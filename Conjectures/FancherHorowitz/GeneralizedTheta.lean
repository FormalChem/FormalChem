import Conjectures.FancherHorowitz.BinaryCutConjectureC
import Conjectures.FancherHorowitz.MultigraphLifting
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators Function

namespace FancherHorowitz

/-- The two poles of a generalized theta graph. -/
abbrev ThetaPole := Fin 2

/-- The poles and the internal vertices indexed by their path and position. -/
abbrev ThetaVertex {k : ℕ} (a : Fin k → ℕ) :=
  ThetaPole ⊕ (Σ i : Fin k, Fin (a i - 1))

/-- The number of vertices, with the two poles listed first. -/
abbrev thetaOrder {k : ℕ} (a : Fin k → ℕ) :=
  2 + ∑ i, (a i - 1)

namespace GeneralizedTheta

variable {k : ℕ} (a : Fin k → ℕ)

private abbrev Internal := Σ i : Fin k, Fin (a i - 1)

/-- The labels (0,1) are the poles. The other labels enumerate internal vertices. -/
noncomputable def vertexEquiv : Fin (thetaOrder a) ≃ ThetaVertex a := by
  have h : Fintype.card (Internal a) = ∑ i, (a i - 1) := by
    simp [Internal, Fintype.card_sigma]
  exact finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl _) ((finCongr h.symm).trans (Fintype.equivFin _).symm))

private abbrev Vertex := Fin (thetaOrder a)
private abbrev Edge := Σ i : Fin k, Fin (a i)
private abbrev Arc := Edge a × Bool

private noncomputable def pole (p : ThetaPole) : Vertex a :=
  (vertexEquiv a).symm (.inl p)

private noncomputable def internal (i : Fin k) (p : Fin (a i - 1)) : Vertex a :=
  (vertexEquiv a).symm (.inr ⟨i, p⟩)

private noncomputable def point (i : Fin k) (p : ℕ) : Vertex a :=
  if hp : p = 0 then pole a 0
  else if ht : p < a i then internal a i ⟨p - 1, by omega⟩
  else pole a 1

private noncomputable def left (e : Edge a) : Vertex a := point a e.1 e.2.val

private noncomputable def right (e : Edge a) : Vertex a := point a e.1 (e.2.val + 1)

private noncomputable def endpoints (x : Arc a) : Vertex a × Vertex a :=
  if x.2 then (left a x.1, right a x.1) else (right a x.1, left a x.1)

end GeneralizedTheta

/-- Consecutive vertices on any of the paths are adjacent in both directions. -/
def generalizedThetaGraph {k : ℕ} (a : Fin k → ℕ)
    (u v : Fin (thetaOrder a)) : Prop :=
  ∃ x : GeneralizedTheta.Arc a, GeneralizedTheta.endpoints a x = (u, v)

noncomputable instance generalizedThetaDecidableRel {k : ℕ} (a : Fin k → ℕ) :
    DecidableRel (generalizedThetaGraph a) := Classical.decRel _

namespace GeneralizedTheta

noncomputable section

open scoped Classical

variable {k : ℕ} {a : Fin k → ℕ}

private theorem pole_ne (p q : ThetaPole) (h : p ≠ q) : pole a p ≠ pole a q :=
  fun he => h (Sum.inl.inj ((vertexEquiv a).symm.injective he))

private theorem internal_ne_pole (i : Fin k) (p : Fin (a i - 1)) (q : ThetaPole) :
    internal a i p ≠ pole a q := fun he =>
  Sum.inr_ne_inl ((vertexEquiv a).symm.injective he)

private theorem internal_eq {i j : Fin k} {p : Fin (a i - 1)} {q : Fin (a j - 1)}
    (h : internal a i p = internal a j q) : i = j ∧ p.val = q.val := by
  have h' := Sum.inr.inj ((vertexEquiv a).symm.injective h)
  exact ⟨congrArg Sigma.fst h', congrArg (fun z : Internal a => z.2.val) h'⟩

private theorem vertex_cases (v : Vertex a) :
    v = pole a 0 ∨ v = pole a 1 ∨ ∃ i p, v = internal a i p := by
  obtain ⟨x, rfl⟩ := (vertexEquiv a).symm.surjective v
  rcases x with p | ⟨i, p⟩
  · fin_cases p
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨i, p, rfl⟩)

@[simp] private theorem point_zero (i : Fin k) : point a i 0 = pole a 0 := by
  simp [point]

private theorem point_last (i : Fin k) (hi : 0 < a i) :
    point a i (a i) = pole a 1 := by
  simp [point, hi.ne']

private theorem point_internal (i : Fin k) (p : Fin (a i - 1)) :
    point a i (p.val + 1) = internal a i p := by
  have hp : p.val + 1 < a i := by have := p.isLt; omega
  simp [point, hp]

private theorem point_cases (i : Fin k) (n : ℕ) (hn : n ≤ a i) :
    (n = 0 ∧ point a i n = pole a 0) ∨
      (n = a i ∧ point a i n = pole a 1) ∨
      ∃ p : Fin (a i - 1), n = p.val + 1 ∧ point a i n = internal a i p := by
  by_cases hz : n = 0
  · subst n
    exact Or.inl ⟨rfl, point_zero i⟩
  by_cases he : n = a i
  · subst n
    exact Or.inr (Or.inl ⟨rfl, point_last i (by omega)⟩)
  let p : Fin (a i - 1) := ⟨n - 1, by omega⟩
  have hp : n = p.val + 1 := by dsimp [p]; omega
  exact Or.inr (Or.inr ⟨p, hp, hp ▸ point_internal i p⟩)

private theorem point_injective (i : Fin k) {m n : ℕ} (hm : m ≤ a i) (hn : n ≤ a i)
    (h : point a i m = point a i n) : m = n := by
  rcases point_cases i m hm with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ | ⟨p, hp, h₁⟩ <;>
    rcases point_cases i n hn with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ | ⟨q, hq, h₂⟩ <;>
    simp only [h₁, h₂] at h
  any_goals rfl
  all_goals first
    | exact (pole_ne _ _ (by decide) h).elim
    | exact (internal_ne_pole _ _ _ h).elim
    | exact (internal_ne_pole _ _ _ h.symm).elim
    | rw [hp, hq, (internal_eq h).2]

private theorem left_ne_right (e : Edge a) : left a e ≠ right a e := by
  intro h
  have hb := e.2.isLt
  have he := point_injective e.1 (by omega) (by omega) h
  omega

private theorem arc_edge (x : Arc a) :
    generalizedThetaGraph a (endpoints a x).1 (endpoints a x).2 :=
  ⟨x, Prod.eta _⟩

private theorem edge_forward (e : Edge a) : generalizedThetaGraph a (left a e) (right a e) :=
  ⟨(e, true), rfl⟩

private theorem edge_backward (e : Edge a) : generalizedThetaGraph a (right a e) (left a e) :=
  ⟨(e, false), rfl⟩

private theorem symmetric {u v : Vertex a} :
    generalizedThetaGraph a u v → generalizedThetaGraph a v u := by
  rintro ⟨⟨e, b⟩, h⟩
  cases b
  · exact ⟨(e, true), by simpa [endpoints] using congrArg Prod.swap h⟩
  · exact ⟨(e, false), by simpa [endpoints] using congrArg Prod.swap h⟩

private theorem loopless (u : Vertex a) : ¬generalizedThetaGraph a u u := by
  rintro ⟨⟨e, b⟩, h⟩
  cases b <;> simp [endpoints, Prod.mk.injEq] at h
  · exact left_ne_right e (h.2.trans h.1.symm)
  · exact left_ne_right e (h.1.trans h.2.symm)


private theorem points_eq_of_interior {i j : Fin k} {m n : ℕ}
    (hm₀ : 0 < m) (hm : m < a i) (hn : n ≤ a j)
    (h : point a i m = point a j n) : i = j := by
  obtain ⟨p, hp, h₁⟩ : ∃ p : Fin (a i - 1), m = p.val + 1 ∧
      point a i m = internal a i p := by
    rcases point_cases i m hm.le with ⟨hz, _⟩ | ⟨hl, _⟩ | hex
    · omega
    · omega
    · exact hex
  rcases point_cases j n hn with ⟨_, h₂⟩ | ⟨_, h₂⟩ | ⟨q, _, h₂⟩
  · exact (internal_ne_pole i p 0 (h₁.symm.trans (h.trans h₂))).elim
  · exact (internal_ne_pole i p 1 (h₁.symm.trans (h.trans h₂))).elim
  · exact (internal_eq (h₁.symm.trans (h.trans h₂))).1

private theorem arc_injective
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j) :
    Function.Injective (endpoints a) := by
  rintro ⟨⟨i, m⟩, b⟩ ⟨⟨j, n⟩, d⟩ h
  have hm := m.isLt
  have hn := n.isLt
  have he :
      (point a i m = point a j n ∧ point a i (m.val + 1) = point a j (n.val + 1)) ∨
      (point a i m = point a j (n.val + 1) ∧ point a i (m.val + 1) = point a j n) := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    cases b <;> cases d <;> simp only [endpoints, left, right, Bool.false_eq_true,
       ↓reduceIte] at h₁ h₂
    · exact Or.inl ⟨h₂, h₁⟩
    · exact Or.inr ⟨h₂, h₁⟩
    · exact Or.inr ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, h₂⟩
  have hi : i = j := by
    by_contra hij
    have hl : a i = 1 := by
      rcases he with h' | h'
      · have hz : m.val = 0 := by
          by_contra! hnz
          exact hij (points_eq_of_interior (Nat.pos_of_ne_zero hnz) hm hn.le h'.1)
        by_contra! hlong
        exact hij (points_eq_of_interior (by omega) (by omega) (by omega) h'.2)
      · have hz : m.val = 0 := by
          by_contra! hnz
          exact hij (points_eq_of_interior (Nat.pos_of_ne_zero hnz) hm (by omega) h'.1)
        by_contra! hlong
        exact hij (points_eq_of_interior (by omega) (by omega) hn.le h'.2)
    have hr : a j = 1 := by
      rcases he with h' | h'
      · have hz : n.val = 0 := by
          by_contra! hnz
          exact hij (points_eq_of_interior (Nat.pos_of_ne_zero hnz) hn hm.le h'.1.symm).symm
        by_contra! hlong
        exact hij (points_eq_of_interior (by omega) (by omega) (by omega) h'.2.symm).symm
      · have hz : n.val = 0 := by
          by_contra! hnz
          exact hij (points_eq_of_interior (Nat.pos_of_ne_zero hnz) hn (by omega) h'.2.symm).symm
        by_contra! hlong
        exact hij (points_eq_of_interior (by omega) (by omega) hm.le h'.1.symm).symm
    exact hij (hshort i j hl hr)
  subst j
  have hd (hp : point a i m = point a i (n.val + 1))
      (hq : point a i (m.val + 1) = point a i n) : False := by
    have h₁ := point_injective i hm.le (by omega) hp
    have h₂ := point_injective i (by omega) hn.le hq
    omega
  have hm' : m = n := by
    rcases he with h' | h'
    · exact Fin.ext (point_injective i hm.le hn.le h'.1)
    · exact (hd h'.1 h'.2).elim
  subst n
  have hb : b = d := by
    cases b <;> cases d
    · rfl
    · exact (left_ne_right ⟨i, m⟩ (congrArg Prod.snd h)).elim
    · exact (left_ne_right ⟨i, m⟩ (congrArg Prod.fst h)).elim
    · rfl
  subst d
  rfl

private def visit {β : Type*} (poles : ThetaPole → β)
    (inside : ∀ i, Fin (a i - 1) → β) (v : Vertex a) : β :=
  match vertexEquiv a v with
  | .inl p => poles p
  | .inr ⟨i, n⟩ => inside i n

@[simp] private theorem visit_pole {β : Type*} (poles : ThetaPole → β)
    (inside : ∀ i, Fin (a i - 1) → β) (p : ThetaPole) :
    visit poles inside (pole a p) = poles p := by simp [visit, pole]

@[simp] private theorem visit_internal {β : Type*} (poles : ThetaPole → β)
    (inside : ∀ i, Fin (a i - 1) → β) (i : Fin k) (p : Fin (a i - 1)) :
    visit poles inside (internal a i p) = inside i p := by simp [visit, internal]

private def restrictedGraph (keep : Edge a → Prop) (u v : Vertex a) : Prop :=
  ∃ x : Arc a, keep x.1 ∧ endpoints a x = (u, v)

private theorem restricted_forward (keep : Edge a → Prop) (e : Edge a) (he : keep e) :
    restrictedGraph keep (left a e) (right a e) :=
  ⟨(e, true), he, rfl⟩

private theorem restricted_symmetric {keep : Edge a → Prop} {u v : Vertex a} :
    restrictedGraph keep u v → restrictedGraph keep v u := by
  rintro ⟨⟨e, b⟩, he, h⟩
  cases b
  · exact ⟨(e, true), he, by simpa [endpoints] using congrArg Prod.swap h⟩
  · exact ⟨(e, false), he, by simpa [endpoints] using congrArg Prod.swap h⟩

private theorem path_reaches (keep : Edge a → Prop) (i : Fin k) {m n : ℕ}
    (hmn : m ≤ n) (hn : n ≤ a i)
    (hkeep : ∀ e : Fin (a i), m ≤ e.val → e.val < n → keep ⟨i, e⟩) :
    Relation.ReflTransGen (restrictedGraph keep) (point a i m) (point a i n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact .refl
  | succ n hmn ih =>
    have he : n < a i := by omega
    exact (ih (by omega) fun e h₁ h₂ => hkeep e h₁ (by omega)).tail
      (restricted_forward keep ⟨i, ⟨n, he⟩⟩ (hkeep ⟨n, he⟩ hmn (Nat.lt_succ_self n)))

private theorem reverse_reaches {keep : Edge a → Prop} {u v : Vertex a}
    (h : Relation.ReflTransGen (restrictedGraph keep) u v) :
    Relation.ReflTransGen (restrictedGraph keep) v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (restricted_symmetric he)).trans ih

private theorem exists_cut_arc {r u : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (P : Vertex a → Prop) (hu : P u) (hr : ¬ P r) :
    ∃ v, v ≠ r ∧ P v ∧ ¬ P (T.parent v) := by
  by_contra! hn
  have h : ∀ j : ℕ, P (T.parent^[j] u) := by
    intro j
    induction j with
    | zero => exact hu
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hn _ (fun he => hr (he ▸ ih)) ih
  exact hr (T.reaches_root u ▸ h _)

private theorem no_two_cycle {r u v : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (hu : u ≠ r) (huv : T.parent u = v) (hvu : T.parent v = u) : False := by
  have hcycle : T.parent^[2] u = u := by
    simpa [Function.iterate_succ_apply', huv] using hvu
  have hreach : T.parent^[2 * thetaOrder a] u = r := by
    simp only [two_mul, Function.iterate_add_apply, T.reaches_root]
  rw [Function.iterate_mul, Function.iterate_fixed hcycle] at hreach
  exact hu hreach

private def treeArc {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (v : {v // v ≠ r}) : Arc a :=
  Classical.choose (T.valid_edge v v.property)

private theorem treeArc_spec {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (v : {v // v ≠ r}) : endpoints a (treeArc T v) = (v.val, T.parent v) :=
  Classical.choose_spec (T.valid_edge v v.property)

private def used {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) : Finset (Edge a) :=
  Finset.univ.image (fun v => (treeArc T v).1)

private theorem mem_used (hshort : ∀ i j, a i = 1 → a j = 1 → i = j) {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (e : Edge a) : e ∈ used T ↔
    ∃ b : Bool, (endpoints a (e, b)).1 ≠ r ∧
      T.parent (endpoints a (e, b)).1 = (endpoints a (e, b)).2 := by
  constructor
  · intro he
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp he
    refine ⟨(treeArc T v).2, ?_⟩
    have h := treeArc_spec T v
    conv at h => lhs; rw [← Prod.eta (treeArc T v), hv]
    rw [congrArg Prod.fst h, congrArg Prod.snd h]
    exact ⟨v.property, rfl⟩
  · intro h
    obtain ⟨b, hb, hp⟩ := h
    let v : {v // v ≠ r} := ⟨(endpoints a (e, b)).1, hb⟩
    have h : treeArc T v = (e, b) :=
      arc_injective hshort ((treeArc_spec T v).trans (by simp [v, hp]))
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, congrArg Prod.fst h⟩


private theorem treeArc_edge_injective {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) :
  Function.Injective (fun v : {v // v ≠ r} => (treeArc T v).1) := by
  intro u v he
  apply Subtype.ext
  by_contra hne
  change (treeArc T u).1 = (treeArc T v).1 at he
  have h₁ := treeArc_spec T u
  have h₂ := treeArc_spec T v
  generalize hux : treeArc T u = x at he h₁
  generalize hvx : treeArc T v = y at he h₂
  rcases x with ⟨e, b⟩
  rcases y with ⟨f, d⟩
  change e = f at he
  subst f
  cases b <;> cases d <;> simp [endpoints, Prod.mk.injEq] at h₁ h₂
  · exact hne (h₁.1.symm.trans h₂.1)
  · exact no_two_cycle T u.property (h₁.2.symm.trans h₂.1) (h₂.2.symm.trans h₁.1)
  · exact no_two_cycle T u.property (h₁.2.symm.trans h₂.1) (h₂.2.symm.trans h₁.1)
  · exact hne (h₁.1.symm.trans h₂.1)

private theorem card_used {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) :
    (used T).card = thetaOrder a - 1 := by
  rw [used, Finset.card_image_of_injective _ (treeArc_edge_injective T), Finset.card_univ]
  simp [Fintype.card_subtype_compl]

private def omitted {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) :
    Finset (Edge a) := Finset.univ \ used T

@[simp] private theorem mem_omitted {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (e : Edge a) : e ∈ omitted T ↔ e ∉ used T := by
  simp [omitted]

private theorem card_omitted (ha : ∀ i, 1 ≤ a i) {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) : (omitted T).card = k - 1 := by
  have hsum : (∑ i, (a i - 1)) + k = ∑ i, a i := by
    calc
      _ = (∑ i, (a i - 1)) + ∑ _ : Fin k, (1 : ℕ) := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
  rw [omitted, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_used]
  simp only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, thetaOrder]
  omega

-- A cut between two omitted edges isolates the internal vertices between them.
private def segment (i : Fin k) (l u : ℕ) : Vertex a → Prop :=
  visit (fun _ => False) (fun j p => i = j ∧ l ≤ p.val ∧ p.val < u)

private theorem segment_point {i : Fin k} {l u : ℕ} (hu : u < a i)
    (j : Fin k) {n : ℕ} (hn : n ≤ a j) :
    segment i l u (point a j n) ↔ i = j ∧ l < n ∧ n ≤ u := by
  rcases point_cases j n hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨p, rfl, h⟩
  · simp [segment, h]
  · rw [h, segment, visit_pole]
    constructor
    · exact False.elim
    · rintro ⟨rfl, _, hb⟩
      omega
  · rw [h, segment, visit_internal]
    omega

private theorem segment_crossing {i : Fin k} {l u : Fin (a i)}
    (x : Arc a)
    (hc : ¬(segment i l.val u.val (endpoints a x).1 ↔
      segment i l.val u.val (endpoints a x).2)) :
    x.1 = ⟨i, l⟩ ∨ x.1 = ⟨i, u⟩ := by
  rcases x with ⟨⟨j, n⟩, b⟩
  have hn := n.isLt
  have hc' : ¬(segment i l.val u.val (point a j n) ↔
      segment i l.val u.val (point a j (n.val + 1))) := by
    cases b
    · exact fun hh => hc hh.symm
    · exact hc
  rw [segment_point u.isLt j hn.le, segment_point u.isLt j (by omega)] at hc'
  have he : i = j := by
    by_contra hnij
    simp [hnij] at hc'
  subst j
  have hval : n.val = l.val ∨ n.val = u.val := by omega
  rcases hval with h | h
  · exact Or.inl (by rw [Fin.ext h])
  · exact Or.inr (by rw [Fin.ext h])

private theorem omitted_injective {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) :
    Set.InjOn Sigma.fst (↑(omitted T) : Set (Edge a)) := by
  rintro ⟨i, m⟩ hm ⟨j, n⟩ hn he
  change i = j at he
  subst j
  have one (l u : Fin (a i)) (hlt : l < u) (hl : (⟨i, l⟩ : Edge a) ∈ omitted T)
      (hu : (⟨i, u⟩ : Edge a) ∈ omitted T) : False := by
    let P : Vertex a → Prop := segment i l.val u.val
    let p : Fin (a i - 1) := ⟨l.val, by have := u.isLt; change l.val < u.val at hlt; omega⟩
    have hp : P (internal a i p) := by
      simpa [P, p, segment] using hlt
    have hs : ¬P (pole a 0) := by simp [P, segment]
    have hc : ∃ v, v ≠ r ∧ ¬(P v ↔ P (T.parent v)) := by
      by_cases hr : P r
      · obtain ⟨v, hv, hv₁, hv₂⟩ := exists_cut_arc T (fun x => ¬P x) hs (not_not_intro hr)
        exact ⟨v, hv, fun hh => hv₂ (fun ht => hv₁ (hh.mpr ht))⟩
      · obtain ⟨v, hv, hv₁, hv₂⟩ := exists_cut_arc T P hp hr
        exact ⟨v, hv, fun hh => hv₂ (hh.mp hv₁)⟩
    obtain ⟨v, hv, hc⟩ := hc
    let w : {v // v ≠ r} := ⟨v, hv⟩
    have hspec := treeArc_spec T w
    have he := segment_crossing (l := l) (u := u) (treeArc T w)
      (by simpa only [hspec] using hc)
    have hused : (treeArc T w).1 ∈ used T :=
      Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    rcases he with he | he
    · exact (mem_omitted T _).mp hl (he ▸ hused)
    · exact (mem_omitted T _).mp hu (he ▸ hused)
  rcases lt_trichotomy m n with h | h | h
  · exact (one m n h hm hn).elim
  · cases h
    rfl
  · exact (one n m h hn hm).elim

private theorem exactly_one_intact (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) :
    ∃! j : Fin k, ∀ e : Fin (a j), (⟨j, e⟩ : Edge a) ∈ used T := by
  let bad := (omitted T).image Sigma.fst
  have hbad : bad.card = k - 1 := by
    rw [Finset.card_image_of_injOn (omitted_injective T), card_omitted ha]
  have hgood : (Finset.univ \ bad).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hbad]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hgood
  have hiff (i : Fin k) : i ∈ (Finset.univ \ bad) ↔
      ∀ e : Fin (a i), (⟨i, e⟩ : Edge a) ∈ used T := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hi e
      by_contra he
      exact hi (Finset.mem_image.mpr ⟨⟨i, e⟩, (mem_omitted T _).mpr he, rfl⟩)
    · intro hi he
      obtain ⟨⟨n, p⟩, hp, rfl⟩ := Finset.mem_image.mp he
      exact (mem_omitted T _).mp hp (hi p)
  exact ⟨j, (hiff j).mp (by simp [hj]), fun i hi => by simpa [hj] using (hiff i).mpr hi⟩

private structure Gaps (a : Fin k → ℕ) where
  intact : Fin k
  atPath : ∀ i : {i : Fin k // i ≠ intact}, Fin (a i.1)

private def Gaps.keeps (g : Gaps a) (e : Edge a) : Prop :=
  ∀ h : e.1 ≠ g.intact, e.2 ≠ g.atPath ⟨e.1, h⟩

private def gapsOfTree (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) : Gaps a := by
  let j := (exactly_one_intact hk ha T).choose
  exact ⟨j, fun i => Classical.choose (show ∃ e : Fin (a i.1), (⟨i.1, e⟩ : Edge a) ∉ used T from
    not_forall.mp (fun h => i.2 ((exactly_one_intact hk ha T).choose_spec.2 i.1 h)))⟩

private theorem gapsOfTree_keeps (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) (e : Edge a) :
    (gapsOfTree hk ha T).keeps e ↔ e ∈ used T := by
  let j := (exactly_one_intact hk ha T).choose
  by_cases he : e.1 = j
  · exact iff_of_true (fun h => (h he).elim) (by
      rcases e with ⟨i, p⟩
      change i = j at he
      subst i
      exact (exactly_one_intact hk ha T).choose_spec.1 p)
  have hm : (⟨e.1, (gapsOfTree hk ha T).atPath ⟨e.1, he⟩⟩ : Edge a) ∈ omitted T :=
    (mem_omitted T _).mpr (Classical.choose_spec (show ∃ p : Fin (a e.1),
      (⟨e.1, p⟩ : Edge a) ∉ used T from not_forall.mp
        (fun h => he ((exactly_one_intact hk ha T).choose_spec.2 _ h))))
  constructor
  · intro hg
    by_contra h
    have heq := omitted_injective T ((mem_omitted T _).mpr h) hm rfl
    exact hg he (congrArg (fun d : Edge a => d.2.val) heq |> Fin.ext)
  · intro hu h hp
    apply (mem_omitted T _).mp hm
    have heq : e = ⟨e.1, (gapsOfTree hk ha T).atPath ⟨e.1, he⟩⟩ := by
      cases e
      exact Sigma.ext rfl (heq_of_eq hp)
    simpa only [← heq] using hu

private theorem gaps_connected (ha : ∀ i, 1 ≤ a i) (g : Gaps a) (u v : Vertex a) :
    Relation.ReflTransGen (restrictedGraph g.keeps) u v := by
  have bridge : Relation.ReflTransGen (restrictedGraph g.keeps) (pole a 0) (pole a 1) := by
    simpa [point_last g.intact (ha g.intact)] using
      path_reaches g.keeps g.intact (m := 0) (n := a g.intact) (Nat.zero_le _) le_rfl
        (fun _ _ _ h => (h rfl).elim)
  have reach (v : Vertex a) :
      Relation.ReflTransGen (restrictedGraph g.keeps) (pole a 0) v := by
    rcases vertex_cases v with rfl | rfl | ⟨i, p, rfl⟩
    · exact .refl
    · exact bridge
    have hp : p.val + 1 ≤ a i := by have := p.isLt; omega
    by_cases hi : i = g.intact
    · subst i
      simpa [point_internal] using path_reaches g.keeps g.intact (Nat.zero_le _) hp
        (fun _ _ _ h => (h rfl).elim)
    let gap := g.atPath ⟨i, hi⟩
    by_cases h : p.val < gap.val
    · simpa [point_internal] using path_reaches g.keeps i (Nat.zero_le _) hp
        (fun e _ he hne heg => by
          have hval : e.val = gap.val := congrArg Fin.val heg
          omega)
    · apply bridge.trans
      apply reverse_reaches
      simpa [point_internal, point_last i (ha i)] using
        path_reaches g.keeps i hp le_rfl (fun e he _ hne heg => by
          have hval : e.val = gap.val := congrArg Fin.val heg
          omega)
  exact (reverse_reaches (reach u)).trans (reach v)

private def gapsTree (ha : ∀ i, 1 ≤ a i) (g : Gaps a) (r : Vertex a) :
    RootedTree (generalizedThetaGraph a) r :=
  let T := (trees_of_strongly_connected (gaps_connected ha g) r).some
  ⟨T.parent, T.root_fixed, fun v hv => by
    obtain ⟨x, _, hx⟩ := T.valid_edge v hv
    exact ⟨x, hx⟩, T.reaches_root⟩

private theorem gapsTree_keeps (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j) (g : Gaps a) (r : Vertex a)
    (e : Edge a) : e ∈ used (gapsTree ha g r) ↔ g.keeps e := by
  let T := gapsTree ha g r
  have hsub : ∀ e ∈ used T, g.keeps e := by
    intro f hf
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hf
    let U := (trees_of_strongly_connected (gaps_connected ha g) r).some
    obtain ⟨x, hx, hx'⟩ := U.valid_edge v v.property
    have he := arc_injective hshort ((treeArc_spec T v).trans hx'.symm)
    rw [← hv, congrArg Prod.fst he]
    exact hx
  constructor
  · exact hsub e
  · intro he
    have hfull : ∀ f : Fin (a g.intact), (⟨g.intact, f⟩ : Edge a) ∈ used T := by
      -- Every broken path already omits its prescribed edge, so only the intact path can be full.
      obtain ⟨j, hj, _⟩ := exactly_one_intact hk ha T
      have hji : j = g.intact := by
        by_contra hn
        exact hsub ⟨j, g.atPath ⟨j, hn⟩⟩ (hj _) hn rfl
      exact hji ▸ hj
    by_contra hn
    by_cases hi : e.1 = g.intact
    · rcases e with ⟨i, p⟩
      change i = g.intact at hi
      subst i
      exact hn (hfull p)
    have hgap : (⟨e.1, g.atPath ⟨e.1, hi⟩⟩ : Edge a) ∈ omitted T := by
      apply (mem_omitted T _).mpr
      intro h
      exact hsub _ h hi rfl
    have h := omitted_injective T ((mem_omitted T _).mpr hn) hgap rfl
    exact he hi (Fin.ext (congrArg (fun f : Edge a => f.2.val) h))


private def directs {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (e : Edge a) (b : Bool) : Prop :=
  (endpoints a (e, b)).1 ≠ r ∧
    T.parent (endpoints a (e, b)).1 = (endpoints a (e, b)).2

private theorem only_one_direction {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) (e : Edge a) (b : Bool)
    (h₁ : directs T e b) (h₂ : directs T e (!b)) : False := by
  cases b
  · exact no_two_cycle T h₁.1 h₁.2 h₂.2
  · exact no_two_cycle T h₁.1 h₁.2 h₂.2

private theorem directs_of_cut {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (e : Edge a) (P : Vertex a → Prop) (hl : ¬P (left a e)) (hr : P (right a e))
    (hcut : ∀ f ∈ used T, ¬(P (left a f) ↔ P (right a f)) → f = e) :
    ∀ b : Bool, directs T e b ↔ (if b then P r else ¬P r) := by
  have one (b : Bool) (hb : if b then P r else ¬P r) : directs T e b := by
    have hex : ∃ v, v ≠ r ∧ (if b then ¬P v ∧ P (T.parent v) else P v ∧ ¬P (T.parent v)) := by
      cases b
      · exact exists_cut_arc T P hr hb
      · obtain ⟨v, hv, hv₁, hv₂⟩ := exists_cut_arc T (fun x => ¬P x) hl (not_not_intro hb)
        exact ⟨v, hv, hv₁, not_not.mp hv₂⟩
    obtain ⟨v, hv, hvp⟩ := hex
    let w : {v // v ≠ r} := ⟨v, hv⟩
    have hs : endpoints a (treeArc T w) = (v, T.parent v) := treeArc_spec T w
    have huse : (treeArc T w).1 ∈ used T :=
      Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    generalize hw : treeArc T w = x at hs huse
    obtain ⟨f, d⟩ := x
    have hne : ¬(P (left a f) ↔ P (right a f)) := by
      cases d <;> cases b <;> simp [endpoints, Prod.mk.injEq] at hs hvp
      · exact fun h => hvp.2 ((hs.2 ▸ h).mpr (hs.1 ▸ hvp.1))
      · exact fun h => hvp.1 ((hs.1 ▸ h).mp (hs.2 ▸ hvp.2))
      · exact fun h => hvp.2 ((hs.2 ▸ h).mp (hs.1 ▸ hvp.1))
      · exact fun h => hvp.1 ((hs.1 ▸ h).mpr (hs.2 ▸ hvp.2))
    have hf := hcut f huse hne
    subst f
    have hd : d = b := by
      cases d <;> cases b <;> simp [endpoints, Prod.mk.injEq] at hs hvp ⊢
      · exact (hvp.1 (hs.1 ▸ hr)).elim
      · exact (hl (hs.1.symm ▸ hvp.1)).elim
    subst d
    exact ⟨by simpa only [congrArg Prod.fst hs] using hv,
      by rw [congrArg Prod.fst hs, congrArg Prod.snd hs]⟩
  intro b
  refine ⟨fun h => ?_, one b⟩
  by_contra hr'
  have hop : if !b then P r else ¬P r := by cases b <;> simpa using hr'
  exact only_one_direction T e b h (one (!b) hop)

-- The root determines where the cyclic ordering of a broken path starts.
private def pivot (i : Fin k) : Vertex a → ℕ :=
  visit (fun _ => 0) (fun j p => if i = j then p.val + 1 else 0)

private theorem segment_iff_pivot (i : Fin k) (l u : ℕ) (r : Vertex a) :
    segment i l u r ↔ l < pivot i r ∧ pivot i r ≤ u := by
  rcases vertex_cases r with rfl | rfl | ⟨j, p, rfl⟩
  · simp [segment, pivot]
  · simp [segment, pivot]
  · by_cases h : i = j <;> simp [segment, pivot, h]

private theorem broken_direction {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (g : Gaps a) (hg : ∀ f, f ∈ used T ↔ g.keeps f)
    (i : Fin k) (hi : i ≠ g.intact) (e : Fin (a i)) (he : e ≠ g.atPath ⟨i, hi⟩) :
    directs T ⟨i, e⟩ true ↔
      if e < g.atPath ⟨i, hi⟩ then
        e.val < pivot i r ∧ pivot i r ≤ (g.atPath ⟨i, hi⟩).val
      else ¬((g.atPath ⟨i, hi⟩).val < pivot i r ∧ pivot i r ≤ e.val) := by
  let d := g.atPath ⟨i, hi⟩
  change directs T ⟨i, e⟩ true ↔ if e < d then _ else _
  by_cases hed : e < d
  · rw [ite_eq_left hed, ← segment_iff_pivot]
    have hn : ¬segment i e.val d.val (left a ⟨i, e⟩) := by
      simp [left, segment_point d.isLt i e.isLt.le]
    have hp : segment i e.val d.val (right a ⟨i, e⟩) := by
      rw [right, segment_point d.isLt i (Nat.succ_le_of_lt e.isLt)]
      exact ⟨rfl, Nat.lt_succ_self _, hed⟩
    refine directs_of_cut T ⟨i, e⟩ _ hn hp (fun f hf hcross => ?_) true
    rcases segment_crossing (l := e) (u := d) (f, true) hcross with h | h
    · exact h
    · change f = _ at h
      subst f
      exact ((hg _).mp hf hi rfl).elim
  · rw [ite_eq_right hed, ← segment_iff_pivot]
    have hde : d < e := lt_of_le_of_ne (le_of_not_gt hed) he.symm
    have hp : segment i d.val e.val (left a ⟨i, e⟩) := by
      rw [left, segment_point e.isLt i e.isLt.le]
      exact ⟨rfl, hde, le_rfl⟩
    have hn : ¬segment i d.val e.val (right a ⟨i, e⟩) := by
      simp [right, segment_point e.isLt i (Nat.succ_le_of_lt e.isLt)]
    refine directs_of_cut T ⟨i, e⟩ (fun v => ¬segment i d.val e.val v)
      (not_not_intro hp) hn (fun f hf hcross => ?_) true
    have hc : ¬(segment i d.val e.val (left a f) ↔ segment i d.val e.val (right a f)) :=
      fun h => hcross (not_congr h)
    rcases segment_crossing (l := d) (u := e) (f, true) hc with h | h
    · change f = _ at h
      subst f
      exact ((hg _).mp hf hi rfl).elim
    · exact h

private def bridgeSide (g : Gaps a) (e : Fin (a g.intact)) : Vertex a → Prop :=
  visit (fun p => p = 1)
    (fun i p => if h : i ≠ g.intact then (g.atPath ⟨i, h⟩).val ≤ p.val
      else e.val ≤ p.val)

private def bridgeThreshold (g : Gaps a) (e : Fin (a g.intact)) (i : Fin k) : ℕ :=
  if h : i ≠ g.intact then (g.atPath ⟨i, h⟩).val else e.val

private theorem bridgeThreshold_lt (g : Gaps a) (e : Fin (a g.intact)) (i : Fin k) :
    bridgeThreshold g e i < a i := by
  unfold bridgeThreshold
  split
  · exact Fin.isLt _
  · rename_i h
    simpa only [not_not.mp h] using e.isLt

private theorem bridgeSide_point (g : Gaps a) (e : Fin (a g.intact)) (i : Fin k) (n : ℕ)
    (hn : n ≤ a i) :
    bridgeSide g e (point a i n) ↔ bridgeThreshold g e i < n := by
  rcases point_cases i n hn with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨p, rfl, h⟩
  · rw [h, bridgeSide, visit_pole]
    simp
  · rw [h, bridgeSide, visit_pole]
    simp [bridgeThreshold_lt]
  · rw [h, bridgeSide, visit_internal]
    unfold bridgeThreshold
    split <;> omega

private theorem intact_direction {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (g : Gaps a) (hg : ∀ f, f ∈ used T ↔ g.keeps f) (e : Fin (a g.intact)) :
    ∀ b : Bool, directs T ⟨g.intact, e⟩ b ↔
      if b then bridgeSide g e r else ¬bridgeSide g e r := by
  refine directs_of_cut T ⟨g.intact, e⟩ (bridgeSide g e) ?_ ?_ ?_
  · simp [left, bridgeSide_point g e g.intact _ e.isLt.le, bridgeThreshold]
  · simp [right, bridgeSide_point g e g.intact _ (Nat.succ_le_of_lt e.isLt), bridgeThreshold]
  · rintro ⟨i, f⟩ hf hcross
    simp only [left, right] at hcross
    rw [bridgeSide_point g e i _ f.isLt.le,
      bridgeSide_point g e i _ (Nat.succ_le_of_lt f.isLt)] at hcross
    have hval : f.val = bridgeThreshold g e i := by omega
    by_cases hi : i = g.intact
    · subst i
      simp [bridgeThreshold] at hval
      rw [Fin.ext hval]
    · simp [bridgeThreshold, hi] at hval
      exact ((hg _).mp hf hi (Fin.ext hval)).elim


private theorem treeSum_pos {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    {W : Fin N → Fin N → ℝ} (hW : ∀ u v, G u v → 0 < W u v)
    (hT : ∀ r, Nonempty (RootedTree G r)) (r : Fin N) :
    0 < treeSum G W r := by
  obtain ⟨T⟩ := hT r
  exact Finset.sum_pos (fun U _ =>
    Finset.prod_pos fun v hv => hW _ _ (U.valid_edge _ (Finset.mem_erase.mp hv).1))
    ⟨T, Finset.mem_univ _⟩

private theorem theta_trees (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) (r : Vertex a) :
    Nonempty (RootedTree (generalizedThetaGraph a) r) :=
  let j : Fin k := ⟨0, hk⟩
  ⟨gapsTree ha ⟨j, fun i => ⟨0, ha i⟩⟩ r⟩

-- Scaling each outgoing row by its tree sum gives a common denominator.
private theorem treeWeight_balFlux {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    (W : Fin N → Fin N → ℝ) {r : Fin N} (T : RootedTree G r) :
    treeWeight (balFlux G W) T =
      (∏ u ∈ Finset.univ.erase r, treeSum G W u) * treeWeight W T := by
  rw [treeWeight, treeWeight, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun u hu => by
    simp only [balFlux, ite_eq_left (T.valid_edge u (Finset.mem_erase.mp hu).1)]

private theorem treeSum_balFlux {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (r : Fin N) :
    treeSum G (balFlux G W) r = ∏ u, treeSum G W u := by
  simp only [treeSum, treeWeight_balFlux, ← Finset.mul_sum]
  change (∏ u ∈ Finset.univ.erase r, treeSum G W u) * treeSum G W r = _
  rw [mul_comm, ← Finset.prod_insert (Finset.notMem_erase r Finset.univ), Finset.insert_erase
    (Finset.mem_univ r)]
  rfl

private theorem P_mat_balFlux {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u, 0 < treeSum G W u) (r : Fin N) (e : Fin N × Fin N) :
    P_mat G (balFlux G W) r e = P_mat G W r e := by
  let c := ∏ u ∈ Finset.univ.erase r, treeSum G W u
  have hc : 0 < c := Finset.prod_pos fun u _ => hW u
  have ht (T : RootedTree G r) :
      (if T.usesEdge e then treeWeight (balFlux G W) T else 0) =
        c * (if T.usesEdge e then treeWeight W T else 0) := by
    split
    · exact treeWeight_balFlux W T
    · simp
  unfold P_mat
  rw [show treeSum G (balFlux G W) r = c * treeSum G W r by
    simp only [treeSum, treeWeight_balFlux, Finset.mul_sum, c]]
  simp only [ht, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

private def difference (q : Vertex a → Vertex a → ℝ) (e : Edge a) : ℝ :=
  q (left a e) (right a e) - q (right a e) (left a e)

private theorem conservation_edges
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (W : Vertex a → Vertex a → ℝ) (r : Vertex a) :
    (∑ e : Edge a, ((if left a e = r then difference (balFlux (generalizedThetaGraph a) W) e else 0) -
      (if right a e = r then difference (balFlux (generalizedThetaGraph a) W) e else 0))) = 0 := by
  classical
  let G := generalizedThetaGraph a
  let q := balFlux G W
  let f (x : Vertex a × Vertex a) :=
    (if x.1 = r then q x.1 x.2 else 0) - (if x.2 = r then q x.1 x.2 else 0)
  have hx : (∑ x : Arc a, f (endpoints a x)) = ∑ x : Vertex a × Vertex a, f x := by
    rw [← Finset.sum_image (f := f) (g := endpoints a)
      (fun x _ y _ h => arc_injective hshort h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    rintro ⟨u, v⟩ _ h
    have hn : ¬G u v := fun ⟨x, hx⟩ => h (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    simp [f, q, balFlux, hn]
  have ha : (∑ x : Vertex a × Vertex a, f x) = 0 := by
    simp only [f, Finset.sum_sub_distrib]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sub_eq_zero.mpr (balFlux_stationary G W r).symm
  rw [Fintype.sum_prod_type] at hx
  apply Eq.trans _ (hx.trans ha)
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  by_cases hl : left a e = r <;> by_cases hr : right a e = r <;>
    simp [difference, f, endpoints, hl, hr, q] <;> ring

private theorem point_eq_start (i : Fin k) (n : ℕ) (hn : n ≤ a i) :
    point a i n = pole a 0 ↔ n = 0 := by
  rcases point_cases i n hn with ⟨rfl, h⟩ | ⟨he, h⟩ | ⟨p, he, h⟩
  · simp [h]
  · have hne : n ≠ 0 := fun hz => pole_ne 0 1 (by decide) ((point_zero i).symm.trans (hz ▸ h))
    simp [h, hne, pole_ne 1 0 (by decide)]
  · have hne := internal_ne_pole i p 0
    simp [he, point_internal, hne]

private theorem point_eq_internal (i j : Fin k) (p : Fin (a j - 1)) (n : ℕ)
    (hn : n ≤ a i) :
    point a i n = internal a j p ↔ i = j ∧ n = p.val + 1 := by
  constructor
  · intro he
    rcases point_cases i n hn with ⟨_, h⟩ | ⟨_, h⟩ | ⟨q, hq, h⟩
    · exact (internal_ne_pole j p 0 (he.symm.trans h)).elim
    · exact (internal_ne_pole j p 1 (he.symm.trans h)).elim
    · obtain ⟨hi, hp⟩ := internal_eq (h.symm.trans he)
      exact ⟨hi, by omega⟩
  · rintro ⟨rfl, rfl⟩
    exact point_internal i p

private theorem flux_path
    (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (W : Vertex a → Vertex a → ℝ) :
    ∃ f : Fin k → ℝ, (∀ e : Edge a, difference (balFlux (generalizedThetaGraph a) W) e = f e.1)
      ∧ ∑ i, f i = 0 := by
  let q := balFlux (generalizedThetaGraph a) W
  let f (i : Fin k) := difference q ⟨i, ⟨0, ha i⟩⟩
  have adjacent (i : Fin k) (n : ℕ) (hn : n + 1 < a i) :
      difference q ⟨i, ⟨n + 1, hn⟩⟩ = difference q ⟨i, ⟨n, by omega⟩⟩ := by
    let p : Fin (a i - 1) := ⟨n, by omega⟩
    have h := conservation_edges hshort W (internal a i p)
    change (∑ e : Edge a, ((if left a e = internal a i p then difference q e else 0) -
      (if right a e = internal a i p then difference q e else 0))) = 0 at h
    rw [Finset.sum_sub_distrib, Fintype.sum_sigma, Fintype.sum_sigma] at h
    have hl : (∑ j : Fin k, ∑ e : Fin (a j),
        if left a ⟨j, e⟩ = internal a i p then difference q ⟨j, e⟩ else 0) =
        difference q ⟨i, ⟨n + 1, hn⟩⟩ := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (⟨n + 1, hn⟩ : Fin (a i))]
        · exact ite_eq_left (point_internal i p)
        · intro e _ hne
          have hpoint := point_eq_internal i i p e.val e.isLt.le
          have hv : e.val ≠ n + 1 := fun h => hne (Fin.ext h)
          simp [left, p, hpoint, hv]
        · simp
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro e _
        simp [left, point_eq_internal j i p e.val e.isLt.le, hj]
      · simp
    have hr : (∑ j : Fin k, ∑ e : Fin (a j),
        if right a ⟨j, e⟩ = internal a i p then difference q ⟨j, e⟩ else 0) =
        difference q ⟨i, ⟨n, by omega⟩⟩ := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (a i))]
        · exact ite_eq_left (point_internal i p)
        · intro e _ hne
          have hpoint := point_eq_internal i i p (e.val + 1) (Nat.succ_le_of_lt e.isLt)
          have hv : e.val ≠ n := fun h => hne (Fin.ext h)
          simp [right, hpoint, p, hv]
        · simp
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro e _
        simp [right, point_eq_internal j i p (e.val + 1) (Nat.succ_le_of_lt e.isLt), hj]
      · simp
    exact sub_eq_zero.mp (by simpa only [hl, hr] using h)
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨i, ⟨n, hn⟩⟩
    induction n with
    | zero => rfl
    | succ n ih => exact (adjacent i n hn).trans (ih (Nat.lt_of_succ_lt hn))
  · have h := conservation_edges hshort W (pole a 0)
    change (∑ e : Edge a, ((if left a e = pole a 0 then difference q e else 0) -
      (if right a e = pole a 0 then difference q e else 0))) = 0 at h
    rw [Fintype.sum_sigma] at h
    rwa [show (∑ i : Fin k, ∑ e : Fin (a i),
        ((if left a ⟨i, e⟩ = pole a 0 then difference q ⟨i, e⟩ else 0) -
        (if right a ⟨i, e⟩ = pole a 0 then difference q ⟨i, e⟩ else 0))) = ∑ i, f i from by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (⟨0, ha i⟩ : Fin (a i))]
      · simp [f, left, right, point_eq_start i 1 (ha i)]
      · intro e _ he
        have hz : e.val ≠ 0 := fun h => he (Fin.ext h)
        simp [left, right, point_eq_start i e.val e.isLt.le,
          point_eq_start i (e.val + 1) (Nat.succ_le_of_lt e.isLt), hz]
      · simp] at h


private def pathSlice (F : Finset (Edge a)) (i : Fin k) : Finset (Fin (a i)) :=
  Finset.univ.filter (fun e => (⟨i, e⟩ : Edge a) ∈ F)

@[simp] private theorem mem_pathSlice (F : Finset (Edge a)) (i : Fin k) (e : Fin (a i)) :
    e ∈ pathSlice F i ↔ (⟨i, e⟩ : Edge a) ∈ F := by simp [pathSlice]

private def cyclicRank (p n m : ℕ) : ℕ := if p ≤ m then m else m + n

private theorem cyclicRank_lt_iff {p n e d : ℕ} (he : e < n) (hd : d < n) (hne : e ≠ d) :
    cyclicRank p n d < cyclicRank p n e ↔
      if e < d then e < p ∧ p ≤ d else ¬(d < p ∧ p ≤ e) := by
  unfold cyclicRank
  split <;> split <;> split <;> omega

private theorem cyclicRank_injective {n : ℕ} (p : ℕ) :
    Function.Injective (fun e : Fin n => cyclicRank p n e.val) := by
  intro e d h
  have he := e.isLt
  have hd := d.isLt
  apply Fin.ext
  simp only [cyclicRank] at h
  split at h <;> split at h <;> omega

private theorem broken_direction_rank {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (g : Gaps a) (hg : ∀ f, f ∈ used T ↔ g.keeps f)
    (i : Fin k) (hi : i ≠ g.intact) (e : Fin (a i)) (he : e ≠ g.atPath ⟨i, hi⟩) :
    directs T ⟨i, e⟩ true ↔
      cyclicRank (pivot i r) (a i) (g.atPath ⟨i, hi⟩).val < cyclicRank (pivot i r) (a i) e.val := by
  rw [broken_direction T g hg i hi e he, cyclicRank_lt_iff e.isLt (Fin.isLt _) (Fin.val_ne_iff.mpr he)]
  rfl

private theorem split_directs (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) (e : Edge a)
    (he : e ∈ used T) : directs T e false ↔ ¬directs T e true := by
  refine ⟨fun h₁ h₂ => only_one_direction T e false h₁ h₂, fun hn => ?_⟩
  obtain ⟨b, hb⟩ := (mem_used hshort T e).mp he
  cases b
  · exact hb
  · exact (hn hb).elim

private def gapOK (F : Finset (Edge a)) (f : Fin k → ℝ) (r : Vertex a)
    (i : Fin k) (d : Fin (a i)) : Prop :=
  d ∈ pathSlice F i ∧ ∀ e ∈ pathSlice F i, e ≠ d →
    (0 < f i ∧ cyclicRank (pivot i r) (a i) d.val < cyclicRank (pivot i r) (a i) e.val) ∨
    (f i < 0 ∧ cyclicRank (pivot i r) (a i) e.val < cyclicRank (pivot i r) (a i) d.val)

private theorem gapOK_exists_unique (F : Finset (Edge a)) (f : Fin k → ℝ) (r : Vertex a)
    (i : Fin k) (hne : (pathSlice F i).Nonempty)
    (hz : f i = 0 → (pathSlice F i).card = 1) : ∃! d, gapOK F f r i d := by
  let s := pathSlice F i
  let R (e : Fin (a i)) := cyclicRank (pivot i r) (a i) e.val
  have hR : Function.Injective R := cyclicRank_injective _
  rcases lt_trichotomy (f i) 0 with hneg | hzero | hpos
  · obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image s R hne
    refine ⟨d, ⟨hd, fun e he hned => Or.inr ⟨hneg, lt_of_le_of_ne (hmax e he)
      (fun h => hned (hR h))⟩⟩, fun e he => ?_⟩
    by_contra hn
    rcases he.2 d hd (Ne.symm hn) with h | h
    · linarith [h.1]
    · exact (not_lt_of_ge (hmax e he.1)) h.2
  · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hz hzero)
    refine ⟨d, ⟨by simp [hd], fun e he hne => ?_⟩, fun e he => ?_⟩
    · exact (hne (by simpa [hd] using he)).elim
    · simpa [hd] using he.1
  · obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image s R hne
    refine ⟨d, ⟨hd, fun e he hned => Or.inl ⟨hpos, lt_of_le_of_ne (hmin e he)
      (fun h => hned (hR h.symm))⟩⟩, fun e he => ?_⟩
    by_contra hn
    rcases he.2 d hd (Ne.symm hn) with h | h
    · exact (not_lt_of_ge (hmin e he.1)) h.2
    · linarith [h.1]

private theorem gapOK_side (F : Finset (Edge a)) (f : Fin k → ℝ) (r : Vertex a)
    (i : Fin k) {d : Fin (a i)} (hd : gapOK F f r i d) :
    d.val < pivot i r ↔
      if 0 < f i then ∀ e ∈ pathSlice F i, e.val < pivot i r
      else ∃ e ∈ pathSlice F i, e.val < pivot i r := by
  have h (e : Fin (a i)) (he : e ∈ pathSlice F i) (hne : e ≠ d) := hd.2 e he hne
  let p := pivot i r
  have hrank (e d : Fin (a i)) (he : e.val < p) (hd : p ≤ d.val) :
      cyclicRank p (a i) d.val < cyclicRank p (a i) e.val := by
    have hb := d.isLt
    simp only [cyclicRank, ite_eq_left hd, ite_eq_right (not_le.mpr he)]
    omega
  by_cases hpos : 0 < f i
  · rw [ite_eq_left hpos]
    refine ⟨fun hleft e he => ?_, fun h_all => h_all d hd.1⟩
    by_contra! hright
    have hne : e ≠ d := fun h => by rw [h] at hright; omega
    rcases h e he hne with hgood | hbad
    · exact (not_lt_of_ge (hrank d e hleft hright).le) hgood.2
    · linarith [hbad.1]
  · rw [ite_eq_right hpos]
    refine ⟨fun he => ⟨d, hd.1, he⟩, fun ⟨e, he, hp⟩ => ?_⟩
    by_contra! hright
    have hne : e ≠ d := fun h => by rw [h] at hp; omega
    rcases h e he hne with hbad | hgood
    · exact hpos hbad.1
    · exact (not_lt_of_ge (hrank e d hp hright).le) hgood.2

-- With every path meeting the slice, this predicate determines the sign of the intact path.
private def positiveSide (F : Finset (Edge a)) (f : Fin k → ℝ) : Vertex a → Prop :=
  visit (fun p => p = 1) (fun i p =>
    if 0 < f i then ∀ e ∈ pathSlice F i, e.val < p.val + 1
    else ∃ e ∈ pathSlice F i, e.val < p.val + 1)

private def Preferred (F : Finset (Edge a)) (f : Fin k → ℝ) {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) : Prop :=
  (∀ e, e ∉ F → e ∈ used T) ∧
  ∀ e ∈ F, e ∈ used T → (0 < f e.1 ∧ directs T e true) ∨
    (f e.1 < 0 ∧ directs T e false)

private theorem preferred_iff
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (g : Gaps a) (hg : ∀ e, e ∈ used T ↔ g.keeps e)
    (F : Finset (Edge a)) (f : Fin k → ℝ) :
    Preferred F f T ↔
      (∀ i : {i // i ≠ g.intact}, gapOK F f r i.1 (g.atPath i)) ∧
      (∀ e ∈ pathSlice F g.intact,
        (0 < f g.intact ∧ bridgeSide g e r) ∨ (f g.intact < 0 ∧ ¬bridgeSide g e r)) := by
  have hb (i : Fin k) (hi : i ≠ g.intact) (e : Fin (a i)) (he : e ≠ g.atPath ⟨i, hi⟩) :
      (⟨i, e⟩ : Edge a) ∈ used T := (hg _).mpr (fun _ => he)
  have hi (e : Fin (a g.intact)) :
      (⟨g.intact, e⟩ : Edge a) ∈ used T := (hg _).mpr (fun h => (h rfl).elim)
  have hphase (i : Fin k) (hi' : i ≠ g.intact) (e : Fin (a i))
      (he : e ≠ g.atPath ⟨i, hi'⟩) :
      (0 < f i ∧ directs T ⟨i, e⟩ true ∨ f i < 0 ∧ directs T ⟨i, e⟩ false) ↔
      (0 < f i ∧ cyclicRank (pivot i r) (a i) (g.atPath ⟨i, hi'⟩).val <
        cyclicRank (pivot i r) (a i) e.val ∨
       f i < 0 ∧ cyclicRank (pivot i r) (a i) e.val <
        cyclicRank (pivot i r) (a i) (g.atPath ⟨i, hi'⟩).val) := by
    rw [split_directs hshort T _ (hb i hi' e he), broken_direction_rank T g hg i hi' e he]
    have hne := (cyclicRank_injective (pivot i r)).ne he
    have hlt : (¬cyclicRank (pivot i r) (a i) (g.atPath ⟨i, hi'⟩).val <
        cyclicRank (pivot i r) (a i) e.val) ↔
        cyclicRank (pivot i r) (a i) e.val < cyclicRank (pivot i r) (a i) (g.atPath ⟨i, hi'⟩).val :=
      not_lt.trans ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
    rw [hlt]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun ⟨i, hi'⟩ => ⟨?_, fun e he hne => ?_⟩, fun e he => ?_⟩
    · by_contra hn
      exact (hg _).mp (h₁ ⟨i, g.atPath ⟨i, hi'⟩⟩ (fun h => hn ((mem_pathSlice ..).mpr h))) hi' rfl
    · exact (hphase i hi' e hne).mp (h₂ ⟨i, e⟩ ((mem_pathSlice ..).mp he) (hb i hi' e hne))
    · have hh := h₂ ⟨g.intact, e⟩ ((mem_pathSlice ..).mp he) (hi e)
      simpa only [intact_direction T g hg e, Bool.false_eq_true, ↓reduceIte] using hh
  · rintro ⟨hgaps, hbridge⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨i, e⟩ he
      apply (hg _).mpr
      intro hn heq
      change e = g.atPath ⟨i, hn⟩ at heq
      exact he ((mem_pathSlice ..).mp (heq.symm ▸ (hgaps ⟨i, hn⟩).1))
    · rintro ⟨i, e⟩ he hu
      by_cases hn : i = g.intact
      · subst i
        simpa only [intact_direction T g hg e, Bool.false_eq_true, ↓reduceIte] using
          hbridge e ((mem_pathSlice ..).mpr he)
      · have hne := (hg _).mp hu hn
        exact (hphase i hn e hne).mpr ((hgaps ⟨i, hn⟩).2 e ((mem_pathSlice ..).mpr he) hne)


private theorem eq_of_used (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {r : Vertex a} (T U : RootedTree (generalizedThetaGraph a) r)
    (he : used T = used U) : T = U := by
  apply RootedTree.ext
  funext v
  by_contra hne
  have diff_step (w : Vertex a) (hd : T.parent w ≠ U.parent w) :
      T.parent (T.parent w) ≠ U.parent (T.parent w) := by
    have hw : w ≠ r := by rintro rfl; exact hd (T.root_fixed.trans U.root_fixed.symm)
    let x : {w // w ≠ r} := ⟨w, hw⟩
    have ht := treeArc_spec T x
    have hm : (treeArc T x).1 ∈ used T :=
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    obtain ⟨b, hb⟩ := (mem_used hshort U _).mp (he ▸ hm)
    generalize hx : treeArc T x = arc at ht hb
    obtain ⟨e, d⟩ := arc
    have hop : b = !d := by
      by_contra h
      have hb' : b = d := by cases b <;> cases d <;> simp_all
      subst b
      exact hd (by
        have hv := congrArg Prod.fst ht
        have hp := congrArg Prod.snd ht
        rw [hv, hp] at hb
        exact hb.2.symm)
    subst b
    have hrev : U.parent (T.parent w) = w := by
      cases d <;> simp [endpoints, Prod.mk.injEq] at ht hb <;>
        exact (congrArg U.parent ht.2.symm).trans (hb.2.trans ht.1)
    exact fun h => no_two_cycle T hw rfl (h.trans hrev)
  have hd (j : ℕ) : T.parent (T.parent^[j] v) ≠ U.parent (T.parent^[j] v) := by
    induction j with
    | zero => exact hne
    | succ j ih => rw [Function.iterate_succ_apply']; exact diff_step _ ih
  exact hd (thetaOrder a) (by rw [T.reaches_root, T.root_fixed, U.root_fixed])

private theorem gapOK_zero_card {F : Finset (Edge a)} {f : Fin k → ℝ} {r : Vertex a}
    {i : Fin k} {d : Fin (a i)} (hd : gapOK F f r i d) (hf : f i = 0) :
    (pathSlice F i).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨d, Finset.ext fun e => ?_⟩
  simp only [Finset.mem_singleton]
  refine ⟨fun he => ?_, fun he => he ▸ hd.1⟩
  by_contra hne
  simpa [hf] using hd.2 e he hne

private theorem preferred_viability (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {F : Finset (Edge a)} {f : Fin k → ℝ} {r : Vertex a}
    {T : RootedTree (generalizedThetaGraph a) r} (hT : Preferred F f T) :
    (∀ i, f i = 0 → (pathSlice F i).card ≤ 1) ∧
      ∃ j, ∀ i ≠ j, (pathSlice F i).Nonempty := by
  let g := gapsOfTree hk ha T
  obtain ⟨hgap, hb⟩ := (preferred_iff hshort T g
    (fun e => (gapsOfTree_keeps hk ha T e).symm) F f).mp hT
  refine ⟨fun i hf => ?_, ⟨g.intact, fun i hi => ⟨_, (hgap ⟨i, hi⟩).1⟩⟩⟩
  by_cases hi : i = g.intact
  · subst i
    have hz : pathSlice F g.intact = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun ⟨e, he⟩ => by simpa [hf] using hb e he
    simp [hz]
  · exact (gapOK_zero_card (hgap ⟨i, hi⟩) hf).le

private def canonicalGaps (F : Finset (Edge a)) (f : Fin k → ℝ) (r : Vertex a)
    (j : Fin k) (hn : ∀ i ≠ j, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) : Gaps a :=
  ⟨j, fun i => (gapOK_exists_unique F f r i.1 (hn i.1 i.2)
    (fun hf => le_antisymm (hz i.1 hf) (Finset.card_pos.mpr (hn i.1 i.2)))).choose⟩

private theorem canonical_gapOK {F : Finset (Edge a)} {f : Fin k → ℝ} {r : Vertex a}
    {j : Fin k} {hn : ∀ i ≠ j, (pathSlice F i).Nonempty}
    {hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1} (i : {i // i ≠ j}) :
    gapOK F f r i.1 ((canonicalGaps F f r j hn hz).atPath i) :=
  (gapOK_exists_unique F f r i.1 (hn i.1 i.2)
    (fun hf => le_antisymm (hz i.1 hf) (Finset.card_pos.mpr (hn i.1 i.2)))).choose_spec.1

private theorem canonicalGaps_unique {F : Finset (Edge a)} {f : Fin k → ℝ} {r : Vertex a}
    {j : Fin k} {hn : ∀ i ≠ j, (pathSlice F i).Nonempty}
    {hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1}
    (g : Gaps a) (hj : g.intact = j) (hg : ∀ i, gapOK F f r i.1 (g.atPath i)) :
    g = canonicalGaps F f r j hn hz := by
  cases g with
  | mk b d =>
    change b = j at hj
    subst b
    congr
    funext i
    exact (gapOK_exists_unique F f r i.1 (hn i.1 i.2)
      (fun hf => le_antisymm (hz i.1 hf) (Finset.card_pos.mpr (hn i.1 i.2)))).choose_spec.2
        _ (hg i)

private theorem bridge_choice {F : Finset (Edge a)} {f : Fin k → ℝ} {r : Vertex a}
    {g : Gaps a} (hne : (pathSlice F g.intact).Nonempty)
    (hgap : ∀ i, gapOK F f r i.1 (g.atPath i)) :
    (∀ e ∈ pathSlice F g.intact,
      (0 < f g.intact ∧ bridgeSide g e r) ∨ (f g.intact < 0 ∧ ¬bridgeSide g e r)) ↔
    (0 < f g.intact ∧ positiveSide F f r) ∨ (f g.intact < 0 ∧ ¬positiveSide F f r) := by
  obtain ⟨u, hu⟩ := hne
  have hc (P : Prop) : (∀ e ∈ pathSlice F g.intact, P) ↔ P :=
    ⟨fun h => h u hu, fun h _ _ => h⟩
  have hpos : 0 < f g.intact →
      ((∀ e ∈ pathSlice F g.intact, bridgeSide g e r) ↔ positiveSide F f r) := by
    intro hp
    rcases vertex_cases r with rfl | rfl | ⟨i, p, rfl⟩
    · simp only [bridgeSide, positiveSide, visit_pole, hc, Fin.zero_ne_one]
    · simp [bridgeSide, positiveSide]
    · by_cases hi : i = g.intact
      · subst i
        simp [bridgeSide, positiveSide, hp]
      · have hs := gapOK_side F f (internal a i p) i (hgap ⟨i, hi⟩)
        have hsp : (g.atPath ⟨i, hi⟩).val ≤ p.val ↔ positiveSide F f (internal a i p) := by
          simpa [pivot, positiveSide] using hs
        simpa only [bridgeSide, visit_internal, dite_eq_left hi, hc] using hsp
  have hneg : f g.intact < 0 →
      ((∀ e ∈ pathSlice F g.intact, ¬bridgeSide g e r) ↔ ¬positiveSide F f r) := by
    intro hp
    rcases vertex_cases r with rfl | rfl | ⟨i, p, rfl⟩
    · simp [bridgeSide, positiveSide]
    · simp only [bridgeSide, positiveSide, visit_pole, hc]
    · by_cases hi : i = g.intact
      · subst i
        simp [bridgeSide, positiveSide, not_lt.mpr hp.le]
      · have hs := gapOK_side F f (internal a i p) i (hgap ⟨i, hi⟩)
        have hsp : (g.atPath ⟨i, hi⟩).val ≤ p.val ↔ positiveSide F f (internal a i p) := by
          simpa [pivot, positiveSide] using hs
        simpa only [bridgeSide, visit_internal, dite_eq_left hi, hc] using not_congr hsp
  rcases lt_trichotomy (f g.intact) 0 with h | h | h
  · simpa [h, not_lt.mpr h.le] using hneg h
  · refine ⟨fun hh => ?_, fun hh => ?_⟩
    · simpa [h] using hh u hu
    · simp [h] at hh
  · simpa [h, not_lt.mpr h.le] using hpos h

private theorem preferred_empty (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {F : Finset (Edge a)} {f : Fin k → ℝ}
    {j : Fin k} (hj : pathSlice F j = ∅) (hn : ∀ i ≠ j, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) (r : Vertex a)
    (T : RootedTree (generalizedThetaGraph a) r) :
    Preferred F f T ↔ T = gapsTree ha (canonicalGaps F f r j hn hz) r := by
  let g := gapsOfTree hk ha T
  let c := canonicalGaps F f r j hn hz
  have hg (e : Edge a) : e ∈ used T ↔ g.keeps e := (gapsOfTree_keeps hk ha T e).symm
  have hc (e : Edge a) : e ∈ used (gapsTree ha c r) ↔ c.keeps e :=
    gapsTree_keeps hk ha hshort c r e
  constructor
  · intro h
    obtain ⟨hgap, _⟩ := (preferred_iff hshort T g hg F f).mp h
    have hji : g.intact = j := by
      by_contra hh
      simpa [hj] using (hgap ⟨j, Ne.symm hh⟩).1
    have he : g = c := canonicalGaps_unique g hji hgap
    apply eq_of_used hshort
    ext e
    simp only [hg, hc, he, c]
  · rintro rfl
    refine (preferred_iff hshort _ c hc F f).mpr ⟨canonical_gapOK, fun e he => ?_⟩
    have he' : e ∈ pathSlice F j := he
    rw [hj] at he'
    exact (Finset.notMem_empty _ he').elim

private def preferredTree (ha : ∀ i, 1 ≤ a i) (F : Finset (Edge a)) (f : Fin k → ℝ)
    (hn : ∀ i, (pathSlice F i).Nonempty) (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1)
    (r : Vertex a) (j : Fin k) : RootedTree (generalizedThetaGraph a) r :=
  gapsTree ha (canonicalGaps F f r j (fun i _ => hn i) hz) r

private theorem preferred_all (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {F : Finset (Edge a)} {f : Fin k → ℝ}
    (hn : ∀ i, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1)
    (r : Vertex a) (T : RootedTree (generalizedThetaGraph a) r) :
    Preferred F f T ↔ ∃ j,
      ((0 < f j ∧ positiveSide F f r) ∨ (f j < 0 ∧ ¬positiveSide F f r)) ∧
      T = preferredTree ha F f hn hz r j := by
  let g := gapsOfTree hk ha T
  have hg (e : Edge a) : e ∈ used T ↔ g.keeps e := (gapsOfTree_keeps hk ha T e).symm
  constructor
  · intro h
    obtain ⟨hgap, hb⟩ := (preferred_iff hshort T g hg F f).mp h
    refine ⟨g.intact, (bridge_choice (hn g.intact) hgap).mp hb, ?_⟩
    let c := canonicalGaps F f r g.intact (fun i _ => hn i) hz
    have he : g = c := canonicalGaps_unique g rfl hgap
    apply eq_of_used hshort
    ext e
    exact (hg e).trans (he ▸ (gapsTree_keeps hk ha hshort c r e).symm)
  · rintro ⟨j, hj, rfl⟩
    let c := canonicalGaps F f r j (fun i _ => hn i) hz
    have hgap : ∀ i, gapOK F f r i.1 (c.atPath i) := canonical_gapOK
    exact (preferred_iff hshort _ c (gapsTree_keeps hk ha hshort c r) F f).mpr
      ⟨hgap, (bridge_choice (hn j) hgap).mpr hj⟩

private theorem preferredTree_injective (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {F : Finset (Edge a)} {f : Fin k → ℝ}
    (hn : ∀ i, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) (r : Vertex a) :
    Function.Injective (preferredTree ha F f hn hz r) := by
  intro i j h
  by_contra hne
  let g := canonicalGaps F f r j (fun i _ => hn i) hz
  let e : Edge a := ⟨i, g.atPath ⟨i, hne⟩⟩
  have hi : e ∈ used (preferredTree ha F f hn hz r i) :=
    (gapsTree_keeps hk ha hshort _ _ e).mpr (fun h => (h rfl).elim)
  rw [h] at hi
  exact (gapsTree_keeps hk ha hshort g r e).mp hi hne rfl


private def direction {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (e : Edge a) : Bool := decide (directs T e true)

private theorem direction_treeArc {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (v : {v // v ≠ r}) : direction T (treeArc T v).1 = (treeArc T v).2 := by
  have hs := treeArc_spec T v
  generalize treeArc T v = x at hs ⊢
  obtain ⟨e, b⟩ := x
  have hv : directs T e b := by
    unfold directs
    rw [congrArg Prod.fst hs, congrArg Prod.snd hs]
    exact ⟨v.property, rfl⟩
  cases b
  · exact decide_eq_false (show ¬directs T e true from only_one_direction T e false hv)
  · exact decide_eq_true hv

private def arcRate (q : Vertex a → Vertex a → ℝ) (e : Edge a) (b : Bool) : ℝ :=
  q (endpoints a (e, b)).1 (endpoints a (e, b)).2

private theorem treeWeight_used {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (q : Vertex a → Vertex a → ℝ) :
    treeWeight q T = ∏ e ∈ used T, arcRate q e (direction T e) := by
  rw [used, Finset.prod_image (fun v _ u _ h => treeArc_edge_injective T h)]
  rw [treeWeight, Finset.prod_subtype (p := fun v : Vertex a => v ≠ r)
    (Finset.univ.erase r) (by simp) (fun v => q v (T.parent v))]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hv := treeArc_spec T v
  simp only [direction_treeArc, arcRate, Prod.eta, hv]

private def baseline (q : Vertex a → Vertex a → ℝ) (e : Edge a) : ℝ :=
  min (q (left a e) (right a e)) (q (right a e) (left a e))

private def signed (f : Fin k → ℝ) (e : Edge a) (b : Bool) : Prop :=
  if b then 0 < f e.1 else f e.1 < 0

private theorem signed_iff
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (f : Fin k → ℝ) (e : Edge a) (he : e ∈ used T) :
    signed f e (direction T e) ↔
      (0 < f e.1 ∧ directs T e true) ∨ (f e.1 < 0 ∧ directs T e false) := by
  rw [split_directs hshort T e he]
  by_cases h : directs T e true <;> simp [signed, direction, h]

private theorem rate_split (q : Vertex a → Vertex a → ℝ) (f : Fin k → ℝ)
    (hf : ∀ e, difference q e = f e.1) (e : Edge a) (b : Bool) :
    arcRate q e b = baseline q e + if signed f e b then |f e.1| else 0 := by
  have he := hf e
  unfold difference at he
  rcases le_total (q (left a e) (right a e)) (q (right a e) (left a e)) with h | h
  · have hnon : f e.1 ≤ 0 := by linarith
    cases b
    · by_cases hlt : f e.1 < 0
      · simp [arcRate, endpoints, baseline, signed, min_eq_left h, hlt, abs_of_neg hlt]
        linarith
      · have hzero : f e.1 = 0 := le_antisymm hnon (le_of_not_gt hlt)
        simp [arcRate, endpoints, baseline, signed, min_eq_left h, hlt]
        linarith
    · simp [arcRate, endpoints, baseline, signed, min_eq_left h, not_lt.mpr hnon]
  · have hnon : 0 ≤ f e.1 := by linarith
    cases b
    · simp [arcRate, endpoints, baseline, signed, min_eq_right h, not_lt.mpr hnon]
    · by_cases hlt : 0 < f e.1
      · simp [arcRate, endpoints, baseline, signed, min_eq_right h, hlt, abs_of_pos hlt]
        linarith
      · have hzero : f e.1 = 0 := le_antisymm (le_of_not_gt hlt) hnon
        simp [arcRate, endpoints, baseline, signed, min_eq_right h, hlt]
        linarith

-- On absent edges the only surviving term of the product is the flux-side unit.
private def baselineFactor (q : Vertex a → Vertex a → ℝ) (F : Finset (Edge a)) : ℝ :=
  ∏ e ∈ Fᶜ, baseline q e

private def fluxFactor (F : Finset (Edge a)) (f : Fin k → ℝ) : ℝ :=
  ∏ i, |f i| ^ ((pathSlice F i).card - 1)

private def sliceWeight (q : Vertex a → Vertex a → ℝ) (f : Fin k → ℝ)
    (F : Finset (Edge a)) {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) : ℝ :=
  if Preferred F f T then baselineFactor q F *
    ∏ e ∈ F, (if e ∈ used T then |f e.1| else 1) else 0

private theorem treeWeight_slices
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (q : Vertex a → Vertex a → ℝ) (f : Fin k → ℝ) (hf : ∀ e, difference q e = f e.1)
    {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) :
    treeWeight q T = ∑ F : Finset (Edge a), sliceWeight q f F T := by
  let S (e : Edge a) := if e ∈ used T then baseline q e else 0
  let A (e : Edge a) := if e ∈ used T then
    if signed f e (direction T e) then |f e.1| else 0 else 1
  have hsum : treeWeight q T = ∏ e, (A e + S e) := by
    rw [treeWeight_used, ← show Finset.univ.filter (fun e => e ∈ used T) = used T from by ext; simp,
      Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro e _
    by_cases h : e ∈ used T
    · simp [S, A, h, rate_split q f hf, add_comm]
    · simp [S, A, h]
  rw [hsum, Fintype.prod_add]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hp : Preferred F f T
  · rw [sliceWeight, ite_eq_left hp, mul_comm (baselineFactor q F)]
    congr 1
    · refine Finset.prod_congr rfl fun e he => ?_
      by_cases hm : e ∈ used T
      · have hsign := (signed_iff hshort T f e hm).mpr (hp.2 e he hm)
        simp [A, hm, hsign]
      · simp [A, hm]
    · refine Finset.prod_congr rfl fun e he => ?_
      simp [S, hp.1 e (Finset.mem_compl.mp he)]
  · rw [sliceWeight, ite_eq_right hp]
    by_cases h₁ : ∀ e, e ∉ F → e ∈ used T
    · have h₂ : ∃ e ∈ F, e ∈ used T ∧ ¬signed f e (direction T e) := by
        by_contra! h
        exact hp ⟨h₁, fun e he hu => (signed_iff hshort T f e hu).mp (h e he hu)⟩
      obtain ⟨e, he, hu, hs⟩ := h₂
      rw [Finset.prod_eq_zero he (show A e = 0 by simp [A, hu, hs]), zero_mul]
    · push Not at h₁
      obtain ⟨e, he, hu⟩ := h₁
      rw [Finset.prod_eq_zero (Finset.mem_compl.mpr he) (show S e = 0 by simp [S, hu]), mul_zero]

private theorem pathSlice_used_card {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) (g : Gaps a)
    (hg : ∀ e, e ∈ used T ↔ g.keeps e) (F : Finset (Edge a))
    (hgap : ∀ i : {i // i ≠ g.intact}, g.atPath i ∈ pathSlice F i.1) (i : Fin k) :
    ((pathSlice F i).filter (fun e => (⟨i, e⟩ : Edge a) ∈ used T)).card =
      if i = g.intact then (pathSlice F i).card else (pathSlice F i).card - 1 := by
  by_cases hi : i = g.intact
  · rw [ite_eq_left hi, Finset.filter_true_of_mem]
    intro e _
    exact (hg _).mpr (fun h => (h hi).elim)
  · rw [ite_eq_right hi, show (pathSlice F i).filter (fun e => (⟨i, e⟩ : Edge a) ∈ used T) =
        (pathSlice F i).erase (g.atPath ⟨i, hi⟩) from by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase, hg, Gaps.keeps]
      exact ⟨fun ⟨hm, hh⟩ => ⟨hh hi, hm⟩, fun ⟨hne, hm⟩ => ⟨hm, fun _ => hne⟩⟩]
    exact Finset.card_erase_of_mem (hgap ⟨i, hi⟩)

private theorem fluxProduct_eq {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) (g : Gaps a)
    (hg : ∀ e, e ∈ used T ↔ g.keeps e) (F : Finset (Edge a))
    (hgap : ∀ i : {i // i ≠ g.intact}, g.atPath i ∈ pathSlice F i.1) (f : Fin k → ℝ) :
    (∏ e ∈ F, (if e ∈ used T then |f e.1| else 1)) =
      fluxFactor F f * if (pathSlice F g.intact).Nonempty then |f g.intact| else 1 := by
  let S (i : Fin k) := (pathSlice F i).filter (fun e => (⟨i, e⟩ : Edge a) ∈ used T)
  have hp : (∏ e ∈ F, (if e ∈ used T then |f e.1| else 1)) =
      ∏ i, |f i| ^ (S i).card := by
    rw [← Finset.prod_filter, show F.filter (fun e => e ∈ used T) =
        Finset.univ.filter (fun e => e ∈ F ∧ e ∈ used T) from by ext; simp,
        Finset.prod_filter, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter, ← Finset.prod_const]
    congr 1
    ext e
    simp [S]
  rw [hp, fluxFactor, ← Finset.prod_mul_prod_compl (s := {g.intact}),
    ← Finset.prod_mul_prod_compl (s := {g.intact}) (f := fun i => |f i| ^ (_ - 1))]
  simp only [Finset.prod_singleton]
  have he : (∏ i ∈ ({g.intact} : Finset (Fin k))ᶜ, |f i| ^ (S i).card) =
      ∏ i ∈ ({g.intact} : Finset (Fin k))ᶜ, |f i| ^ ((pathSlice F i).card - 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ g.intact := by simpa using hi
    rw [show (S i).card = _ from pathSlice_used_card T g hg F hgap i, ite_eq_right hne]
  rw [he, show (S g.intact).card = (pathSlice F g.intact).card by
    simp [S, pathSlice_used_card T g hg F hgap]]
  by_cases h : (pathSlice F g.intact).Nonempty
  · have hcard := Finset.card_pos.mpr h
    rw [ite_eq_left h, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hcard]
  · have hcard : (pathSlice F g.intact).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    simp [h, hcard]


private def baseEdges (F : Finset (Edge a)) {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) : Finset (Edge a) :=
  (used T).filter (fun e => e ∉ F)

private def favEdges (F : Finset (Edge a)) (f : Fin k → ℝ) {r : Vertex a}
    (T : RootedTree (generalizedThetaGraph a) r) : Finset (Edge a) :=
  (used T).filter (fun e => e ∈ F ∧ signed f e (direction T e))

private def bonusEdges (F : Finset (Edge a)) (f : Fin k → ℝ) (B : Finset (Fin k))
    {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) : Finset (Edge a) :=
  (favEdges F f T).filter (fun e => e.1 ∈ B)

private theorem preferred_count (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r)
    (F : Finset (Edge a)) (f : Fin k → ℝ) :
    Preferred F f T ↔ baseEdges F T = Fᶜ ∧
      favEdges F f T = (used T).filter (fun e => e ∈ F) := by
  constructor
  · intro h
    constructor
    · ext e
      exact ⟨fun he => Finset.mem_compl.mpr (Finset.mem_filter.mp he).2,
        fun he => Finset.mem_filter.mpr ⟨h.1 _ (Finset.mem_compl.mp he), Finset.mem_compl.mp he⟩⟩
    · ext e
      simp only [favEdges, Finset.mem_filter]
      exact ⟨fun ⟨hu, hm, _⟩ => ⟨hu, hm⟩, fun ⟨hu, hm⟩ =>
        ⟨hu, hm, (signed_iff hshort T f e hu).mpr (h.2 e hm hu)⟩⟩
  · rintro ⟨hb, hf⟩
    refine ⟨fun e he => (Finset.mem_filter.mp (show e ∈ baseEdges F T from
      hb ▸ Finset.mem_compl.mpr he)).1, fun e he hu => ?_⟩
    have hh : e ∈ favEdges F f T := hf ▸ Finset.mem_filter.mpr ⟨hu, he⟩
    exact (signed_iff hshort T f e hu).mp (Finset.mem_filter.mp hh).2.2

-- Base-2 weights encode the three successive preferences as one integer score.
private def exposureExponent (F : Finset (Edge a)) (f : Fin k → ℝ) (B : Finset (Fin k))
    (e : Edge a) (b : Bool) : ℕ :=
  let m := Fintype.card (Edge a)
  if e ∉ F then (m + 2)^2
  else if signed f e b then (m + 1) + (if e.1 ∈ B then 1 else 0)
  else 0

private def exposureScore (F : Finset (Edge a)) (f : Fin k → ℝ) (B : Finset (Fin k))
    {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) : ℕ :=
  let m := Fintype.card (Edge a)
  (baseEdges F T).card * (m + 2)^2 + (favEdges F f T).card * (m + 1) +
    (bonusEdges F f B T).card

private def exposureRates (_hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (B : Finset (Fin k)) (u v : Vertex a) : ℝ :=
  if h : generalizedThetaGraph a u v then (2 : ℝ) ^ exposureExponent F f B h.choose.1 h.choose.2
  else 1

private theorem exposureRates_arc (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (B : Finset (Fin k)) (e : Edge a) (b : Bool) :
    arcRate (exposureRates hshort F f B) e b = (2 : ℝ) ^ exposureExponent F f B e b := by
  unfold arcRate exposureRates
  rw [dite_eq_left (arc_edge (e, b))]
  have he := arc_injective hshort ((arc_edge (e, b)).choose_spec.trans (Prod.eta _).symm)
  rw [he]

private theorem weight_exposure (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (B : Finset (Fin k))
    {r : Vertex a} (T : RootedTree (generalizedThetaGraph a) r) :
    treeWeight (exposureRates hshort F f B) T = (2 : ℝ) ^ exposureScore F f B T := by
  rw [treeWeight_used]
  simp only [exposureRates_arc]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : ∀ e : Edge a,
      exposureExponent F f B e (direction T e) =
        (if e ∉ F then (Fintype.card (Edge a) + 2)^2 else 0) +
        (if e ∈ F ∧ signed f e (direction T e) then Fintype.card (Edge a) + 1 else 0) +
        (if (e ∈ F ∧ signed f e (direction T e)) ∧ e.1 ∈ B then 1 else 0) := by
    intro e
    by_cases hf : e ∈ F <;> by_cases hs : signed f e (direction T e) <;>
      by_cases hb : e.1 ∈ B <;> simp [exposureExponent, hf, hs, hb]
  simp only [hsum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, exposureScore, baseEdges, favEdges, bonusEdges, Finset.filter_filter, mul_one]
  simp [Nat.mul_succ]

private theorem exposure_comparison (m s p b s' p' b' : ℕ)
    (hp : p ≤ m) (hb : b ≤ m)
    (h : s < s' ∨ (s = s' ∧ p < p') ∨ (s = s' ∧ p = p' ∧ b < b')) :
    s * (m + 2)^2 + p * (m + 1) + b <
      s' * (m + 2)^2 + p' * (m + 1) + b' := by
  rcases h with hs | ⟨rfl, ht⟩ | ⟨rfl, rfl, ht⟩
  · have h₁ := Nat.mul_le_mul_right ((m + 2)^2) hs
    have h₂ := Nat.mul_le_mul_right (m + 1) hp
    change (s + 1) * (m + 2)^2 ≤ _ at h₁
    rw [Nat.add_mul, one_mul] at h₁
    have h₃ : m * (m + 1) + m < (m + 2)^2 := by nlinarith
    omega
  · have h₁ := Nat.mul_le_mul_right (m + 1) ht
    change (p + 1) * (m + 1) ≤ _ at h₁
    rw [Nat.add_mul, one_mul] at h₁
    omega
  · omega

private theorem dominant_of_bonus
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (B : Finset (Fin k))
    (α : TreeFamily (generalizedThetaGraph a))
    (hp : ∀ r, Preferred F f (α r))
    (hb : ∀ r (T : RootedTree (generalizedThetaGraph a) r), Preferred F f T →
      T ≠ α r → (bonusEdges F f B T).card < (bonusEdges F f B (α r)).card) :
    IsDominant (generalizedThetaGraph a) α := by
  refine ⟨exposureRates hshort F f B, fun u v hv => ?_, fun r T ht => ?_⟩
  · unfold exposureRates
    rw [dite_eq_left hv]
    positivity
  · simp only [weight_exposure]
    apply pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
    unfold exposureScore
    apply exposure_comparison
    · exact Finset.card_le_univ _
    · exact Finset.card_le_univ _
    obtain ⟨hbase, hfav⟩ := (preferred_count hshort (α r) F f).mp (hp r)
    have hbaseT : baseEdges F T ⊆ Fᶜ := fun _ he =>
      Finset.mem_compl.mpr (Finset.mem_filter.mp he).2
    have hs := Finset.card_le_card hbaseT
    by_cases hlt : (baseEdges F T).card < Fᶜ.card
    · exact Or.inl (hbase ▸ hlt)
    have hbaseEq : baseEdges F T = Fᶜ :=
      Finset.eq_of_subset_of_card_le hbaseT (le_of_not_gt hlt)
    have hfsub : favEdges F f T ⊆ (used T).filter (fun e => e ∈ F) :=
      fun _ he => let h := Finset.mem_filter.mp he; Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
    have hsum (U : RootedTree (generalizedThetaGraph a) r) :
        ((used U).filter (fun e => e ∈ F)).card + (baseEdges F U).card = thetaOrder a - 1 :=
      (Finset.card_filter_add_card_filter_not (s := used U) (fun e => e ∈ F)).trans (card_used U)
    have hfc : ((used T).filter (fun e => e ∈ F)).card = (favEdges F f (α r)).card := by
      have h₁ := hsum T
      have h₂ := hsum (α r)
      rw [hbaseEq] at h₁
      rw [hbase, ← hfav] at h₂
      omega
    have hfcT := Finset.card_le_card hfsub
    rw [hfc] at hfcT
    have hbe : (baseEdges F T).card = (baseEdges F (α r)).card := by rw [hbaseEq, hbase]
    by_cases hlt' : (favEdges F f T).card < (favEdges F f (α r)).card
    · exact Or.inr (Or.inl ⟨hbe, hlt'⟩)
    have hfe := le_antisymm hfcT (le_of_not_gt hlt')
    have hfp : favEdges F f T = (used T).filter (fun e => e ∈ F) :=
      Finset.eq_of_subset_of_card_le hfsub (hfc.trans hfe.symm).le
    exact Or.inr (Or.inr ⟨hbe, hfe, hb r T ((preferred_count hshort T F f).mpr ⟨hbaseEq, hfp⟩) ht⟩)

private def emptyFamily (ha : ∀ i, 1 ≤ a i) (F : Finset (Edge a)) (f : Fin k → ℝ)
    (j : Fin k) (hn : ∀ i ≠ j, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) : TreeFamily (generalizedThetaGraph a) :=
  fun r => gapsTree ha (canonicalGaps F f r j hn hz) r

private theorem emptyFamily_dominant (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (j : Fin k) (hj : pathSlice F j = ∅)
    (hn : ∀ i ≠ j, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) :
    IsDominant (generalizedThetaGraph a) (emptyFamily ha F f j hn hz) := by
  apply dominant_of_bonus hshort F f ∅
  · intro r
    exact (preferred_empty hk ha hshort hj hn hz r _).mpr rfl
  · intro r T hp ht
    exact (ht ((preferred_empty hk ha hshort hj hn hz r T).mp hp)).elim

private def pairFamily (ha : ∀ i, 1 ≤ a i) (F : Finset (Edge a)) (f : Fin k → ℝ)
    (hn : ∀ i, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1)
    (i j : Fin k) : TreeFamily (generalizedThetaGraph a) :=
  fun r => preferredTree ha F f hn hz r (if positiveSide F f r then i else j)

private theorem bonus_card_two
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {r : Vertex a} {T : RootedTree (generalizedThetaGraph a) r} {F : Finset (Edge a)}
    {f : Fin k → ℝ} (hT : Preferred F f T) {i j : Fin k} (hne : i ≠ j) :
    (bonusEdges F f {i, j} T).card =
      ((pathSlice F i).filter (fun e => (⟨i, e⟩ : Edge a) ∈ used T)).card +
      ((pathSlice F j).filter (fun e => (⟨j, e⟩ : Edge a) ∈ used T)).card := by
  let D (n : Fin k) := (pathSlice F n).filter (fun e => (⟨n, e⟩ : Edge a) ∈ used T)
  let em (n : Fin k) : Fin (a n) ↪ Edge a :=
    ⟨fun p => ⟨n, p⟩, fun p q h => by
      change (⟨n, p⟩ : Edge a) = ⟨n, q⟩ at h
      exact Fin.ext (congrArg (fun e : Edge a => e.2.val) h)⟩
  have hd : Disjoint ((D i).map (em i)) ((D j).map (em j)) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨p, _, hp⟩ := Finset.mem_map.mp he₁
    obtain ⟨q, _, hq⟩ := Finset.mem_map.mp he₂
    exact hne (congrArg Sigma.fst (hp.trans hq.symm))
  have same (n : Fin k) (e : Fin (a n)) :
      (⟨n, e⟩ : Edge a) ∈ (D n).map (em n) ↔ e ∈ D n := by
    constructor
    · intro he
      obtain ⟨p, hp, h⟩ := Finset.mem_map.mp he
      exact (em n).injective h ▸ hp
    · intro he
      exact Finset.mem_map.mpr ⟨e, he, rfl⟩
  have different (m n : Fin k) (h : m ≠ n) (e : Fin (a n)) :
      (⟨n, e⟩ : Edge a) ∉ (D m).map (em m) := by
    intro he
    obtain ⟨p, _, hp⟩ := Finset.mem_map.mp he
    exact h (congrArg Sigma.fst hp)
  have he : bonusEdges F f {i, j} T = (D i).map (em i) ∪ (D j).map (em j) := by
    ext ⟨n, e⟩
    rw [bonusEdges, (preferred_count hshort T F f).mp hT |>.2]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    by_cases hi : n = i
    · subst n
      simp [same, different j i (Ne.symm hne), D, and_comm]
    by_cases hj : n = j
    · subst n
      simp [same, different i j hne, D, and_comm]
    · simp [hi, hj, different i n (Ne.symm hi), different j n (Ne.symm hj)]
  rw [he, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]

private theorem pairFamily_dominant (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (hn : ∀ i, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1)
    (i j : Fin k) (hi : 0 < f i) (hj : f j < 0) :
    IsDominant (generalizedThetaGraph a) (pairFamily ha F f hn hz i j) := by
  let α := pairFamily ha F f hn hz i j
  have hij : i ≠ j := fun h => by rw [h] at hi; linarith
  have hp (r : Vertex a) : Preferred F f (α r) := by
    apply (preferred_all hk ha hshort hn hz r _).mpr
    by_cases h : positiveSide F f r
    · exact ⟨i, Or.inl ⟨hi, h⟩, by simp [α, pairFamily, h]⟩
    · exact ⟨j, Or.inr ⟨hj, h⟩, by simp [α, pairFamily, h]⟩
  refine dominant_of_bonus hshort F f {i, j} α hp (fun r T hT hne => ?_)
  obtain ⟨n, hn', rfl⟩ := (preferred_all hk ha hshort hn hz r T).mp hT
  let C (p : Fin k) := (pathSlice F p).card
  have hC (p : Fin k) : 0 < C p := Finset.card_pos.mpr (hn p)
  have hbonus (p : Fin k) (hP : Preferred F f (preferredTree ha F f hn hz r p)) :
      (bonusEdges F f {i, j} (preferredTree ha F f hn hz r p)).card =
        (if i = p then C i else C i - 1) + (if j = p then C j else C j - 1) := by
    rw [bonus_card_two hshort hP hij]
    let g := canonicalGaps F f r p (fun n _ => hn n) hz
    let T' := preferredTree ha F f hn hz r p
    have hg (e : Edge a) : e ∈ used T' ↔ g.keeps e := gapsTree_keeps hk ha hshort g r e
    have hgap (n : {n // n ≠ g.intact}) : g.atPath n ∈ pathSlice F n.1 :=
      (canonical_gapOK n).1
    exact congrArg₂ (· + ·) (pathSlice_used_card T' g hg F hgap i)
      (pathSlice_used_card T' g hg F hgap j)
  rw [hbonus n hT]
  by_cases h : positiveSide F f r
  · have he : α r = preferredTree ha F f hn hz r i := by simp [α, pairFamily, h]
    have hni : i ≠ n := fun he' => hne (he' ▸ he.symm)
    have hnj : j ≠ n := fun he' => by
      rw [← he'] at hn'
      rcases hn' with hpos | hneg
      · linarith [hpos.1]
      · exact hneg.2 h
    rw [he, hbonus i (he ▸ hp r)]
    simp only [hni, hnj, Ne.symm hij, ite_false, ite_true]
    exact Nat.add_lt_add_right (by have := hC i; omega) _
  · have he : α r = preferredTree ha F f hn hz r j := by simp [α, pairFamily, h]
    have hnj : j ≠ n := fun he' => hne (he' ▸ he.symm)
    have hni : i ≠ n := fun he' => by
      rw [← he'] at hn'
      rcases hn' with hpos | hneg
      · exact h hpos.2
      · linarith [hneg.1]
    rw [he, hbonus j (he ▸ hp r)]
    simp only [hni, hnj, hij, ite_false, ite_true]
    exact Nat.add_lt_add_left (by have := hC j; omega) _


private abbrev PositivePaths (f : Fin k → ℝ) := {i : Fin k // 0 < f i}
private abbrev NegativePaths (f : Fin k → ℝ) := {i : Fin k // f i < 0}

private theorem pairFamily_injective (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (hn : ∀ i, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) :
    Function.Injective (fun p : PositivePaths f × NegativePaths f =>
      pairFamily ha F f hn hz p.1 p.2) := by
  intro p p' he
  have ht : positiveSide F f (pole a 1) := by simp [positiveSide]
  have hs : ¬positiveSide F f (pole a 0) := by simp [positiveSide]
  apply Prod.ext
  · apply Subtype.ext
    apply preferredTree_injective hk ha hshort hn hz (pole a 1)
    simpa only [pairFamily, ite_eq_left ht] using congrFun he (pole a 1)
  · apply Subtype.ext
    apply preferredTree_injective hk ha hshort hn hz (pole a 0)
    simpa only [pairFamily, ite_eq_right hs] using congrFun he (pole a 0)

private def totalFlow (f : Fin k → ℝ) : ℝ := ∑ i : PositivePaths f, f i

private theorem totalFlow_eq_negative (f : Fin k → ℝ) (hf : ∑ i, f i = 0) :
    ∑ j : NegativePaths f, -f j = totalFlow f := by
  change _ = ∑ i : PositivePaths f, f i
  rw [← Finset.sum_subtype (p := fun i => f i < 0) (Finset.univ.filter (fun i => f i < 0))
    (by simp) (fun i => -f i),
    ← Finset.sum_subtype (p := fun i => 0 < f i) (Finset.univ.filter (fun i => 0 < f i))
      (by simp) f]
  simp only [Finset.sum_filter]
  have hposneg : (∑ i, if 0 < f i then f i else 0) -
      (∑ i, if f i < 0 then -f i else 0) = ∑ i, f i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (f i) 0 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  exact (sub_eq_zero.mp (hposneg.trans hf)).symm

private theorem totalFlow_pos (f : Fin k → ℝ) (hf : ∑ i, f i = 0)
    (hne : ¬∀ i, f i = 0) : 0 < totalFlow f := by
  obtain ⟨i, hi⟩ := not_forall.mp hne
  rcases lt_or_gt_of_ne hi with h | h
  · rw [← totalFlow_eq_negative f hf]
    exact Finset.sum_pos (fun j _ => neg_pos.mpr j.2) ⟨⟨i, h⟩, Finset.mem_univ _⟩
  · exact Finset.sum_pos (fun j _ => j.2) ⟨⟨i, h⟩, Finset.mem_univ _⟩

private theorem sliceProduct_pos {q : Vertex a → Vertex a → ℝ}
    (hq : ∀ u v, generalizedThetaGraph a u v → 0 < q u v)
    (F : Finset (Edge a)) (f : Fin k → ℝ)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) :
    0 < baselineFactor q F * fluxFactor F f := by
  refine mul_pos (Finset.prod_pos fun e _ =>
    lt_min (hq _ _ (edge_forward e)) (hq _ _ (edge_backward e))) ?_
  refine Finset.prod_pos fun i _ => ?_
  by_cases h : f i = 0
  · rw [Nat.sub_eq_zero_of_le (hz i h), pow_zero]
    exact zero_lt_one
  · exact pow_pos (abs_pos.mpr h) _

private structure SliceMixture (q : Vertex a → Vertex a → ℝ) (f : Fin k → ℝ)
    (F : Finset (Edge a)) where
  weight : TreeFamily (generalizedThetaGraph a) → ℝ
  nonneg : ∀ α, 0 ≤ weight α
  vanishes : ∀ α, ¬IsDominant (generalizedThetaGraph a) α → weight α = 0
  marginal_eq : ∀ r (v : RootedTree (generalizedThetaGraph a) r → ℝ),
    (∑ T, sliceWeight q f F T * v T) = ∑ α, weight α * v (α r)

private def mixtureOfIndex {q : Vertex a → Vertex a → ℝ} {f : Fin k → ℝ}
    {F : Finset (Edge a)} {I : Type} [Fintype I]
    (α : I → TreeFamily (generalizedThetaGraph a)) (hinj : Function.Injective α)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, IsDominant (generalizedThetaGraph a) (α i))
    (hm : ∀ r (v : RootedTree (generalizedThetaGraph a) r → ℝ),
      (∑ T, sliceWeight q f F T * v T) = ∑ i, w i * v (α i r)) : SliceMixture q f F := by
  let weight (β : TreeFamily (generalizedThetaGraph a)) :=
    if h : ∃ i, α i = β then w h.choose else 0
  have pushWeight (β : TreeFamily (generalizedThetaGraph a)) :
      weight β = ∑ i, if α i = β then w i else 0 := by
    by_cases h : ∃ i, α i = β
    · dsimp only [weight]
      rw [dite_eq_left h, Finset.sum_eq_single h.choose, ite_eq_left h.choose_spec]
      · intro i _ hi
        exact ite_eq_right (fun he => hi (hinj (he.trans h.choose_spec.symm)))
      · simp
    · have hne (i : I) : α i ≠ β := fun he => h ⟨i, he⟩
      simp [weight, hne]
  refine ⟨weight, fun β => ?_, fun β hβ => ?_, fun r v => ?_⟩
  · unfold weight
    split
    · exact hw _
    · exact le_rfl
  · have h : ¬∃ i, α i = β := fun ⟨i, hi⟩ => hβ (hi ▸ hd i)
    exact dite_eq_right h
  · rw [hm]
    simp only [pushWeight, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp

private theorem sliceWeight_eq_of_gaps {q : Vertex a → Vertex a → ℝ}
    {F : Finset (Edge a)} {f : Fin k → ℝ} {r : Vertex a}
    {T : RootedTree (generalizedThetaGraph a) r} (g : Gaps a)
    (hg : ∀ e, e ∈ used T ↔ g.keeps e)
    (hshort : ∀ i j, a i = 1 → a j = 1 → i = j) (hp : Preferred F f T) :
    sliceWeight q f F T = baselineFactor q F * fluxFactor F f *
        if (pathSlice F g.intact).Nonempty then |f g.intact| else 1 := by
  obtain ⟨hgap, _⟩ := (preferred_iff hshort T g hg F f).mp hp
  rw [sliceWeight, ite_eq_left hp, fluxProduct_eq T g hg F (fun i => (hgap i).1) f, ← mul_assoc]

private def emptySliceMixture
    (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {q : Vertex a → Vertex a → ℝ} (hq : ∀ u v, generalizedThetaGraph a u v → 0 < q u v)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (j : Fin k) (hj : pathSlice F j = ∅)
    (hn : ∀ i ≠ j, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) : SliceMixture q f F := by
  let α := emptyFamily ha F f j hn hz
  refine mixtureOfIndex (I := Unit) (fun _ => α) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => baselineFactor q F * fluxFactor F f)
    (fun _ => (sliceProduct_pos hq F f hz).le) (fun _ => emptyFamily_dominant hk ha hshort F f j hj hn hz)
    (fun r v => ?_)
  have hpre (T : RootedTree (generalizedThetaGraph a) r) : Preferred F f T ↔ T = α r :=
    preferred_empty hk ha hshort hj hn hz r T
  rw [Finset.sum_eq_single (α r)]
  · have h := sliceWeight_eq_of_gaps (q := q) (canonicalGaps F f r j hn hz)
      (gapsTree_keeps hk ha hshort _ r) hshort ((hpre (α r)).mpr rfl)
    simpa [α, emptyFamily, canonicalGaps, hj] using congrArg (· * v (α r)) h
  · intro T _ hn'
    have hn'' : ¬Preferred F f T := fun hp => hn' ((hpre T).mp hp)
    simp [sliceWeight, hn'']
  · simp

private theorem preferred_sum
    (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {F : Finset (Edge a)} {f : Fin k → ℝ}
    (hn : ∀ i, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1)
    (r : Vertex a) (H : RootedTree (generalizedThetaGraph a) r → ℝ)
    (h0 : ∀ T, ¬Preferred F f T → H T = 0) :
    (∑ T, H T) =
      if positiveSide F f r then ∑ i : PositivePaths f, H (preferredTree ha F f hn hz r i)
      else ∑ j : NegativePaths f, H (preferredTree ha F f hn hz r j) := by
  let P (j : Fin k) := (0 < f j ∧ positiveSide F f r) ∨ (f j < 0 ∧ ¬positiveSide F f r)
  let t := preferredTree ha F f hn hz r
  have hi : Function.Injective t := preferredTree_injective hk ha hshort hn hz r
  have he : (∑ T, H T) = ∑ i ∈ Finset.univ.filter P, H (t i) := by
    rw [← Finset.sum_image (fun x _ y _ h => hi h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ hT
    apply h0
    intro hp
    obtain ⟨i, hi, rfl⟩ := (preferred_all hk ha hshort hn hz r T).mp hp
    exact hT (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
  rw [he]
  by_cases hs : positiveSide F f r
  · rw [ite_eq_left hs, ← Finset.sum_subtype (p := fun i => 0 < f i)
      (Finset.univ.filter (fun i => 0 < f i)) (by simp) (fun i => H (t i))]
    simp [P, hs, t]
  · rw [ite_eq_right hs, ← Finset.sum_subtype (p := fun i => f i < 0)
      (Finset.univ.filter (fun i => f i < 0)) (by simp) (fun i => H (t i))]
    simp [P, hs, t]

-- The independent coupling has the positive and negative path fluxes as marginals.
private def fullSliceMixture
    (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {q : Vertex a → Vertex a → ℝ} (hq : ∀ u v, generalizedThetaGraph a u v → 0 < q u v)
    (F : Finset (Edge a)) (f : Fin k → ℝ) (hf : ∑ i, f i = 0) (hΦ : 0 < totalFlow f)
    (hn : ∀ i, (pathSlice F i).Nonempty)
    (hz : ∀ i, f i = 0 → (pathSlice F i).card ≤ 1) : SliceMixture q f F := by
  let c := baselineFactor q F * fluxFactor F f
  let α (p : PositivePaths f × NegativePaths f) := pairFamily ha F f hn hz p.1 p.2
  let w (p : PositivePaths f × NegativePaths f) := c * (f p.1 * (-f p.2) / totalFlow f)
  have hw (p : PositivePaths f × NegativePaths f) : 0 < w p :=
    mul_pos (sliceProduct_pos hq F f hz) (div_pos (mul_pos p.1.2 (neg_pos.mpr p.2.2)) hΦ)
  refine mixtureOfIndex α (pairFamily_injective hk ha hshort F f hn hz) w (fun p => (hw p).le)
    (fun p => pairFamily_dominant hk ha hshort F f hn hz _ _ p.1.2 p.2.2)
    (fun r v => ?_)
  rw [preferred_sum hk ha hshort hn hz r (fun T => sliceWeight q f F T * v T)
    (fun T h => by simp [sliceWeight, h])]
  have hs (i : Fin k) (hi : (0 < f i ∧ positiveSide F f r) ∨ (f i < 0 ∧ ¬positiveSide F f r)) :
      sliceWeight q f F (preferredTree ha F f hn hz r i) = c * |f i| := by
    let g := canonicalGaps F f r i (fun j _ => hn j) hz
    have hP := (preferred_all hk ha hshort hn hz r _).mpr ⟨i, hi, rfl⟩
    change sliceWeight q f F (gapsTree ha g r) = c * |f i|
    rw [sliceWeight_eq_of_gaps g (gapsTree_keeps hk ha hshort g r) hshort hP,
      ite_eq_left (show (pathSlice F g.intact).Nonempty from hn i)]
    rfl
  have hneg := totalFlow_eq_negative f hf
  by_cases h : positiveSide F f r
  · rw [ite_eq_left h, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs i (Or.inl ⟨i.2, h⟩), abs_of_pos i.2, w, α, pairFamily, ite_eq_left h]
    calc
      _ = (c * f i * v (preferredTree ha F f hn hz r i)) *
          ((∑ j : NegativePaths f, -f j) / totalFlow f) := by rw [hneg, div_self hΦ.ne', mul_one]
      _ = _ := by
        rw [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  · rw [ite_eq_right h, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hs j (Or.inr ⟨j.2, h⟩), abs_of_neg j.2, w, α, pairFamily, ite_eq_right h]
    calc
      _ = (c * -f j * v (preferredTree ha F f hn hz r j)) *
          ((∑ i : PositivePaths f, f i) / totalFlow f) := by
        rw [← totalFlow, div_self hΦ.ne', mul_one]
      _ = _ := by
        rw [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

private def slices
    (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {q : Vertex a → Vertex a → ℝ} (hq : ∀ u v, generalizedThetaGraph a u v → 0 < q u v)
    (f : Fin k → ℝ) (hf : ∑ i, f i = 0) (hΦ : 0 < totalFlow f)
    (F : Finset (Edge a)) : SliceMixture q f F := by
  by_cases hv : (∀ i, f i = 0 → (pathSlice F i).card ≤ 1) ∧
      ∃ j, ∀ i ≠ j, (pathSlice F i).Nonempty
  · by_cases hn : ∀ i, (pathSlice F i).Nonempty
    · exact fullSliceMixture hk ha hshort hq F f hf hΦ hn hv.1
    · let j := (not_forall.mp hn).choose
      have hj : pathSlice F j = ∅ := Finset.not_nonempty_iff_eq_empty.mp (not_forall.mp hn).choose_spec
      have hje : j = hv.2.choose := by
        by_contra hne
        simpa [hj] using hv.2.choose_spec j hne
      exact emptySliceMixture hk ha hshort hq F f j hj
        (fun i hi => hv.2.choose_spec i (hje ▸ hi)) hv.1
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun r v => ?_⟩
    have hno (T : RootedTree (generalizedThetaGraph a) r) : ¬Preferred F f T :=
      fun h => hv (preferred_viability hk ha hshort h)
    simp [sliceWeight, hno]

private theorem dom_of_slice_expansion
    (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (W : Vertex a → Vertex a → ℝ) (hW : ∀ u v, generalizedThetaGraph a u v → 0 < W u v)
    (f : Fin k → ℝ) (hf : ∑ i, f i = 0) (hΦ : 0 < totalFlow f)
    (hnet : ∀ e, difference (balFlux (generalizedThetaGraph a) W) e = f e.1) :
    ConjectureADom (generalizedThetaGraph a) W := by
  let G := generalizedThetaGraph a
  let q := balFlux G W
  have hwpos := treeSum_pos hW (theta_trees hk ha)
  let D := ∏ r, treeSum G W r
  have hD : 0 < D := Finset.prod_pos fun r _ => hwpos r
  have hq (u v : Vertex a) (h : G u v) : 0 < q u v := by
    simp only [q, balFlux, ite_eq_left h]
    exact mul_pos (hwpos u) (hW u v h)
  let μ := slices hk ha hshort hq f hf hΦ
  let θ (α : TreeFamily G) := (∑ F, (μ F).weight α) / D
  have he (r : Vertex a) (v : RootedTree G r → ℝ) :
      (∑ T, treeWeight q T * v T) / D = ∑ α, θ α * v (α r) := by
    calc
      _ = (∑ F : Finset (Edge a), ∑ T : RootedTree G r, sliceWeight q f F T * v T) / D := by
        simp only [treeWeight_slices hshort q f hnet, Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = (∑ F, ∑ α, (μ F).weight α * v (α r)) / D := by
        congr 1
        exact Finset.sum_congr rfl fun F _ => (μ F).marginal_eq r v
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_mul]
        dsimp only [θ]
        ring
  refine ⟨θ, fun α => div_nonneg (Finset.sum_nonneg fun F _ => (μ F).nonneg α) hD.le,
    fun α h => by
      have hzero (F : Finset (Edge a)) := (μ F).vanishes α h
      simp [θ, hzero], ?_, fun r e => ?_⟩
  · let r : Vertex a := pole a 0
    have h := he r (fun _ => 1)
    simp only [mul_one] at h
    change treeSum G q r / D = _ at h
    rw [treeSum_balFlux, show (∏ u, treeSum G W u) = D from rfl, div_self hD.ne'] at h
    exact h.symm
  · rw [← P_mat_balFlux W hwpos]
    change P_mat G q r e = _
    unfold P_mat
    rw [treeSum_balFlux]
    exact (by
      simpa only [M_mat, mul_ite, mul_one, mul_zero] using
        he r (fun T => if T.usesEdge e then 1 else 0))

private theorem dom_of_zero_flux
    (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i)
    (W : Vertex a → Vertex a → ℝ) (hW : ∀ u v, generalizedThetaGraph a u v → 0 < W u v)
    (hnet : ∀ e, difference (balFlux (generalizedThetaGraph a) W) e = 0) :
    ConjectureADom (generalizedThetaGraph a) W := by
  let G := generalizedThetaGraph a
  have hpos := treeSum_pos hW (theta_trees hk ha)
  refine conjectureADom_detailedBalance (G := G) (fun _ _ h => symmetric h) loopless hW ?_ hpos
  refine ⟨treeSum G W, hpos, ?_⟩
  rintro u v ⟨⟨e, b⟩, h⟩
  have he := sub_eq_zero.mp (hnet e)
  simp only [balFlux, ite_eq_left (edge_forward e), ite_eq_left (edge_backward e)] at he
  cases b <;> simp only [endpoints, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
  · simpa only [← h.1, ← h.2] using he.symm
  · simpa only [← h.1, ← h.2] using he


private theorem conjectures_of_A {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    {W : Fin N → Fin N → ℝ} (hSum : ∀ r, 0 < treeSum G W r) (hA : ConjectureA G W) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
  have hB := (conjectureA_iff_conjectureB hSum).mp hA
  refine ⟨hA, hB, fun d => ?_⟩
  obtain ⟨θ, hθ, hm⟩ := hB
  exact ⟨θ, hθ, hm d⟩

private theorem conjectures_of_supergraph {N : ℕ} {G H : Fin N → Fin N → Prop}
    [DecidableRel G] [DecidableRel H] (hSub : ∀ u v, H u v → G u v)
    (hConn : ∀ u v, Relation.ReflTransGen H u v)
    (hG : ∀ V : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 < V u v) → ConjectureA G V)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, H u v → 0 < W u v) :
    ConjectureA H W ∧ ConjectureB H W ∧ ∀ d, ConjectureC H W d :=
  let hT := trees_of_strongly_connected hConn
  conjectures_of_A (treeSum_pos hW hT) (conjectureA_of_spanning_supergraph hSub hT hG W hW)

private theorem pole_val (p : ThetaPole) : (pole a p).val = p.val := by
  simp [pole, vertexEquiv, finSumFinEquiv_apply_left]

private theorem internal_val (i : Fin k) (p : Fin (a i - 1)) :
    2 ≤ (internal a i p).val := by
  simp [internal, vertexEquiv, finSumFinEquiv_apply_right]

private def bipartite {N : ℕ} (u v : Fin N) : Prop :=
  (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)

private theorem lengthTwo_edges (k : ℕ) :
    generalizedThetaGraph (fun _ : Fin k => 2) = bipartite := by
  let a : Fin k → ℕ := fun _ => 2
  have h₀ (i : Fin k) (p : Fin (a i - 1)) : p.val = 0 := by
    have := p.isLt
    change p.val < 1 at this
    omega
  have hs (i : Fin k) (p : Fin (a i - 1)) :
      generalizedThetaGraph a (pole a 0) (internal a i p) := by
    have hp : point a i 1 = internal a i p := by
      simpa only [h₀ i p, Nat.zero_add] using point_internal i p
    have he : generalizedThetaGraph a (point a i 0) (point a i 1) :=
      edge_forward (a := a) ⟨i, (0 : Fin 2)⟩
    rwa [point_zero, hp] at he
  have ht (i : Fin k) (p : Fin (a i - 1)) :
      generalizedThetaGraph a (pole a 1) (internal a i p) := by
    have hp : point a i 1 = internal a i p := by
      simpa only [h₀ i p, Nat.zero_add] using point_internal i p
    have hl : point a i 2 = pole a 1 := point_last i (by decide)
    have he : generalizedThetaGraph a (point a i 2) (point a i 1) :=
      edge_backward (a := a) ⟨i, (1 : Fin 2)⟩
    rwa [hp, hl] at he
  have leftRight (u v : Vertex a) (hu : u.val < 2) (hv : 2 ≤ v.val) :
      generalizedThetaGraph a u v := by
    obtain ⟨i, p, rfl⟩ : ∃ i p, v = internal a i p := by
      rcases vertex_cases v with rfl | rfl | h
      · simp [pole_val] at hv
      · simp [pole_val] at hv
      · exact h
    rcases vertex_cases u with rfl | rfl | ⟨j, q, rfl⟩
    · exact hs i p
    · exact ht i p
    · exact (not_lt_of_ge (internal_val j q) hu).elim
  have harc (e : Edge a) : bipartite (left a e) (right a e) := by
    obtain ⟨i, m⟩ := e
    have hp : point a i 1 = internal a i (0 : Fin 1) := point_internal (a := a) i (0 : Fin 1)
    have hl : point a i 2 = pole a 1 := point_last i (by decide)
    change Fin 2 at m
    fin_cases m
    · change bipartite (point a i 0) (point a i 1)
      rw [point_zero, hp]
      exact Or.inl ⟨by simp [pole_val], internal_val i _⟩
    · change bipartite (point a i 1) (point a i 2)
      rw [hp, hl]
      exact Or.inr ⟨by simp [pole_val], internal_val i _⟩
  funext u v
  apply propext
  constructor
  · rintro ⟨⟨e, b⟩, h⟩
    have hab := harc e
    cases b <;> simp only [endpoints, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    · rw [← h.1, ← h.2]
      exact hab.symm
    · rw [← h.1, ← h.2]
      exact hab
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact leftRight u v hu hv
    · exact symmetric (leftRight v u hv hu)

end

end GeneralizedTheta

open GeneralizedTheta

/-- The dominant-family conjecture for any number of internally disjoint bidirected paths. -/
theorem conjectureADom_generalizedTheta {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (W : Fin (thetaOrder a) → Fin (thetaOrder a) → ℝ)
    (hW : ∀ u v, generalizedThetaGraph a u v → 0 < W u v) :
    ConjectureADom (generalizedThetaGraph a) W := by
  have hk' : 1 ≤ k := by omega
  obtain ⟨f, hnet, hf⟩ := flux_path ha hshort W
  by_cases hz : ∀ i, f i = 0
  · exact dom_of_zero_flux hk' ha W hW (fun e => (hnet e).trans (hz e.1))
  · exact dom_of_slice_expansion hk' ha hshort W hW f hf (totalFlow_pos f hf hz) hnet

/-- Conjectures A, B and C for a bidirected generalized theta graph. -/
theorem conjectures_generalizedTheta {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (W : Fin (thetaOrder a) → Fin (thetaOrder a) → ℝ)
    (hW : ∀ u v, generalizedThetaGraph a u v → 0 < W u v) :
    ConjectureA (generalizedThetaGraph a) W ∧ ConjectureB (generalizedThetaGraph a) W ∧
      ∀ d, ConjectureC (generalizedThetaGraph a) W d :=
  conjectures_of_A (treeSum_pos hW (theta_trees (by omega) ha))
    (conjectureADom_generalizedTheta hk a ha hshort W hW).toConjectureA

/-- Conjectures A, B and C for strongly connected spanning subgraphs of a theta graph. -/
theorem conjectures_generalizedTheta_spanning_subgraph {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    (H : Fin (thetaOrder a) → Fin (thetaOrder a) → Prop) [DecidableRel H]
    (hSub : ∀ u v, H u v → generalizedThetaGraph a u v)
    (hConn : ∀ u v, Relation.ReflTransGen H u v)
    (W : Fin (thetaOrder a) → Fin (thetaOrder a) → ℝ) (hW : ∀ u v, H u v → 0 < W u v) :
    ConjectureA H W ∧ ConjectureB H W ∧ ∀ d, ConjectureC H W d :=
  conjectures_of_supergraph hSub hConn
    (fun V hV => (conjectures_generalizedTheta hk a ha hshort V hV).1) W hW

/-- The spanning subgraph result allows arbitrary parallel channels on each arc. -/
theorem multiConjectures_generalizedTheta_all_multigraphs
    {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hshort : ∀ i j, a i = 1 → a j = 1 → i = j)
    {C : Type*} [Fintype C] [DecidableEq C] (M : MultiDigraph (thetaOrder a) C)
    (hSub : ∀ u v, M.underlying u v → generalizedThetaGraph a u v)
    (hConn : ∀ u v, Relation.ReflTransGen M.underlying u v)
    (W : C → ℝ) (hW : ∀ c, 0 < W c) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW
    (conjectures_generalizedTheta_spanning_subgraph hk a ha hshort M.underlying hSub hConn
      (M.aggRate W) (fun _ _ => M.aggRate_pos hW)).1

/-- The standard labeling puts the two-vertex part of (K_{2,k}) at labels (0,1). -/
def k2kGraph (k : ℕ) (u v : Fin (k + 2)) : Prop :=
  (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)

instance (k : ℕ) : DecidableRel (k2kGraph k) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

private theorem conjectures_lengthTwo {k N : ℕ} (hk : 2 ≤ k)
    (hN : thetaOrder (fun _ : Fin k => 2) = N) :
    let G : Fin N → Fin N → Prop := bipartite
    ∀ [DecidableRel G] (W : Fin N → Fin N → ℝ), (∀ u v, G u v → 0 < W u v) →
      ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
  subst N
  rw [← lengthTwo_edges k]
  intro G dG W hW
  have hd : dG = generalizedThetaDecidableRel (fun _ : Fin k => 2) := Subsingleton.elim _ _
  subst dG
  exact conjectures_generalizedTheta hk (fun _ : Fin k => 2) (fun _ => by decide)
    (fun _ _ h _ => by contradiction) W hW

/-- Conjectures A, B and C for the complete bipartite graph (K_{2,k}). -/
theorem conjectures_K2k {k : ℕ} (hk : 2 ≤ k) (W : Fin (k + 2) → Fin (k + 2) → ℝ)
    (hW : ∀ u v, k2kGraph k u v → 0 < W u v) :
    ConjectureA (k2kGraph k) W ∧ ConjectureB (k2kGraph k) W ∧
      ∀ d, ConjectureC (k2kGraph k) W d := by
  have hN : thetaOrder (fun _ : Fin k => 2) = k + 2 := by
    change 2 + (∑ _ : Fin k, (1 : ℕ)) = k + 2
    simp [Nat.add_comm]
  exact @conjectures_lengthTwo k (k + 2) hk hN
    (inferInstanceAs (DecidableRel (k2kGraph k))) W hW

/-- Conjectures A, B and C for parallel channels on strongly connected spanning subgraphs of
(K_{2,k}). -/
theorem multiConjectures_K2k_all_multigraphs {k : ℕ} (hk : 2 ≤ k)
    {C : Type*} [Fintype C] [DecidableEq C] (M : MultiDigraph (k + 2) C)
    (hSub : ∀ u v, M.underlying u v → k2kGraph k u v)
    (hConn : ∀ u v, Relation.ReflTransGen M.underlying u v)
    (W : C → ℝ) (hW : ∀ c, 0 < W c) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW
    (conjectures_of_supergraph hSub hConn (fun V hV => (conjectures_K2k hk V hV).1)
      (M.aggRate W) (fun _ _ => M.aggRate_pos hW)).1

end FancherHorowitz
