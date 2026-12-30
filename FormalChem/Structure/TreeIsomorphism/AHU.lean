module

public import FormalChem.Structure.TreeIsomorphism.RootedTrees
public import FormalChem.Structure.TreeIsomorphism.Radix

/-! # Level ranks, canonical words and work bounds for the AHU algorithm

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.TreeIsomorphism

variable {k : ℕ}

namespace AHU

private def label : RTree k → Fin k | .node a _ _ => a
private def children : RTree k → List (RTree k) | .node _ _ c => List.ofFn c

/-- A forest at one depth; each item has a constant-time satellite field (its parent index). -/
private abbrev Item (k : ℕ) := RTree k × ℕ

private def nextFrom : ℕ → List (Item k) → List (Item k)
  | _, [] => []
  | i, x::xs => ((children x.1).map (fun t => (t,i))) ++ nextFrom (i+1) xs

private def weight (xs : List (Item k)) := (xs.map (fun x => size x.1)).sum

private theorem weight_conservation (xs : List (Item k)) (i : ℕ) :
    weight (nextFrom i xs) + xs.length = weight xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨⟨a,m,c⟩,z⟩
    have := ih (i+1)
    simp [weight,nextFrom,children,size,List.map_ofFn,Fin.sum_ofFn,Function.comp_def] at *
    omega

private theorem children_of_parent (xs : List (Item k)) (i : ℕ) (j : Fin xs.length) :
    (((nextFrom i xs).filter (fun p => p.2 == i+j.val)).map Prod.fst) = children xs[j.val].1 := by
  have later (ys : List (Item k)) (s q : ℕ) (hq : q < s) :
      ((nextFrom s ys).filter fun p => p.2 == q) = [] := by
    induction ys generalizing s with
    | nil => rfl
    | cons x ys ih =>
      rw [nextFrom,List.filter_append,ih (s+1) (by omega)]
      simp [List.filter_map,Function.comp_def,Nat.ne_of_gt hq]
  induction xs generalizing i with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [nextFrom,List.filter_append,List.filter_map,Function.comp_def,later _ _ _
      (Nat.lt_succ_self i)]
    · have hn : i ≠ i + (j.val+1) := by omega
      have hb : (i == i + (j.val+1)) = false := beq_eq_false_iff_ne.mpr hn
      simpa [nextFrom,List.filter_append, List.filter_map, Function.comp_def,
        Nat.add_assoc, Nat.add_comm 1, hb] using
        ih (i+1) j

private theorem parent_bound (xs : List (Item k)) (i : ℕ) (p : Item k) (h : p ∈ nextFrom i xs) :
    p.2 < i + xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    simp only [nextFrom,List.mem_append,List.mem_map] at h
    rcases h with ⟨t,_,rfl⟩ | hh
    · simp
    · have := ih (i+1) hh
      simp; omega

private def stamp {β γ : Type*} [DecidableEq γ] (key : β → γ) (start : ℕ) : List β → List (ℕ × β)
  | [] => []
  | x::xs => (start,x) :: match xs with
    | [] => []
    | y::ys => stamp key (if key x = key y then start else start+1) (y::ys)

private theorem stamp_map {β γ : Type*} [DecidableEq γ] (key : β → γ) (s : ℕ) (xs : List β) :
    (stamp key s xs).map Prod.snd = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases xs <;> simp [stamp,ih]

private theorem stamp_bounds {β γ : Type*} [DecidableEq γ] (key : β → γ) (s : ℕ) (xs : List β)
    (p : ℕ × β) (hp : p ∈ stamp key s xs) : s ≤ p.1 ∧ p.1 < s+xs.length := by
  induction xs generalizing s with
  | nil => cases hp
  | cons x xs ih =>
    cases xs with
    | nil => simp [stamp] at hp; simp [hp]
    | cons y ys =>
      rw [stamp,List.mem_cons] at hp
      rcases hp with rfl | h
      · simp
      · have := ih _ h
        split_ifs at this <;> simp at * <;> omega

private theorem stamp_order {β γ : Type*} [LinearOrder γ] [DecidableEq γ]
    (key : β → γ) (s : ℕ) (xs : List β)
    (hs : xs.Pairwise (fun x y => key x ≤ key y)) :
    ∀ p ∈ stamp key s xs, ∀ q ∈ stamp key s xs, p.1 ≤ q.1 ↔ key p.2 ≤ key q.2 := by
  induction xs generalizing s with
  | nil => simp [stamp]
  | cons x xs ih =>
    cases xs with
    | nil => simp [stamp]
    | cons y ys =>
      let t := if key x = key y then s else s+1
      let tail := stamp key t (y::ys)
      have hy : (t,y) ∈ tail := by cases ys <;> simp [tail,stamp]
      have split (p : ℕ × β) (h : p ∈ tail) : s ≤ p.1 ∧ key x ≤ key p.2 ∧
          (p.1 ≤ s ↔ key p.2 ≤ key x) := by
        have lo := (stamp_bounds key t (y::ys) p h).1
        have ky := (ih t hs.tail (t,y) hy p h).mp lo
        have kx := (List.pairwise_cons.mp hs).1 y (by simp)
        by_cases he : key x = key y
        · simpa [t,he] using And.intro lo (And.intro ky (ih t hs.tail p h (t,y) hy))
        · have lt := lt_of_le_of_ne kx he
          have st : s < t := by simp [t,he]
          exact ⟨st.le.trans lo,kx.trans ky,iff_of_false (by omega) (not_le.mpr (lt_of_lt_of_le lt
            ky))⟩
      change ∀ p ∈ (s,x)::tail, ∀ q ∈ (s,x)::tail, _
      intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · exact iff_of_true (split _ hq).1 (split _ hq).2.1
      · exact (split _ hp).2.2
      · exact ih t hs.tail _ hp _ hq


private theorem stamp_sorted {β γ : Type*} [DecidableEq γ] (key : β → γ) (s : ℕ) (xs : List β) :
    (stamp key s xs).Pairwise (fun p q => p.1 ≤ q.1) := by
  induction xs generalizing s with
  | nil => simp [stamp]
  | cons x xs ih =>
    cases xs with
    | nil => simp [stamp]
    | cons y ys =>
      rw [stamp,List.pairwise_cons]
      refine ⟨fun p hp => ?_,ih _⟩
      have := (stamp_bounds _ _ _ _ hp).1
      split_ifs at this <;> omega

/-- A rank and a difference-list writer for the subtree, with its input satellite. -/
private structure Hit (k : ℕ) where
  rank : ℕ
  item : Item k
  emit : List ℕ → List ℕ

private def compact (cap a : ℕ) : Fin (cap + 1) := ⟨min a cap,by omega⟩

private def signature (x : Item k) (kids : List (Hit k)) := (label x.1).val :: kids.map Hit.rank

private def writer (x : Item k) (kids : List (Hit k)) (tail : List ℕ) :=
  0 :: ((label x.1).val + 2) :: kids.foldr (fun h acc => h.emit acc) (1 :: tail)

private abbrev Payload (k : ℕ) := Item k × (List ℕ → List ℕ)
private abbrev Input (k cap : ℕ) := List (Fin (cap + 1)) × Payload k

private def row (cap : ℕ) (x : Item k) (kids : List (Hit k)) : Input k cap :=
  ⟨(signature x kids).map (compact cap),x,writer x kids⟩

private def orderKey {cap : ℕ} (x : Input k cap) := x.1.map Fin.val ++ [cap + 1]

private def buckets (n : ℕ) (below : List (Hit k)) :=
  Radix.scatter (fun h : Hit k => compact n h.item.2) below (Vector.replicate _ [])

private def rowsAt (xs : List (Item k)) (below : List (Hit k)) :=
  let cap := k + below.length
  let b := buckets xs.length below
  xs.mapFinIdx (fun i x hi => row cap x (b[i]'(by omega)))

private def makeHit {cap : ℕ} (p : ℕ × Input k cap) : Hit k := ⟨p.1,p.2.2.1,p.2.2.2⟩

private def liftLevel (xs : List (Item k)) (below : List (Hit k)) : List (Hit k) :=
  let sorted := Radix.sortTuples (rowsAt xs below)
  (stamp orderKey 0 sorted).map makeHit

private def number : List (Item k) → List (Hit k)
  | [] => []
  | x::xs => liftLevel (x::xs) (number (nextFrom 0 (x::xs)))
termination_by xs => weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

private structure Correct (xs : List (Item k)) (hs : List (Hit k)) : Prop where
  perm : (hs.map Hit.item).Perm xs
  sorted : hs.Pairwise (fun p q => p.rank ≤ q.rank)
  bounded : ∀ h ∈ hs, h.rank < xs.length
  order : ∀ p ∈ hs, ∀ q ∈ hs, p.rank ≤ q.rank ↔ canonString p.item.1 ≤ canonString q.item.1
  emits : ∀ h ∈ hs, ∀ tail, h.emit tail = canonString h.item.1 ++ tail

private theorem grouped_children (xs : List (Item k)) (below : List (Hit k))
    (hc : Correct (nextFrom 0 xs) below) (j : Fin xs.length) :
    let kids := (buckets xs.length below)[j.val]'(by omega)
    (kids.map fun h => h.item.1).Perm (children xs[j.val].1) ∧
      kids.Pairwise (fun p q => p.rank ≤ q.rank) ∧ ∀ p ∈ kids, p ∈ below := by
  have parent (h : Hit k) (hp : h ∈ below) : h.item.2 < xs.length := by
    simpa using parent_bound xs 0 h.item (hc.perm.mem_iff.mp (List.mem_map_of_mem hp))
  have eq : (buckets xs.length below)[j.val]'(by omega) =
      below.filter (fun h => h.item.2 == j.val) := by
    let ix : Fin (xs.length+1) := ⟨j.val,by omega⟩
    change (Radix.scatter _ below _)[ix.val] = _
    have get (ys : List (Hit k)) :
        (Radix.scatter (fun h => compact xs.length h.item.2) ys
          (Vector.replicate (xs.length+1) []))[ix.val] =
        ys.filter (fun h => compact xs.length h.item.2 == ix) := by
      rw [Radix.scatter, List.foldl_reverse]
      induction ys with
      | nil => simp
      | cons h ys ih =>
        by_cases e : compact xs.length h.item.2 = ix
        · simp [e, ih]
        · simp [Fin.val_ne_of_ne e, e, ih]
    rw [get]
    apply List.filter_congr
    intro h hh
    simp [ix,compact,Fin.ext_iff,Nat.min_eq_left (parent h hh).le]
  dsimp only
  rw [eq]
  refine ⟨?_,hc.sorted.filter _,fun p hp => (List.mem_filter.mp hp).1⟩
  have perm := (hc.perm.filter (fun t => t.2 == j.val)).map Prod.fst
  have target := children_of_parent xs 0 j
  simp only [Nat.zero_add] at target
  rw [← target]
  simpa [List.filter_map,Function.comp_def] using perm

private theorem child_words (x : Item k) (kids : List (Hit k))
    (hp : (kids.map (fun h => h.item.1)).Perm (children x.1))
    (hs : kids.Pairwise (fun p q => canonString p.item.1 ≤ canonString q.item.1)) :
    canonString x.1 = 0 :: ((label x.1).val+2) ::
      (kids.map (fun p => canonString p.item.1)).flatten ++ [1] := by
  rcases x with ⟨⟨a,m,c⟩,z⟩
  let f := fun i => canonString (c i)
  have he : kids.map (fun p => canonString p.item.1) = List.ofFn (f ∘ Tuple.sort f) := by
    have p : (kids.map (fun p => canonString p.item.1)).Perm (List.ofFn f) := by
      simpa [children,List.map_ofFn,Function.comp_def,f] using hp.map canonString
    exact (p.trans ((Tuple.sort f).ofFn_comp_perm f).symm).eq_of_pairwise'
      (List.pairwise_map.mpr hs) (Tuple.monotone_sort f).sortedLE_ofFn.pairwise
  rw [canonString, he]
  rfl

private theorem writer_spec (x : Item k) (kids : List (Hit k))
    (hword : canonString x.1 = 0 :: ((label x.1).val+2) ::
        (kids.map (fun p => canonString p.item.1)).flatten ++ [1])
    (he : ∀ h ∈ kids, ∀ s, h.emit s = canonString h.item.1 ++ s) (tail : List ℕ) :
    writer x kids tail = canonString x.1 ++ tail := by
  have fold (s : List ℕ) : kids.foldr (fun h acc => h.emit acc) s =
      (kids.map (fun p => canonString p.item.1)).flatten ++ s := by
    clear hword
    induction kids with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons,List.flatten_cons,List.append_assoc]
      rw [he _ (by simp), ih (fun q h => he q (by simp [h]))]
  simp [writer,hword,fold,List.append_assoc]

/-- A strict comparison between two words survives arbitrary suffixes if the
smaller word is not a prefix of the larger one. -/
private theorem extend_lt {a b : List ℕ} (h : a < b) (hn : ¬ a <+: b) (s t : List ℕ) :
    a ++ s < b ++ t := by
  change List.Lex (· < ·) a b at h
  induction h with
  | nil => simp at hn
  | rel h => exact List.Lex.rel h
  | cons _h ih =>
    apply List.Lex.cons
    apply ih
    simpa using hn

private theorem word_extend_lt {p q : RTree k} (h : canonString p < canonString q) (s t : List ℕ) :
    canonString p ++ s < canonString q ++ t := by
  apply extend_lt h _ s t
  rintro ⟨u,hu⟩
  exact h.ne (canonString_prefix_free p q u [] (by simpa using hu)).1

private def childText (hs : List (Hit k)) := (hs.map (fun h => canonString h.item.1)).flatten ++ [1]

private theorem compare_children {cap : ℕ} (universeHits : List (Hit k))
    (bound : ∀ h ∈ universeHits, h.rank < cap + 1)
    (ord : ∀ p ∈ universeHits, ∀ q ∈ universeHits, p.rank ≤ q.rank ↔ canonString p.item.1 ≤
      canonString q.item.1)
    (as bs : List (Hit k)) (ha : as ⊆ universeHits) (hb : bs ⊆ universeHits) :
    as.map Hit.rank ++ [cap + 1] < bs.map Hit.rank ++ [cap + 1] ↔ childText as < childText bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have hr := bound b (hb (by simp))
      have hc : childText (b::bs) < childText ([] : List (Hit k)) := by
        unfold childText
        simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.nil_append]
        cases b.item.1; exact List.Lex.rel (show 0 < 1 by decide)
      exact iff_of_false (not_lt.mpr (le_of_lt (List.Lex.rel hr))) (not_lt.mpr hc.le)
  | cons a as ih =>
    cases bs with
    | nil =>
      refine iff_of_true (List.Lex.rel (bound a (ha (by simp)))) ?_
      unfold childText
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.nil_append]
      cases a.item.1; exact List.Lex.rel (show 0 < 1 by decide)
    | cons b bs =>
      have h₁ := ord a (ha (by simp)) b (hb (by simp))
      have h₂ := ord b (hb (by simp)) a (ha (by simp))
      have ca : childText (a::as) = canonString a.item.1 ++ childText as :=
          by simp [childText,List.append_assoc]
      have cb : childText (b::bs) = canonString b.item.1 ++ childText bs :=
          by simp [childText,List.append_assoc]
      rw [ca,cb]
      rcases lt_trichotomy a.rank b.rank with h | h | h
      · exact iff_of_true (List.Lex.rel h) (word_extend_lt (lt_of_not_ge (fun e =>
        h.not_ge (h₂.mpr e))) _ _)
      · have he := le_antisymm (h₁.mp h.le) (h₂.mp h.ge)
        simp only [List.map_cons,List.cons_append,h,he]
        rw [show ∀ (s t : List ℕ) (n : ℕ), n::s < n::t ↔ s < t from fun _ _ _ => List.lex_cons_iff]
        have tail := ih bs (fun _ hx => ha (by simp [hx])) (fun _ hx => hb (by simp [hx]))
        rw [tail]
        induction canonString b.item.1 with
        | nil => rfl
        | cons n ns h => exact h.trans List.lex_cons_iff.symm
      · exact iff_of_false (not_lt_of_gt (List.Lex.rel h))
          (not_lt_of_gt (word_extend_lt (lt_of_not_ge (fun e => h.not_ge (h₁.mpr e))) _ _))

private theorem rows_index (xs : List (Item k)) (below : List (Hit k))
    {p : Input k (k + below.length)}
    (hp : p ∈ rowsAt xs below) :
    ∃ i : Fin xs.length, p = row _ xs[i.val] ((buckets xs.length below)[i.val]'(by omega)) := by
  rw [rowsAt,List.mapFinIdx_eq_ofFn] at hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨i,rfl⟩

private theorem lift_correct (xs : List (Item k)) (below : List (Hit k)) (hc :
    Correct (nextFrom 0 xs) below) :
    Correct xs (liftLevel xs below) := by
  let cap := k + below.length
  let b := buckets xs.length below
  let kids (i : Fin xs.length) := b[i.val]'(by omega)
  let atRow (i : Fin xs.length) := row cap xs[i.val] (kids i)
  let rows := rowsAt xs below
  let sorted := Radix.sortTuples rows
  let stamps := stamp orderKey 0 sorted
  have out : liftLevel xs below = stamps.map makeHit := rfl
  obtain ⟨sortPerm,sortOrd⟩ := Radix.sortTuples_spec rows
  have rowPerm : (stamps.map (fun p => p.2.2.1)).Perm xs := by
    have h := sortPerm.map (fun p => p.2.1)
    have hm := stamp_map orderKey 0 sorted
    have hr : rows.map (fun p => p.2.1) = xs := by
      simp [rows,rowsAt,List.mapFinIdx_eq_ofFn,List.map_ofFn,Function.comp_def,row]
    rw [← hr]
    have comp : stamps.map (fun p => p.2.2.1) = sorted.map (fun p => p.2.1) := by
      conv_rhs => rw [← hm,List.map_map]
      rfl
    rw [comp]
    exact h
  have hlen : xs.length = sorted.length := by simpa [sorted,rows,rowsAt] using
      sortPerm.length_eq.symm
  have belowLen := hc.perm.length_eq
  simp only [List.length_map] at belowLen
  have small (h : Hit k) (hh : h ∈ below) : h.rank < cap + 1 := by
    have := hc.bounded h hh
    dsimp [cap]; omega
  have localWords (i : Fin xs.length) : canonString xs[i.val].1 =
      0 :: ((label xs[i.val].1).val+2) :: childText (kids i) := by
    obtain ⟨perm,ord,sub⟩ := grouped_children xs below hc i
    apply child_words _ _ perm
    exact ord.imp_of_mem (fun hp hq h => (hc.order _ (sub _ hp) _ (sub _ hq)).mp h)
  have compactKey (i : Fin xs.length) : orderKey (atRow i) =
      (label xs[i.val].1).val :: ((kids i).map Hit.rank ++ [cap + 1]) := by
    have hlabel := (label xs[i.val].1).isLt
    have sub := (grouped_children xs below hc i).2.2
    simp only [orderKey,atRow,row,signature,List.map_cons,List.map_map,List.cons_append]
    apply congrArg₂ List.cons
    · exact Nat.min_eq_left (by dsimp [cap]; omega)
    · apply congrArg (· ++ [cap + 1])
      apply List.map_congr_left
      intro h hh
      exact Nat.min_eq_left (by have := small _ (sub _ hh); omega)
  have keyLt (i j : Fin xs.length) : orderKey (atRow i) < orderKey (atRow j) ↔
      canonString xs[i.val].1 < canonString xs[j.val].1 := by
    rw [compactKey,compactKey,localWords i,localWords j]
    change _ ↔ List.Lex (· < ·) (0 :: _) (0 :: _)
    rw [List.lex_cons_iff]
    have it := (grouped_children xs below hc i).2.2
    have jt := (grouped_children xs below hc j).2.2
    rcases lt_trichotomy (label xs[i.val].1).val (label xs[j.val].1).val with h | h | h
    · exact iff_of_true (List.Lex.rel h) (List.Lex.rel (by omega))
    · rw [h]
      exact List.lex_cons_iff.trans ((compare_children below small hc.order (kids i)
        (kids j) it jt).trans
        List.lex_cons_iff.symm)
    · exact iff_of_false (not_lt_of_gt (List.Lex.rel h))
        (asymm_of (List.Lex ((· < ·) : ℕ → ℕ → Prop)) (List.Lex.rel
          (show (label xs[j.val].1).val+2 < (label xs[i.val].1).val+2 by omega)))
  have inRow (p : ℕ × Input k cap) (hp : p ∈ stamps) : p.2 ∈ rows := by
    apply sortPerm.mem_iff.mp
    change p.2 ∈ sorted
    rw [← stamp_map orderKey 0 sorted]
    exact List.mem_map_of_mem hp
  rw [out]
  constructor
  · simpa [List.map_map,Function.comp_def,makeHit] using rowPerm
  · exact List.pairwise_map.mpr (stamp_sorted orderKey 0 sorted)
  · intro h hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
    simpa [makeHit,hlen] using (stamp_bounds orderKey 0 sorted p hp).2
  · intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b',hb,rfl⟩ := List.mem_map.mp hq
    change a.1 ≤ b'.1 ↔ canonString a.2.2.1.1 ≤ canonString b'.2.2.1.1
    rw [stamp_order orderKey 0 sorted sortOrd a ha b' hb]
    obtain ⟨i,hi⟩ := rows_index _ _ (inRow _ ha)
    obtain ⟨j,hj⟩ := rows_index _ _ (inRow _ hb)
    rw [hi,hj]
    change orderKey (atRow i) ≤ orderKey (atRow j) ↔ canonString xs[i.val].1 ≤
      canonString xs[j.val].1
    simpa only [not_lt] using not_congr (keyLt j i)
  · intro h hh tail
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
    obtain ⟨i,hi⟩ := rows_index _ _ (inRow _ hp)
    change p.2.2.2 tail = canonString p.2.2.1.1 ++ tail
    rw [hi]
    exact writer_spec _ _ (localWords i) (fun q hq => hc.emits q ((grouped_children xs below hc
      i).2.2 q hq)) tail

private theorem number_correct (xs : List (Item k)) : Correct xs (number xs) := by
  cases xs with
  | nil => constructor <;> simp [number]
  | cons x xs => rw [number]; exact lift_correct _ _ (number_correct _)
termination_by weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

/-- Rank each occurrence in a common forest of rooted subtrees. -/
@[no_expose] def levelRanks (ts : List (RTree k)) :=
  (number (ts.map (fun t => (t,0)))).map fun h => (h.rank,h.item.1)

/-- Specification of ranks within a level. -/
theorem levelRanks_spec (ts : List (RTree k)) :
    ((levelRanks ts).map Prod.snd).Perm ts ∧
    (∀ p ∈ levelRanks ts, p.1 < ts.length) ∧
    (∀ p ∈ levelRanks ts, ∀ q ∈ levelRanks ts,
      p.1 ≤ q.1 ↔ canonString p.2 ≤ canonString q.2) := by
  have hc := number_correct (ts.map (fun t => (t,0)))
  refine ⟨?_,?_,?_⟩
  · simpa [levelRanks,List.map_map,Function.comp_def] using hc.perm.map Prod.fst
  · intro p hp
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hp
    simpa using hc.bounded h hh
  · intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact hc.order a ha b hb

/-- The two trees are numbered together, so a rank has a common meaning at a given depth. -/
@[no_expose] def rootIDs (s t : RTree k) : ℕ × ℕ :=
  let hs := number [(s,0),(t,1)]
  let idFor (i : ℕ) := ((hs.find? fun h => h.item.2 == i).map Hit.rank).getD 0
  (idFor 0,idFor 1)

/-- Criterion for equal root identifiers. -/
theorem rootIDs_eq_iff (s t : RTree k) :
    (rootIDs s t).1 = (rootIDs s t).2 ↔ canonString s = canonString t := by
  let xs : List (Item k) := [(s,0),(t,1)]
  let hs := number xs
  have hc := number_correct xs
  have found {x : Item k} (hx : x ∈ xs) (hu : ∀ y ∈ xs, y.2 = x.2 → y = x) :
      ∃ p ∈ hs, p.item = x ∧ (hs.find? fun h => h.item.2 == x.2) = some p := by
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (hc.perm.mem_iff.mpr hx)
    have someP : (hs.find? fun h => h.item.2 == x.2).isSome :=
      List.find?_isSome.mpr ⟨q,hq,beq_iff_eq.mpr (congrArg Prod.snd eq)⟩
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp someP
    have hm := List.mem_of_find?_eq_some hp
    have pred := List.find?_some (p := fun h : Hit k => h.item.2 == x.2) hp
    exact ⟨p,hm,hu _ (hc.perm.mem_iff.mp (List.mem_map_of_mem hm)) (beq_iff_eq.mp pred),hp⟩
  obtain ⟨p,hp,ep,fp⟩ := found (x := (s,0)) (by simp [xs]) (by simp [xs])
  obtain ⟨q,hq,eq,fq⟩ := found (x := (t,1)) (by simp [xs]) (by simp [xs])
  change (Option.map Hit.rank _).getD 0 = (Option.map Hit.rank _).getD 0 ↔ _
  rw [fp,fq]
  change p.rank = q.rank ↔ _
  have a := hc.order p hp q hq
  have b := hc.order q hq p hp
  rw [ep,eq] at a b
  exact ⟨fun h => le_antisymm (a.mp h.le) (b.mp h.ge),fun h => le_antisymm (a.mpr h.le)
    (b.mpr h.ge)⟩

/-- Emit the sorted bracket word by following the child order from the integer passes. -/
@[no_expose] def canonicalWord (t : RTree k) : List ℕ :=
  match number [(t,0)] with
  | [] => []
  | h::_ => h.emit []

/-- Canonical word from the ranked levels. -/
theorem canonicalWord_eq (t : RTree k) : canonicalWord t = canonString t := by
  have hc := number_correct [(t,0)]
  generalize he : number [(t,0)] = hs at hc
  unfold canonicalWord
  rw [he]
  cases hs with
  | nil => have := hc.perm.length_eq; simp at this
  | cons h hs =>
    have hm : h ∈ h::hs := by simp
    have e := List.mem_singleton.mp (hc.perm.mem_iff.mp (List.mem_map_of_mem hm))
    simpa [e] using hc.emits _ hm []

private theorem next_length (xs : List (Item k)) (i : ℕ) :
    (nextFrom i xs).length = (xs.map (fun x => (children x.1).length)).sum := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [nextFrom,ih]

/-- Number of child-rank entries read over all occupied depths of a forest. -/
private def childEntries : List (Item k) → ℕ
  | [] => 0
  | x::xs => let ys := nextFrom 0 (x::xs); ys.length + childEntries ys
termination_by xs => weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

private theorem entries_count (xs : List (Item k)) :
    childEntries xs + xs.length = weight xs := by
  cases xs with
  | nil => simp [childEntries,weight]
  | cons x xs =>
    rw [childEntries]
    change (nextFrom 0 (x::xs)).length + childEntries (nextFrom 0 (x::xs)) +
      (x::xs).length = weight (x::xs)
    have hcount := entries_count (nextFrom 0 (x::xs))
    have hweight := weight_conservation (x::xs) 0
    simp only [List.length_cons] at hcount hweight ⊢
    omega
termination_by weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

/-- Rank entries of the child lists. -/
@[no_expose] def childRankEntries (t : RTree k) : ℕ := childEntries [(t,0)]

/-- There is one child rank entry per nonroot vertex. -/
theorem childRankEntries_eq (t : RTree k) : childRankEntries t = size t - 1 := by
  have := entries_count [(t,0)]
  change childEntries [(t,0)] = _
  simp [weight] at this
  omega

private theorem row_mass (xs : List (Item k)) (below : List (Hit k)) (hc :
    Correct (nextFrom 0 xs) below) :
    ((rowsAt xs below).map (fun r => r.1.length)).sum = xs.length + (nextFrom 0 xs).length := by
  have keys : (rowsAt xs below).map (fun r => r.1.length) = xs.map (fun x => (children x.1).length +
      1) := by
    apply List.ext_getElem
    · simp [rowsAt]
    · intro i hi _
      have h : i < xs.length := by simpa [rowsAt] using hi
      have hc' := (grouped_children xs below hc ⟨i,h⟩).1.length_eq
      simp only [List.length_map] at hc'
      simp [rowsAt,row,signature,hc']
  rw [keys,next_length]
  clear keys hc below
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

/-- Short-circuit integer-tuple equality, paired with its number of inspections.
The terminal list-constructor test takes one step. -/
private def inspect : List ℕ → List ℕ → Bool × ℕ
  | a::as, b::bs =>
    if a = b then let (same,n) := inspect as bs; (same,n+1) else (false,1)
  | [], [] => (true,1)
  | _, _ => (false,1)

private theorem inspect_eq (a b : List ℕ) : (inspect a b).1 = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [inspect]
  | cons x xs ih => cases b with
    | nil => simp [inspect]
    | cons y ys => by_cases h : x = y <;> simp [inspect,h,ih]

private def comparisons (a b : List ℕ) := (inspect a b).2

private theorem comparisons_le (a b : List ℕ) : comparisons a b ≤ a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [comparisons,inspect]
  | cons x xs ih =>
    cases b with
    | nil => simp [comparisons,inspect]
    | cons y ys =>
      by_cases h : x = y
      · simpa [comparisons,inspect,h] using ih ys
      · simp [comparisons,inspect,h]

private def scanSteps {cap : ℕ} : List (Input k cap) → ℕ
  | [] => 0
  | [_] => 2
  | p::q::ps => 4 + 2*(p.1.length + q.1.length) + comparisons (orderKey p) (orderKey q) +
      scanSteps (q::ps)

private def scan {cap : ℕ} (start : ℕ) : List (Input k cap) → List (ℕ × Input k cap) × ℕ
  | [] => ([],0)
  | [x] => ([(start,x)],2)
  | x::y::ys =>
    let (same,tests) := inspect (orderKey x) (orderKey y)
    let (rs,n) := scan (if same then start else start+1) (y::ys)
    ((start,x)::rs, 4 + 2*(x.1.length+y.1.length) + tests + n)

private theorem scan_spec {cap : ℕ} (start : ℕ) (xs : List (Input k cap)) :
    scan start xs = (stamp orderKey start xs,scanSteps xs) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [scan,stamp,scanSteps,comparisons,inspect_eq,ih]

private theorem scan_bound {cap : ℕ} (xs : List (Input k cap)) :
    scanSteps xs + 2*(xs.head?.map (fun p => p.1.length)).getD 0 ≤
      8*xs.length + 5*(xs.map (fun p => p.1.length)).sum := by
  induction xs with
  | nil => simp [scanSteps]
  | cons x xs ih =>
    cases xs with
    | nil => simp [scanSteps]; omega
    | cons y ys =>
      have h := comparisons_le (orderKey x) (orderKey y)
      have hlen : (orderKey x).length = x.1.length + 1 := by simp [orderKey]
      rw [hlen] at h
      simp only [scanSteps,List.head?_cons,
        Option.map_some,Option.getD_some,List.length_cons,List.map_cons,
        List.sum_cons] at ⊢
      simp only [List.head?_cons,Option.map_some,Option.getD_some, List.length_cons,
        List.map_cons, List.sum_cons] at ih
      omega

/-- Per-depth work for enumerating vertices and child entries, collecting children
by parent, sorting tuples, numbering adjacent keys and creating the output writers.
Integer array accesses and list-cell operations use the unit-cost word-RAM model. -/
private def levelSteps (xs : List (Item k)) (below : List (Hit k)) :=
  let rows := rowsAt xs below
  12 * xs.length + 14 * below.length + 5 + Radix.tupleSteps rows + scanSteps (Radix.sortTuples rows)

private theorem level_bound (xs : List (Item k)) (below : List (Hit k)) (hc :
    Correct (nextFrom 0 xs) below) (nonempty : xs ≠ []) :
    levelSteps xs below ≤ (11*k+116)*xs.length + 64*(nextFrom 0 xs).length + 28 := by
  let rows := rowsAt xs below
  have tuple := Radix.tupleSteps_bound rows
  have scan := scan_bound (Radix.sortTuples rows)
  have perm := (Radix.sortTuples_spec rows).1
  have lens := (perm.map (fun p => p.1.length)).sum_eq
  have er := perm.length_eq
  have hr : rows.length = xs.length := by simp [rows,rowsAt]
  have hm : (rows.map (fun p => p.1.length)).sum = xs.length + (nextFrom 0 xs).length :=
      row_mass xs below hc
  have hb := hc.perm.length_eq
  simp only [List.length_map] at hb
  change 12*xs.length + 14*below.length + 5 + Radix.tupleSteps rows +
    scanSteps (Radix.sortTuples rows) ≤ _
  have pos := List.length_pos_iff.mpr nonempty
  have hk : 11*k ≤ 11*k*xs.length := Nat.le_mul_of_pos_right _ pos
  rw [lens,er,hr,hm] at scan
  rw [hr,hm] at tuple
  rw [Nat.add_mul]
  omega

private def forestSteps : List (Item k) → ℕ
  | [] => 0
  | x::xs =>
    let ys := nextFrom 0 (x::xs)
    levelSteps (x::xs) (number ys) + forestSteps ys
termination_by xs => weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

private theorem forest_bound (xs : List (Item k)) :
    forestSteps xs + 64*xs.length ≤ (11*k+208)*weight xs := by
  cases xs with
  | nil => simp [forestSteps,weight]
  | cons x xs =>
    let cur := x::xs
    let ys := nextFrom 0 cur
    have h := forest_bound ys
    have hl := level_bound cur (number ys) (number_correct ys) (List.cons_ne_nil _ _)
    change levelSteps cur (number ys) ≤ (11*k+116)*cur.length + 64*ys.length + 28 at hl
    have hw : weight ys + cur.length = weight cur := weight_conservation cur 0
    have pos : 0 < cur.length := Nat.zero_lt_succ _
    rw [forestSteps]
    change levelSteps cur (number ys) + forestSteps ys + 64*cur.length ≤ (11*k+208)*weight cur
    rw [← hw,Nat.mul_add]
    simp only [Nat.add_mul] at *
    omega
termination_by weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

/-- Enumerate the children once, recurse on their joint level, then return both
the parent ranks and the counted work. The digit columns and sorted rows are
shared between the output and the counter. -/
private def counted : List (Item k) → List (Hit k) × ℕ
  | [] => ([],0)
  | x::xs =>
    let cur := x::xs
    let (below,lowerSteps) := counted (nextFrom 0 cur)
    let (sorted,sortSteps) := Radix.sortTuplesWithSteps (rowsAt cur below)
    let (parents,rankSteps) := scan 0 sorted
    (parents.map makeHit,12*cur.length + 14*below.length + 5 + sortSteps + rankSteps + lowerSteps)
termination_by xs => weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

private theorem counted_spec (xs : List (Item k)) : counted xs = (number xs,forestSteps xs) := by
  cases xs with
  | nil => simp [counted,number,forestSteps]
  | cons x xs =>
    simp only [counted]
    generalize hbelow : counted (nextFrom 0 (x::xs)) = below
    have hbelow' : below = (number (nextFrom 0 (x::xs)), forestSteps (nextFrom 0 (x::xs))) := by
      rw [← hbelow]
      exact counted_spec (nextFrom 0 (x::xs))
    rw [hbelow']
    simp only [scan_spec]
    simp [liftLevel, levelSteps, forestSteps, number, Radix.sortTuples, Radix.tupleSteps]
termination_by weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

/-- Produce the canonical word and count the work on the same run. The final
traversal charges one step per written token and a further step per token for
traversal and reading the output. -/
@[no_expose] def canonicalWordWithSteps (t : RTree k) : List ℕ × ℕ :=
  let (roots,n) := counted [(t,0)]
  let w := match roots with | [] => [] | h::_ => h.emit []
  (w,n+2*w.length)

/-- Correctness of the costed canonical word computation. -/
theorem canonicalWordWithSteps_correct (t : RTree k) :
    (canonicalWordWithSteps t).1 = canonString t := by
  simpa [canonicalWordWithSteps,counted_spec,canonicalWord] using canonicalWord_eq t

/-- Work of the AHU procedure. -/
def ahuSteps (t : RTree k) : ℕ := (canonicalWordWithSteps t).2

/-- Linear bound on AHU work. -/
theorem ahuSteps_linear (t : RTree k) : ahuSteps t ≤ (11*k+214)*size t := by
  have h := forest_bound [(t,0)]
  simp only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
  have he : ahuSteps t = forestSteps [(t,0)] + 2*(canonicalWord t).length := by
    simp [ahuSteps,canonicalWordWithSteps,counted_spec,canonicalWord]
  rw [he,canonicalWord_eq,canonString_length]
  simp only [Nat.add_mul] at *
  omega

end AHU
end FormalChem.Structure.TreeIsomorphism
