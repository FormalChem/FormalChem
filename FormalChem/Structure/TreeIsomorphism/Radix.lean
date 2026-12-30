module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Fin

/-! # Stable radix sorting of variable-length tuples

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.TreeIsomorphism

namespace Radix

variable {α : Type*} {N : ℕ}

/-- Stable direct-address distribution. Visiting the input in reverse keeps each
bucket in input order. The tail-recursive fold passes the scratch array directly
to its next iteration so an exclusively owned array can be updated in place. -/
def scatter (digit : α → Fin N) (xs : List α) (buf : Vector (List α) N) : Vector (List α) N :=
  xs.reverse.foldl (fun b x =>
    let i := digit x
    b.set i.val (x :: b[i.val])) buf

private theorem scatter_get (digit : α → Fin N) (xs : List α) (buf : Vector (List α) N) (i :
    Fin N) :
    (scatter digit xs buf)[i.val] = xs.filter (fun x => digit x == i) ++ buf[i.val] := by
  rw [scatter, List.foldl_reverse]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : digit x = i
    · simp [h,ih]
    · simp [Fin.val_ne_of_ne h,h,ih]

private def clear (keys : List (Fin N)) (buf : Vector (List α) N) :=
  keys.foldl (fun b i => b.set i.val []) buf

private theorem clear_get (keys : List (Fin N)) (buf : Vector (List α) N) (i : Fin N) :
    (clear keys buf)[i.val] = if i ∈ keys then [] else buf[i.val] := by
  induction keys generalizing buf with
  | nil => simp [clear]
  | cons a ks ih =>
    change (clear ks _)[i.val] = _
    rw [ih,Vector.getElem_set]
    simp only [List.mem_cons]
    grind [Fin.ext]

/-- With a sorted list of the occupied digits, clearing and collecting touch only
those buckets. The returned array is the scratch storage for the next pass. -/
@[no_expose]
def pass (keys : List (Fin N)) (digit : α → Fin N) (xs : List α) (buf : Vector (List α) N) :=
  let b := scatter digit xs (clear keys buf)
  (keys.flatMap (fun i => b[i.val]), b)

private theorem pass_spec (keys : List (Fin N)) (d : α → Fin N) (xs : List α) (b :
    Vector (List α) N) :
    (pass keys d xs b).1 = keys.flatMap (fun i => xs.filter (fun x => d x == i)) := by
  apply List.flatMap_congr
  intro i hi
  simp [scatter_get,clear_get,hi]

private theorem grouped_perm (ks : List (Fin N)) (hks : ks.Nodup) (d : α → Fin N) (xs : List α)
    (cover : ∀ x ∈ xs, d x ∈ ks) :
    (ks.flatMap fun i => xs.filter (fun x => d x == i)).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := cover x (by simp)
    have tail := ih fun y hy => cover y (by simp [hy])
    have go (ls : List (Fin N)) (hn : ls.Nodup) :
        (ls.flatMap fun i => (x :: xs).filter (fun y => d y == i)).Perm
          ((if d x ∈ ls then [x] else []) ++
            ls.flatMap (fun i => xs.filter (fun y => d y == i))) := by
      induction ls with
      | nil => simp
      | cons a as hi =>
        have ht := hi (List.nodup_cons.mp hn).2
        by_cases e : d x = a
        · have hm := (List.nodup_cons.mp hn).1
          simp only [e, hm, ↓reduceIte, List.nil_append, List.flatMap_cons, BEq.rfl,
            List.filter_cons_of_pos, List.cons_append, List.mem_cons, or_false, List.perm_cons]
            at ht ⊢
          exact ht.append_left _
        · by_cases hm : d x ∈ as
          · simp only [hm, ↓reduceIte, List.cons_append, List.nil_append, List.flatMap_cons,
              beq_iff_eq, e, not_false_eq_true, List.filter_cons_of_neg, List.mem_cons, or_true]
              at ht ⊢
            exact (ht.append_left _).trans (List.perm_middle ..)
          · simp only [hm, ↓reduceIte, List.nil_append, List.flatMap_cons, beq_iff_eq, e,
              not_false_eq_true, List.filter_cons_of_neg, List.mem_cons, or_self] at ht ⊢
            exact ht.append_left _
    have step := go ks hks
    simp [hx] at step
    exact step.trans (tail.cons x)

private theorem pass_perm (ks : List (Fin N)) (hk : ks.Nodup) (d : α → Fin N) (xs : List α)
    (b : Vector (List α) N) (hc : ∀ x ∈ xs, d x ∈ ks) : (pass ks d xs b).1.Perm xs := by
  rw [pass_spec]
  exact grouped_perm ks hk d xs hc

/-- A dense pass enumerates all the digits once. -/
def dense (d : α → Fin N) (xs : List α) : List α :=
  (scatter d xs (Vector.replicate N [])).toList.flatten

private theorem dense_spec (d : α → Fin N) (xs : List α) :
    dense d xs = (List.finRange N).flatMap fun i => xs.filter (fun x => d x == i) := by
  unfold dense
  rw [← List.ofFn_getElem (xs := (scatter d xs _).toList)]
  simp [List.ofFn_eq_map, List.flatMap, scatter_get]

private theorem dense_perm (d : α → Fin N) (xs : List α) : (dense d xs).Perm xs := by
  rw [dense_spec]
  exact grouped_perm _ (List.nodup_finRange _) _ _ fun _ _ => List.mem_finRange _

private theorem dense_sorted (d : α → Fin N) (xs : List α) : (dense d xs).Pairwise (fun x y => d x ≤
    d y) := by
  rw [dense_spec, List.pairwise_flatMap]
  constructor
  · intro i _
    apply List.pairwise_of_forall_mem_list
    simp +contextual
  · apply (List.pairwise_lt_finRange N).imp
    intro i j hij x hx y hy
    simpa [(List.mem_filter.mp hx).2 |> beq_iff_eq.mp,
      (List.mem_filter.mp hy).2 |> beq_iff_eq.mp] using hij.le

/-- Remove consecutive duplicate digits from a sorted column. -/
private def uniqueDigits : List (Fin N) → List (Fin N)
  | [] => []
  | a :: xs => if xs.head? = some a then uniqueDigits xs else a :: uniqueDigits xs

private theorem unique_spec (xs : List (Fin N)) (hs : xs.Pairwise (· ≤ ·)) :
    (uniqueDigits xs).Pairwise (· < ·) ∧ ∀ i, i ∈ uniqueDigits xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [uniqueDigits]
  | cons a xs ih =>
    obtain ⟨ht,hm⟩ := ih hs.tail
    have ha := (List.pairwise_cons.mp hs).1
    rw [uniqueDigits]
    split_ifs with h
    · have ham : a ∈ xs := List.mem_of_head? h
      exact ⟨ht,fun i => by rw [hm]; simp_all⟩
    · have hn : a ∉ xs := by
        cases xs with
        | nil => simp
        | cons b bs =>
          simp only [List.head?_cons, Option.some.injEq] at h
          simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm h, fun hh => h (le_antisymm ((List.pairwise_cons.mp hs.tail).1 a hh)
            (ha b (by simp)))⟩
      simp only [List.pairwise_cons, List.mem_cons, hm, ht, and_true, iff_self, implies_true]
      exact fun b hb => lt_of_le_of_ne (ha b hb) (fun he => hn (he ▸ hb))

/-- Current suffix, consumed digits in reverse order, and the satellite record. -/
private structure Row (N : ℕ) (α : Type*) where
  suffix : List (Fin (N+1))
  past : List (Fin (N+1))
  val : α

private def peel {A : ℕ} (r : Row A α) : Option (Row A α) :=
  match r.suffix with
  | [] => none
  | d :: ds => some ⟨ds,d :: r.past,r.val⟩

private def first {A : ℕ} (r : Row A α) := r.past.headD 0

private def restore {A : ℕ} (r : Row A α) : Row A α :=
  ⟨first r :: r.suffix,r.past.tail,r.val⟩

private def terminal {A : ℕ} (r : Row A α) := r.suffix.isEmpty

/-- Stable least-significant-position radix sorting for variable-length keys.
Each column lists its occupied digits in increasing order. Finished keys go
last because the closing delimiter follows the opening delimiter. -/
private def sweep {A : ℕ} (cols : List (List (Fin (A + 1)))) (xs : List (Row A α)) :
    List (Row A α) × Vector (List (Row A α)) (A + 1) × ℕ :=
  match cols with
  | [] => (xs,Vector.replicate _ [],A+2)
  | keys :: rest =>
    let active := xs.filterMap peel
    let (ys,b,steps) := sweep rest active
    let (zs,b') := pass keys first ys b
    (zs.map restore ++ xs.filter terminal,b',1 + 3*keys.length + 3*xs.length + 9*active.length +
      steps)

private def Covered {A : ℕ} : List (List (Fin (A + 1))) → List (Fin (A + 1)) → Prop
  | _, [] => True
  | [], _::_ => False
  | keys::rest, d::ds => d ∈ keys ∧ Covered rest ds

private def word {A : ℕ} (r : Row A α) : List ℕ := r.suffix.map Fin.val ++ [A + 1]

private theorem partition_rows {A : ℕ} (xs : List (Row A α)) :
    ((xs.filterMap peel).map restore ++ xs.filter terminal).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨s,past,val⟩
    cases s with
    | nil =>
      simp only [List.filterMap_cons,List.filter_cons,peel,terminal,List.isEmpty_nil,↓reduceIte] at
        *
      exact ((List.perm_middle ..).trans (ih.cons ⟨[],past,val⟩))
    | cons d ds => simpa [peel,terminal,restore,first] using ih.cons ⟨d::ds,past,val⟩

private theorem sweep_spec {A : ℕ} (cols : List (List (Fin (A + 1)))) (xs : List (Row A α))
    (ordered : ∀ ks ∈ cols, ks.Pairwise (· < ·))
    (covers : ∀ x ∈ xs, Covered cols x.suffix) :
    (sweep cols xs).1.Perm xs ∧ (sweep cols xs).1.Pairwise (fun x y => word x ≤ word y) := by
  induction cols generalizing xs with
  | nil =>
    refine ⟨.refl _,List.pairwise_of_forall_mem_list fun x hx y hy => ?_⟩
    have empty (r : Row A α) (h : r ∈ xs) : r.suffix = [] := by
      have := covers r h
      cases he : r.suffix <;> simp_all [Covered]
    simp [word,empty _ hx,empty _ hy]
  | cons ks rest ih =>
    let sub := xs.filterMap peel
    have peel_mem {r : Row A α} (h : r ∈ sub) :
        Covered rest r.suffix ∧ first r ∈ ks := by
      obtain ⟨⟨ds,ps,x⟩,hx,he⟩ := List.mem_filterMap.mp h
      have hc := covers _ hx
      cases ds with
      | nil => simp [peel] at he
      | cons d ds =>
        obtain rfl : (⟨ds,d::ps,x⟩ : Row A α) = r := by simpa [peel] using he
        exact ⟨hc.2,hc.1⟩
    let ys := (sweep rest sub).1
    let buf := (sweep rest sub).2.1
    obtain ⟨hp,hord⟩ := ih sub (fun l hl => ordered l (by simp [hl])) (fun _ h => (peel_mem h).1)
    have hk := ordered ks (by simp)
    have hperm := pass_perm ks (hk.imp ne_of_lt) first ys buf (fun _ h =>
        (peel_mem (hp.mem_iff.mp h)).2)
    change ((pass ks first ys buf).1.map restore ++ xs.filter terminal).Perm xs ∧ _
    refine ⟨((hperm.trans hp).map restore |>.append_right _).trans (partition_rows xs), ?_⟩
    change ((pass ks first ys buf).1.map restore ++ xs.filter terminal).Pairwise _
    rw [List.pairwise_append, List.pairwise_map, pass_spec, List.pairwise_flatMap]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i _
      apply List.Pairwise.imp_of_mem _ (hord.filter _)
      intro x y hx hy h
      have ex := beq_iff_eq.mp (List.mem_filter.mp hx).2
      have ey := beq_iff_eq.mp (List.mem_filter.mp hy).2
      simpa [word,restore,ex,ey] using List.cons_le_cons i.val h
    · apply hk.imp
      intro i j hij x hx y hy
      have ex := beq_iff_eq.mp (List.mem_filter.mp hx).2
      have ey := beq_iff_eq.mp (List.mem_filter.mp hy).2
      exact le_of_lt (List.Lex.rel (by simpa [restore,ex,ey] using hij : (first x).val <
        (first y).val))
    · apply List.pairwise_of_forall_mem_list
      intro x hx y hy
      have ex := List.mem_filter.mp hx |>.2
      have ey := List.mem_filter.mp hy |>.2
      simp only [terminal,List.isEmpty_iff] at ex ey
      simp [word,ex,ey]
    · intro x hx y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      have ey := List.mem_filter.mp hy |>.2
      simp only [terminal,List.isEmpty_iff] at ey
      change _ ≤ y.suffix.map Fin.val ++ [A + 1]
      rw [ey]
      exact le_of_lt (List.Lex.rel (first z).isLt)

private theorem covered_of_lookup {A : ℕ} (cols : List (List (Fin (A + 1)))) (ds : List (Fin (A +
    1)))
    (h : ∀ (i : ℕ) d, ds[i]? = some d → ∃ c, cols[i]? = some c ∧ d ∈ c) : Covered cols ds := by
  induction ds generalizing cols with
  | nil => cases cols <;> trivial
  | cons d ds ih =>
    obtain ⟨c,hc,hd⟩ := h 0 d rfl
    cases cols with
    | nil => cases hc
    | cons k ks =>
      obtain rfl := Option.some.inj hc
      exact ⟨hd,ih ks (fun i a hi => h (i+1) a hi)⟩

private def occurrences {A : ℕ} (xs : List (Row A α)) :=
  xs.flatMap (fun r => r.suffix.zipIdx)

private def position (n : ℕ) {β : Type*} (p : β × ℕ) : Fin (n+1) := ⟨min p.2 n,by omega⟩

private def columns {A : ℕ} (xs : List (Row A α)) :=
  let es := occurrences xs
  let ordered := dense Prod.fst es
  let table := scatter (position es.length) ordered (Vector.replicate _ [])
  table.toList.map fun col => uniqueDigits (col.map Prod.fst)

private theorem columns_spec {A : ℕ} (xs : List (Row A α)) :
    (∀ c ∈ columns xs, c.Pairwise (· < ·)) ∧ ∀ r ∈ xs, Covered (columns xs) r.suffix := by
  let es : List (Fin (A + 1) × ℕ) := occurrences xs
  let ys := dense Prod.fst es
  let b := scatter (position es.length) ys (Vector.replicate _ [])
  have cell (i : Fin (es.length + 1)) :
      b[i.val]'i.isLt = ys.filter (fun x => position es.length x == i) := by simp [b,scatter_get]
  have ord (i : Fin (es.length + 1)) : ((b[i.val]'i.isLt).map Prod.fst).Pairwise (fun u v :
      Fin (A + 1) => u ≤ v) := by
    apply List.pairwise_map.mpr
    rw [cell]
    exact (dense_sorted Prod.fst es).filter _
  have lookup (i : Fin (es.length+1)) :
      (columns xs)[i.val]? = some (uniqueDigits ((b[i.val]'i.isLt).map Prod.fst)) := by
    change (b.toList.map _)[i.val]? = _
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  constructor
  · intro c hc
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
    have hj' : j < es.length+1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simpa [columns,es] using this
    rw [lookup ⟨j,hj'⟩] at hj
    exact Option.some.inj hj ▸ (unique_spec _ (ord ⟨j,hj'⟩)).1
  · intro r hr
    apply covered_of_lookup
    intro j d hj
    have elt : (d,j) ∈ es := List.mem_flatMap.mpr ⟨r,hr,List.mk_mem_zipIdx_iff_getElem?.mpr hj⟩
    have bound : j < es.length+1 := by
      have hlen : r.suffix.zipIdx.length ≤ es.length :=
        List.Sublist.length_le (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun s :
          Row A α => s.suffix.zipIdx) hr))
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_zipIdx] at hlen
      omega
    let i : Fin (es.length+1) := ⟨j,bound⟩
    refine ⟨_,lookup i, (unique_spec _ (ord i)).2 d |>.mpr ?_⟩
    apply List.mem_map.mpr
    refine ⟨(d,j),?_,rfl⟩
    rw [cell]
    apply List.mem_filter.mpr
    refine ⟨(dense_perm Prod.fst es).mem_iff.mpr elt,beq_iff_eq.mpr (Fin.ext ?_)⟩
    change min j es.length = j
    omega

/-- Sort integer tuples in reverse-prefix lexicographic order, with a satellite
record on each row. The two preprocessing distributions order digits and then
collect them by position. Their work schedule charges ten operations per alphabet
slot (with a sentinel), eighteen per digit occurrence, and four per input row.
The variable-length pass adds charges for the rows and buckets it visits. -/
@[no_expose] def sortTuplesWithSteps {A : ℕ} (xs : List (List (Fin (A + 1)) × α)) :
    List (List (Fin (A + 1)) × α) × ℕ :=
  let rows := xs.map (fun x => (⟨x.1,[],x.2⟩ : Row A α))
  let (sorted,_,steps) := sweep (columns rows) rows
  let digits := (occurrences rows).length
  (sorted.map (fun r => (r.suffix,r.val)), 10*(A+2) + 18*digits + 4*xs.length + steps)

/-- Radix sorting of variable-length tuples. -/
def sortTuples {A : ℕ} (xs : List (List (Fin (A + 1)) × α)) := (sortTuplesWithSteps xs).1

/-- Correctness of tuple sorting. -/
theorem sortTuples_spec {A : ℕ} (xs : List (List (Fin (A + 1)) × α)) :
    (sortTuples xs).Perm xs ∧ (sortTuples xs).Pairwise (fun x y =>
      x.1.map Fin.val ++ [A + 1] ≤ y.1.map Fin.val ++ [A + 1]) := by
  let rows := xs.map (fun x => (⟨x.1,[],x.2⟩ : Row A α))
  obtain ⟨hp,ho⟩ := sweep_spec (columns rows) rows (columns_spec rows).1 (columns_spec rows).2
  constructor
  · simpa [sortTuples,sortTuplesWithSteps,rows,Function.comp_def] using hp.map (fun r : Row A α =>
    (r.suffix,r.val))
  · exact List.pairwise_map.mpr ho


private def mass {A : ℕ} (xs : List (Row A α)) := (xs.map (fun r => r.suffix.length)).sum

private theorem mass_peel {A : ℕ} (xs : List (Row A α)) :
    mass (xs.filterMap peel) + (xs.filterMap peel).length = mass xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rcases r with ⟨s,p,x⟩
    cases s <;> simp [mass,peel,List.filterMap_cons] at * <;> omega

private theorem unique_length (ds : List (Fin N)) : (uniqueDigits ds).length ≤ ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [uniqueDigits]; split <;> simp <;> omega

private theorem columns_size {A : ℕ} (xs : List (Row A α)) :
    (columns xs).length = mass xs + 1 ∧ ((columns xs).map List.length).sum ≤ mass xs := by
  let es := occurrences xs
  let ys := dense Prod.fst es
  let b := scatter (position es.length) ys (Vector.replicate _ [])
  have he : es.length = mass xs := by
    simp [es,occurrences,List.flatMap,List.length_flatten,mass,Function.comp_def]
  have hf : b.toList.flatten.Perm ys := dense_perm (position es.length) ys
  have hb := hf.length_eq.trans (dense_perm Prod.fst es).length_eq
  rw [List.length_flatten] at hb
  replace hb := hb.trans he
  constructor
  · simpa [columns] using he
  · change ((b.toList.map _).map List.length).sum ≤ _
    rw [← hb,List.map_map]
    induction b.toList with
    | nil => rfl
    | cons c cs ih =>
      exact Nat.add_le_add (by simpa using unique_length (c.map Prod.fst)) ih

/-- Work charged to an LSD pass includes testing and peeling each active row,
clearing occupied buckets, stable insertion, collection, restoring the digit,
and appending finished rows. -/
private def sweepSteps {A : ℕ} (cs : List (List (Fin (A + 1)))) (xs : List (Row A α)) :=
  (sweep cs xs).2.2

private theorem sweep_bound {A : ℕ} (cs : List (List (Fin (A + 1)))) (xs : List (Row A α)) :
    sweepSteps cs xs ≤ A+2 + cs.length + 3 * (cs.map List.length).sum +
      12 * (mass xs + xs.length) := by
  induction cs generalizing xs with
  | nil => simp [sweepSteps,sweep]
  | cons ks cs ih =>
    have := mass_peel xs
    have := ih (xs.filterMap peel)
    have ha := List.length_filterMap_le (f := peel) (l := xs)
    change 1 + 3*ks.length + 3*xs.length + 9*(xs.filterMap peel).length +
      sweepSteps cs (xs.filterMap peel) ≤ _
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Word-RAM pass counter. Preprocessing visits key occurrences to enumerate
columns, distribute on digit and position, and compact the sorted digit lists. -/
def tupleSteps {A : ℕ} (xs : List (List (Fin (A + 1)) × α)) := (sortTuplesWithSteps xs).2

/-- Work bound for tuple sorting. -/
theorem tupleSteps_bound {A : ℕ} (xs : List (List (Fin (A + 1)) × α)) :
    tupleSteps xs ≤ 11 * (A+2) + 34 * (xs.map (fun p => p.1.length)).sum + 16 * xs.length + 1 := by
  let rows := xs.map (fun x => (⟨x.1,[],x.2⟩ : Row A α))
  have hc := columns_size rows
  have hs := sweep_bound (columns rows) rows
  have hm : mass rows = (xs.map (fun p => p.1.length)).sum := by simp [rows,mass,Function.comp_def]
  have ho : (occurrences rows).length = mass rows := by
    simp [occurrences,List.flatMap,List.length_flatten,mass,Function.comp_def]
  have hl : rows.length = xs.length := List.length_map _
  change 10 * (A+2) + 18 * (occurrences rows).length + 4 * xs.length +
    sweepSteps (columns rows) rows ≤ _
  omega

end Radix

end FormalChem.Structure.TreeIsomorphism
