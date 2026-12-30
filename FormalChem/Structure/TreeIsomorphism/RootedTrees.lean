module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Fin

/-! # Canonical bracket words for rooted labelled trees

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

/-- Finite rooted trees with labels from a fixed alphabet. -/
inductive RTree (k : ℕ) where
  | node (label : Fin k) (arity : ℕ) (child : Fin arity → RTree k)

/-- Number of vertices in a rooted tree. -/
def size : RTree k → ℕ
  | .node _ _ c => (∑ i, size (c i)) + 1

/-- A rooted match preserves labels and bijectively matches the child occurrences. -/
def RootedIso : RTree k → RTree k → Prop
  | .node a m c, .node b n d =>
    a = b ∧ ∃ e : Fin m ≃ Fin n, ∀ i, RootedIso (c i) (d (e i))
termination_by structural t _ => t

/-- Order the words of the children lexicographically. -/
def sortedWords {m : ℕ} (f : Fin m → List ℕ) : List (List ℕ) :=
  List.ofFn (f ∘ Tuple.sort f)

/-- Write the label between the opening token and the sorted sequence of child words. -/
def canonString : RTree k → List ℕ
  | .node a _ c => 0 :: (a.val + 2) :: (sortedWords (fun i => canonString (c i))).flatten ++ [1]

/-- Find the suffix after the matching closing token, given the number of additional
open brackets nested inside the current pair. -/
def afterClose : List ℕ → ℕ → Option (List ℕ)
  | [], _ => none
  | 0 :: xs, n => afterClose xs (n + 1)
  | 1 :: xs, 0 => some xs
  | 1 :: xs, n + 1 => afterClose xs n
  | (_ + 2) :: xs, n => afterClose xs n

private theorem skip_forest (ws : List (List ℕ))
    (h : ∀ w ∈ ws, ∀ xs n, afterClose (w ++ xs) n = afterClose xs n) (xs : List ℕ) (n : ℕ) :
    afterClose (ws.flatten ++ xs) n = afterClose xs n := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatten_cons, List.append_assoc, h w (by simp)]
    exact ih (fun z hz => h z (by simp [hz]))

private theorem skip_tree (t : RTree k) (xs : List ℕ) (n : ℕ) :
    afterClose (canonString t ++ xs) n = afterClose xs n := by
  induction t generalizing xs n with
  | node a m c ih =>
    simp only [canonString, List.cons_append, List.append_assoc,
      afterClose]
    rw [skip_forest]
    · rfl
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact ih _

/-- Parsing recovers the canonical tree encoding. -/
theorem parse_canonString (t : RTree k) (xs : List ℕ) :
    afterClose ((canonString t ++ xs).tail) 0 = some xs := by
  cases t with
  | node a m c =>
    simp only [canonString, List.cons_append, List.tail_cons, List.append_assoc,
      afterClose]
    rw [skip_forest]
    · rfl
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact skip_tree _

/-- Canonical words form a prefix-free family. -/
theorem canonString_prefix_free (s t : RTree k) (xs ys : List ℕ)
    (h : canonString s ++ xs = canonString t ++ ys) : canonString s = canonString t ∧ xs = ys := by
  have e := congrArg (fun w : List ℕ => afterClose w.tail 0) h
  change afterClose _ _ = afterClose _ _ at e
  rw [parse_canonString, parse_canonString] at e
  obtain rfl := Option.some.inj e
  exact ⟨List.append_cancel_right h, rfl⟩

private theorem forest_inj (ws zs : List (List ℕ))
    (hw : ∀ w ∈ ws, ∃ t : RTree k, w = canonString t)
    (hz : ∀ z ∈ zs, ∃ t : RTree k, z = canonString t)
    (he : ws.flatten = zs.flatten) : ws = zs := by
  induction ws generalizing zs with
  | nil =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      obtain ⟨⟨a,m,c⟩, rfl⟩ := hz z (by simp)
      simp [canonString] at he
  | cons w ws ih =>
    obtain ⟨t, rfl⟩ := hw w (by simp)
    cases zs with
    | nil => cases t; simp [canonString] at he
    | cons z zs =>
      obtain ⟨s, rfl⟩ := hz z (by simp)
      obtain ⟨h₁,h₂⟩ := canonString_prefix_free _ _ _ _ he
      rw [h₁, ih zs (fun w h => hw w (by simp [h])) (fun z h => hz z (by simp [h])) h₂]

private theorem sortedWords_eq_iff {m n : ℕ} (f : Fin m → List ℕ) (g : Fin n → List ℕ) :
    sortedWords f = sortedWords g ↔ ∃ e : Fin m ≃ Fin n, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    have hn : m = n := by simpa [sortedWords] using congrArg List.length h
    subst n
    have hs := List.ofFn_injective h
    refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), fun i => ?_⟩
    simpa [Function.comp] using congrFun hs ((Tuple.sort f).symm i)
  · rintro ⟨e, he⟩
    obtain rfl : m = n := by simpa using Fintype.card_congr e
    change List.ofFn _ = List.ofFn _
    have h : f = g ∘ e := funext he
    rw [h, Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- Recursively matching child occurrences is equivalent to equality of the bracket words. -/
theorem rootedIso_iff_canonString (s t : RTree k) :
    RootedIso s t ↔ canonString s = canonString t := by
  induction s generalizing t with
  | node a m c ih =>
    cases t with
    | node b n d =>
      let f := fun i => canonString (c i)
      let g := fun j => canonString (d j)
      have valid {p : ℕ} (c' : Fin p → RTree k) :
          ∀ w ∈ sortedWords (fun i => canonString (c' i)), ∃ t : RTree k, w = canonString t := by
        intro w hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
        exact ⟨_, rfl⟩
      change (a = b ∧ ∃ e : Fin m ≃ Fin n, ∀ i, RootedIso (c i) (d (e i))) ↔
        0 :: (a.val + 2) :: (sortedWords f).flatten ++ [1] =
        0 :: (b.val + 2) :: (sortedWords g).flatten ++ [1]
      simp only [List.cons.injEq, true_and, Nat.add_right_cancel_iff, Fin.val_inj,
        List.append_cancel_right_eq]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨e, he⟩
        exact congrArg List.flatten ((sortedWords_eq_iff f g).2 ⟨e, fun i => (ih i _).1 (he i)⟩)
      · intro h
        obtain ⟨e, he⟩ := (sortedWords_eq_iff f g).1 (forest_inj _ _ (valid c) (valid d) h)
        exact ⟨e, fun i => (ih i _).2 (he i)⟩

/-- Length of a canonical word. -/
theorem canonString_length (t : RTree k) : (canonString t).length = 3 * size t := by
  induction t with
  | node a n c ih =>
    let f := fun i => canonString (c i)
    have p := (Tuple.sort f).ofFn_comp_perm f
    have hs := (p.map List.length).sum_eq
    simp only [canonString, List.length_cons, List.length_append, List.length_nil,
      List.length_flatten, sortedWords, size]
    rw [hs, List.map_ofFn, Fin.sum_ofFn]
    simp only [Function.comp_apply, f, ih]
    rw [← Finset.mul_sum]
    omega

end FormalChem.Structure.TreeIsomorphism
