module


public import Chemlib.Structure.PolyaEnumeration
public import Mathlib.GroupTheory.Perm.Cycle.Factors

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Tactic.LinearCombination

/-!
# Counting alkane constitutional isomers by cycle index

A hydrogen occupies an empty branch of size zero. A planted carbon has three
unordered branch sites and a distinguished vertex has four. At a distinguished
edge both halves are nonempty. Sizes count carbon atoms.

G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und
chemische Verbindungen*, Acta Mathematica 68 (1937), 145–254.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.AlkaneIsomers

open Equiv MulAction Chemlib.Structure.PolyaEnumeration
open scoped BigOperators Polynomial

private def block {k : ℕ} (p : Perm (Fin k)) (x : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (p.SameCycle x)

private def profile {k : ℕ} (p : Perm (Fin k)) : Multiset ℕ :=
  (Finset.univ.image (block p)).val.map Finset.card

private theorem monomial_profile {R : Type*} [CommMonoid R] {k : ℕ}
    (p : Perm (Fin k)) (s : ℕ → R) :
    cycleMonomial p s = ((profile p).map s).prod := by
  classical
  let B := Finset.univ.image (block p)
  let b (i : Fin k) : B := ⟨block p i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have surj : Function.Surjective b := by
    rintro ⟨t, ht⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
    exact ⟨i, Subtype.ext hi⟩
  have same (i j : Fin k) : p.SameCycle i j ↔ b i = b j := by
    change _ ↔ (⟨_, _⟩ : B) = ⟨_, _⟩
    rw [Subtype.ext_iff]
    change _ ↔ block p i = block p j
    constructor
    · intro h
      ext t
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h.symm.trans, h.trans⟩
    · intro h
      have hj : j ∈ block p j := by simp [block, Perm.SameCycle.refl]
      rw [← h] at hj
      simpa [block] using hj
  rw [cycleMonomial_of_partition p b surj same]
  have size (t : B) : @Fintype.card {x // b x = t}
      (@Subtype.fintype _ _ (fun x => Classical.propDecidable (b x = t)) _) = t.val.card := by
    obtain ⟨j, rfl⟩ := surj t
    rw [← Fintype.card_coe]
    let e : {x // b x = b j} ≃ ↥(block p j) := Equiv.subtypeEquivRight fun i => by
      simpa [block] using (same i j).symm.trans (show p.SameCycle i j ↔ p.SameCycle j i from
        ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩)
    exact @Fintype.card_congr _ _ (@Subtype.fintype _ _
      (fun x => Classical.propDecidable (b x = b j)) _) _ e
  calc
    _ = ∏ t : B, s t.val.card := by
      apply Finset.prod_congr rfl
      intro t _
      apply congrArg s
      exact size t
    _ = _ := by
      rw [Finset.prod_coe_sort B (fun t => s (Finset.card t))]
      simp only [B, profile, Finset.prod, Multiset.map_map, Function.comp_def]

private def profiles (k : ℕ) : Multiset (Multiset ℕ) :=
  (@Finset.univ (Perm (Fin k)) fintypePerm).val.map profile

private def mono {R : Type*} [CommMonoid R] (s : ℕ → R) (m : Multiset ℕ) : R :=
  (m.map s).prod

private theorem profile_sum {R : Type*} [CommSemiring R] (k : ℕ) (s : ℕ → R) :
    (∑ p : Perm (Fin k), cycleMonomial p s) = ((profiles k).map (mono s)).sum := by
  simp_rw [monomial_profile]
  unfold profiles
  rw [show (fintypePerm : Fintype (Perm (Fin k))) = (inferInstance : Fintype (Perm (Fin k)))
    from Subsingleton.elim _ _]
  simp only [Finset.sum, Multiset.map_map, Function.comp_def, mono]

private theorem profiles_two : profiles 2 = {({1, 1} : Multiset ℕ), {2}} := by decide
private theorem profiles_three : profiles 3 = {({1, 1, 1} : Multiset ℕ)} +
    Multiset.replicate 3 {1, 2} + Multiset.replicate 2 {3} := by decide
private theorem profiles_four : profiles 4 = {({1, 1, 1, 1} : Multiset ℕ)} +
    Multiset.replicate 6 {1, 1, 2} + Multiset.replicate 3 {2, 2} +
    Multiset.replicate 8 {1, 3} + Multiset.replicate 6 {4} := by decide

variable {R : Type*} [CommSemiring R]

/-- The unnormalized cycle index of two interchangeable edge halves. -/
theorem cycle_sum_two (s : ℕ → R) :
    (∑ p : Perm (Fin 2), cycleMonomial p s) = s 1 ^ 2 + s 2 := by
  rw [profile_sum, profiles_two]
  simp [mono, sq]

/-- The unnormalized cycle index at a planted carbon. -/
theorem cycle_sum_three (s : ℕ → R) :
    (∑ p : Perm (Fin 3), cycleMonomial p s) =
      s 1 ^ 3 + 3 * (s 1 * s 2) + 2 * s 3 := by
  rw [profile_sum, profiles_three]
  simp [mono]
  ring

/-- The unnormalized cycle index at a distinguished carbon vertex. -/
theorem cycle_sum_four (s : ℕ → R) :
    (∑ p : Perm (Fin 4), cycleMonomial p s) = s 1 ^ 4 + 6 * (s 1 ^ 2 * s 2) +
      3 * s 2 ^ 2 + 8 * (s 1 * s 3) + 6 * s 4 := by
  rw [profile_sum, profiles_four]
  simp [mono]
  ring

attribute [local instance] colourAction

/-- Unordered tuples of branches, modulo the full symmetric group on the sites. -/
abbrev BranchOrbit (k : ℕ) (C : Type*) :=
  Quotient (orbitRel (Perm (Fin k)) (Fin k → C))

/-- Total carbon number is independent of the order of the branches. -/
def branchSize {k : ℕ} {C : Type*} (d : C → ℕ) : BranchOrbit k C → ℕ :=
  Quotient.lift (fun f => ∑ i, d (f i)) (by
    rintro _ f ⟨g, rfl⟩
    exact Equiv.sum_comp g.symm (fun i => d (f i)))

/-- The homogeneous component of the unordered branch species. -/
abbrev Branches (k : ℕ) {C : Type*} (d : C → ℕ) (n : ℕ) :=
  {o : BranchOrbit k C // branchSize d o = n}

/-- Integral, graded Burnside formula. The coefficient is the group order
times the cardinality of the actual size fibre of the colouring quotient. -/
theorem graded_burnside {C : Type*} [Fintype C] (k n : ℕ) (d : C → ℕ) :
    (∑ p : Perm (Fin k), cycleMonomial p
      (fun j => ∑ c : C, (Polynomial.X : ℕ[X]) ^ (d c * j))).coeff n =
      k.factorial * Nat.card (Branches k d n) := by
  classical
  let G := Perm (Fin k)
  let w (c : C) := (Polynomial.X : ℕ[X]) ^ d c
  let W (o : BranchOrbit k C) := (Polynomial.X : ℕ[X]) ^ branchSize d o
  have weight (f : Fin k → C) : colouringWeight w f = W (Quotient.mk _ f) := by
    simp [colouringWeight, W, w, branchSize, Finset.prod_pow_eq_pow_sum]
  have inventory : (∑ p : G, cycleMonomial p (fun j => ∑ c, w c ^ j)) =
      (Fintype.card G : ℕ[X]) * ∑ o, W o := calc
    _ = ∑ p : G, ∑ f : fixedBy (Fin k → C) p, colouringWeight w f.val := by
      apply Finset.sum_congr rfl
      intro p _
      convert! (fixedColouring_sum (X := Fin k) p w).symm using 1
      congr 2
      exact Subsingleton.elim _ _
    _ = _ := by simp_rw [weight]; exact weighted_burnside W
  simp only [w, ← pow_mul] at inventory
  rw [inventory, show Fintype.card G = k.factorial by simp [G, Fintype.card_perm],
    ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [W, Polynomial.coeff_X_pow, Finset.card_filter, Nat.cast_id, eq_comm (a := n)]

/-- The finite branch inventory evaluated at x^j. The index is the size and
its multiplicity is the number of possible branch shapes of that size. -/
noncomputable def inventory {m : ℕ} (a : Fin m → ℕ) (j : ℕ) : ℕ[X] :=
  ∑ i, Polynomial.monomial (i.val * j) (a i)

private theorem inventory_colours {m : ℕ} (a : Fin m → ℕ) (j : ℕ) :
    (∑ c : (Σ i, Fin (a i)), (Polynomial.X : ℕ[X]) ^ (c.1.val * j)) = inventory a j := by
  simp only [inventory, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Nat.cast_id (a i), Polynomial.C_eq_natCast,
    Nat.cast_id]

/-- The three fixed-colouring terms before division by the order of S₃. -/
noncomputable def plantedNumerator {m : ℕ} (a : Fin m → ℕ) : ℕ[X] :=
  let s := inventory a
  s 1 ^ 3 + 3 * (s 1 * s 2) + 2 * s 3

private theorem planted_orbits {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    (plantedNumerator a).coeff n = 6 * Nat.card
      (Branches 3 (fun c : (Σ i, Fin (a i)) => c.1.val) n) := by
  have h := graded_burnside 3 n (fun c : (Σ i, Fin (a i)) => c.1.val)
  simp_rw [inventory_colours] at h
  rw [cycle_sum_three] at h
  exact h

/-- Coefficient of a product A(x^j₁)⋯A(x^jᵣ). Removing the first cycle
uses exactly i*j carbon atoms if its common branch has size i. -/
def cycleCoeff {m : ℕ} (a : Fin m → ℕ) : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | j :: js, n => ∑ i, if i.val * j ≤ n then
      a i * cycleCoeff a js (n - i.val * j) else 0

private theorem coeff_monomial_product (r e n : ℕ) (p : ℕ[X]) :
    ((Polynomial.monomial e r) * p).coeff n =
      if e ≤ n then r * p.coeff (n-e) else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  split <;> simp_all

/-- Cycle coefficient as a power series coefficient. -/
theorem cycleCoeff_eq_coeff {m : ℕ} (a : Fin m → ℕ) (js : List ℕ) (n : ℕ) :
    cycleCoeff a js n = ((js.map (inventory a)).prod).coeff n := by
  induction js generalizing n with
  | nil => simp [cycleCoeff, Polynomial.coeff_one]
  | cons j js ih =>
    simp only [cycleCoeff, List.map_cons, List.prod_cons, inventory, Finset.sum_mul,
      Polynomial.finsetSum_coeff, coeff_monomial_product]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all

/-- Cycle sum on three branches before division by the symmetry order. -/
def three {m : ℕ} (a : Fin m → ℕ) (n : ℕ) : ℕ :=
  cycleCoeff a [1,1,1] n + 3 * cycleCoeff a [1,2] n + 2 * cycleCoeff a [3] n

private theorem three_eq {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    three a n = (plantedNumerator a).coeff n := by
  simp only [three, cycleCoeff_eq_coeff, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, plantedNumerator, Polynomial.coeff_add]
  simp only [show (3 : ℕ[X]) = Polynomial.C 3 by norm_num,
    show (2 : ℕ[X]) = Polynomial.C 2 by norm_num, Polynomial.coeff_C_mul]
  rw [pow_succ, sq, mul_assoc]

/-- Dynamic programming by carbon number. Extending the prefix only reads
indices in Fin (n+1), strictly smaller than the new index n+1. -/
def radicalTable : (n : ℕ) → Fin (n+1) → ℕ
  | 0 => fun _ => 1
  | n+1 => Fin.snoc (radicalTable n) (three (radicalTable n) n / 6)

/-- Number of rooted alkyl radicals, including the empty branch at zero. -/
def radical (n : ℕ) : ℕ := radicalTable n (Fin.last n)

private theorem table_correct (n : ℕ) (i : Fin (n + 1)) :
    radicalTable n i = radical i.val := by
  induction n with
  | zero => fin_cases i; rfl
  | succ n ih =>
    refine Fin.lastCases ?_ (fun t => ?_) i
    · rfl
    · simp only [radicalTable, Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih t

/-- The unique size-zero branch represents hydrogen. -/
theorem radical_zero : radical 0 = 1 := by simp [radical, radicalTable]

/-- The coefficient form of 6(A-1) = x(A³ + 3 A A(x²) + 2 A(x³)). -/
theorem radical_recurrence (n : ℕ) :
    6 * radical (n+1) = (plantedNumerator (fun i : Fin (n+1) => radical i.val)).coeff n := by
  have ht : (fun i : Fin (n+1) => radical i.val) = radicalTable n :=
    funext fun i => (table_correct n i).symm
  rw [ht]
  simp only [radical, radicalTable, Fin.snoc_last]
  rw [three_eq, planted_orbits]
  omega

/-- The denominator divides the fixed-colouring numerator at every size. -/
theorem radical_divisibility (n : ℕ) :
    6 ∣ (plantedNumerator (fun i : Fin (n+1) => radical i.val)).coeff n :=
  ⟨radical (n+1), (radical_recurrence n).symm⟩

/-- Initial counts of alkyl radicals. -/
theorem radical_initial : (List.range 8).map radical = [1,1,1,2,4,8,17,39] := by
  decide

/-- Graded unlabelled planted trees. Size zero is the hydrogen placeholder.
A positive-size object is an orbit of triples of already constructed trees;
the branch sizes must add up to one less than the new size. -/
def Planted : ℕ → Type
  | 0 => Unit
  | n+1 => Branches 3 (fun c : (Σ i : Fin (n+1), Planted i.val) => c.1.val) n
termination_by n => n

/-- Deleting or adjoining the planted carbon gives the rooted-tree species
bijection, with permutations of the three branches already quotiented out. -/
def rootDecomposition (n : ℕ) : Planted (n+1) ≃
    Branches 3 (fun c : (Σ i : Fin (n+1), Planted i.val) => c.1.val) n :=
  Equiv.cast (Planted.eq_2 n)

/-- Only finitely many planted trees have a given size. -/
instance plantedFinite (n : ℕ) : Finite (Planted n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [Planted]; infer_instance
    | succ n =>
      let (i : Fin (n+1)) : Finite (Planted i.val) := ih i.val i.isLt
      exact Finite.of_equiv _ (rootDecomposition n).symm

private theorem inventory_species {m : ℕ} (T : Fin m → Type*) [∀ i, Fintype (T i)] (j : ℕ) :
    (∑ c : (Σ i, T i), (Polynomial.X : ℕ[X]) ^ (c.1.val * j)) =
      inventory (fun i => Nat.card (T i)) j := by
  simp only [inventory, Nat.card_eq_fintype_card, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact (Polynomial.C_eq_natCast (R := ℕ) (Fintype.card (T i)) ▸
    Polynomial.C_mul_X_pow_eq_monomial (R := ℕ) (a := (Fintype.card (T i) : ℕ)))

/-- The recurrence counts the recursively constructed species at every size. -/
theorem card_planted (n : ℕ) : Nat.card (Planted n) = radical n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [Planted, radical_zero]; simp
    | succ n =>
      classical
      let T (i : Fin (n+1)) := Planted i.val
      let (i : Fin (n+1)) : Fintype (T i) := Fintype.ofFinite _
      have h := graded_burnside 3 n (fun c : (Σ i, T i) => c.1.val)
      simp_rw [inventory_species T] at h
      rw [cycle_sum_three] at h
      change (plantedNumerator (fun i => Nat.card (T i))).coeff n = 6 * _ at h
      have hc (i : Fin (n+1)) : Nat.card (T i) = radical i.val := ih _ i.isLt
      simp_rw [hc] at h
      rw [← radical_recurrence] at h
      rw [Nat.card_congr (rootDecomposition n)]
      exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) h).symm

/-- Cycle sum on four branches before division by the symmetry order. -/
def four {m : ℕ} (a : Fin m → ℕ) (n : ℕ) : ℕ :=
  cycleCoeff a [1,1,1,1] n + 6 * cycleCoeff a [1,1,2] n +
    3 * cycleCoeff a [2,2] n + 8 * cycleCoeff a [1,3] n + 6 * cycleCoeff a [4] n

/-- Cycle sum on two branches before division by the symmetry order. -/
def two {m : ℕ} (a : Fin m → ℕ) (n : ℕ) : ℕ :=
  cycleCoeff a [1,1] n + cycleCoeff a [2] n

/-- Vertex-rooted contribution, with the conventional constant term 1. -/
def vertexCount : ℕ → ℕ
  | 0 => 1
  | n+1 => four (radicalTable n) n / 24

/-- Branch inventory for an edge half. The empty branch is excluded. -/
def nonemptyTable (n : ℕ) (i : Fin (n + 1)) : ℕ :=
  if i.val = 0 then 0 else radicalTable n i

/-- Unordered pairs of nonempty planted halves, graded by total carbon number. -/
def edgeCount (n : ℕ) : ℕ := two (nonemptyTable n) n / 2

/-- An invertible edge joins two copies of one nonempty planted half. -/
def symmetricCount (n : ℕ) : ℕ := cycleCoeff (nonemptyTable n) [2] n

private theorem four_eq {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    four a n = ((inventory a 1)^4 + 6 * ((inventory a 1)^2 * inventory a 2) +
      3 * (inventory a 2)^2 + 8 * (inventory a 1 * inventory a 3) + 6 * inventory a 4).coeff n := by
  simp only [four, cycleCoeff_eq_coeff, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Polynomial.coeff_add, show (6 : ℕ[X]) = Polynomial.C 6 by norm_num,
    show (3 : ℕ[X]) = Polynomial.C 3 by norm_num, show (8 : ℕ[X]) = Polynomial.C 8 by norm_num,
    Polynomial.coeff_C_mul]
  simp [pow_succ, mul_assoc]

private theorem two_eq {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    two a n = ((inventory a 1)^2 + inventory a 2).coeff n := by
  simp [two, cycleCoeff_eq_coeff, sq]

private theorem four_orbits {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    four a n = 24 * Nat.card (Branches 4 (fun c : (Σ i, Fin (a i)) => c.1.val) n) := by
  have h := graded_burnside 4 n (fun c : (Σ i, Fin (a i)) => c.1.val)
  simp_rw [inventory_colours] at h
  rw [cycle_sum_four] at h
  exact (four_eq a n).trans h

private theorem two_orbits {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    two a n = 2 * Nat.card (Branches 2 (fun c : (Σ i, Fin (a i)) => c.1.val) n) := by
  have h := graded_burnside 2 n (fun c : (Σ i, Fin (a i)) => c.1.val)
  simp_rw [inventory_colours] at h
  rw [cycle_sum_two] at h
  exact (two_eq a n).trans h

/-- Coefficients of 24(P-1) = x(A⁴ + 6A²A(x²) + 3A(x²)² + 8AA(x³) + 6A(x⁴)). -/
theorem vertex_recurrence (n : ℕ) :
    let s := inventory (radicalTable n)
    24 * vertexCount (n+1) = (s 1 ^ 4 + 6 * (s 1 ^ 2 * s 2) + 3 * s 2 ^ 2 +
      8 * (s 1 * s 3) + 6 * s 4).coeff n := by
  dsimp only
  rw [← four_eq, vertexCount, four_orbits]
  omega

/-- Coefficients of 2Q = (A-1)² + A(x²)-1. -/
theorem edge_recurrence (n : ℕ) :
    let s := inventory (nonemptyTable n)
    2 * edgeCount n = (s 1 ^ 2 + s 2).coeff n := by
  dsimp only
  rw [← two_eq, edgeCount, two_orbits]
  omega

/-- Coefficients of S = A(x²)-1. -/
theorem symmetry_recurrence (n : ℕ) :
    symmetricCount n = (inventory (nonemptyTable n) 2).coeff n := by
  simp [symmetricCount, cycleCoeff_eq_coeff]

/-- Signed coefficients of the Pólya–Otter dissimilarity inventory. -/
def alkane (n : ℕ) : ℤ :=
  (vertexCount n : ℤ) - edgeCount n + symmetricCount n

private lemma alkane_initial_1 : alkane 1 = 1 := by decide
private lemma alkane_initial_2 : alkane 2 = 1 := by decide
private lemma alkane_initial_3 : alkane 3 = 1 := by decide
private lemma alkane_initial_4 : alkane 4 = 2 := by decide
private lemma alkane_initial_5 : alkane 5 = 3 := by decide
private lemma alkane_initial_6 : alkane 6 = 5 := by decide
private lemma alkane_initial_7 : alkane 7 = 9 := by decide
private lemma alkane_initial_8 : alkane 8 = 18 := by decide
private lemma alkane_initial_9 : alkane 9 = 35 := by decide
private lemma alkane_initial_10 : alkane 10 = 75 := by decide

/-- Initial alkane isomer counts. -/
lemma alkane_initial : ((List.range 10).map fun n => alkane (n+1)) =
    [1,1,1,2,3,5,9,18,35,75] := by
  change [alkane 1, alkane 2, alkane 3, alkane 4, alkane 5, alkane 6, alkane 7, alkane 8,
    alkane 9, alkane 10] = _
  simp only [alkane_initial_1, alkane_initial_2, alkane_initial_3, alkane_initial_4,
    alkane_initial_5, alkane_initial_6, alkane_initial_7, alkane_initial_8,
    alkane_initial_9, alkane_initial_10]


noncomputable section

open Polynomial

/-- The normalized S₂ cycle index evaluated on a branch polynomial. -/
def symmetricPair (a : ℚ[X]) : ℚ[X] :=
  (1/2 : ℚ) • (a^2 + Polynomial.expand ℚ 2 a)

/-- The normalized S₃ cycle index evaluated on a branch polynomial. -/
def symmetricTriple (a : ℚ[X]) : ℚ[X] :=
  (1/6 : ℚ) • (a^3 + 3 * (a * Polynomial.expand ℚ 2 a) + 2 * Polynomial.expand ℚ 3 a)

/-- The normalized S₄ cycle index evaluated on a branch polynomial. -/
def symmetricQuadruple (a : ℚ[X]) : ℚ[X] :=
  (1/24 : ℚ) • (a^4 + 6 * (a^2 * Polynomial.expand ℚ 2 a) +
    3 * (Polynomial.expand ℚ 2 a)^2 + 8 * (a * Polynomial.expand ℚ 3 a) +
      6 * Polynomial.expand ℚ 4 a)

/-- Planted trees of height at most h. Height zero contains just hydrogen. -/
def heightInventory : ℕ → ℚ[X]
  | 0 => 1
  | h+1 => 1 + X * symmetricTriple (heightInventory h)

/-- Free trees counted at their center. At a vertex center at least two of
the four branches attain the maximum height. At an edge center the two
nonempty halves have equal height. The base contains the conventional
constant and the single carbon, which has no nonempty branch. -/
def centerInventory : ℕ → ℚ[X]
  | 0 => 1 + X
  | h+1 =>
    let a := heightInventory h
    let d := heightInventory (h+1) - a
    centerInventory h +
      X * (symmetricPair a * symmetricPair d + a * symmetricTriple d + symmetricQuadruple d) +
        symmetricPair d

private theorem symmetricPair_add (a d : ℚ[X]) : symmetricPair (a+d) = symmetricPair a + a*d +
    symmetricPair d := by
  simp only [symmetricPair, map_add]
  algebra with ℚ

private theorem twice_symmetricPair (d : ℚ[X]) : 2 * symmetricPair d = d^2 +
    Polynomial.expand ℚ 2 d := by
  unfold symmetricPair
  algebra with ℚ

/-- Pólya–Otter dissimilarity: counting at the center, or marking a vertex,
subtracting an unordered edge, and restoring the interchangeable halves,
gives the same inventory at every height cutoff. -/
theorem center_dissimilarity (h : ℕ) :
    let a := heightInventory h
    centerInventory h = (1 + X * symmetricQuadruple a) - symmetricPair (a-1) +
      Polynomial.expand ℚ 2 (a-1) := by
  induction h with
  | zero =>
    norm_num [centerInventory, heightInventory, symmetricPair, symmetricQuadruple]
    algebra
  | succ h ih =>
    let a := heightInventory h
    let d := heightInventory (h+1) - a
    have step : heightInventory (h+1) = a + d := by simp [d]
    have root : X * symmetricTriple a = a + d - 1 := by
      rw [← step, heightInventory]; ring
    have splitFour : symmetricQuadruple (a+d) = symmetricQuadruple a + symmetricTriple a * d +
        symmetricPair a * symmetricPair d + a * symmetricTriple d + symmetricQuadruple d := by
      simp only [symmetricPair, symmetricTriple, symmetricQuadruple, map_add]
      algebra
    change centerInventory h + X * (symmetricPair a * symmetricPair d + a * symmetricTriple d +
      symmetricQuadruple d) + symmetricPair d = _
    change centerInventory h = 1 + X * symmetricQuadruple a - symmetricPair (a-1) +
      Polynomial.expand ℚ 2 (a-1) at ih
    rw [ih]
    rw [step, splitFour]
    rw [show a+d-1 = (a-1)+d by ring, symmetricPair_add, map_add]
    linear_combination -d * root + twice_symmetricPair d

/-! Stabilization connects the center inventory with the integer recurrence.
Products through degree n only depend on their factors through that degree. -/

private def Agree (n : ℕ) (p q : ℚ[X]) := ∀ i ≤ n, p.coeff i = q.coeff i

private theorem agree_refl (n : ℕ) (p : ℚ[X]) : Agree n p p := fun _ _ => rfl

private theorem agree_add {n : ℕ} {a b c d : ℚ[X]} (h : Agree n a b) (k : Agree n c d) :
    Agree n (a+c) (b+d) := by intro i hi; simp [h i hi, k i hi]

private theorem agree_mul {n : ℕ} {a b c d : ℚ[X]} (h : Agree n a b) (k : Agree n c d) :
    Agree n (a*c) (b*d) := by
  intro i hi
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ huv
  have uv := Finset.mem_antidiagonal.mp huv
  rw [h u (by omega), k v (by omega)]

private theorem agree_pow {n : ℕ} {a b : ℚ[X]} (h : Agree n a b) (k : ℕ) :
    Agree n (a^k) (b^k) := by
  induction k with
  | zero => simp [agree_refl]
  | succ k ih => simpa only [pow_succ] using agree_mul ih h

private theorem agree_scale {n : ℕ} {a b : ℚ[X]} (r : ℚ) (h : Agree n a b) :
    Agree n (r • a) (r • b) := by intro i hi; simp [h i hi]

private theorem agree_subst {n j : ℕ} {a b : ℚ[X]} (hj : 0 < j) (h : Agree n a b) :
    Agree n (Polynomial.expand ℚ j a) (Polynomial.expand ℚ j b) := by
  intro i hi
  simp only [coeff_expand hj, h _ ((Nat.div_le_self i j).trans hi)]

private theorem agree_indices {n : ℕ} {a b : ℚ[X]} (h : Agree n a b) :
    Agree n (symmetricPair a) (symmetricPair b) ∧
      Agree n (symmetricTriple a) (symmetricTriple b) ∧
      Agree n (symmetricQuadruple a) (symmetricQuadruple b) := by
  have e₂ := agree_subst (j := 2) (by decide) h
  have e₃ := agree_subst (j := 3) (by decide) h
  have e₄ := agree_subst (j := 4) (by decide) h
  have coeff (c : ℚ[X]) {p q : ℚ[X]} (e : Agree n p q) := agree_mul (agree_refl n c) e
  refine ⟨agree_scale _ (agree_add (agree_pow h 2) e₂), ?_, ?_⟩
  · exact agree_scale _ (agree_add (agree_add (agree_pow h 3) (coeff 3 (agree_mul h e₂)))
    (coeff 2 e₃))
  · exact agree_scale _ (agree_add (agree_add (agree_add (agree_add (agree_pow h 4)
      (coeff 6 (agree_mul (agree_pow h 2) e₂))) (coeff 3 (agree_pow e₂ 2)))
      (coeff 8 (agree_mul h e₃))) (coeff 6 e₄))

private def polynomialOf {m : ℕ} (a : Fin m → ℕ) : ℚ[X] :=
  (inventory a 1).map (Nat.castRingHom ℚ)

private theorem map_inventory {m : ℕ} (a : Fin m → ℕ) (j : ℕ) :
    (inventory a j).map (Nat.castRingHom ℚ) = Polynomial.expand ℚ j (polynomialOf a) := by
  simp [polynomialOf, inventory, Polynomial.map_sum]

private theorem inventory_coeff {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    (polynomialOf a).coeff i.val = a i := by
  simp [polynomialOf, inventory, Finsupp.single_apply, Fin.val_inj]

private theorem symmetricTriple_coeff {m : ℕ} (a : Fin m → ℕ) (i : ℕ) :
    (symmetricTriple (polynomialOf a)).coeff i = (three a i : ℚ) / 6 := by
  have h : ((plantedNumerator a).map (Nat.castRingHom ℚ)) =
      (polynomialOf a)^3 + 3 * (polynomialOf a * Polynomial.expand ℚ 2 (polynomialOf a)) +
        2 * Polynomial.expand ℚ 3 (polynomialOf a) := by
    simp [plantedNumerator, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_inventory]
  rw [symmetricTriple, ← h, AddMonoidAlgebra.coeff_smul_apply, coeff_map, three_eq]
  simp; ring

private theorem symmetricQuadruple_coeff {m : ℕ} (a : Fin m → ℕ) (i : ℕ) :
    (symmetricQuadruple (polynomialOf a)).coeff i = (four a i : ℚ) / 24 := by
  let s := inventory a
  let f := s 1 ^ 4 + 6 * (s 1 ^ 2 * s 2) + 3 * s 2 ^ 2 + 8 * (s 1 * s 3) + 6 * s 4
  have h : f.map (Nat.castRingHom ℚ) = (polynomialOf a)^4 +
      6 * ((polynomialOf a)^2 * Polynomial.expand ℚ 2 (polynomialOf a)) +
      3 * (Polynomial.expand ℚ 2 (polynomialOf a))^2 +
      8 * (polynomialOf a * Polynomial.expand ℚ 3 (polynomialOf a)) +
      6 * Polynomial.expand ℚ 4 (polynomialOf a) := by
    simp [f, s, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_inventory]
  rw [symmetricQuadruple, ← h, AddMonoidAlgebra.coeff_smul_apply, coeff_map, four_eq]
  change (1/24 : ℚ) * (f.coeff i : ℚ) = (f.coeff i : ℚ) / 24
  ring

private theorem symmetricPair_coeff {m : ℕ} (a : Fin m → ℕ) (i : ℕ) :
    (symmetricPair (polynomialOf a)).coeff i = (two a i : ℚ) / 2 := by
  have h : ((inventory a 1)^2 + inventory a 2).map (Nat.castRingHom ℚ) =
      (polynomialOf a)^2 + Polynomial.expand ℚ 2 (polynomialOf a) := by
    simp [Polynomial.map_add, Polynomial.map_pow, map_inventory]
  rw [symmetricPair, ← h, AddMonoidAlgebra.coeff_smul_apply, coeff_map, two_eq]
  simp; ring

private theorem symmetricTriple_radical (n : ℕ) :
    (symmetricTriple (polynomialOf (radicalTable n))).coeff n = radical (n+1) := by
  rw [symmetricTriple_coeff, three_eq, ← show (fun i : Fin (n+1) => radical i.val) =
    radicalTable n from
    funext fun i => (table_correct n i).symm, ← radical_recurrence, Nat.cast_mul]
  norm_num

/-- A planted tree with n carbons has height at most n: the coefficient
in the bounded-height construction has stabilized by that step. -/
theorem height_stabilizes (h n : ℕ) (hn : n ≤ h) :
    (heightInventory h).coeff n = radical n := by
  induction h generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [heightInventory, radical_zero]
  | succ h ih =>
    cases n with
    | zero => simp [heightInventory, radical_zero]
    | succ n =>
      have same : Agree n (heightInventory h) (polynomialOf (radicalTable n)) := by
        intro i hi
        rw [ih i (by omega)]
        simpa only [table_correct] using (inventory_coeff (radicalTable n) ⟨i, by omega⟩).symm
      simp only [heightInventory, coeff_add, coeff_one, Nat.succ_ne_zero, ite_false,
        zero_add, coeff_X_mul]
      rw [(agree_indices same).2.1 n le_rfl, symmetricTriple_radical]

private theorem agree_radical (h n : ℕ) (hn : n ≤ h) :
    Agree n (heightInventory h) (polynomialOf (radicalTable n)) := by
  intro i hi
  rw [height_stabilizes h i (by omega)]
  calc
    _ = ((radicalTable n ⟨i, by omega⟩ : ℕ) : ℚ) := by rw [table_correct]
    _ = _ := (inventory_coeff (radicalTable n) ⟨i, by omega⟩).symm

private theorem agree_nonempty (h n : ℕ) (hn : n ≤ h) :
    Agree n (heightInventory h - 1) (polynomialOf (nonemptyTable n)) := by
  intro i hi
  rw [coeff_sub, height_stabilizes h i (by omega), coeff_one]
  rw [show (polynomialOf (nonemptyTable n)).coeff i = nonemptyTable n ⟨i, by omega⟩ from
    inventory_coeff (nonemptyTable n) ⟨i, by omega⟩]
  by_cases hz : i = 0
  · subst i; simp [nonemptyTable, radical_zero]
  · simp [nonemptyTable, hz, table_correct]

private theorem vertex_height (h n : ℕ) (hn : n ≤ h) :
    (1 + X * symmetricQuadruple (heightInventory h) : ℚ[X]).coeff n = (vertexCount n : ℚ) := by
  cases n with
  | zero => simp [vertexCount]
  | succ n =>
    simp only [coeff_add, coeff_one, Nat.succ_ne_zero, ite_false, zero_add, coeff_X_mul]
    rw [(agree_indices (agree_radical h n (by omega))).2.2 n le_rfl, symmetricQuadruple_coeff,
      four_eq,
      ← vertex_recurrence, Nat.cast_mul]
    norm_num

private theorem edge_height (h n : ℕ) (hn : n ≤ h) :
    (symmetricPair (heightInventory h - 1)).coeff n = edgeCount n := by
  rw [(agree_indices (agree_nonempty h n hn)).1 n le_rfl, symmetricPair_coeff, two_eq,
    ← edge_recurrence, Nat.cast_mul]
  norm_num

private theorem symmetry_height (h n : ℕ) (hn : n ≤ h) :
    (Polynomial.expand ℚ 2 (heightInventory h - 1)).coeff n = symmetricCount n := by
  rw [agree_subst (j := 2) (by decide) (agree_nonempty h n hn) n le_rfl,
    ← map_inventory, coeff_map, symmetry_recurrence]
  rfl

/-- The coefficient of the independent center decomposition is the signed
vertex/edge/symmetry count. In particular cutoff n suffices for order n. -/
theorem alkane_eq_center_coeff (h n : ℕ) (hn : n ≤ h) :
    (alkane n : ℚ) = (centerInventory h).coeff n := by
  rw [center_dissimilarity, coeff_add, coeff_sub, vertex_height h n hn,
    edge_height h n hn, symmetry_height h n hn]
  simp [alkane]

private def positiveCoeffs : Subsemiring ℚ[X] where
  carrier := {p | ∀ i, 0 ≤ p.coeff i}
  one_mem' i := by simp [coeff_one]; split <;> norm_num
  zero_mem' _i := by simp
  add_mem' ha hb i := by simpa only [coeff_add] using add_nonneg (ha i) (hb i)
  mul_mem' ha hb i := by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j.1) (hb j.2)

private theorem positive_X : X ∈ positiveCoeffs := by
  intro i
  simp only [coeff_X]
  split <;> norm_num

private theorem positive_expand {p : ℚ[X]} (hp : p ∈ positiveCoeffs) {j : ℕ} (hj : 0 < j) :
    Polynomial.expand ℚ j p ∈ positiveCoeffs := by
  intro i
  rw [coeff_expand hj]
  split <;> first | exact hp _ | exact le_rfl

private theorem positive_scale {p : ℚ[X]} (hp : p ∈ positiveCoeffs) {r : ℚ} (hr : 0 ≤ r) :
    r • p ∈ positiveCoeffs :=
  fun i => mul_nonneg hr (hp i)

private theorem positive_indices {a : ℚ[X]} (ha : a ∈ positiveCoeffs) :
    symmetricPair a ∈ positiveCoeffs ∧ symmetricTriple a ∈ positiveCoeffs ∧
      symmetricQuadruple a ∈ positiveCoeffs := by
  have e₂ := positive_expand ha (j := 2) (by decide)
  have e₃ := positive_expand ha (j := 3) (by decide)
  have e₄ := positive_expand ha (j := 4) (by decide)
  have coeff (c : ℕ) {p : ℚ[X]} (hp : p ∈ positiveCoeffs) :=
    positiveCoeffs.mul_mem (natCast_mem positiveCoeffs c) hp
  have add {p q : ℚ[X]} (hp : p ∈ positiveCoeffs) (hq : q ∈ positiveCoeffs) :=
      positiveCoeffs.add_mem hp hq
  have mul {p q : ℚ[X]} (hp : p ∈ positiveCoeffs) (hq : q ∈ positiveCoeffs) :=
      positiveCoeffs.mul_mem hp hq
  refine ⟨positive_scale (add (positiveCoeffs.pow_mem ha 2) e₂) (by norm_num), ?_, ?_⟩
  · exact positive_scale (add (add (positiveCoeffs.pow_mem ha 3) (coeff 3 (mul ha e₂)))
      (coeff 2 e₃)) (by norm_num)
  · exact positive_scale (add (add (add (add (positiveCoeffs.pow_mem ha 4)
      (coeff 6 (mul (positiveCoeffs.pow_mem ha 2) e₂))) (coeff 3 (positiveCoeffs.pow_mem e₂ 2)))
      (coeff 8 (mul ha e₃))) (coeff 6 e₄)) (by norm_num)

private theorem positive_layers (h : ℕ) :
    heightInventory h ∈ positiveCoeffs ∧ heightInventory (h+1) - heightInventory h ∈
      positiveCoeffs := by
  induction h with
  | zero =>
    refine ⟨positiveCoeffs.one_mem, ?_⟩
    simpa only [heightInventory, add_sub_cancel_left] using
      positiveCoeffs.mul_mem positive_X (positive_indices positiveCoeffs.one_mem).2.1
  | succ h ih =>
    let a := heightInventory h
    let d := heightInventory (h+1) - a
    have step : heightInventory (h+1) = a+d := by simp [d]
    have splitThree : symmetricTriple (a+d) =
        symmetricTriple a + symmetricPair a*d + a*symmetricPair d + symmetricTriple d := by
      simp only [symmetricPair, symmetricTriple, map_add]
      algebra with ℚ
    refine ⟨step ▸ positiveCoeffs.add_mem ih.1 ih.2, ?_⟩
    have diff : heightInventory (h+2) - heightInventory (h+1) =
        X * (symmetricPair a*d + a*symmetricPair d + symmetricTriple d) := by
      change 1 + X * symmetricTriple (heightInventory (h+1)) - (1 + X * symmetricTriple a) = _
      rw [step, splitThree]
      ring
    rw [diff]
    exact positiveCoeffs.mul_mem positive_X (positiveCoeffs.add_mem (positiveCoeffs.add_mem
      (positiveCoeffs.mul_mem (positive_indices ih.1).1 ih.2)
      (positiveCoeffs.mul_mem ih.1 (positive_indices ih.2).1)) (positive_indices ih.2).2.1)

/-- Although dissimilarity uses subtraction, each free-tree coefficient is a
nonnegative integer, since its center inventory counts disjoint cases. -/
theorem alkane_nonneg (n : ℕ) : 0 ≤ alkane n := by
  have hc (h : ℕ) : centerInventory h ∈ positiveCoeffs := by
    induction h with
    | zero => exact positiveCoeffs.add_mem positiveCoeffs.one_mem positive_X
    | succ h ih =>
      obtain ⟨ha, hd⟩ := positive_layers h
      obtain ⟨p, t, q⟩ := positive_indices hd
      exact positiveCoeffs.add_mem (positiveCoeffs.add_mem ih (positiveCoeffs.mul_mem positive_X
        (positiveCoeffs.add_mem (positiveCoeffs.add_mem (positiveCoeffs.mul_mem
          (positive_indices ha).1 p) (positiveCoeffs.mul_mem ha t)) q))) p
  have hq : 0 ≤ (alkane n : ℚ) := alkane_eq_center_coeff n n le_rfl ▸ hc n n
  exact_mod_cast hq

end
end FormalChem.Structure.AlkaneIsomers
