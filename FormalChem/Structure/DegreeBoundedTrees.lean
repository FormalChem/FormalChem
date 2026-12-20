import FormalChem.Structure.AlkaneIsomers
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Analysis.Subadditive
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Unlabelled trees of maximum degree four

The empty branch in the three- and four-site cycle indices has weight one.
The planted and free series below count only nonempty trees.
-/

namespace FormalChem.Structure.DegreeBoundedTrees

open AlkaneIsomers
open scoped Polynomial PowerSeries

/-- Labelled representatives with the degree bound imposed at every vertex. -/
abbrev LabelledTree (n : ℕ) :=
  {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ v, Nat.card (G.neighborSet v) ≤ 4}

/-- Isomorphism classes of trees of order `n` and maximum degree four. -/
def TreeIsoClass (n : ℕ) := Quotient (α := LabelledTree n) {
  r := fun G H => Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ => ⟨RelIso.refl _⟩, fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩ }

theorem finite_tree_iso_class (n : ℕ) : Finite (TreeIsoClass n) := by
  unfold TreeIsoClass
  infer_instance

noncomputable section

/-! ## Canonical trees rooted at their center

A bounded-height family is finite even before fixing the carbon number.
When a vertex is the center, at least two of its branches have maximum
height. When an edge is the center, the two halves have equal height.
The constructors below quotient the sites in each equal-height group.
-/

private structure Family where
  Shape : Type
  [finite : Fintype Shape]
  size : Shape → ℕ

attribute [local instance] Family.finite

private def atom (n : ℕ) : Family := ⟨Unit, fun _ => n⟩

private def choice (a b : Family) : Family := ⟨a.Shape ⊕ b.Shape, Sum.elim a.size b.size⟩

private def join (a b : Family) : Family :=
  ⟨a.Shape × b.Shape, fun t => a.size t.1 + b.size t.2⟩

private def unordered (k : ℕ) (a : Family) : Family := by
  classical
  exact ⟨BranchOrbit k a.Shape, branchSize a.size⟩

private def weight (a : Family) : ℚ[X] := ∑ t : a.Shape, Polynomial.X ^ a.size t

private theorem weight_atom (n : ℕ) : weight (atom n) = Polynomial.X ^ n := by
  change (∑ _ : Unit, (Polynomial.X : ℚ[X]) ^ n) = _
  simp

private theorem weight_choice (a b : Family) : weight (choice a b) = weight a + weight b := by
  change (∑ t : a.Shape ⊕ b.Shape, (Polynomial.X : ℚ[X]) ^ Sum.elim a.size b.size t) = _
  rw [Fintype.sum_sum_type]
  rfl

private theorem weight_join (a b : Family) : weight (join a b) = weight a * weight b := by
  change (∑ t : a.Shape × b.Shape, (Polynomial.X : ℚ[X]) ^ (a.size t.1 + b.size t.2)) = _
  simp only [Fintype.sum_prod_type, pow_add, weight, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem weight_coeff (a : Family) (n : ℕ) :
    (weight a).coeff n = (Nat.card {t : a.Shape // a.size t = n} : ℚ) := by
  classical
  simp only [weight, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp [eq_comm]

open Chemlib.Structure.PolyaEnumeration Equiv MulAction in
private theorem weight_cycle (k : ℕ) (a : Family) :
    (∑ p : Perm (Fin k), cycleMonomial p (fun j => Polynomial.expand ℚ j (weight a))) =
      k.factorial * weight (unordered k a) := by
  classical
  let := colourAction (Perm (Fin k)) (Fin k) a.Shape
  let w (c : a.Shape) : ℚ[X] := Polynomial.X ^ a.size c
  let W (o : BranchOrbit k a.Shape) : ℚ[X] := Polynomial.X ^ branchSize a.size o
  have hw (f : Fin k → a.Shape) : colouringWeight w f = W (Quotient.mk _ f) := by
    simp [colouringWeight, w, W, branchSize, Finset.prod_pow_eq_pow_sum]
  have he (j : ℕ) : Polynomial.expand ℚ j (weight a) = ∑ c, w c ^ j := by
    simp [weight, w, Polynomial.expand_X, ← pow_mul, mul_comm]
  simp_rw [he]
  calc
    _ = ∑ p : Perm (Fin k), ∑ f : fixedBy (Fin k → a.Shape) p, colouringWeight w f.val := by
      apply Finset.sum_congr rfl
      intro p _
      convert! (fixedColouring_sum (X := Fin k) p w).symm using 1
      congr 2
      exact Subsingleton.elim _ _
    _ = _ := by
      simp_rw [hw]
      rw [weighted_burnside, Fintype.card_perm]
      congr 1
      simp

private theorem weight_unordered_two (a : Family) :
    weight (unordered 2 a) = symmetricPair (weight a) := by
  have h := weight_cycle 2 a
  rw [AlkaneIsomers.cycle_sum_two] at h
  norm_num [Nat.factorial, Polynomial.expand_one] at h
  unfold symmetricPair
  rw [h]
  algebra with ℚ

private theorem weight_unordered_three (a : Family) :
    weight (unordered 3 a) = symmetricTriple (weight a) := by
  have h := weight_cycle 3 a
  rw [AlkaneIsomers.cycle_sum_three] at h
  norm_num [Nat.factorial, Polynomial.expand_one] at h
  unfold symmetricTriple
  rw [h]
  algebra with ℚ

private theorem weight_unordered_four (a : Family) :
    weight (unordered 4 a) = symmetricQuadruple (weight a) := by
  have h := weight_cycle 4 a
  rw [AlkaneIsomers.cycle_sum_four] at h
  norm_num [Nat.factorial, Polynomial.expand_one] at h
  unfold symmetricQuadruple
  rw [h]
  algebra with ℚ

private structure Levels where
  shorter : Family
  tallest : Family
  centers : Family

private def levels : ℕ → Levels
  | 0 => ⟨atom 0, atom 1, choice (atom 0) (atom 1)⟩
  | h+1 =>
    let prev := levels h
    let a := prev.shorter
    let d := prev.tallest
    let tall := join (atom 1) (choice (choice (join (unordered 2 a) d)
      (join a (unordered 2 d))) (unordered 3 d))
    let vertex := join (atom 1) (choice (choice (join (unordered 2 a) (unordered 2 d))
      (join a (unordered 3 d))) (unordered 4 d))
    ⟨choice a d, tall, choice (choice prev.centers vertex) (unordered 2 d)⟩

private theorem triple_add (a d : ℚ[X]) :
    symmetricTriple (a+d) = symmetricTriple a + symmetricPair a*d +
      a*symmetricPair d + symmetricTriple d := by
  simp only [symmetricTriple, symmetricPair, map_add]
  algebra with ℚ

private theorem levels_weight (h : ℕ) :
    weight (levels h).shorter = heightInventory h ∧
    weight (levels h).tallest = heightInventory (h+1) - heightInventory h ∧
    weight (levels h).centers = centerInventory h := by
  induction h with
  | zero =>
    simp [levels, weight_atom, weight_choice, heightInventory, symmetricTriple, centerInventory]
    algebra with ℚ
  | succ h ih =>
    obtain ⟨ha, hd, hc⟩ := ih
    let a := heightInventory h
    let d := heightInventory (h+1) - a
    have had : heightInventory (h+1) = a+d := by simp [d]
    have hs : heightInventory (h+2) - heightInventory (h+1) =
        Polynomial.X * (symmetricPair a * d + a * symmetricPair d + symmetricTriple d) := by
      change (1 + Polynomial.X * symmetricTriple (heightInventory (h+1))) -
        (1 + Polynomial.X * symmetricTriple a) = _
      rw [had, triple_add]
      ring
    simp only [levels, weight_choice, weight_join, weight_atom, pow_one, weight_unordered_two,
      weight_unordered_three, weight_unordered_four, ha, hd, hc]
    exact ⟨had.symm, hs.symm, rfl⟩

/-- At a distinguished vertex all four branches have height at most the
total number of vertices below it. The four slots are interchangeable. -/
def VertexRootedTree : ℕ → Type
  | 0 => Empty
  | n+1 => {t : (unordered 4 (levels n).shorter).Shape //
      (unordered 4 (levels n).shorter).size t = n}

instance (n : ℕ) : Finite (VertexRootedTree n) := by
  cases n <;> unfold VertexRootedTree <;> infer_instance

/-! ## The cycle indices as formal power series -/

private abbrev PS := PowerSeries ℚ

private def branches : PS := PowerSeries.mk fun n => (radical n : ℚ)

/-- Nonempty planted trees, with up to three children at every vertex. -/
def plantedSeries : PowerSeries ℚ := branches - 1

/-- Free-tree inventory from the stabilized center decomposition. -/
def freeSeries : PowerSeries ℚ := (PowerSeries.mk fun n => (alkane n : ℚ)) - 1

local notation "sub2" => PowerSeries.expand (R := ℚ) 2 (by decide)
local notation "sub3" => PowerSeries.expand (R := ℚ) 3 (by decide)
local notation "sub4" => PowerSeries.expand (R := ℚ) 4 (by decide)

private def pair (a : PS) := (1/2 : ℚ) • (a^2 + sub2 a)
private def triple (a : PS) := (1/6 : ℚ) • (a^3 + 3 * (a * sub2 a) + 2 * sub3 a)
private def quadruple (a : PS) := (1/24 : ℚ) • (a^4 + 6 * (a^2 * sub2 a) +
  3 * (sub2 a)^2 + 8 * (a * sub3 a) + 6 * sub4 a)

/-- A distinguished vertex has four available sites, including empty ones. -/
def vertexSeries : PowerSeries ℚ := PowerSeries.mk fun n => (Nat.card (VertexRootedTree n) : ℚ)

private def Matches (n : ℕ) (p : ℚ[X]) (f : PS) :=
  ∀ i ≤ n, p.coeff i = PowerSeries.coeff i f

private theorem Matches.add {n p q f g} (hp : Matches n p f) (hq : Matches n q g) :
    Matches n (p+q) (f+g) := by intro i hi; simp [hp i hi, hq i hi]

private theorem Matches.sub {n p q f g} (hp : Matches n p f) (hq : Matches n q g) :
    Matches n (p-q) (f-g) := by intro i hi; simp [hp i hi, hq i hi]

private theorem Matches.mul {n p q f g} (hp : Matches n p f) (hq : Matches n q g) :
    Matches n (p*q) (f*g) := by
  intro i hi
  rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ hjk
  have e := Finset.mem_antidiagonal.mp hjk
  rw [hp j (by omega), hq k (by omega)]

private theorem matches_one (n : ℕ) : Matches n 1 1 := by
  intro i _
  rw [Polynomial.coeff_one, PowerSeries.coeff_one]

private theorem matches_X (n : ℕ) : Matches n Polynomial.X PowerSeries.X := by
  intro i _
  simp [Polynomial.coeff_X, PowerSeries.coeff_X, eq_comm]

private theorem Matches.pow {n p f} (h : Matches n p f) (k : ℕ) : Matches n (p^k) (f^k) := by
  induction k with
  | zero => simpa using matches_one n
  | succ k ih => simpa only [pow_succ] using ih.mul h

private theorem Matches.scale {n p f} (h : Matches n p f) (r : ℚ) :
    Matches n (r • p) (r • f) := by
  intro i hi
  simp [h i hi]

private theorem Matches.natMul {n p f} (h : Matches n p f) (k : ℕ) :
    Matches n (k*p) (k*f) := by
  simpa only [nsmul_eq_mul] using
    (show Matches n (k • p) (k • f) by intro i hi; simp [h i hi])

private theorem Matches.expand {n p f} (h : Matches n p f) (k : ℕ) (hk : k ≠ 0) :
    Matches n (Polynomial.expand ℚ k p) (PowerSeries.expand k hk f) := by
  intro i hi
  rw [Polynomial.coeff_expand (Nat.pos_of_ne_zero hk), PowerSeries.coeff_expand]
  simp [h _ ((Nat.div_le_self i k).trans hi)]

private theorem Matches.indices {n p f} (h : Matches n p f) :
    Matches n (symmetricPair p) (pair f) ∧ Matches n (symmetricTriple p) (triple f) ∧
      Matches n (symmetricQuadruple p) (quadruple f) := by
  have b := h.expand 2 (by decide)
  have c := h.expand 3 (by decide)
  have d := h.expand 4 (by decide)
  exact ⟨((h.pow 2).add b).scale _, (((h.pow 3).add ((h.mul b).natMul 3)).add (c.natMul 2)).scale _,
    (((((h.pow 4).add (((h.pow 2).mul b).natMul 6)).add ((b.pow 2).natMul 3)).add
      ((h.mul c).natMul 8)).add (d.natMul 6)).scale _⟩

private theorem height_matches (h n : ℕ) (hn : n ≤ h) : Matches n (heightInventory h) branches := by
  intro i hi
  rw [branches, PowerSeries.coeff_mk, height_stabilizes h i (hi.trans hn)]

private theorem branches_eq : branches = 1 + PowerSeries.X * triple branches := by
  ext n
  have lhs := height_matches (n+1) n (by omega) n le_rfl
  rw [heightInventory] at lhs
  exact lhs.symm.trans (((matches_one n).add ((matches_X n).mul
    (height_matches n n le_rfl).indices.2.1)) n le_rfl)

theorem planted_coeff (n : ℕ) :
    PowerSeries.coeff (n+1) plantedSeries = (Nat.card (Planted (n+1)) : ℚ) := by
  simp [plantedSeries, branches, PowerSeries.coeff_one, card_planted]

private theorem triple_expand_one {A : Type*} [CommRing A] [Algebra ℚ A] (a b c : A) :
    (1/6 : ℚ) • ((1+a)^3 + 3*((1+a)*(1+b)) + 2*(1+c)) =
      1+a+(1/2 : ℚ) • (a^2+b)+(1/6 : ℚ) • (a^3+3*(a*b)+2*c) := by
  algebra with ℚ

/-- Pólya's equation, split according to the number of nonempty children. -/
theorem planted_cycle_index :
    plantedSeries = PowerSeries.X * (1 + plantedSeries +
      (1/2 : ℚ) • (plantedSeries^2 + sub2 plantedSeries) +
      (1/6 : ℚ) • (plantedSeries^3 + 3 * (plantedSeries * sub2 plantedSeries) +
        2 * sub3 plantedSeries)) := by
  have hb : branches = 1 + plantedSeries := by simp [plantedSeries]
  calc
    plantedSeries = PowerSeries.X * triple branches := by
      unfold plantedSeries
      exact sub_eq_of_eq_add (branches_eq.trans (add_comm _ _))
    _ = _ := by
      rw [hb]
      congr 1
      generalize plantedSeries = t
      simp only [triple, map_add, map_one]
      exact triple_expand_one _ _ _

private theorem vertex_as_quad : vertexSeries = PowerSeries.X * quadruple branches := by
  ext n
  cases n with
  | zero => simp [vertexSeries, VertexRootedTree]
  | succ n =>
    rw [vertexSeries, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
    change (Nat.card {t : (unordered 4 (levels n).shorter).Shape //
      (unordered 4 (levels n).shorter).size t = n} : ℚ) = _
    rw [← weight_coeff, weight_unordered_four, (levels_weight n).1]
    exact (height_matches n n le_rfl).indices.2.2 n le_rfl

/-- The four-site cycle index at a marked vertex. -/
theorem vertex_cycle_index :
    let a := 1 + plantedSeries
    vertexSeries = PowerSeries.X * ((1/24 : ℚ) • (a^4 + 6 * (a^2 * sub2 a) +
      3 * (sub2 a)^2 + 8 * (a * sub3 a) + 6 * sub4 a)) := by
  change vertexSeries = PowerSeries.X * quadruple (1 + plantedSeries)
  simpa [plantedSeries] using vertex_as_quad

theorem free_coeff (n : ℕ) :
    PowerSeries.coeff (n+1) freeSeries = (centerInventory (n+1)).coeff (n+1) := by
  simp [freeSeries, PowerSeries.coeff_one, alkane_eq_center_coeff (n+1) (n+1) le_rfl]

/-- Otter's edge correction joins two nonempty planted halves. -/
theorem otter_dissymmetry :
    freeSeries = vertexSeries - (1/2 : ℚ) • (plantedSeries^2 - sub2 plantedSeries) := by
  have he : (PowerSeries.mk fun n => (alkane n : ℚ)) =
      1 + PowerSeries.X * quadruple branches - pair plantedSeries + sub2 plantedSeries := by
    ext n
    rw [PowerSeries.coeff_mk, alkane_eq_center_coeff n n le_rfl, center_dissimilarity]
    have h := height_matches n n le_rfl
    have d := h.sub (matches_one n)
    exact (((((matches_one n).add ((matches_X n).mul h.indices.2.2)).sub d.indices.1).add
      (d.expand 2 (by decide))) n le_rfl)
  unfold freeSeries
  rw [he, vertex_as_quad]
  unfold pair
  algebra with ℚ

theorem planted_first_ten :
    ((List.range 10).map fun n => PowerSeries.coeff (n+1) plantedSeries) =
      [1,1,2,4,8,17,39,89,211,507] := by
  simp_rw [planted_coeff, card_planted]
  decide

theorem free_first_ten :
    ((List.range 10).map fun n => PowerSeries.coeff (n+1) freeSeries) =
      [1,1,1,2,3,5,9,18,35,75] := by
  simp only [freeSeries, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false,
    sub_zero, PowerSeries.coeff_mk]
  decide

/-- At order four there are four vertex-rooted shapes. The edge correction
subtracts two, leaving the two butane skeletons. -/
theorem butane_dissymmetry :
    PowerSeries.coeff 4 vertexSeries = 4 ∧
    PowerSeries.coeff 4 ((1/2 : ℚ) • (plantedSeries^2 - sub2 plantedSeries)) = 2 ∧
    PowerSeries.coeff 4 freeSeries = 2 := by
  have ft : PowerSeries.coeff 4 freeSeries = 2 := by
    norm_num [freeSeries, PowerSeries.coeff_one, show alkane 4 = 2 by decide]
  have ct : PowerSeries.coeff 4 ((1/2 : ℚ) • (plantedSeries^2 - sub2 plantedSeries)) = 2 := by
    rw [map_smul, map_sub, sq, PowerSeries.coeff_mul,
      show (4:ℕ) = 2*2 by decide, PowerSeries.coeff_expand_mul]
    rw [show Finset.antidiagonal (2*2:ℕ) = {(0,4),(1,3),(2,2),(3,1),(4,0)} by decide]
    norm_num [plantedSeries, branches, PowerSeries.coeff_one, radical_zero,
      show radical 1 = 1 by decide, show radical 2 = 1 by decide, show radical 3 = 2 by decide]
  have eq := congrArg (PowerSeries.coeff 4) otter_dissymmetry
  rw [map_sub, ft, ct] at eq
  exact ⟨by linarith, ct, ft⟩

/-- A nonempty unlabelled tree in center form. Branches of the same kind are
unordered; the order of the two halves of an edge center is also forgotten. -/
def UnlabelledTree : ℕ → Type
  | 0 => Empty
  | n+1 => {t : (levels (n+1)).centers.Shape // (levels (n+1)).centers.size t = n+1}

instance (n : ℕ) : Finite (UnlabelledTree n) := by
  cases n <;> unfold UnlabelledTree <;> infer_instance

/-- At every positive order the coefficient counts actual center forms. -/
theorem free_card_centered (n : ℕ) :
    PowerSeries.coeff (n+1) freeSeries = (Nat.card (UnlabelledTree (n+1)) : ℚ) := by
  rw [free_coeff, ← (levels_weight (n+1)).2.2, weight_coeff]
  rfl

/-- Every free-series coefficient counts the unlabelled species, including
the zero coefficient at the empty order. -/
theorem otter_count (n : ℕ) :
    (Nat.card (UnlabelledTree n) : ℚ) = PowerSeries.coeff n
      (vertexSeries - (1/2 : ℚ) • (plantedSeries^2 - sub2 plantedSeries)) := by
  rw [← otter_dissymmetry]
  cases n with
  | zero => simp [UnlabelledTree, freeSeries, show alkane 0 = 1 by decide]
  | succ n => exact (free_card_centered n).symm

/-! ## Bounds on the planted coefficients -/

private def NonnegSeries (f : PS) := ∀ n, 0 ≤ PowerSeries.coeff n f

private theorem NonnegSeries.mul {f g} (hf : NonnegSeries f) (hg : NonnegSeries g) :
    NonnegSeries (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hf k.1) (hg k.2)

private theorem NonnegSeries.expand {f} (hf : NonnegSeries f) {k : ℕ} (hk : k ≠ 0) :
    NonnegSeries (PowerSeries.expand k hk f) := by
  intro n
  rw [PowerSeries.coeff_expand]
  split <;> first | exact hf _ | exact le_rfl

private theorem coeff_product_ge {f g} (hf : NonnegSeries f) (hg : NonnegSeries g) (m n : ℕ) :
    PowerSeries.coeff m f * PowerSeries.coeff n g ≤ PowerSeries.coeff (m+n) (f*g) := by
  rw [PowerSeries.coeff_mul]
  have mem : (m,n) ∈ Finset.antidiagonal (m+n) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun k : ℕ × ℕ =>
    PowerSeries.coeff k.1 f * PowerSeries.coeff k.2 g)
    (fun k _ => mul_nonneg (hf _) (hg _)) mem

private theorem branches_nn : NonnegSeries branches := by
  intro n
  simp [branches]

/-- Two prescribed branches and an empty site contribute to the identity
permutation at a new root. At most six orderings represent one orbit. -/
theorem planted_supermultiplicative (m n : ℕ) :
    radical m * radical n ≤ 6 * radical (m+n+1) := by
  have h := congrArg (PowerSeries.coeff (m+n+1)) branches_eq
  simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, zero_add,
    PowerSeries.coeff_succ_X_mul, triple, map_smul, smul_eq_mul,
    PowerSeries.coeff_ofNat_mul] at h
  have h1 := coeff_product_ge branches_nn branches_nn m n
  have h2 := coeff_product_ge (branches_nn.mul branches_nn) branches_nn (m+n) 0
  have b0 : PowerSeries.coeff 0 branches = 1 := by simp [branches, radical_zero]
  rw [Nat.add_zero, b0, mul_one, ← sq, ← pow_succ] at h2
  rw [← sq] at h1
  have hn := (branches_nn.mul (branches_nn.expand (k := 2) (by decide))) (m+n)
  have ht := (branches_nn.expand (k := 3) (by decide)) (m+n)
  have bound : PowerSeries.coeff m branches * PowerSeries.coeff n branches ≤
      6 * PowerSeries.coeff (m+n+1) branches := by linarith
  simp only [branches, PowerSeries.coeff_mk] at bound
  exact_mod_cast bound

private theorem radical_pos (n : ℕ) : 0 < radical n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := planted_supermultiplicative n 0
    rw [radical_zero, mul_one, Nat.add_zero] at h
    omega

private def positivePolynomials : Subsemiring ℚ[X] where
  carrier := {p | ∀ n, 0 ≤ p.coeff n}
  one_mem' n := by simp [Polynomial.coeff_one]; split <;> norm_num
  zero_mem' n := by simp
  add_mem' hp hq n := by simpa using add_nonneg (hp n) (hq n)
  mul_mem' hp hq n := by
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k.1) (hq k.2)

private theorem height_positive (h : ℕ) : heightInventory h ∈ positivePolynomials := by
  induction h with
  | zero => exact positivePolynomials.one_mem
  | succ h ih =>
    have hx : Polynomial.X ∈ positivePolynomials := by
      intro n
      simp only [Polynomial.coeff_X]
      split <;> norm_num
    have hex (k : ℕ) (hk : 0 < k) : Polynomial.expand ℚ k (heightInventory h) ∈
        positivePolynomials := by
      intro n
      rw [Polynomial.coeff_expand hk]
      split <;> first | exact ih _ | exact le_rfl
    apply positivePolynomials.add_mem positivePolynomials.one_mem
    apply positivePolynomials.mul_mem hx
    have mulNat (k : ℕ) {p : ℚ[X]} (hp : p ∈ positivePolynomials) :=
      positivePolynomials.mul_mem (natCast_mem positivePolynomials k) hp
    have hh := positivePolynomials.add_mem (positivePolynomials.add_mem
      (positivePolynomials.pow_mem ih 3) (mulNat 3 (positivePolynomials.mul_mem ih
        (hex 2 (by decide))))) (mulNat 2 (hex 3 (by decide)))
    intro n
    exact mul_nonneg (by norm_num : (0 : ℚ) ≤ 1/6) (hh n)

private theorem height_eval_step (h : ℕ) (x : ℚ) :
    (heightInventory (h+1)).eval x =
      let f := fun r => (heightInventory h).eval r
      1 + x * (1/6 * (f x ^ 3 + 3 * (f x * f (x^2)) + 2 * f (x^3))) := by
  simp [heightInventory, symmetricTriple, Polynomial.expand_eval, mul_add]
  ring

private theorem height_eval_nonneg (h : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ (heightInventory h).eval x := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (height_positive h k) (pow_nonneg hx _)

private theorem height_eval_bounds (h : ℕ) :
    (∀ x : ℚ, 0 ≤ x → x ≤ 1/10 → (heightInventory h).eval x ≤ 3/2) ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ 3/10 → (heightInventory h).eval x ≤ 2) := by
  induction h with
  | zero => constructor <;> intros <;> norm_num [heightInventory]
  | succ h ih =>
    have step (x A B : ℚ) (hx : 0 ≤ x) (hu : x ≤ 3/10)
        (hA : (heightInventory h).eval x ≤ A) (hB : x ≤ B) :
        (heightInventory (h+1)).eval x ≤ 1 + B*(1/6*(A^3 + 3*(A*(3/2))+2*(3/2))) := by
      have hb : x^2 ≤ 1/10 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 3/10+x)]
      have hc : x^3 ≤ 1/10 := by nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1-x)]
      have h2 := ih.1 _ (sq_nonneg x) hb
      have h3 := ih.1 _ (pow_nonneg hx 3) hc
      have ha := height_eval_nonneg h hx
      have hb' := height_eval_nonneg h (sq_nonneg x)
      have hc' := height_eval_nonneg h (pow_nonneg hx 3)
      rw [height_eval_step]
      dsimp only
      gcongr <;> linarith
    constructor
    · intro x hx hu
      exact (step x _ _ hx (by linarith) (ih.1 x hx hu) hu).trans (by norm_num)
    · intro x hx hu
      exact (step x _ _ hx hu (ih.2 x hx hu) hu).trans (by norm_num)

/-- A uniform bound from the height recurrence evaluated at 3/10. -/
theorem planted_exponential_bound (n : ℕ) : (radical n : ℚ) ≤ 2*(10/3 : ℚ)^n := by
  let p := heightInventory n
  have h : p.coeff n * (3/10 : ℚ)^n ≤ p.eval (3/10) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
    by_cases hn : n ∈ p.support
    · exact Finset.single_le_sum (fun k _ => mul_nonneg (height_positive n k)
        (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/10) k)) hn
    · rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (height_positive n k)
        (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/10) k)
  have hh := h.trans ((height_eval_bounds n).2 _ (by norm_num) le_rfl)
  change (heightInventory n).coeff n * _ ≤ _ at hh
  rw [height_stabilizes n n le_rfl] at hh
  calc
    _ = (radical n * (3/10 : ℚ)^n) * (10/3 : ℚ)^n := by
      rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

open Filter
open scoped Topology

private def logCost : ℕ → ℝ
  | 0 => 0
  | n+1 => Real.log 6 - Real.log (radical n)

private theorem logCost_subadditive : Subadditive logCost := by
  intro m n
  cases m with
  | zero => simp [logCost]
  | succ m =>
    cases n with
    | zero => simp [logCost]
    | succ n =>
      have hpos (k : ℕ) : 0 < (radical k : ℝ) := by exact_mod_cast radical_pos k
      have h : (radical m : ℝ) * radical n ≤ 6 * radical (m+n+1) := by
        exact_mod_cast planted_supermultiplicative m n
      have hlog := Real.log_le_log (mul_pos (hpos m) (hpos n)) h
      rw [Real.log_mul (hpos m).ne' (hpos n).ne',
        Real.log_mul (by norm_num) (hpos _).ne'] at hlog
      change Real.log 6 - Real.log (radical (m+1+n)) ≤ _
      rw [show m+1+n = m+n+1 by omega]
      simp only [logCost]
      linarith

private theorem logCost_lower (n : ℕ) : -Real.log (10/3) ≤ logCost n / n := by
  have hK : 0 ≤ Real.log (10/3) := Real.log_nonneg (by norm_num)
  cases n with
  | zero => simpa using hK
  | succ n =>
    have hp : 0 < (radical n : ℝ) := by exact_mod_cast radical_pos n
    have hu : (radical n : ℝ) ≤ 2 * (10/3 : ℝ)^n := by
      have hc := (Rat.cast_le (K := ℝ)).mpr (planted_exponential_bound n)
      simpa using hc
    have hh := Real.log_le_log hp hu
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hh
    have h26 : Real.log 2 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    simp only [logCost, Nat.cast_succ]
    linarith

/-- Fekete's lemma for the shifted logarithms yields the exponential
growth constant of the planted species. -/
theorem planted_growth :
    ∃ α : ℝ, 1 < α ∧ α ≤ 10/3 ∧
      Tendsto (fun n : ℕ => (radical n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 α) := by
  have h := logCost_subadditive
  have bounded : BddBelow (Set.range fun n => logCost n / n) :=
    ⟨-Real.log (10/3), by rintro _ ⟨n,rfl⟩; exact logCost_lower n⟩
  have ht := h.tendsto_lim bounded
  have hl := ge_of_tendsto ht (Eventually.of_forall logCost_lower)
  have h8 := h.lim_le_div bounded (n := 8) (by decide)
  have h7 : radical 7 = 39 := by decide
  have hneg : h.lim < 0 := by
    change h.lim ≤ (Real.log 6 - Real.log (radical 7)) / (8:ℝ) at h8
    rw [h7] at h8
    have hh : Real.log 6 < Real.log (39:ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at h8
    linarith
  refine ⟨Real.exp (-h.lim), Real.one_lt_exp_iff.mpr (by linarith), ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr (by linarith : -h.lim ≤ Real.log (10/3))).trans_eq
      (Real.exp_log (by norm_num))
  · have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hs := ht.comp (tendsto_add_atTop_nat 1)
    have hm := (tendsto_const_nhds.mul hn (a := Real.log 6)).sub
      (hs.mul (tendsto_const_nhds.add hn (a := (1:ℝ))))
    have hlog : Tendsto (fun n : ℕ => Real.log (radical n) * (n:ℝ)⁻¹) atTop (𝓝 (-h.lim)) := by
      simp only [mul_zero, add_zero, mul_one, zero_sub] at hm
      apply hm.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn'
      have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
      change Real.log 6 * (n:ℝ)⁻¹ - (Real.log 6 - Real.log (radical n)) /
        ((n+1:ℕ):ℝ) * (1+(n:ℝ)⁻¹) = _
      push_cast
      field_simp
      ring
    apply (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr
    intro n
    exact (Real.rpow_def_of_pos (by exact_mod_cast radical_pos n) _).symm

/-! ## Comparing free and planted coefficients -/

private theorem NonnegSeries.add {f g} (hf : NonnegSeries f) (hg : NonnegSeries g) :
    NonnegSeries (f+g) := fun n => (map_add (PowerSeries.coeff n) f g).symm ▸ add_nonneg (hf n) (hg n)

private theorem NonnegSeries.scale {f} (hf : NonnegSeries f) {r : ℚ} (hr : 0 ≤ r) :
    NonnegSeries (r • f) := fun n => (PowerSeries.coeff_smul n f r).symm ▸ mul_nonneg hr (hf n)

private theorem NonnegSeries.pow {f} (hf : NonnegSeries f) (k : ℕ) : NonnegSeries (f^k) := by
  induction k with
  | zero => intro n; simp [PowerSeries.coeff_one]; split <;> norm_num
  | succ k ih => simpa only [pow_succ] using ih.mul hf

private theorem NonnegSeries.derivative {f} (hf : NonnegSeries f) :
    NonnegSeries (PowerSeries.derivative f) := by
  intro n
  rw [PowerSeries.coeff_derivative]
  exact mul_nonneg (hf _) (by positivity)

private theorem X_nn : NonnegSeries PowerSeries.X := by
  intro n
  simp only [PowerSeries.coeff_X]
  split <;> norm_num

private def CoeffLE (f g : PS) := ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g

private theorem CoeffLE.mul {a b c d} (hab : CoeffLE a b) (hcd : CoeffLE c d)
    (hc : NonnegSeries c) (hb : NonnegSeries b) : CoeffLE (a*c) (b*d) := by
  intro n
  simp only [PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun k _ => mul_le_mul (hab _) (hcd _) (hc _) (hb _)

private theorem diag_le_pow (f : PS) (hf : NonnegSeries f) (k n : ℕ) :
    (PowerSeries.coeff n f)^k ≤ PowerSeries.coeff (k*n) (f^k) := by
  induction k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (hf _)).trans (coeff_product_ge (hf.pow k) hf _ _)

private theorem subst_le_pow {f : PS} (hf : NonnegSeries f)
    (hc : ∀ n, PowerSeries.coeff n f = 0 ∨ 1 ≤ PowerSeries.coeff n f) (k : ℕ) (hk : k ≠ 0) :
    CoeffLE (PowerSeries.expand k hk f) (f^k) := by
  intro n
  by_cases h : k ∣ n
  · obtain ⟨m,rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul]
    apply le_trans _ (diag_le_pow f hf k m)
    rcases hc m with hz | ho
    · simp [hz, hk]
    · exact le_self_pow₀ ho hk
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h]
    exact hf.pow _ _

private theorem coeff_branches_ge_one (n : ℕ) : 1 ≤ PowerSeries.coeff n branches := by
  simp only [branches, PowerSeries.coeff_mk]
  exact_mod_cast radical_pos n

private theorem branch_subst_le (k : ℕ) (hk : k ≠ 0) :
    CoeffLE (PowerSeries.expand k hk branches) (branches^k) :=
  subst_le_pow branches_nn (fun n => Or.inr (coeff_branches_ge_one n)) k hk

private theorem pow_step (k n : ℕ) : PowerSeries.coeff n (branches^k) ≤
    PowerSeries.coeff n (branches^(k+1)) := by
  simpa [pow_succ, branches, radical_zero] using
    coeff_product_ge (branches_nn.pow k) branches_nn n 0

private theorem index_bounds (n : ℕ) :
    (PowerSeries.coeff n (branches^3) ≤ 6 * PowerSeries.coeff n (triple branches)) ∧
    (PowerSeries.coeff n (triple branches) ≤ PowerSeries.coeff n (branches^3)) ∧
    (PowerSeries.coeff n (branches^4) ≤ 24 * PowerSeries.coeff n (quadruple branches)) ∧
    (PowerSeries.coeff n (quadruple branches) ≤ PowerSeries.coeff n (branches^4)) := by
  have e2 := branch_subst_le 2 (by decide)
  have e3 := branch_subst_le 3 (by decide)
  have e4 := branch_subst_le 4 (by decide)
  have b := branches_nn
  have b2 := b.expand (k := 2) (by decide)
  have b3 := b.expand (k := 3) (by decide)
  have b4 := b.expand (k := 4) (by decide)
  have refl (f : PS) : CoeffLE f f := fun _ => le_rfl
  have ab := (refl branches).mul e2 b2 b n
  have aab := (refl (branches^2)).mul e2 b2 (b.pow 2) n
  have bb := e2.mul e2 b2 (b.pow 2) n
  have ac := (refl branches).mul e3 b3 b n
  have p3 : branches * branches^2 = branches^3 := by ring
  have p4 : branches^2 * branches^2 = branches^4 := by ring
  have p4' : branches * branches^3 = branches^4 := by ring
  rw [p3] at ab
  rw [p4] at aab bb
  rw [p4'] at ac
  rw [← sq] at bb
  have v1 := b.mul b2 n
  have v2 := (b.pow 2).mul b2 n
  have v3 := b2.pow 2 n
  have v4 := b.mul b3 n
  have c := b3 n
  have d := b4 n
  have u := e3 n
  have v := e4 n
  simp only [quadruple, triple, map_smul, smul_eq_mul, map_add, PowerSeries.coeff_ofNat_mul]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private theorem planted_as_triple : plantedSeries = PowerSeries.X * triple branches := by
  exact sub_eq_of_eq_add (branches_eq.trans (add_comm _ _))


private theorem coeff_triple (n : ℕ) : PowerSeries.coeff n (triple branches) = radical (n+1) := by
  have h := planted_coeff n
  rw [planted_as_triple, PowerSeries.coeff_succ_X_mul, card_planted] at h
  exact h

private theorem vertex_bounds (n : ℕ) : (radical (n+1) : ℚ) ≤
    24 * PowerSeries.coeff (n+1) vertexSeries ∧
    PowerSeries.coeff (n+1) vertexSeries ≤ 36 * (radical (n+2) : ℚ) := by
  rw [vertex_as_quad, PowerSeries.coeff_succ_X_mul]
  obtain ⟨_,ht,hq,hq'⟩ := index_bounds n
  constructor
  · rw [← coeff_triple]
    exact (ht.trans (pow_step 3 n)).trans hq
  · have le6 : CoeffLE (PowerSeries.X * branches^3) ((6:ℚ) • branches) := by
      intro j
      rw [PowerSeries.coeff_smul]
      cases j with
      | zero => simp [branches, radical_zero]
      | succ j =>
        rw [PowerSeries.coeff_succ_X_mul]
        exact (index_bounds j).1.trans_eq (by rw [coeff_triple]; simp [branches])
    have h6 := le6.mul (fun _ => le_rfl : CoeffLE branches branches) branches_nn
      (branches_nn.scale (by norm_num)) (n+1)
    rw [mul_assoc, ← pow_succ, PowerSeries.coeff_succ_X_mul, smul_mul_assoc,
      PowerSeries.coeff_smul, ← sq] at h6
    have h3 := (index_bounds (n+1)).1
    rw [coeff_triple] at h3
    simp only [smul_eq_mul] at h6
    have h23 := pow_step 2 (n+1)
    linarith

private theorem free_le_vertex (n : ℕ) :
    PowerSeries.coeff n freeSeries ≤ PowerSeries.coeff n vertexSeries := by
  have hc (i : ℕ) : PowerSeries.coeff i plantedSeries = 0 ∨
      1 ≤ PowerSeries.coeff i plantedSeries := by
    cases i with
    | zero => left; simp [plantedSeries, branches, radical_zero]
    | succ i => right; rw [planted_coeff, card_planted]; exact_mod_cast radical_pos (i+1)
  have hn : NonnegSeries plantedSeries := by
    intro i
    rcases hc i with h | h <;> linarith
  have h := subst_le_pow hn hc 2 (by decide) n
  rw [otter_dissymmetry, map_sub, map_smul, map_sub, smul_eq_mul]
  linarith

/-- Differentiating the cycle index cancels the derivative of the planted
series against the edge correction. All remaining terms count marked sites. -/
private theorem rooted_derivative {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (x a b c d : A) (hx : D x = 1)
    (ha : a - 1 = x * ((1/6 : ℚ) • (a^3 + 3*(a*b) + 2*c))) :
    let q := (1/24 : ℚ) • (a^4 + 6*(a^2*b) + 3*b^2 + 8*(a*c) + 6*d)
    D (x*q - (1/2 : ℚ) • ((a-1)^2 - (b-1))) =
      q + x * ((1/4 : ℚ) • ((a^2+b)*D b) + (1/3 : ℚ) • (a*D c) +
        (1/4 : ℚ) • D d) + (1/2 : ℚ) • D b := by
  have dn (n : ℕ) : D (n : A) = 0 := D.map_natCast n
  dsimp only
  simp only [map_sub, Derivation.map_smul, map_add, Derivation.leibniz, Derivation.leibniz_pow, hx,
    Derivation.map_one_eq_zero, sub_zero, smul_eq_mul, nsmul_eq_mul,
    show D (6:A) = 0 from dn 6, show D (3:A) = 0 from dn 3,
    show D (8:A) = 0 from dn 8, mul_zero, add_zero]
  norm_num1
  rw [ha]
  algebra with ℚ

private theorem vertex_le_pointed (n : ℕ) :
    PowerSeries.coeff (n+1) vertexSeries ≤ (n+1) * PowerSeries.coeff (n+1) freeSeries := by
  let D := PowerSeries.derivative (R := ℚ)
  have h := rooted_derivative D PowerSeries.X branches (sub2 branches) (sub3 branches)
    (sub4 branches) PowerSeries.derivative_X planted_as_triple
  have he : sub2 plantedSeries = sub2 branches - 1 := by simp [plantedSeries]
  dsimp only at h
  change D (PowerSeries.X * quadruple branches - (1/2 : ℚ) •
    (plantedSeries ^ 2 - (sub2 branches - 1))) = quadruple branches + _ + _ at h
  rw [← he, ← vertex_as_quad, ← otter_dissymmetry] at h
  have hpos := X_nn.mul ((((branches_nn.pow 2).add (branches_nn.expand (k := 2) (by decide))).mul
      (branches_nn.expand (k := 2) (by decide)).derivative).scale (by norm_num : (0:ℚ) ≤ 1/4) |>.add
      ((branches_nn.mul (branches_nn.expand (k := 3) (by decide)).derivative).scale
        (by norm_num : (0:ℚ) ≤ 1/3)) |>.add
      ((branches_nn.expand (k := 4) (by decide)).derivative.scale (by norm_num : (0:ℚ) ≤ 1/4)))
  have hd := (branches_nn.expand (k := 2) (by decide)).derivative.scale (by norm_num : (0:ℚ) ≤ 1/2)
  have eq := congrArg (PowerSeries.coeff n) h
  simp only [D, PowerSeries.coeff_derivative, map_add] at eq
  rw [vertex_as_quad, PowerSeries.coeff_succ_X_mul]
  linarith [hpos n, hd n]

/-- The planted and free degree-four tree species have a common exponential
growth constant strictly between one and four. -/
theorem otter_growth :
    ∃ α : ℝ, 1 < α ∧ α < 4 ∧
      Tendsto (fun n : ℕ => (Nat.card (Planted n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 α) ∧
      Tendsto (fun n : ℕ => (Nat.card (UnlabelledTree n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 α) := by
  obtain ⟨α, ha, hb, ht⟩ := planted_growth
  refine ⟨α, ha, by linarith, by simpa only [card_planted] using ht, ?_⟩
  have invlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have constlim (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => c ^ (n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := c)).rpow invlim (Or.inl hc.ne')
  have natlim : Tendsto (fun n : ℕ => (n:ℝ) ^ (n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def, one_div] using
      tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have shift : Tendsto (fun n : ℕ => (radical (n+1):ℝ) ^ (n:ℝ)⁻¹) atTop (𝓝 α) := by
    have hs := (ht.comp (tendsto_add_atTop_nat 1)).rpow
      ((tendsto_const_nhds (x := (1:ℝ))).add invlim) (Or.inl (by linarith))
    simp only [add_zero, Real.rpow_one] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change ((radical (n+1):ℝ) ^ ((n+1:ℕ):ℝ)⁻¹) ^ (1+(n:ℝ)⁻¹) = _
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have lo := ht.div ((constlim 24 (by norm_num)).mul natlim) (by norm_num)
  have hi := (constlim 36 (by norm_num)).mul shift
  simp only [one_mul, div_one] at lo hi
  apply lo.squeeze' hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have v := vertex_le_pointed m
    have b := (vertex_bounds m).1
    rw [free_card_centered] at v
    have bq : (radical (m+1):ℚ) ≤ 24*((m+1:ℕ):ℚ)*Nat.card (UnlabelledTree (m+1)) := by
      push_cast
      linarith
    have br : (radical (m+1):ℝ) ≤ 24*((m+1:ℕ):ℝ)*Nat.card (UnlabelledTree (m+1)) := by
      exact_mod_cast bq
    have bl := (div_le_iff₀ (by positivity : 0 < 24*((m+1:ℕ):ℝ))).mpr (by linarith only [br] :
      (radical (m+1):ℝ) ≤ Nat.card (UnlabelledTree (m+1)) * (24*((m+1:ℕ):ℝ)))
    have hr := Real.rpow_le_rpow (by positivity) bl (by positivity : 0 ≤ ((m+1:ℕ):ℝ)⁻¹)
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)] at hr
    exact hr
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have b := (free_le_vertex (m+1)).trans (vertex_bounds m).2
    rw [free_card_centered] at b
    have br : (Nat.card (UnlabelledTree (m+1)):ℝ) ≤ 36*(radical (m+2):ℝ) := by exact_mod_cast b
    have hr := Real.rpow_le_rpow (by positivity) br (by positivity : 0 ≤ ((m+1:ℕ):ℝ)⁻¹)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hr
    exact hr

end
end FormalChem.Structure.DegreeBoundedTrees
