import Chemlib.Structure.PolyaEnumeration
import FormalChem.Structure.ChiralityCriterion
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Enumeration of tetrahedral and octahedral stereoisomers

Sites are rigid vertices of a regular tetrahedron or octahedron. A colour represents
a monodentate ligand type. Ligands of the same type are interchangeable. Rotation
orbits count both members of an enantiomeric pair. Full symmetry orbits count each
achiral pattern once and each enantiomeric pair once. The improper coset alone,
normalized by the rotation group order, counts the achiral patterns. For A achiral
patterns and E enantiomeric pairs the two orbit counts are A + 2E and A + E.

The model omits fluxional motion, geometric distortions and absolute configuration
labels. See Harary and Palmer, *Graphical Enumeration* (1973), chapter 4.
-/

namespace FormalChem.Structure.StereoisomerCounting

open Equiv MulAction Chemlib.Structure.PolyaEnumeration
open scoped BigOperators

/-- The subgroup specifies the allowed proper motions of a finite action. -/
structure ModelAssumptions {G : Type*} [Group G] (H : Subgroup G) : Prop where
  index_two : H.index = 2

section Mirror
variable {G X : Type*} [Group G] (H : Subgroup G) [MulAction G X]

/-- Forget orientation in a rotational orbit. -/
def forgetOrientation : orbitRel.Quotient H X → orbitRel.Quotient G X :=
  Quotient.map id fun _ _ ⟨h, hh⟩ => ⟨h.val, hh⟩

abbrev rotationOrbit (x : X) := Quotient.mk (orbitRel H X) x
abbrev fullOrbit (x : X) := Quotient.mk (orbitRel G X) x

/-- The fibre over a full orbit consists of the original and its image under
any chosen improper operation. The two entries can coincide. -/
theorem mirror_fibre (M : ModelAssumptions H) {t : G} (ht : t ∉ H) (x : X) :
    {q | forgetOrientation H q = fullOrbit x} = ({rotationOrbit H x, rotationOrbit H (t • x)} : Set _) := by
  ext q
  induction q using Quotient.inductionOn with
  | _ y =>
    change fullOrbit y = fullOrbit x ↔
      rotationOrbit H y = rotationOrbit H x ∨ rotationOrbit H y = rotationOrbit H (t • x)
    constructor
    · intro h
      obtain ⟨g, rfl⟩ := Quotient.exact h
      by_cases hg : g ∈ H
      · exact Or.inl (Quotient.sound ⟨⟨g, hg⟩, rfl⟩)
      · right
        have hh : g * t⁻¹ ∈ H := (H.mul_mem_iff_of_index_two M.index_two).2 (by simp [hg, ht])
        exact Quotient.sound ⟨⟨g * t⁻¹, hh⟩, by change (g * t⁻¹) • (t • x) = _; simp [mul_smul]⟩
    · rintro (h | h)
      · exact congrArg (forgetOrientation H) h
      · exact (congrArg (forgetOrientation H) h).trans (Quotient.sound ⟨t, rfl⟩)

/-- A mirror orbit coincides with the original precisely when an improper
operation stabilizes the labelled object itself. -/
theorem mirror_eq_iff (M : ModelAssumptions H) {t : G} (ht : t ∉ H) (x : X) :
    rotationOrbit H (t • x) = rotationOrbit H x ↔ ∃ g : G, g ∉ H ∧ g • x = x := by
  constructor
  · intro he
    obtain ⟨h, hh⟩ := Quotient.exact he
    refine ⟨h.val⁻¹ * t, ?_, ?_⟩
    · simp [H.mul_mem_iff_of_index_two M.index_two, h.property, ht]
    · change h.val • x = t • x at hh
      simp [mul_smul, ← hh]
  · rintro ⟨g, hg, hfix⟩
    have hh : t * g⁻¹ ∈ H := (H.mul_mem_iff_of_index_two M.index_two).2 (by simp [ht, hg])
    exact Quotient.sound ⟨⟨t * g⁻¹, hh⟩, by
      change (t * g⁻¹) • x = _
      rw [mul_smul, inv_smul_eq_iff.mpr hfix.symm]⟩

variable [Fintype X]
attribute [local instance] Classical.propDecidable

/-- Number of rotational orbits above a full orbit. -/
noncomputable def multiplicity (q : orbitRel.Quotient G X) : ℕ :=
  Fintype.card {r : orbitRel.Quotient H X // forgetOrientation H r = q}

theorem mirror_multiplicity (M : ModelAssumptions H) (x : X) :
    multiplicity H (fullOrbit x) = if ∃ g : G, g ∉ H ∧ g • x = x then 1 else 2 := by
  classical
  obtain ⟨t, ht, _⟩ := H.index_eq_two_iff_exists_notMem_and.mp M.index_two
  change Fintype.card ↥{q | forgetOrientation H q = fullOrbit x} = _
  rw [Set.fintypeCard_eq_ncard, mirror_fibre H M ht]
  by_cases h : ∃ g : G, g ∉ H ∧ g • x = x
  · simp [h, (mirror_eq_iff H M ht x).2 h]
  · simp [h, Set.ncard_pair (Ne.symm (fun he => h ((mirror_eq_iff H M ht x).1 he)))]

noncomputable def achiralCount : ℕ :=
  Fintype.card {q : orbitRel.Quotient G X // multiplicity H q = 1}

noncomputable def pairCount : ℕ :=
  Fintype.card {q : orbitRel.Quotient G X // multiplicity H q = 2}

variable (X) in
theorem orbit_decomposition (M : ModelAssumptions H) :
    Chemlib.Structure.BurnsideOrbits.orbitCount H X = achiralCount (X := X) H + 2 * pairCount (X := X) H ∧
    Chemlib.Structure.BurnsideOrbits.orbitCount G X = achiralCount (X := X) H + pairCount (X := X) H := by
  classical
  have dich (q : orbitRel.Quotient G X) : multiplicity H q = 1 ∨ multiplicity H q = 2 := by
    induction q using Quotient.inductionOn with
    | _ x => rw [show multiplicity H ⟦x⟧ = _ from mirror_multiplicity H M x]; split <;> simp
  have count (n : ℕ) : Fintype.card {q : orbitRel.Quotient G X // multiplicity H q = n} =
      ∑ q : orbitRel.Quotient G X, if multiplicity H q = n then 1 else 0 := by
    simp [Fintype.card_subtype]
  have hf := Fintype.card_congr (Equiv.sigmaFiberEquiv (forgetOrientation (X := X) H))
  rw [Fintype.card_sigma] at hf
  unfold Chemlib.Structure.BurnsideOrbits.orbitCount achiralCount pairCount
  rw [count, count, Finset.mul_sum]
  constructor
  · rw [← hf, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    change multiplicity H q = _
    rcases dich q with h | h <;> simp [h]
  · rw [← Finset.sum_add_distrib, Fintype.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro q _
    rcases dich q with h | h <;> simp [h]

variable (X) in
theorem stereoisomer_counts (M : ModelAssumptions H) :
    pairCount (X := X) H = Chemlib.Structure.BurnsideOrbits.orbitCount H X - Chemlib.Structure.BurnsideOrbits.orbitCount G X ∧
    achiralCount (X := X) H = 2 * Chemlib.Structure.BurnsideOrbits.orbitCount G X - Chemlib.Structure.BurnsideOrbits.orbitCount H X ∧
    2 * pairCount (X := X) H = 2 * (Chemlib.Structure.BurnsideOrbits.orbitCount H X - Chemlib.Structure.BurnsideOrbits.orbitCount G X) := by
  obtain ⟨hr, hf⟩ := orbit_decomposition X H M
  omega

variable (X) [Fintype G]

/-- Burnside averaging over the improper coset, including its exact denominator. -/
theorem improper_burnside (M : ModelAssumptions H) :
    (∑ g : G with g ∉ H, Chemlib.Structure.BurnsideOrbits.fixedPointCount G X g) =
        Fintype.card H * achiralCount (X := X) H ∧
    achiralCount (X := X) H =
        (∑ g : G with g ∉ H, Chemlib.Structure.BurnsideOrbits.fixedPointCount G X g) / Fintype.card H := by
  classical
  have hc := H.index_mul_card
  rw [M.index_two, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  have hsub : (∑ g : G with g ∈ H, Chemlib.Structure.BurnsideOrbits.fixedPointCount G X g) =
      ∑ h : H, Chemlib.Structure.BurnsideOrbits.fixedPointCount H X h := by
    exact Finset.sum_subtype _ (by simp) (Chemlib.Structure.BurnsideOrbits.fixedPointCount G X)
  have hsum := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun g : G => g ∈ H)
    (Chemlib.Structure.BurnsideOrbits.fixedPointCount G X)
  rw [hsub] at hsum
  change (∑ h : H, Fintype.card (fixedBy X h)) + _ = ∑ g : G, Fintype.card (fixedBy X g) at hsum
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group,
    sum_card_fixedBy_eq_card_orbits_mul_card_group] at hsum
  obtain ⟨hr, hf⟩ := orbit_decomposition X H M
  change Chemlib.Structure.BurnsideOrbits.orbitCount H X * _ + _ = Chemlib.Structure.BurnsideOrbits.orbitCount G X * _ at hsum
  rw [hr, hf, ← hc] at hsum
  have he : (∑ g : G with g ∉ H, Chemlib.Structure.BurnsideOrbits.fixedPointCount G X g) =
      Fintype.card H * achiralCount (X := X) H := by nlinarith only [hsum]
  exact ⟨he, by rw [he, Nat.mul_div_cancel_left _ Fintype.card_pos]⟩

omit [Fintype G] in
/-- Count the individual chiral rotational orbits inside two-member fibres. -/
theorem chiral_stereoisomer_count (M : ModelAssumptions H) :
    Fintype.card {r : orbitRel.Quotient H X // multiplicity H (forgetOrientation H r) = 2} =
      2 * (Chemlib.Structure.BurnsideOrbits.orbitCount H X - Chemlib.Structure.BurnsideOrbits.orbitCount G X) := by
  classical
  rw [← (stereoisomer_counts X H M).2.2, pairCount]
  simp only [Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
  let w (q : orbitRel.Quotient G X) : ℕ := if multiplicity H q = 2 then 1 else 0
  change (∑ r, w (forgetOrientation H r)) = _
  rw [← Fintype.sum_fiberwise' (forgetOrientation H) w]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change multiplicity H q * w q = _
  by_cases h : multiplicity H q = 2 <;> simp [w, h]

end Mirror

/-- A spatial point group with an improper operation supplies the index-two
hypothesis for the orbit decomposition. -/
theorem spatial_model {G : Subgroup Chemlib.Structure.PointGroupOperations.O3} (t : G) (h : t.val.val.det = -1) :
    ModelAssumptions (Chemlib.Structure.PointGroupOperations.properRotations G) :=
  ⟨(ChiralityCriterion.normal_index_two_of_improper t h).2⟩

/-- The permutation criterion agrees with spatial superposition on the regular
tetrahedron: precisely the non-injective ligand labellings are achiral. -/
theorem tetrahedral_achiral_iff {C : Type*} (f : Fin 4 → C) :
    ChiralityCriterion.Achiral (ChiralityCriterion.tetrahedron f) ↔ ¬ Function.Injective f := by
  constructor
  · exact fun h hf => ChiralityCriterion.distinct_labels_chiral hf h
  · intro h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, he, hn⟩ := h
    exact ChiralityCriterion.equal_labels_achiral hn he

/-- Sites 0, 1, 2 are the positive coordinate directions and 3, 4, 5 are their negatives. -/
def opposite (x : Fin 6) : Fin 6 := x + 3

/-- All signed coordinate permutations, acting faithfully on the six endpoints. -/
def octFull : Subgroup (Perm (Fin 6)) where
  carrier := {p | ∀ x, p (opposite x) = opposite (p x)}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq x := (congrArg p (hq x)).trans (hp (q x))
  inv_mem' {p} hp x := p.injective (by simpa using (hp (p.symm x)).symm)

instance (p : Perm (Fin 6)) : Decidable (p ∈ octFull) :=
  inferInstanceAs (Decidable (∀ x, p (opposite x) = opposite (p x)))

private def axis (x : Fin 6) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩
private def positive (a : Fin 3) : Fin 6 := a.castLE (by decide)

private theorem axis_cases (x : Fin 6) :
    positive (axis x) = x ∨ opposite (positive (axis x)) = x := by
  revert x
  decide

private theorem axis_map (p : octFull) (x : Fin 6) :
    axis (p.val (positive (axis x))) = axis (p.val x) := by
  have neg : ∀ y, axis (opposite y) = axis y := by decide
  rcases axis_cases x with h | h
  · rw [h]
  · rw [← h, p.property, neg, neg]
    rw [show axis (positive (axis x)) = axis x from (by revert x; decide)]

/-- The permutation of the three unoriented coordinate axes. -/
def axisAction : octFull →* Perm (Fin 3) where
  toFun p := {
    toFun := fun a => axis (p.val (positive a))
    invFun := fun a => axis (p.val.symm (positive a))
    left_inv := fun a => by
      change axis ((p⁻¹).val (positive (axis (p.val (positive a))))) = _
      rw [axis_map]
      change axis (p.val.symm (p.val _)) = _
      rw [p.val.symm_apply_apply]
      exact (by revert a; decide)
    right_inv := fun a => by
      change axis (p.val (positive (axis (p.val.symm (positive a))))) = _
      rw [axis_map, p.val.apply_symm_apply]
      exact (by revert a; decide) }
  map_one' := Perm.ext (by decide)
  map_mul' p q := Perm.ext fun a => (axis_map p (q.val (positive a))).symm

/-- Determinant of a signed permutation. The sign on six endpoints records
the parity of sign flips (an exchange of coordinate axes exchanges two pairs). -/
def orientation : octFull →* ℤˣ :=
  (Perm.sign.comp octFull.subtype) * (Perm.sign.comp axisAction)

/-- Proper octahedral symmetries, embedded via the inclusion of the full group. -/
abbrev octRot := orientation.ker
abbrev tetraRot := alternatingGroup (Fin 4)

instance (p : octFull) : Decidable (p ∈ octRot) :=
  inferInstanceAs (Decidable (orientation p = 1))

/-- The signed permutation matrix in the positive coordinate basis. -/
def signedMatrix (p : octFull) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun row col => if axis (p.val (positive col)) = row then
    (if (p.val (positive col)).val < 3 then 1 else -1) else 0

attribute [local instance] fintypePerm

set_option maxRecDepth 65536 in
/-- The orientation character is the actual Cartesian determinant. -/
theorem octahedral_determinant (p : octFull) : (orientation p : ℤ) = (signedMatrix p).det := by
  rw [Matrix.det_fin_three]
  revert p
  decide +kernel

/-- Central inversion exchanges the endpoints of each coordinate axis. -/
def inversion : octFull :=
  ⟨⟨opposite, opposite, by decide, by decide⟩, fun _ => rfl⟩

private theorem inversion_central (p : octFull) : inversion * p = p * inversion :=
  Subtype.ext (Perm.ext fun x => (p.property x).symm)

private def inversionFactor (u : ℤˣ) : octFull := if u = 1 then 1 else inversion

private theorem factor_sign (u : ℤˣ) : orientation (inversionFactor u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private theorem factor_square (u : ℤˣ) : inversionFactor u * inversionFactor u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- The full octahedral group splits as rotations times the two central
operations (identity and inversion), parametrized by the integer units. -/
def octahedralProduct : octRot × ℤˣ ≃* octFull where
  toFun a := a.1.val * inversionFactor a.2
  invFun p := (⟨p * inversionFactor (orientation p), by
    change orientation (_ * _) = 1
    rw [map_mul, factor_sign]
    rcases Int.units_eq_one_or (orientation p) with h | h <;> rw [h] <;> decide⟩, orientation p)
  left_inv := by
    rintro ⟨r,u⟩
    have hr : orientation r.val = 1 := r.property
    apply Prod.ext
    · apply Subtype.ext
      change (r.val * inversionFactor u) * inversionFactor (orientation (_ * _)) = _
      rw [map_mul, hr, one_mul, factor_sign, mul_assoc, factor_square, mul_one]
    · change orientation (_ * _) = _
      rw [map_mul, hr, one_mul, factor_sign]
  right_inv p := by
    change (p * _) * _ = p
    rw [mul_assoc, factor_square, mul_one]
  map_mul' := by
    rintro ⟨r,u⟩ ⟨s,v⟩
    have mulFactor : inversionFactor (u*v) = inversionFactor u * inversionFactor v := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;> decide
    have comm : inversionFactor u * s.val = s.val * inversionFactor u := by
      unfold inversionFactor
      split
      · simp
      · exact inversion_central _
    change (r.val * s.val) * inversionFactor (u*v) = (r.val * inversionFactor u) * (s.val * inversionFactor v)
    rw [mulFactor]
    simp only [mul_assoc, ← mul_assoc (inversionFactor u) s.val, comm]

private def cycleProfile {n : ℕ} (p : Perm (Fin n)) : Multiset ℕ :=
  let : DecidableRel (Perm.SameCycle.setoid p).r := Perm.instDecidableRelSameCycle p
  Finset.univ.val.map fun q : Cycles p =>
    (Finset.univ.filter fun x => cycleOf p x = q).card

/-- The multiset of cycle lengths includes all singleton sites. -/
def octahedralClassSignature (p : octFull) := (orientation p, cycleProfile p.val)

private def conjugates (p : octFull) := Finset.univ.image fun g : octFull => g * p * g⁻¹

/-- The images of the three positive endpoints determine a signed permutation. -/
private def endpoints (p : octFull) := (p.val 0, p.val 1, p.val 2)

private theorem endpoints_injective : Function.Injective endpoints := by
  intro p q h
  simp only [endpoints, Prod.mk.injEq] at h
  obtain ⟨h₀, h₁, h₂⟩ := h
  apply Subtype.ext
  apply Perm.ext
  intro x
  have hpos (i : Fin 3) : p.val (positive i) = q.val (positive i) := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  rcases axis_cases x with hx | hx
  · rw [← hx, hpos]
  · rw [← hx, p.property, q.property, hpos]

/-- Choose one representative of each signed cycle type on the three axes. -/
private def classReps : Finset octFull :=
  Finset.univ.filter fun p =>
    endpoints p ∈ ([(0, 1, 2), (0, 1, 5), (0, 4, 5), (3, 4, 5),
      (0, 2, 1), (0, 2, 4), (3, 2, 1), (3, 2, 4), (1, 2, 0), (1, 2, 3)] :
      List (Fin 6 × Fin 6 × Fin 6))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem conjugate_partition (p : octFull) :
    conjugates p = Finset.univ.filter fun q => octahedralClassSignature q = octahedralClassSignature p := by
  -- Compare each representative's conjugates with its signature fibre once.
  have checks :
      (∀ a : octFull, ∃ r ∈ classReps, octahedralClassSignature a = octahedralClassSignature r) ∧
      (∀ r ∈ classReps, (Finset.univ.image fun g : octFull => endpoints (g * r * g⁻¹)) =
        (Finset.univ.filter fun q => octahedralClassSignature q = octahedralClassSignature r).image
          endpoints) := by
    decide +kernel
  obtain ⟨r, hr, hp⟩ := checks.1 p
  have classOf (q : octFull) : IsConj r q ↔ octahedralClassSignature q = octahedralClassSignature r := by
    have he : conjugates r = Finset.univ.filter fun a =>
        octahedralClassSignature a = octahedralClassSignature r := by
      apply Finset.image_injective endpoints_injective
      rw [conjugates, Finset.image_image]
      exact checks.2 r hr
    simpa [isConj_iff, conjugates] using Finset.ext_iff.mp he q
  have h := (classOf p).mpr hp
  ext q
  simp only [conjugates, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
    ← isConj_iff, hp, ← classOf]
  exact ⟨h.trans, h.symm.trans⟩

/-- Within each orientation coset the five listed cycle types distinguish
the actual conjugacy classes of the full octahedral group. -/
theorem octahedral_conjugacy (p q : octFull) :
    (∃ g : octFull, g * p * g⁻¹ = q) ↔ octahedralClassSignature q = octahedralClassSignature p := by
  have he := Finset.ext_iff.mp (conjugate_partition p) q
  simpa [conjugates] using he

private def term {R : Type*} [CommMonoid R] (s : ℕ → R) (m : Multiset ℕ) := (m.map s).prod

private theorem profile_correct {n : ℕ} {R : Type*} [CommMonoid R] (p : Perm (Fin n)) (s : ℕ → R) :
    cycleMonomial p s = term s (cycleProfile p) := by
  let : DecidableRel (Perm.SameCycle.setoid p).r := Perm.instDecidableRelSameCycle p
  have h (q : Cycles p) : cycleLength p q = (Finset.univ.filter fun x => cycleOf p x = q).card := by
    rw [cycleLength, Fintype.card_subtype]
  simp_rw [cycleMonomial, h]
  unfold term cycleProfile
  simp only [Finset.prod, Multiset.map_map, Function.comp_def]
  congr!

private def inventory {G : Type*} [Fintype G] {n : ℕ} (ρ : G → Perm (Fin n)) :=
  Finset.univ.val.map fun g => cycleProfile (ρ g)

private theorem inventory_sum {G R : Type*} [Fintype G] [CommSemiring R] {n : ℕ}
    (ρ : G → Perm (Fin n)) (s : ℕ → R) :
    (∑ g, cycleMonomial (ρ g) s) = ((inventory ρ).map (term s)).sum := by
  simp only [profile_correct, inventory, Finset.sum, Multiset.map_map, Function.comp_def]


private abbrev Table := List (ℕ × List ℕ)
private def tetraProper : Table := [(1, [1, 1, 1, 1]), (8, [1, 3]), (3, [2, 2])]
private def tetraImproper : Table := [(6, [1, 1, 2]), (6, [4])]
private def octProper : Table :=
  [(1, [1, 1, 1, 1, 1, 1]), (6, [1, 1, 4]), (3, [1, 1, 2, 2]), (8, [3, 3]), (6, [2, 2, 2])]
private def octImproper : Table :=
  [(1, [2, 2, 2]), (6, [2, 4]), (3, [1, 1, 1, 1, 2]), (8, [6]), (6, [1, 1, 2, 2])]

private def expandTable (l : Table) : Multiset (Multiset ℕ) :=
  (l.map fun (k, m) => Multiset.replicate k (m : Multiset ℕ)).sum

private def tableSum {R : Type*} [CommSemiring R] (l : Table) (s : ℕ → R) : R :=
  (l.map fun (k, m) => (k : R) * (m.map s).prod).sum

private theorem table_correct {R : Type*} [CommSemiring R] (l : Table) (s : ℕ → R) :
    ((expandTable l).map (term s)).sum = tableSum l s := by
  induction l with
  | nil => simp [expandTable, tableSum]
  | cons a l ih =>
    rcases a with ⟨k,m⟩
    simpa [expandTable, tableSum, term, nsmul_eq_mul] using
      congrArg ((k : R) * (m.map s).prod + ·) ih

abbrev octInclusion := octFull.subtype.comp octRot.subtype

private theorem tetra_rot_types : inventory tetraRot.subtype = expandTable tetraProper := by decide +kernel
private theorem tetra_full_types : inventory (MonoidHom.id (Perm (Fin 4))) =
    expandTable (tetraProper ++ tetraImproper) := by decide +kernel

-- Check both inventories together so the kernel can share the enumeration of octFull.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem oct_types : inventory octInclusion = expandTable octProper ∧
    inventory octFull.subtype = expandTable (octProper ++ octImproper) := by
  decide +kernel

private theorem oct_rot_types : inventory octInclusion = expandTable octProper := oct_types.1
private theorem oct_full_types : inventory octFull.subtype = expandTable (octProper ++ octImproper) :=
  oct_types.2

private theorem order_of_table {G : Type*} [Fintype G] {n : ℕ}
    (ρ : G → Perm (Fin n)) {l : Table} (h : inventory ρ = expandTable l) :
    Fintype.card G = (expandTable l).card := by simpa [inventory] using congrArg Multiset.card h

theorem group_orders : Fintype.card tetraRot = 12 ∧ Fintype.card (Perm (Fin 4)) = 24 ∧
    Fintype.card octRot = 24 ∧ Fintype.card octFull = 48 :=
  ⟨order_of_table _ tetra_rot_types, order_of_table _ tetra_full_types,
    order_of_table _ oct_rot_types, order_of_table _ oct_full_types⟩

/-- The determinant-one subgroup as a subgroup of permutations of the six sites. -/
def octRotationGroup : Subgroup (Perm (Fin 6)) := octRot.map octFull.subtype

theorem octRotationGroup_characterization (p : Perm (Fin 6)) :
    p ∈ octRotationGroup ↔ ∃ hp : p ∈ octFull, (signedMatrix ⟨p, hp⟩).det = 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.property, ?_⟩
    change (signedMatrix q).det = 1
    rw [← octahedral_determinant q, show orientation q = 1 from hq]
    rfl
  · rintro ⟨hp, hd⟩
    refine ⟨⟨p,hp⟩, ?_, rfl⟩
    change orientation _ = 1
    apply Units.ext
    exact (octahedral_determinant _).trans hd

theorem octRotationGroup_order : Nat.card octRotationGroup = 24 := by
  rw [octRotationGroup, Subgroup.card_subtype, Nat.card_eq_fintype_card, group_orders.2.2.1]

theorem rotation_indices : ModelAssumptions tetraRot ∧ ModelAssumptions octRot := by
  obtain ⟨ht, hf, ho, ha⟩ := group_orders
  have t := tetraRot.index_mul_card
  have o := octRot.index_mul_card
  simp only [Nat.card_eq_fintype_card, ht, hf, ho, ha] at t o
  exact ⟨⟨by omega⟩, ⟨by omega⟩⟩

private theorem index_from_table {G R : Type*} [Group G] [Fintype G] [CommSemiring R] [Algebra ℚ R]
    {n : ℕ} (ρ : G →* Perm (Fin n)) {l : Table} (h : inventory ρ = expandTable l) (s : ℕ → R) :
    cycleIndex ρ s = algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ * tableSum l s := by
  rw [cycleIndex, inventory_sum, h, table_correct]

section Indices
variable {R : Type*} [CommSemiring R] [Algebra ℚ R] (s : ℕ → R)

theorem tetra_rotation_index : cycleIndex tetraRot.subtype s =
    algebraMap ℚ R (1/12) * (s 1 ^ 4 + 8 * (s 1 * s 3) + 3 * s 2 ^ 2) := by
  rw [index_from_table _ tetra_rot_types, group_orders.1]
  norm_num [tableSum, tetraProper]
  ring

theorem tetra_full_index : cycleIndex (MonoidHom.id (Perm (Fin 4))) s =
    algebraMap ℚ R (1/24) * (s 1 ^ 4 + 8 * (s 1 * s 3) + 3 * s 2 ^ 2 +
      6 * (s 1 ^ 2 * s 2) + 6 * s 4) := by
  rw [index_from_table _ tetra_full_types, group_orders.2.1]
  norm_num [tableSum, tetraProper, tetraImproper]
  ring

theorem oct_rotation_index : cycleIndex octInclusion s =
    algebraMap ℚ R (1/24) * (s 1 ^ 6 + 6 * (s 1 ^ 2 * s 4) + 3 * (s 1 ^ 2 * s 2 ^ 2) +
      8 * s 3 ^ 2 + 6 * s 2 ^ 3) := by
  rw [index_from_table _ oct_rot_types, group_orders.2.2.1]
  norm_num [tableSum, octProper]
  ring

theorem oct_full_index : cycleIndex octFull.subtype s =
    algebraMap ℚ R (1/48) * (s 1 ^ 6 + 6 * (s 1 ^ 2 * s 4) + 3 * (s 1 ^ 2 * s 2 ^ 2) +
      8 * s 3 ^ 2 + 6 * s 2 ^ 3 + s 2 ^ 3 + 6 * (s 2 * s 4) + 3 * (s 1 ^ 4 * s 2) +
      8 * s 6 + 6 * (s 1 ^ 2 * s 2 ^ 2)) := by
  rw [index_from_table _ oct_full_types, group_orders.2.2.2]
  norm_num [tableSum, octProper, octImproper]
  ring

end Indices


private instance (p : Perm (Fin 4)) : Decidable (p ∈ tetraRot) :=
  inferInstanceAs (Decidable (Perm.sign p = 1))

private theorem tetra_improper_types :
    inventory (Subtype.val : {p : Perm (Fin 4) // p ∉ tetraRot} → _) = expandTable tetraImproper := by
  decide +kernel

theorem tetra_reflection_index {R : Type*} [CommSemiring R] [Algebra ℚ R] (s : ℕ → R) :
    algebraMap ℚ R (1/12) * (∑ p : {p : Perm (Fin 4) // p ∉ tetraRot}, cycleMonomial p.val s) =
    algebraMap ℚ R (1/2) * (s 1 ^ 2 * s 2 + s 4) := by
  rw [inventory_sum Subtype.val, tetra_improper_types, table_correct]
  have h : algebraMap ℚ R (1/2) = algebraMap ℚ R (1/12) * 6 := by
    have hn : algebraMap ℚ R (6 : ℚ) = 6 := map_natCast (algebraMap ℚ R) 6
    rw [← hn, ← map_mul]
    norm_num
  rw [h]
  norm_num [tableSum, tetraImproper]
  ring

section Compositions
open MvPolynomial
attribute [local instance] colourAction
variable {G S C : Type*} [Group G] [MulAction G S] [Fintype S] [Fintype C]

/-- The exponent of each ligand variable is its site multiplicity. -/
noncomputable def content (f : S → C) : C →₀ ℕ := ∑ i, Finsupp.single (f i) 1

omit [Fintype C] in
private theorem content_invariant (g : G) (f : S → C) : content (g • f) = content f :=
  Equiv.sum_comp (toPermHom G S g⁻¹) (fun i => Finsupp.single (f i) 1)

abbrev Colourings (S : Type*) [Fintype S] {C : Type*} (d : C →₀ ℕ) :=
  {f : S → C // content f = d}

instance {d : C →₀ ℕ} : MulAction G (Colourings S d) where
  smul g f := ⟨g • f.val, (content_invariant g f.val).trans f.property⟩
  one_smul f := Subtype.ext (one_smul _ f.val)
  mul_smul g h f := Subtype.ext (mul_smul g h f.val)

private noncomputable def orbitContent (G : Type*) [Group G] [MulAction G S] :
    orbitRel.Quotient G (S → C) → (C →₀ ℕ) :=
  Quotient.lift content fun _ b ⟨g,h⟩ => h ▸ content_invariant g b

private noncomputable def compositionEquiv (G : Type*) [Group G] [MulAction G S] (d : C →₀ ℕ) :
    orbitRel.Quotient G (Colourings S d) ≃ {q : orbitRel.Quotient G (S → C) // orbitContent G q = d} :=
  Equiv.ofBijective (Quotient.lift
    (fun f : Colourings S d => (⟨Quotient.mk _ f.val, f.property⟩ : {q // orbitContent G q = d}))
    (fun _ _ ⟨g,h⟩ => Subtype.ext (Quotient.sound ⟨g, congrArg Subtype.val h⟩))) (by
      constructor
      · intro a b
        induction a using Quotient.inductionOn with
        | _ x =>
          induction b using Quotient.inductionOn with
          | _ y =>
            intro h
            obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h)
            exact Quotient.sound ⟨g, Subtype.ext hg⟩
      · rintro ⟨q,h⟩
        induction q using Quotient.inductionOn with
        | _ f => exact ⟨Quotient.mk _ ⟨f,h⟩, rfl⟩)

attribute [local instance] Classical.propDecidable

/-- The coefficient of the Pólya inventory is the number of actual orbits
of colourings with the prescribed composition. -/
theorem composition_coefficient (G : Type*) [Group G] [Fintype G] [MulAction G S] (d : C →₀ ℕ) :
    (cycleIndex (toPermHom G S) (fun j => ∑ c : C, (X c : MvPolynomial C ℚ) ^ j)).coeff d =
      Nat.card (orbitRel.Quotient G (Colourings S d)) := by
  classical
  rw [← polya_enumeration, coeff_sum, Nat.card_congr (compositionEquiv G d),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro o _
  induction o using Quotient.inductionOn with
  | _ f =>
    change (∏ i, (X (f i) : MvPolynomial C ℚ)).coeff d = _
    have hw : (∏ i, (X (f i) : MvPolynomial C ℚ)) = monomial (content f) 1 := by
      simpa [content, MvPolynomial.X] using
        (monomial_sum_one (R := ℚ) Finset.univ (fun i => Finsupp.single (f i) 1)).symm
    rw [hw, coeff_monomial]
    change _ = ((if content f = d then 1 else 0 : ℕ) : ℚ)
    split <;> norm_num

end Compositions


section Extraction
open MvPolynomial

private def termCoeff {k : ℕ} : List ℕ → (Fin k → ℕ) → ℕ
  | [], d => if ∀ c, d c = 0 then 1 else 0
  | j :: js, d => ∑ c, if j ≤ d c then
      termCoeff js (fun i => d i - if c = i then j else 0) else 0

private def tableCoeff {k : ℕ} (l : Table) (d : Fin k → ℕ) : ℕ :=
  (l.map fun (n,m) => n * termCoeff m d).sum

private noncomputable def powerSum (k j : ℕ) : MvPolynomial (Fin k) ℚ := ∑ c, X c ^ j

private theorem coeff_term {k : ℕ} (js : List ℕ) (d : Fin k →₀ ℕ) :
    ((js.map (powerSum k)).prod).coeff d = termCoeff js d := by
  classical
  induction js generalizing d with
  | nil =>
    simp only [List.map_nil, List.prod_nil, coeff_one, termCoeff]
    have h : 0 = d ↔ ∀ c, d c = 0 := by simp [Finsupp.ext_iff, eq_comm]
    by_cases hz : 0 = d <;> simp_all
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, powerSum, Finset.sum_mul, coeff_sum,
      X_pow_eq_monomial, coeff_monomial_mul', Finsupp.single_le_iff, one_mul, termCoeff, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs
    · have hd : ⇑(d - Finsupp.single c j) = fun i => d i - if c = i then j else 0 := by
        funext i
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      exact (ih (d - Finsupp.single c j)).trans (by rw [hd])
    · simp

private theorem coeff_table {k : ℕ} (l : Table) (d : Fin k →₀ ℕ) :
    (tableSum l (powerSum k)).coeff d = tableCoeff l d := by
  induction l with
  | nil => simp [tableSum, tableCoeff]
  | cons a l ih =>
    obtain ⟨n,js⟩ := a
    change ((n : MvPolynomial (Fin k) ℚ) * _ + tableSum l _).coeff d = ((n * _ + tableCoeff l d : ℕ) : ℚ)
    have addCoeff (p q : MvPolynomial (Fin k) ℚ) : (p + q).coeff d = p.coeff d + q.coeff d := rfl
    rw [addCoeff, ← C_eq_natCast, coeff_C_mul, coeff_term, ih, Nat.cast_add, Nat.cast_mul]

private theorem extracted_count {G : Type*} [Group G] [Fintype G] {n k : ℕ}
    [MulAction G (Fin n)] {l : Table} (h : inventory (toPermHom G (Fin n)) = expandTable l)
    (d : Fin k →₀ ℕ) :
    Fintype.card G * Nat.card (orbitRel.Quotient G (Colourings (Fin n) d)) = tableCoeff l d := by
  have he := composition_coefficient (S := Fin n) G d
  change (cycleIndex (toPermHom G (Fin n)) (powerSum k)).coeff d = _ at he
  rw [index_from_table _ h, algebraMap_eq, coeff_C_mul, coeff_table] at he
  have hn : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  exact_mod_cast (show (Fintype.card G : ℚ) * Nat.card (orbitRel.Quotient G (Colourings (Fin n) d)) =
    tableCoeff l d from by rw [← he]; field_simp)
end Extraction

attribute [local instance] Classical.propDecidable

/-- Counts for a fixed composition, in the order rotation orbits, full orbits,
achiral patterns and enantiomeric pairs. -/
structure PatternCounts {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (H : Subgroup G) (rotations fullSymmetry achiral pairs : ℕ) : Prop where
  rotation_count : Nat.card (orbitRel.Quotient H X) = rotations
  full_count : Nat.card (orbitRel.Quotient G X) = fullSymmetry
  achiral_count : achiralCount (X := X) H = achiral
  pair_count : pairCount (X := X) H = pairs

private theorem counts_of_orbits {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (H : Subgroup G) (M : ModelAssumptions H) {r f a e : ℕ}
    (hr : Nat.card (orbitRel.Quotient H X) = r) (hf : Nat.card (orbitRel.Quotient G X) = f)
    (ha : 2 * f - r = a) (he : r - f = e) : PatternCounts (X := X) H r f a e := by
  obtain ⟨hp, hA, _⟩ := stereoisomer_counts X H M
  simp only [Chemlib.Structure.BurnsideOrbits.orbitCount, ← Nat.card_eq_fintype_card, hr, hf] at hp hA
  exact ⟨hr, hf, hA.trans ha, hp.trans he⟩

noncomputable abbrev degree {k : ℕ} (d : Fin k → ℕ) := Finsupp.equivFunOnFinite.symm d

abbrev TetraCounts {k : ℕ} (d : Fin k → ℕ) :=
  PatternCounts (X := Colourings (Fin 4) (degree d)) tetraRot
abbrev OctCounts {k : ℕ} (d : Fin k → ℕ) :=
  PatternCounts (X := Colourings (Fin 6) (degree d)) octRot

private theorem tetra_extract {k : ℕ} (d : Fin k → ℕ) {r f a e : ℕ}
    (hr : 12 * r = tableCoeff tetraProper d) (hf : 24 * f = tableCoeff (tetraProper ++ tetraImproper) d)
    (ha : 2 * f - r = a) (he : r - f = e) : TetraCounts d r f a e := by
  apply counts_of_orbits _ rotation_indices.1 _ _ ha he
  · have h := extracted_count (G := tetraRot) tetra_rot_types (degree d)
    rw [group_orders.1] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (h.trans hr.symm)
  · have h := extracted_count (G := Perm (Fin 4)) tetra_full_types (degree d)
    rw [group_orders.2.1] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) (h.trans hf.symm)

private theorem oct_extract {k : ℕ} (d : Fin k → ℕ) {r f a e : ℕ}
    (hr : 24 * r = tableCoeff octProper d) (hf : 48 * f = tableCoeff (octProper ++ octImproper) d)
    (ha : 2 * f - r = a) (he : r - f = e) : OctCounts d r f a e := by
  apply counts_of_orbits _ rotation_indices.2 _ _ ha he
  · have h := extracted_count (G := octRot) oct_rot_types (degree d)
    rw [group_orders.2.2.1] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) (h.trans hr.symm)
  · have h := extracted_count (G := octFull) oct_full_types (degree d)
    rw [group_orders.2.2.2] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 48) (h.trans hf.symm)

/-- The rotation contribution also occurs in the full inventory. -/
private theorem oct_extract_split {k : ℕ} (d : Fin k → ℕ) {r f a e : ℕ}
    (hr : 24 * r = tableCoeff octProper d) (hi : 48 * f = 24 * r + tableCoeff octImproper d)
    (ha : 2 * f - r = a) (he : r - f = e) : OctCounts d r f a e := by
  apply oct_extract d hr _ ha he
  rw [hi, hr]
  simp only [tableCoeff, List.map_append, List.sum_append]

/-- All five multiplicity partitions of four tetrahedral sites. -/
theorem tetrahedral_compositions :
    TetraCounts ![4] 1 1 1 0 ∧ TetraCounts ![3, 1] 1 1 1 0 ∧ TetraCounts ![2, 2] 1 1 1 0 ∧
    TetraCounts ![2, 1, 1] 1 1 1 0 ∧ TetraCounts ![1, 1, 1, 1] 2 1 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply tetra_extract <;> decide

/-- Binary ligand inventories from zero through six ligands of the second type. -/
def binaryCounts : Fin 7 → ℕ := ![1, 1, 2, 2, 2, 1, 1]

theorem octahedral_binary (m : Fin 7) :
    OctCounts ![6 - m.val, m.val] (binaryCounts m) (binaryCounts m) (binaryCounts m) 0 := by
  fin_cases m <;> apply oct_extract_split <;> decide

private theorem six_distinct_ligands : OctCounts ![1, 1, 1, 1, 1, 1] 30 15 0 15 := by
  apply oct_extract_split <;> decide +kernel

theorem octahedral_multiligand :
    OctCounts ![2, 2, 2] 6 5 4 1 ∧ OctCounts ![2, 2, 1, 1] 8 6 4 2 ∧
    OctCounts ![1, 1, 1, 1, 1, 1] 30 15 0 15 := by
  refine ⟨?_, ?_, six_distinct_ligands⟩ <;> apply oct_extract_split <;> decide


section Palettes
attribute [local instance] colourAction

/-- In the tetrahedral site action, singleton fibres are exactly the
configurations superimposable on their spatial mirror image. -/
theorem tetrahedral_spatial_fibre {C : Type*} [Fintype C] (f : Fin 4 → C) :
    multiplicity tetraRot (fullOrbit (G := Perm (Fin 4)) f) = 1 ↔
      ChiralityCriterion.Achiral (ChiralityCriterion.tetrahedron f) := by
  classical
  rw [mirror_multiplicity _ rotation_indices.1, tetrahedral_achiral_iff]
  have criterion : (∃ g : Perm (Fin 4), g ∉ tetraRot ∧ g • f = f) ↔ ¬ Function.Injective f := by
    constructor
    · rintro ⟨g, hg, hfix⟩ hinj
      have he : ∀ i, f (g i) = f i := (fixedColouring_iff g f).mp hfix
      have hg1 : g = 1 := Perm.ext fun i => hinj (he i)
      exact hg (hg1 ▸ tetraRot.one_mem)
    · intro hi
      unfold Function.Injective at hi
      push Not at hi
      obtain ⟨i,j,he,hn⟩ := hi
      refine ⟨swap i j, by simp [tetraRot, Perm.sign_swap hn], (fixedColouring_iff _ f).mpr ?_⟩
      intro k
      change f (swap i j k) = f k
      by_cases hk : k = i
      · simpa [hk] using he.symm
      by_cases hj : k = j
      · simpa [hj] using he
      · rw [swap_apply_of_ne_of_ne hk hj]
  split_ifs with h
  · exact iff_of_true rfl (criterion.mp h)
  · exact iff_of_false (by decide) (fun hn => h (criterion.mpr hn))

/-- In this all-cis colouring the two sites carrying each ligand type are adjacent. -/
def allCis : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

theorem octahedral_all_cis_pair :
    content allCis = degree ![2, 2, 2] ∧ (∀ x, allCis x ≠ allCis (opposite x)) ∧
    multiplicity octRot (fullOrbit (G := octFull) allCis) = 2 := by
  refine ⟨?_, by decide, ?_⟩
  · ext c
    fin_cases c <;> simp [content, allCis, degree, Fin.sum_univ_succ]
  · have h : ¬ ∃ p : octFull, p ∉ octRot ∧ ∀ i, allCis (p.val i) = allCis i := by decide +kernel
    rw [mirror_multiplicity _ rotation_indices.2]
    split_ifs with he
    · obtain ⟨p, hp, hf⟩ := he
      exact (h ⟨p, hp, (fixedColouring_iff p allCis).mp hf⟩).elim
    · rfl

private theorem choose_four (k : ℕ) :
    (k.choose 4 : ℚ) = k * ((k : ℚ) - 1) * ((k : ℚ) - 2) * ((k : ℚ) - 3) / 24 := by
  obtain h | h := lt_or_ge k 3
  · interval_cases k <;> norm_num [Nat.choose]
  · have he := congrArg (Nat.cast : ℕ → ℚ) (Nat.descFactorial_eq_factorial_mul_choose k 4)
    norm_num [Nat.descFactorial_succ, Nat.cast_sub (show 3 ≤ k from h),
      Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 1 ≤ k by omega)] at he
    linarith

/-- Tetrahedral counts with an unrestricted palette of k distinct colours. -/
theorem tetrahedral_palette (k : ℕ) :
    (Chemlib.Structure.BurnsideOrbits.orbitCount tetraRot (Fin 4 → Fin k) : ℚ) = (k ^ 4 + 11 * k ^ 2) / 12 ∧
    Chemlib.Structure.BurnsideOrbits.orbitCount (Perm (Fin 4)) (Fin 4 → Fin k) = (k + 3).choose 4 ∧
    (achiralCount (X := Fin 4 → Fin k) tetraRot : ℚ) = (k ^ 3 + k) / 2 ∧
    pairCount (X := Fin 4 → Fin k) tetraRot = k.choose 4 := by
  have hr := cycleIndex_uniform (G := tetraRot) (X := Fin 4) (R := ℚ) (Fin k)
  have hf := cycleIndex_uniform (G := Perm (Fin 4)) (X := Fin 4) (R := ℚ) (Fin k)
  change _ = cycleIndex tetraRot.subtype _ at hr
  change _ = cycleIndex (MonoidHom.id (Perm (Fin 4))) _ at hf
  rw [tetra_rotation_index] at hr
  rw [tetra_full_index] at hf
  simp only [Fintype.card_fin, Algebra.algebraMap_self_apply] at hr hf
  obtain ⟨h1,h2⟩ := orbit_decomposition (Fin 4 → Fin k) tetraRot rotation_indices.1
  have e1 := congrArg (Nat.cast : ℕ → ℚ) h1
  have e2 := congrArg (Nat.cast : ℕ → ℚ) h2
  push_cast at e1 e2
  simp only [Chemlib.Structure.BurnsideOrbits.orbitCount, ← Nat.card_eq_fintype_card] at hr hf e1 e2 ⊢
  refine ⟨by linear_combination hr, ?_, by linear_combination 2*hf - hr + e1 - 2*e2, ?_⟩
  · apply Nat.cast_injective (R := ℚ)
    rw [choose_four]
    push_cast
    linear_combination hf
  · apply Nat.cast_injective (R := ℚ)
    rw [choose_four]
    linear_combination hr - hf - e1 + e2

/-- For a ligand present twice an opposite pair is trans. For a ligand
present three times an opposite pair is meridional. In their absence the
two sites are cis or the three sites form a face, respectively. -/
def containsOppositePair (f : Fin 6 → Fin 2) (c : Fin 2) : Prop :=
  ∃ i, f i = c ∧ f (opposite i) = c

/-- Place colour c at site 0 and either its neighbour 1 or its opposite 3.
A third occurrence occupies site 2. -/
private def binaryForm (c : Fin 2) (n : ℕ) (paired : Bool) (i : Fin 6) : Fin 2 :=
  if i = 0 ∨ i = (if paired then 3 else 1) ∨ (n = 3 ∧ i = 2) then c else c + 1

set_option maxRecDepth 65536 in
private theorem binary_normalize (c : Fin 2) (f : Fin 6 → Fin 2)
    (hf : (Finset.univ.filter fun i => f i = c).card ∈ ({2, 3} : Finset ℕ)) :
    ∃ r : octRot, ∀ i, f (r.val.val i) =
      binaryForm c (Finset.univ.filter fun j => f j = c).card
        (decide (∃ j, f j = c ∧ f (opposite j) = c)) i := by
  revert c f
  decide +kernel

theorem octahedral_binary_geometry (c : Fin 2) (f g : Fin 6 → Fin 2)
    (hf : (Finset.univ.filter fun i => f i = c).card ∈ ({2, 3} : Finset ℕ))
    (hg : (Finset.univ.filter fun i => f i = c).card = (Finset.univ.filter fun i => g i = c).card) :
    (∃ r : octRot, ∀ i, f (r.val.val i) = g i) ↔
      (containsOppositePair f c ↔ containsOppositePair g c) := by
  unfold containsOppositePair
  revert c f g
  as_aux_lemma =>
    intro c f g hf hg
    constructor
    · rintro ⟨r, hr⟩
      constructor
      · rintro ⟨i, hi, ho⟩
        obtain ⟨j, rfl⟩ := r.val.val.surjective i
        exact ⟨j, (hr j).symm.trans hi, by rw [← hr, r.val.property, ho]⟩
      · rintro ⟨i, hi, ho⟩
        exact ⟨r.val.val i, (hr i).trans hi, by rw [← r.val.property, hr, ho]⟩
    · intro h
      obtain ⟨r, hr⟩ := binary_normalize c f hf
      obtain ⟨s, hs⟩ := binary_normalize c g (hg ▸ hf)
      refine ⟨r * s⁻¹, fun i => ?_⟩
      obtain ⟨j, rfl⟩ := s.val.val.surjective i
      change f (r.val.val (s.val.val.symm (s.val.val j))) = _
      rw [Equiv.symm_apply_apply, hr, hs, hg, decide_eq_decide.mpr h]

/-- All ten unrestricted binary octahedral patterns are achiral. -/
theorem octahedral_binary_total :
    PatternCounts (X := Fin 6 → Fin 2) octRot 10 10 10 0 := by
  apply counts_of_orbits _ rotation_indices.2 _ _ (by decide) (by decide)
  · have h := cycleIndex_uniform (G := octRot) (X := Fin 6) (R := ℚ) (Fin 2)
    change _ = cycleIndex octInclusion _ at h
    rw [oct_rotation_index] at h
    conv_rhs at h => simp only [Fintype.card_fin, Algebra.algebraMap_self_apply]; norm_num
    simp only [Chemlib.Structure.BurnsideOrbits.orbitCount, ← Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  · have h := cycleIndex_uniform (G := octFull) (X := Fin 6) (R := ℚ) (Fin 2)
    change _ = cycleIndex octFull.subtype _ at h
    rw [oct_full_index] at h
    conv_rhs at h => simp only [Fintype.card_fin, Algebra.algebraMap_self_apply]; norm_num
    simp only [Chemlib.Structure.BurnsideOrbits.orbitCount, ← Nat.card_eq_fintype_card] at h
    exact_mod_cast h
end Palettes

end FormalChem.Structure.StereoisomerCounting
