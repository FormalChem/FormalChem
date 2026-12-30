module

public import Chemlib.Structure.PolyaEnumeration
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Basic

/-! # Signed axis permutations and colourings with fixed multiplicities

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.StereoisomerCounting

open Equiv MulAction Chemlib.Structure.PolyaEnumeration
open scoped BigOperators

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

/-- Axis containing a given site. -/
def axis (x : Fin 6) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩
/-- Positive endpoint of a coordinate axis. -/
def positive (a : Fin 3) : Fin 6 := a.castLE (by decide)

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
  map_mul' p q := by exact Perm.ext fun a => (axis_map p (q.val (positive a))).symm

/-- Determinant of a signed permutation. The sign on six endpoints records
the parity of sign flips (an exchange of coordinate axes exchanges two pairs). -/
def orientation : octFull →* ℤˣ :=
  (Perm.sign.comp octFull.subtype) * (Perm.sign.comp axisAction)

/-- Proper octahedral symmetries, embedded via the inclusion of the full group. -/
abbrev octRot := orientation.ker
/-- Tetrahedral rotation action. -/
abbrev tetraRot := alternatingGroup (Fin 4)

instance (p : octFull) : Decidable (p ∈ octRot) :=
  inferInstanceAs (Decidable (orientation p = 1))

/-- The signed permutation matrix in the positive coordinate basis. -/
def signedMatrix (p : octFull) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun row col => if axis (p.val (positive col)) = row then
    (if (p.val (positive col)).val < 3 then 1 else -1) else 0

attribute [local instance] fintypePerm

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
@[no_expose] def octahedralProduct : octRot × ℤˣ ≃* octFull where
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
      rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl |
        rfl <;> decide
    have comm : inversionFactor u * s.val = s.val * inversionFactor u := by
      unfold inversionFactor
      split
      · simp
      · exact inversion_central _
    change (r.val * s.val) * inversionFactor (u*v) = (r.val * inversionFactor u) * (s.val *
      inversionFactor v)
    rw [mulFactor]
    simp only [mul_assoc, ← mul_assoc (inversionFactor u) s.val, comm]

section Compositions
open MvPolynomial
attribute [local instance] colourAction
variable {G S C : Type*} [Group G] [MulAction G S] [Fintype S] [Fintype C]

/-- The exponent of each ligand variable is its site multiplicity. -/
noncomputable def content (f : S → C) : C →₀ ℕ := ∑ i, Finsupp.single (f i) 1

omit [Fintype C] in
private theorem content_invariant (g : G) (f : S → C) : content (g • f) = content f :=
  Equiv.sum_comp (toPermHom G S g⁻¹) (fun i => Finsupp.single (f i) 1)

/-- Assignments of colors to sites. -/
abbrev Colourings (S : Type*) [Fintype S] {C : Type*} (d : C →₀ ℕ) :=
  {f : S → C // content f = d}

instance {d : C →₀ ℕ} : MulAction G (Colourings S d) where
  smul g f := ⟨g • f.val, by exact (content_invariant g f.val).trans f.property⟩
  one_smul f := Subtype.ext (one_smul _ f.val)
  mul_smul g h f := Subtype.ext (mul_smul g h f.val)

private noncomputable def orbitContent (G : Type*) [Group G] [MulAction G S] :
    orbitRel.Quotient G (S → C) → (C →₀ ℕ) :=
  Quotient.lift content fun _ b ⟨g,h⟩ => h ▸ content_invariant g b

private noncomputable def compositionEquiv (G : Type*) [Group G] [MulAction G S] (d : C →₀ ℕ) :
    orbitRel.Quotient G (Colourings S d) ≃ {q : orbitRel.Quotient G (S → C) // orbitContent G q =
      d} :=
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
    by_cases hfd : content f = d
    · simp [hfd]
    · have hfd' : ¬ d = content f := fun h => hfd (Eq.symm h)
      simp [hfd, hfd']

end Compositions

end FormalChem.Structure.StereoisomerCounting
