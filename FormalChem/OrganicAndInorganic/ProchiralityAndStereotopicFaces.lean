module

public import FormalChem.Structure.Stereochemistry
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Stereotopic ligands and the replacement test

Four sites form a rigid nondegenerate tetrahedral frame. The subgroup G records
admissible rigid operations of the surrounding scaffold in site coordinates.
Ligand labels impose an additional symmetry restriction. A fresh isotopic tag
retains the original ligand identity. K describes constitutional relabellings;
for the classification it contains G. This distinction excludes constitutional
isomers from the diastereomer class.

A local prochiral centre admits an improper parent symmetry and one tag suffices
to distinguish all four ligands. Chirality of the whole tagged scaffold alone
is a weaker condition. Face coordinates list a viewing point and the three
face ligands in priority order, with axes chosen so positive volume denotes Re.

## ProchiralityModel

1. `ProchiralityModel` requires mirror superposability of the parent under the chosen operation
   group and injective labels after marking the selected site.
2. Site permutations encode allowed motions and a distinct marker records a single substitution.
3. This is a discrete symmetry criterion with no dimensionless tolerance for near symmetry.
4. Unresolved labels after substitution can retain an improper symmetry and prevent chirality.
5. `marked_match_iff` reduces marked matching to parent matching and site transfer for any
   labels.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces

open Equiv
open FormalChem.Structure.Stereochemistry

/-- Index of a substituent site. -/
abbrev Site := Fin 4
/-- Permutation acting on sites. -/
abbrev Operation := Perm Site

variable {L : Type*}

/-- Reading a placement after moving each source site to its target. -/
def Matches {A : Type*} (g : Operation) (a b : Site → A) : Prop :=
  ∀ k, b (g k) = a k

/-- An isotope marker preserves the identity of the unmarked ligand. -/
def marked (l : Site → L) (i k : Site) : L × Bool := (l k, decide (k = i))

/-- Proper superposition with the target frame placed by v in space. -/
def Superposable {A : Type*} (G : Subgroup Operation) (v : Operation)
    (a b : Site → A) : Prop :=
  ∃ g ∈ G, Matches g a b ∧ Perm.sign (v * g) = 1

/-- A reference mirror of the complete target frame. -/
def mirror : Operation := Equiv.swap 0 1

/-- Transfer of two sites by a label-preserving scaffold operation. -/
def Transfers (G : Subgroup Operation) (l : Site → L) (i j : Site) (g : Operation) : Prop :=
  g ∈ G ∧ Matches g l l ∧ g i = j

/-- Marked sites equivalent under proper symmetry. -/
def Homotopic (G : Subgroup Operation) (l : Site → L) (i j : Site) : Prop :=
  Superposable G 1 (marked l i) (marked l j)

/-- Marked sites related as nonsuperposable mirror images. -/
def Enantiotopic (G : Subgroup Operation) (l : Site → L) (i j : Site) : Prop :=
  Superposable G mirror (marked l i) (marked l j) ∧ ¬ Homotopic G l i j

/-- Same tagged constitution, with neither direct nor mirror superposition. -/
def Diastereotopic (G K : Subgroup Operation) (l : Site → L) (i j : Site) : Prop :=
  (∃ g ∈ K, Matches g (marked l i) (marked l j)) ∧
    ¬ Homotopic G l i j ∧ ¬ Superposable G mirror (marked l i) (marked l j)

/-- Matching marked configurations requires transport of the marked site. -/
theorem marked_match_iff (l : Site → L) (i j : Site) (g : Operation) :
    Matches g (marked l i) (marked l j) ↔ Matches g l l ∧ g i = j := by
  constructor
  · intro h
    exact ⟨fun k => congrArg Prod.fst (h k), by simpa [marked] using congrArg Prod.snd (h i)⟩
  · rintro ⟨h, rfl⟩ k
    simp [marked, h k]

/-- Proper site transfer characterizes homotopicity. -/
theorem homotopic_iff_proper (G : Subgroup Operation) (l : Site → L) (i j : Site) :
    Homotopic G l i j ↔ ∃ g, Transfers G l i j g ∧ Perm.sign g = 1 := by
  simp only [Homotopic, Superposable, one_mul, marked_match_iff, Transfers]
  grind

private theorem sign_mirror : Perm.sign mirror = -1 := Perm.sign_swap (by decide)

/-- Improper transfer characterizes mirror superposition. -/
theorem mirror_superposition_iff_improper (G : Subgroup Operation) (l : Site → L)
    (i j : Site) (r : Operation) (hr : Perm.sign r = -1) :
    Superposable G r (marked l i) (marked l j) ↔
      ∃ g, Transfers G l i j g ∧ Perm.sign g = -1 := by
  simp only [Superposable, Transfers, marked_match_iff, map_mul, hr, neg_one_mul,
    neg_eq_iff_eq_neg]
  grind

/-- Enantiotopic sites admit only improper transfers. -/
theorem enantiotopic_iff_improper_only (G : Subgroup Operation) (l : Site → L) (i j : Site) :
    Enantiotopic G l i j ↔ (∃ g, Transfers G l i j g) ∧
      (∀ g, Transfers G l i j g → Perm.sign g = -1) := by
  rw [Enantiotopic, mirror_superposition_iff_improper G l i j mirror sign_mirror,
    homotopic_iff_proper]
  constructor
  · rintro ⟨⟨g, hg, _⟩, hn⟩
    refine ⟨⟨g, hg⟩, fun f hf => (Int.units_eq_one_or _).resolve_left ?_⟩
    exact fun he => hn ⟨f, hf, he⟩
  · rintro ⟨⟨g, hg⟩, h⟩
    exact ⟨⟨g, hg, h g hg⟩, fun ⟨f, hf, he⟩ => by simpa [he] using h f hf⟩

/-- Orbit criterion for diastereotopic sites. -/
theorem diastereotopic_iff_separate_orbits (G K : Subgroup Operation) (l : Site → L)
    (i j : Site) : Diastereotopic G K l i j ↔
      (∃ g, Transfers K l i j g) ∧ ¬ ∃ g, Transfers G l i j g := by
  simp only [Diastereotopic, marked_match_iff, homotopic_iff_proper,
    mirror_superposition_iff_improper G l i j mirror sign_mirror]
  constructor
  · rintro ⟨⟨g, hK, hl, hj⟩, hp, hm⟩
    refine ⟨⟨g, hK, hl, hj⟩, fun ⟨f, hf⟩ => ?_⟩
    rcases Int.units_eq_one_or (Perm.sign f) with h | h
    · exact hp ⟨f, hf, h⟩
    · exact hm ⟨f, hf, h⟩
  · rintro ⟨⟨g, hK, hl, hj⟩, hn⟩
    exact ⟨⟨g, hK, hl, hj⟩, fun ⟨f, hf, _⟩ => hn ⟨f, hf⟩,
      fun ⟨f, hf, _⟩ => hn ⟨f, hf⟩⟩

/-- Exactly one outcome for a pair of constitutionally equivalent sites. -/
theorem replacement_trichotomy (G K : Subgroup Operation) (l : Site → L) (i j : Site)
    (hk : ∃ g, Transfers K l i j g) :
    (Homotopic G l i j ∧ ¬ Enantiotopic G l i j ∧ ¬ Diastereotopic G K l i j) ∨
    (Enantiotopic G l i j ∧ ¬ Homotopic G l i j ∧ ¬ Diastereotopic G K l i j) ∨
    (Diastereotopic G K l i j ∧ ¬ Homotopic G l i j ∧ ¬ Enantiotopic G l i j) := by
  obtain ⟨g, hK, hl, hj⟩ := hk
  have hm := (marked_match_iff l i j g).2 ⟨hl, hj⟩
  unfold Enantiotopic Diastereotopic
  by_cases hp : Homotopic G l i j <;>
    by_cases hr : Superposable G mirror (marked l i) (marked l j) <;> grind

/-- An improper symmetry at either marked product would turn the mirror
superposition into a direct one. -/
theorem enantiotopic_replacements_chiral (G : Subgroup Operation) (l : Site → L) (i j : Site)
    (h : Enantiotopic G l i j) :
    ¬ Superposable G mirror (marked l i) (marked l i) ∧
    ¬ Superposable G mirror (marked l j) (marked l j) := by
  obtain ⟨⟨g, hg, ho⟩, hn⟩ := h
  have odd : Perm.sign g = -1 := by simpa [map_mul, sign_mirror, neg_eq_iff_eq_neg] using ho.2
  constructor <;> rintro ⟨s, hs, hmatch, hodd⟩
  · have odd' : Perm.sign s = -1 := by
      simpa [map_mul, sign_mirror, neg_eq_iff_eq_neg] using hodd
    exact hn ⟨g * s, G.mul_mem hg hs, fun k => (ho.1 (s k)).trans (hmatch k),
      by simp [odd, odd']⟩
  · have odd' : Perm.sign s = -1 := by
      simpa [map_mul, sign_mirror, neg_eq_iff_eq_neg] using hodd
    exact hn ⟨s * g, G.mul_mem hs hg, fun k => (hmatch (g k)).trans (ho.1 k),
      by simp [odd, odd']⟩

/-- Parent achirality and the chemical one-replacement criterion for a
tetrahedral centre with four distinguishable ligands in the product. -/
structure ProchiralityModel (G : Subgroup Operation) (l : Site → L) (i : Site) : Prop where
  /-- The parent is superposable on its mirror image. -/
  parentMirror : Superposable G mirror l l
  /-- Marking distinguishes every site. -/
  resolved : Function.Injective (marked l i)

private theorem off_inj {l : Site → L} {i : Site} (h : Function.Injective (marked l i))
    {a b : Site} (ha : a ≠ i) (hb : b ≠ i) (hab : l a = l b) : a = b :=
  h (by simp [marked, ha, hb, hab])

private theorem rigid_of_same_image {l : Site → L} {i : Site}
    (h : Function.Injective (marked l i)) {g f : Operation}
    (hg : Matches g l l) (hf : Matches f l l) (hi : g i = f i) : g = f := by
  apply Equiv.ext
  intro k
  have compare : marked l i (f.symm (g k)) = marked l i k := by
    have hl := (hf (f.symm (g k))).symm.trans (by simpa using hg k)
    have he : f.symm (g k) = i ↔ k = i := by rw [Equiv.symm_apply_eq, ← hi, g.injective.eq_iff]
    simp [marked, hl, he]
  simpa using congrArg f (h compare)

private theorem swap_matches {l : Site → L} {i j : Site} (h : l j = l i) :
    Matches (Equiv.swap i j) l l := by
  intro k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [Equiv.swap_apply_def]

/-- All molecular operations of a locally resolved parent are the identity
or the interchange of the repeated ligands. Both actually occur. -/
theorem prochiral_parent_symmetries {G : Subgroup Operation} {l : Site → L} {i : Site}
    (M : ProchiralityModel G l i) :
    ∃ j ≠ i, ∀ g : Operation, (g ∈ G ∧ Matches g l l) ↔ g = 1 ∨ g = Equiv.swap i j := by
  obtain ⟨s, hs, hl, hsign⟩ := M.parentMirror
  have odd : Perm.sign s = -1 := by
    simpa [map_mul, sign_mirror, neg_eq_iff_eq_neg] using hsign
  have moved : s i ≠ i := by
    intro he
    have eq1 := rigid_of_same_image M.resolved hl (f := 1) (fun _ => rfl) he
    simp [eq1] at odd
  have hswap := swap_matches (hl i)
  have seq : s = Equiv.swap i (s i) :=
    rigid_of_same_image M.resolved hl hswap (by simp)
  refine ⟨s i, moved, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨_, hm⟩
    by_cases he : g i = i
    · exact Or.inl (rigid_of_same_image M.resolved hm (f := 1) (fun _ => rfl) he)
    · have eqs := off_inj M.resolved he moved ((hm i).trans (hl i).symm)
      exact Or.inr ((rigid_of_same_image M.resolved hm hl eqs).trans seq)
  · rintro (rfl | rfl)
    · exact ⟨G.one_mem, fun _ => rfl⟩
    · exact ⟨seq ▸ hs, hswap⟩

private theorem only_pair {G : Subgroup Operation} {l : Site → L} {i j : Site}
    (hij : j ≠ i) (h : ∀ g : Operation, (g ∈ G ∧ Matches g l l) ↔ g = 1 ∨ g = Equiv.swap i j)
    (a b : Site) :
    Enantiotopic G l a b ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  rw [enantiotopic_iff_improper_only]
  have idmem : (1 : Operation) ∈ G := G.one_mem
  have odd := Perm.sign_swap hij.symm
  constructor
  · rintro ⟨⟨g, hg, hl, rfl⟩, ho⟩
    have ne : g a ≠ a := by
      intro he
      have := ho 1 ⟨idmem, fun _ => rfl, he.symm⟩
      simp at this
    rcases (h g).1 ⟨hg, hl⟩ with rfl | rfl
    · exact (ne rfl).elim
    · by_cases ha : a = i <;> by_cases hb : a = j <;> simp_all [Equiv.swap_apply_def]
  · have hs := (h (Equiv.swap i j)).2 (Or.inr rfl)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals
      refine ⟨⟨_, hs.1, hs.2, by simp⟩, ?_⟩
      rintro g ⟨hg, hl, ha⟩
      rcases (h g).1 ⟨hg, hl⟩ with rfl | rfl
      · simp_all
      · exact odd

/-- Uniqueness of the enantiotopic partner in the prochiral case. -/
theorem prochiral_unique_enantiotopic_pair {G : Subgroup Operation} {l : Site → L} {i : Site}
    (M : ProchiralityModel G l i) :
    ∃! p : Finset Site, ∃ a b, Enantiotopic G l a b ∧ p = {a, b} := by
  obtain ⟨j, hj, h⟩ := prochiral_parent_symmetries M
  refine ⟨{i, j}, ⟨i, j, (only_pair hj h i j).2 (Or.inl ⟨rfl, rfl⟩), rfl⟩, ?_⟩
  rintro p ⟨a, b, hab, rfl⟩
  rcases (only_pair hj h a b).1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.pair_comm _ _

/-- A tetrahedron of type AABC realizes both model hypotheses. -/
theorem ProchiralityModel_realized :
    ProchiralityModel ⊤ (fun k : Site => if k = 1 then 0 else k) 0 := by
  constructor
  · refine ⟨mirror, trivial, ?_, by simp [map_mul, sign_mirror]⟩
    apply swap_matches
    decide
  · intro a b
    fin_cases a <;> fin_cases b <;> decide

private abbrev cycleGroup : Subgroup Operation :=
  Subgroup.centralizer ({finRotate 4} : Set Operation)

private theorem cycle_determined {g f : Operation} (hg : g ∈ cycleGroup) (hf : f ∈ cycleGroup)
    (he : g 0 = f 0) : g = f := by
  have step (k : Site) (hk : g k = f k) : g (finRotate 4 k) = f (finRotate 4 k) := by
    have comm (s : Operation) (hs : s ∈ cycleGroup) :=
      Subgroup.mem_centralizer_iff.mp hs (finRotate 4) (Set.mem_singleton _)
    exact (congrArg (fun s : Operation => s k) (comm g hg)).symm.trans
      ((congrArg (finRotate 4) hk).trans (congrArg (fun s : Operation => s k) (comm f hf)))
  have h1 : g 1 = f 1 := step 0 he
  have h2 : g 2 = f 2 := step 1 h1
  have h3 : g 3 = f 3 := step 2 h2
  apply Equiv.ext
  intro k
  fin_cases k <;> assumption

/-- Whole-scaffold chirality induced by one tag can coexist with two distinct
enantiotopic pairs. A four-cycle acts on four alike ligands. -/
theorem whole_scaffold_counterexample :
    ∃ (G : Subgroup Operation) (l : Site → Unit),
      Superposable G mirror l l ∧ ¬ Superposable G mirror (marked l 0) (marked l 0) ∧
      Enantiotopic G l 0 1 ∧ Enantiotopic G l 0 3 ∧
      ({0, 1} : Finset Site) ≠ {0, 3} := by
  let r := finRotate 4
  let l := fun _ : Site => ()
  have hr : r ∈ cycleGroup := by
    apply Subgroup.mem_centralizer_iff.mpr
    simp [r]
  have ho : Perm.sign r = -1 := by norm_num [r, sign_finRotate, pow_succ]
  have pair (s : Operation) (hs : s ∈ cycleGroup) (hsign : Perm.sign s = -1) :
      Enantiotopic cycleGroup l 0 (s 0) := by
    apply (enantiotopic_iff_improper_only ..).2
    refine ⟨⟨s, hs, fun _ => rfl, rfl⟩, ?_⟩
    rintro g ⟨hg, _, he⟩
    rwa [cycle_determined hg hs he]
  have h1 : Enantiotopic cycleGroup l 0 1 := pair r hr ho
  have h3 : Enantiotopic cycleGroup l 0 3 := pair r⁻¹ (cycleGroup.inv_mem hr) (by simp [ho])
  exact ⟨cycleGroup, l, ⟨r, hr, fun _ => rfl, by simp [map_mul, sign_mirror, ho]⟩,
    (enantiotopic_replacements_chiral _ _ _ _ h1).1, h1, h3, by decide⟩

/-- Binary stereochemical face descriptor. -/
abbrev Face := Bool

/-- Re face. -/
abbrev Face.re : Face := true
/-- Si face. -/
abbrev Face.si : Face := false

/-- Exchange Re and Si. -/
def Face.opposite : Face → Face := Bool.not

/-- The viewer occupies site zero; sites one through three have decreasing
priority. Coplanarity of the viewer and the three sites leaves the face undefined. -/
noncomputable def faceDescriptor (p : Site → Fin 3 → ℝ) : Option Face :=
  if 0 < orient p then some Face.re else if orient p < 0 then some Face.si else none

/-- The face descriptor is undefined exactly at coplanarity. -/
theorem face_undefined_iff_coplanar (p : Site → Fin 3 → ℝ) :
    faceDescriptor p = none ↔ diffDet p = 0 := by
  rw [← orient_eq_diffDet]
  unfold faceDescriptor
  split_ifs <;> simp_all <;> linarith

private theorem opposite_of_neg {p q : Site → Fin 3 → ℝ} (h : orient q = -orient p) :
    faceDescriptor q = (faceDescriptor p).map Face.opposite := by
  rcases lt_trichotomy (orient p) 0 with hn | hz | hp
  · simp [faceDescriptor, h, hn, hn.not_gt, Face.opposite]
  · simp [faceDescriptor, h, hz]
  · simp [faceDescriptor, h, hp, hp.not_gt, Face.opposite]

/-- Even frame permutations preserve the face. -/
theorem proper_frame_preserves_face (p : Site → Fin 3 → ℝ) (s : Operation)
    (hs : Perm.sign s = 1) : faceDescriptor (p ∘ s) = faceDescriptor p := by
  simp [faceDescriptor, orient_perm, hs]

/-- Odd frame permutations interchange the faces. -/
theorem improper_frame_exchanges_faces (p : Site → Fin 3 → ℝ) (s : Operation)
    (hs : Perm.sign s = -1) : faceDescriptor (p ∘ s) = (faceDescriptor p).map Face.opposite :=
  opposite_of_neg (by simp [orient_perm, hs])

/-- Reflection acts on the viewing point together with the three ranked ligands. -/
theorem reflection_exchanges_re_si (p : Site → Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : S.det = -1) :
    faceDescriptor (fun i => S.mulVec (p i)) = (faceDescriptor p).map Face.opposite :=
  opposite_of_neg (orient_reflection p S hS)

/-- The assumptions yield a distinct enantiotopic partner. -/
theorem ProchiralityModel_bridge {G : Subgroup Operation} {l : Site → L} {i : Site}
    (M : ProchiralityModel G l i) :
    ∃ j ≠ i, Enantiotopic G l i j ∧ ¬ Superposable G mirror (marked l i) (marked l i) ∧
      ∀ a b, Enantiotopic G l a b ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  obtain ⟨j, hj, hg⟩ := prochiral_parent_symmetries M
  have h := only_pair hj hg
  have hij := (h i j).2 (Or.inl ⟨rfl, rfl⟩)
  exact ⟨j, hj, hij, (enantiotopic_replacements_chiral _ _ _ _ hij).1, h⟩

end FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces
