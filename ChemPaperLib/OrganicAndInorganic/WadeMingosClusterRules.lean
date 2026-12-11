import Mathlib.Data.Finset.Card

/-!
# Wade-Mingos skeletal electron counts

## ModelAssumptions

The parent has the Euler and face-edge incidence counts of a triangulated sphere.
In an ideal closed-shell surface-orbital model exactly the coherent radial singlet
lies below the filling threshold. The two tangential families have matched modes
on opposite sides of the gap. The indices enumerate modes, not localized bonds.
Only the signs of the energies matter. These spectral hypotheses are physical
input; Euler's formula alone determines neither level ordering nor molecular
geometry. Opening a cage removes a proper subset of the parent sites while
retaining its filled skeletal shell. The construction predicts a vacancy class.

One external B-H pair per boron or six non-skeletal pairs per isolobal metal
vertex convert skeletal to total valence counts. The unqualified half-total rule
fails already for [B6H6](2-): 26 valence electrons, 14 skeletal electrons.
In a closed shell the total must first be reduced by the non-skeletal electrons.

Condensation uses compatible occupied-orbital labels on the two fragments.
In the shared electron-precise metal fragment each metal supplies nine local
orbital slots and each shared two-centre bond uses one slot on each endpoint.
Extra delocalized pairs are counted separately. A triangular interface usually
subtracts 48 electrons; the 50-electron deltahedral interface requires one
additional pair. Capping here is regular face fusion with an electron-precise
tetrahedron. Arbitrary caps or changes in frontier-level ordering are outside
this model.

References: Wade, Chem. Commun. (1971), doi:10.1039/C29710000792;
Stone and Alderton, Inorg. Chem. (1982), doi:10.1021/ic00136a034;
Mingos, Chem. Commun. (1983), doi:10.1039/C39830000706.
-/

namespace ChemPaperLib.OrganicAndInorganic.WadeMingosClusterRules

/-- Energies are signed level labels relative to the closed-shell gap. -/
structure ModelAssumptions where
  sites : Finset ℕ
  holes : Finset ℕ
  parentSize : 4 ≤ sites.card
  removedFromParent : holes ⊆ sites
  sitesRemain : holes.card < sites.card
  edges : ℕ
  faces : ℕ
  euler : sites.card + faces = edges + 2
  incidence : 3 * faces = 2 * edges
  singlet : ℕ
  singlet_mem : singlet ∈ sites
  radial : ℕ → ℤ
  tangent : Bool → ℕ → ℤ
  radialGround : ∀ i ∈ sites, radial i < 0 ↔ i = singlet
  paired : ∀ i ∈ sites, (tangent false i < 0 ∧ 0 < tangent true i) ∨
    (0 < tangent false i ∧ tangent true i < 0)

/-- Each occupied spatial mode holds one electron pair. -/
def skeletalPairs (m : ModelAssumptions) : ℕ :=
  (m.sites.filter (fun i => m.radial i < 0)).card +
  (m.sites.filter (fun i => m.tangent false i < 0)).card +
  (m.sites.filter (fun i => m.tangent true i < 0)).card

def vertexCount (m : ModelAssumptions) : ℕ := (m.sites \ m.holes).card

def metalValence (m : ModelAssumptions) : ℕ :=
  2 * (6 * vertexCount m + skeletalPairs m)

private def octahedron : ModelAssumptions where
  sites := Finset.range 6
  holes := ∅
  parentSize := by decide
  removedFromParent := Finset.empty_subset _
  sitesRemain := by decide
  edges := 12
  faces := 8
  euler := by decide
  incidence := by decide
  singlet := 0
  singlet_mem := by decide
  radial := fun i => if i = 0 then -1 else 1
  tangent := fun b _ => if b then 1 else -1
  radialGround := by intro i _; by_cases h : i = 0 <;> simp [h]
  paired := by intro i _; exact Or.inl (by decide)

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := ⟨octahedron⟩

/-- Count occupied orbitals, retained sites, edges and faces from the model inputs. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    4 ≤ m.sites.card ∧ 0 < vertexCount m ∧ vertexCount m + m.holes.card = m.sites.card ∧
    m.edges + 6 = 3 * m.sites.card ∧ m.faces + 4 = 2 * m.sites.card ∧
    skeletalPairs m = m.sites.card + 1 := by
  have hr : m.sites.filter (fun i => m.radial i < 0) = {m.singlet} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => (m.radialGround i h.1).mp h.2, by
      rintro rfl
      exact ⟨m.singlet_mem, (m.radialGround _ m.singlet_mem).mpr rfl⟩⟩
  have ht : m.sites.filter (fun i => m.tangent true i < 0) =
      m.sites.filter (fun i => ¬ m.tangent false i < 0) := by
    apply Finset.filter_congr
    intro i hi
    rcases m.paired i hi with h | h <;> omega
  have hc := Finset.card_filter_add_card_filter_not (s := m.sites)
    (fun i => m.tangent false i < 0)
  have hv : vertexCount m + m.holes.card = m.sites.card :=
    Finset.card_sdiff_add_card_eq_card m.removedFromParent
  refine ⟨m.parentSize, by have := m.sitesRemain; omega, hv,
    by have := m.euler; have := m.incidence; omega,
    by have := m.euler; have := m.incidence; omega, ?_⟩
  unfold skeletalPairs
  rw [hr, ht, Finset.card_singleton]
  omega

private theorem parent_shell (m : ModelAssumptions) :
    skeletalPairs m = vertexCount m + m.holes.card + 1 := by
  obtain ⟨_, _, hv, _, _, hp⟩ := modelAssumptions_bridge m
  omega

/-- Zero missing sites. Both counts use the number of occupied vertices. -/
theorem closo_rule (m : ModelAssumptions) (h : m.holes.card = 0) :
    skeletalPairs m = vertexCount m + 1 ∧ metalValence m = 14 * vertexCount m + 2 := by
  unfold metalValence
  have := parent_shell m
  omega

/-- One missing site of the parent deltahedron. -/
theorem nido_rule (m : ModelAssumptions) (h : m.holes.card = 1) :
    skeletalPairs m = vertexCount m + 2 ∧ metalValence m = 14 * vertexCount m + 4 := by
  unfold metalValence
  have := parent_shell m
  omega

/-- Two missing sites of the parent deltahedron. -/
theorem arachno_rule (m : ModelAssumptions) (h : m.holes.card = 2) :
    skeletalPairs m = vertexCount m + 3 ∧ metalValence m = 14 * vertexCount m + 6 := by
  unfold metalValence
  have := parent_shell m
  omega

/-- Three missing sites of the parent deltahedron. -/
theorem hypho_rule (m : ModelAssumptions) (h : m.holes.card = 3) :
    skeletalPairs m = vertexCount m + 4 := by
  have := parent_shell m
  omega

/-- Either the skeletal excess or the metal valence excess recovers the vacancy count. -/
theorem vacancy_class_iff (m : ModelAssumptions) (k : ℕ) :
    (m.holes.card = k ↔ skeletalPairs m = vertexCount m + k + 1) ∧
    (m.holes.card = k ↔ metalValence m = 14 * vertexCount m + 2 * (k + 1)) := by
  unfold metalValence
  have := parent_shell m
  omega

/-- Different fragments with the same nuclearity and pair count have the same class. -/
theorem isoelectronic_class (a b : ModelAssumptions)
    (hv : vertexCount a = vertexCount b) (hp : skeletalPairs a = skeletalPairs b) :
    a.holes.card = b.holes.card := by
  have := parent_shell a
  have := parent_shell b
  omega

/-- B contributes three electrons, H one, and each excess negative charge one. -/
def boraneValence (borons hydrogens excessElectrons : ℕ) : ℕ :=
  3 * borons + hydrogens + excessElectrons

/-- Removing one terminal B-H pair per vertex gives the spectrum count for
both the closo dianion and the neutral nido hydride. -/
theorem borane_formulae (m : ModelAssumptions) (n : ℕ) (hn : vertexCount m = n) :
    (m.holes.card = 0 → boraneValence n n 2 = 2 * n + 2 * skeletalPairs m) ∧
    (m.holes.card = 1 → boraneValence n (n + 4) 0 = 2 * n + 2 * skeletalPairs m) := by
  unfold boraneValence
  have := parent_shell m
  omega

/-- Exact condition for halving a closed-shell total, with the corrected formula. -/
theorem skeletal_half_valence_iff (total localPairs skeleton : ℕ)
    (balance : total = 2 * localPairs + 2 * skeleton) :
    (total / 2 = skeleton ↔ localPairs = 0) ∧
    (total - 2 * localPairs) / 2 = skeleton := by omega

/-- An octahedral hexaborate dianion refutes the unqualified half-total statement. -/
theorem hexaborate_counterexample :
    ∃ m : ModelAssumptions, vertexCount m = 6 ∧ m.holes.card = 0 ∧
      boraneValence 6 6 2 = 26 ∧ skeletalPairs m = 7 ∧
      boraneValence 6 6 2 / 2 ≠ skeletalPairs m := by
  exact ⟨octahedron, by decide, by decide, rfl, by decide, by decide⟩

/-- Common labels identify orbitals (and atoms) across the two fragments. -/
structure Fragment where
  vertices : Finset ℕ
  occupied : Finset ℕ

def Fragment.valence (f : Fragment) : ℕ := 2 * f.occupied.card

def Fragment.fuse (a b : Fragment) : Fragment :=
  ⟨a.vertices ∪ b.vertices, a.occupied ∪ b.occupied⟩

/-- Local pairs use one metal slot, two-centre bonds use two. Optional additional
delocalized interface modes include the extra pair of a 50-electron triangle. -/
structure Interface (a b : Fragment) where
  localPairs : Finset ℕ
  bonds : Finset ℕ
  delocalized : Finset ℕ
  separateBonds : Disjoint localPairs bonds
  separateExtra : Disjoint (localPairs ∪ bonds) delocalized
  commonModes : a.occupied ∩ b.occupied = (localPairs ∪ bonds) ∪ delocalized
  metalSlots : localPairs.card + 2 * bonds.card = 9 * (a.vertices ∩ b.vertices).card

/-- Inclusion-exclusion for the two sets of atoms and their occupied valence MOs.
The additive form avoids any truncation in natural-number subtraction. -/
theorem condensation_balance (a b : Fragment) (i : Interface a b) :
    (a.fuse b).vertices.card + (a.vertices ∩ b.vertices).card =
      a.vertices.card + b.vertices.card ∧
    (a.fuse b).valence + 18 * (a.vertices ∩ b.vertices).card + 2 * i.delocalized.card =
      a.valence + b.valence + 2 * i.bonds.card := by
  refine ⟨Finset.card_union_add_card_inter _ _, ?_⟩
  have hc := Finset.card_union_add_card_inter a.occupied b.occupied
  rw [i.commonModes, Finset.card_union_of_disjoint i.separateExtra,
    Finset.card_union_of_disjoint i.separateBonds] at hc
  have hs := i.metalSlots
  unfold Fragment.valence Fragment.fuse
  dsimp
  omega

theorem vertex_condensation (a b : Fragment) (i : Interface a b)
    (hv : (a.vertices ∩ b.vertices).card = 1) (hb : i.bonds.card = 0)
    (hd : i.delocalized.card = 0) :
    (a.fuse b).vertices.card + 1 = a.vertices.card + b.vertices.card ∧
    (a.fuse b).valence + 18 = a.valence + b.valence := by
  obtain ⟨h, e⟩ := condensation_balance a b i
  omega

theorem edge_condensation (a b : Fragment) (i : Interface a b)
    (hv : (a.vertices ∩ b.vertices).card = 2) (hb : i.bonds.card = 1)
    (hd : i.delocalized.card = 0) :
    (a.fuse b).vertices.card + 2 = a.vertices.card + b.vertices.card ∧
    (a.fuse b).valence + 34 = a.valence + b.valence := by
  obtain ⟨h, e⟩ := condensation_balance a b i
  omega

/-- Three shared metals and three shared bonds: the 48- and 50-electron
corrections are characterized by zero and one additional pair respectively. -/
theorem face_condensation (a b : Fragment) (i : Interface a b)
    (hv : (a.vertices ∩ b.vertices).card = 3) (hb : i.bonds.card = 3) :
    (a.fuse b).vertices.card + 3 = a.vertices.card + b.vertices.card ∧
    ((a.fuse b).valence + 48 = a.valence + b.valence ↔ i.delocalized.card = 0) ∧
    ((a.fuse b).valence + 50 = a.valence + b.valence ↔ i.delocalized.card = 1) := by
  obtain ⟨h, e⟩ := condensation_balance a b i
  omega

/-- For a metal fragment the six non-skeletal pairs per vertex are removed. -/
def Fragment.skeletalPairs (f : Fragment) : ℕ := f.occupied.card - 6 * f.vertices.card

/-- A regular cap is the fourth metal of an electron-precise tetrahedron.
Six internal bonds are counted at both ends in the four local 18-electron shells.
Sharing the triangular base leaves one new metal and six new valence pairs. -/
theorem capping_principle (core tet : Fragment) (i : Interface core tet)
    (hcore : 6 * core.vertices.card ≤ core.occupied.card)
    (ht : tet.vertices.card = 4) (hslots : tet.occupied.card + 6 = 9 * tet.vertices.card)
    (hv : (core.vertices ∩ tet.vertices).card = 3) (hb : i.bonds.card = 3)
    (hd : i.delocalized.card = 0) :
    (core.fuse tet).vertices.card = core.vertices.card + 1 ∧
    (core.fuse tet).valence = core.valence + 12 ∧
    (core.fuse tet).skeletalPairs = core.skeletalPairs ∧
    (core.fuse tet).valence = 12 * (core.fuse tet).vertices.card + 2 * core.skeletalPairs := by
  obtain ⟨h, hf, _⟩ := face_condensation core tet i hv hb
  have e := hf.mpr hd
  unfold Fragment.valence at e ⊢
  unfold Fragment.skeletalPairs
  omega

end ChemPaperLib.OrganicAndInorganic.WadeMingosClusterRules
