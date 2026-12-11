import ChemPaperLib.OrganicAndInorganic.AromaticityAndPericyclic

/-!
# Cycloaddition and sigmatropic selection rules

We use the open-chain Hückel standing waves, with one π electron per site, negative
hopping and two electrons per occupied spatial orbital. An even chain of length
`m` has HOMO index `m / 2`. Single excitation supplies a donor in the next mode.
The acceptor supplies its LUMO. Constructive overlap at both forming bonds is
possible precisely when the product of the two terminal overlaps is positive.
Accessing the opposite face at one end reverses its p-orbital sign.

For a hydrogen shift the odd allylic fragment contributes its singly occupied
middle mode and the hydrogen 1s orbital has constant sign. In the cyclic shell
count each antarafacial component contributes one twist. A periodic (Hückel)
shell sequence starts with a single spatial orbital followed by doublets. The
antiperiodic (Möbius) sequence starts with doublets. We use these shell
multiplicities as model input. All selections refer to orbital symmetry of a
concerted path. Geometric accessibility and reaction rates lie outside the model.

Reference: R. B. Woodward and R. Hoffmann, *The Conservation of Orbital Symmetry*.
-/

namespace ChemPaperLib.OrganicAndInorganic.CycloadditionSigmatropicRules

open ChemPaperLib.OrganicAndInorganic.AromaticityAndPericyclic

noncomputable section

inductive Face where
  | supra
  | antara
  deriving DecidableEq

inductive Activation where
  | thermal
  | photo
  deriving DecidableEq

/-- Change of donor mode on single photoexcitation. -/
def Activation.promotion : Activation → ℕ
  | .thermal => 0
  | .photo => 1

def Face.twists : Face → ℕ
  | .supra => 0
  | .antara => 1

def Face.orient (f : Face) (overlap : ℝ) : ℝ :=
  match f with
  | .supra => overlap
  | .antara => -overlap

/-- Gauge-independent product of the two end amplitudes. -/
def terminalProduct (n k : ℕ) : ℝ := linearCoeff n k 1 * linearCoeff n k n

/-- Includes strict negativity in the even case, excluding a nodal endpoint. -/
theorem terminal_phase_parity {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (0 < terminalProduct n k ↔ k % 2 = 1) ∧ (terminalProduct n k < 0 ↔ k % 2 = 0) := by
  have hleft : 0 < linearCoeff n k 1 := by
    simp only [linearCoeff, Nat.cast_one, mul_one]
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    apply (div_lt_iff₀ (by positivity)).2
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    exact_mod_cast (show k < n + 1 by omega)
  have href := mirror_parity n k 1 (by omega) hkn le_rfl (by omega)
  simp only [Nat.add_sub_cancel] at href
  rw [terminalProduct, href, mirrorParity, neg_one_pow_eq_ite]
  by_cases h : Even (k + 1)
  · rw [ite_eq_left h]
    have hmod := Nat.even_iff.mp h
    simp [one_mul, mul_pos hleft hleft, (mul_pos hleft hleft).not_gt]
    omega
  · rw [ite_eq_right h]
    have hmod : (k + 1) % 2 ≠ 0 := fun he => h (Nat.even_iff.mpr he)
    simp [mul_pos hleft hleft, (mul_pos hleft hleft).not_gt]
    omega

/-- A component carries its number of electron pairs and its mode of approach. -/
structure Component where
  pairs : ℕ
  face : Face
  pairs_pos : 0 < pairs

/-- Counts a suprafacial (4q+2)-electron or an antarafacial (4r)-electron component. -/
def Component.counted (c : Component) : Bool :=
  match c.face with
  | .supra => c.pairs % 2 == 1
  | .antara => c.pairs % 2 == 0

/-- Number of occupied spatial orbitals in a complete set of cyclic shells.
Each filled doublet takes two electron pairs. An even number of twists additionally
gives the unpaired lowest spatial orbital, which takes one electron pair. -/
def cyclicClosedShell (cs : List Component) : Prop :=
  ∃ doublets : ℕ, (cs.map Component.pairs).sum =
    2 * doublets + (if (cs.map (fun c => c.face.twists)).sum % 2 = 0 then 1 else 0)

private theorem count_parity (cs : List Component) :
    cs.countP Component.counted % 2 =
      ((cs.map Component.pairs).sum + (cs.map (fun c => c.face.twists)).sum) % 2 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨p, f, _⟩ := c
    simp only [Face.twists] at ih
    cases f <;> simp only [List.countP_cons, Component.counted, beq_iff_eq,
      List.map_cons, List.sum_cons, Face.twists] <;> split <;> omega

/-- General thermal Woodward–Hoffmann component-count rule, for any cycle length. -/
theorem woodward_hoffmann_count (cs : List Component) :
    cyclicClosedShell cs ↔ cs.countP Component.counted % 2 = 1 := by
  rw [count_parity]
  unfold cyclicClosedShell
  split <;> constructor
  all_goals first | rintro ⟨q, hq⟩; omega
                  | intro h; exact ⟨(cs.map Component.pairs).sum / 2, by omega⟩

/-- Positive even chain sizes for the closed-shell frontier orbitals. -/
abbrev ClosedShellChain (n : ℕ) : Prop := 2 ≤ n ∧ n % 2 = 0

/-- At the first contact the two orbital signs may be chosen freely. The product
over both contacts then tests whether they can both be made bonding. The first
component is suprafacial and `f` is the geometry on the second. -/
def CycloAllowed (a : Activation) (f : Face) (m n : ℕ) : Prop :=
  0 < terminalProduct m (m / 2 + a.promotion) * f.orient (terminalProduct n (n / 2 + 1))

private theorem cyclo_parity (a : Activation) (f : Face) {m n : ℕ}
    (hm : ClosedShellChain m) (hn : ClosedShellChain n) :
    CycloAllowed a f m n ↔ ((m + n) / 2 + a.promotion + f.twists) % 2 = 1 := by
  obtain ⟨hm₂, hme⟩ := hm
  obtain ⟨hn₂, hne⟩ := hn
  have hp : a.promotion ≤ 1 := by cases a <;> decide
  have donor := terminal_phase_parity (n := m) (k := m / 2 + a.promotion) (by omega) (by omega)
  have acceptor := terminal_phase_parity (n := n) (k := n / 2 + 1) (by omega) (by omega)
  cases f <;> simp only [CycloAllowed, Face.orient, Face.twists, mul_pos_iff,
    neg_pos, neg_lt_zero, donor.1, donor.2, acceptor.1, acceptor.2] <;> omega

private theorem cyclo_residue (a : Activation) (f : Face) {m n : ℕ}
    (hm : ClosedShellChain m) (hn : ClosedShellChain n) :
    CycloAllowed a f m n ↔ (m + n) % 4 = (if a.promotion = f.twists then 2 else 0) := by
  rw [cyclo_parity _ _ hm hn]
  have he := hm.2
  have he' := hn.2
  cases a <;> cases f <;> simp [Activation.promotion, Face.twists] <;> omega

theorem thermal_supra_supra_iff {m n : ℕ} (hm : ClosedShellChain m) (hn : ClosedShellChain n) :
    CycloAllowed .thermal .supra m n ↔ (m + n) % 4 = 2 :=
  cyclo_residue _ _ hm hn

theorem photo_supra_supra_iff {m n : ℕ} (hm : ClosedShellChain m) (hn : ClosedShellChain n) :
    CycloAllowed .photo .supra m n ↔ (m + n) % 4 = 0 :=
  cyclo_residue _ _ hm hn

theorem thermal_supra_antara_iff {m n : ℕ} (hm : ClosedShellChain m) (hn : ClosedShellChain n) :
    CycloAllowed .thermal .antara m n ↔ (m + n) % 4 = 0 :=
  cyclo_residue _ _ hm hn

theorem photo_supra_antara_iff {m n : ℕ} (hm : ClosedShellChain m) (hn : ClosedShellChain n) :
    CycloAllowed .photo .antara m n ↔ (m + n) % 4 = 2 :=
  cyclo_residue _ _ hm hn

theorem diels_alder_thermal : CycloAllowed .thermal .supra 4 2 :=
  (thermal_supra_supra_iff (by decide) (by decide)).2 (by decide)

theorem two_plus_two_thermal_forbidden : ¬ CycloAllowed .thermal .supra 2 2 := by
  rw [thermal_supra_supra_iff (by decide) (by decide)]
  decide

theorem two_plus_two_photo_allowed : CycloAllowed .photo .supra 2 2 :=
  (photo_supra_supra_iff (by decide) (by decide)).2 (by decide)

/-- Overlap of hydrogen 1s with the two ends of the middle radical orbital. -/
def HydrogenShiftAllowed (f : Face) (j : ℕ) : Prop :=
  0 < f.orient (terminalProduct j ((1 + j) / 2))

theorem hydrogen_shift_supra_iff {j : ℕ} (hj : j % 2 = 1) :
    HydrogenShiftAllowed .supra j ↔ (1 + j) % 4 = 2 := by
  change 0 < terminalProduct j ((1 + j) / 2) ↔ _
  rw [(terminal_phase_parity (by omega) (by omega)).1]
  omega

theorem hydrogen_shift_antara_iff {j : ℕ} (hj : j % 2 = 1) :
    HydrogenShiftAllowed .antara j ↔ (1 + j) % 4 = 0 := by
  change 0 < -terminalProduct j ((1 + j) / 2) ↔ _
  rw [neg_pos, (terminal_phase_parity (by omega) (by omega)).2]
  omega

theorem hydrogen_shift_one_five : HydrogenShiftAllowed .supra 5 :=
  (hydrogen_shift_supra_iff (by decide)).2 (by decide)

theorem hydrogen_shift_one_three :
    ¬ HydrogenShiftAllowed .supra 3 ∧ HydrogenShiftAllowed .antara 3 := by
  rw [hydrogen_shift_supra_iff (by decide), hydrogen_shift_antara_iff (by decide)]
  decide

/-- The eight-electron [1,7] example corrects the suprafacial example in CAT-ORG-015. -/
theorem hydrogen_shift_one_seven :
    ¬ HydrogenShiftAllowed .supra 7 ∧ HydrogenShiftAllowed .antara 7 := by
  rw [hydrogen_shift_supra_iff (by decide), hydrogen_shift_antara_iff (by decide)]
  decide

/-- Admissible frontier-orbital fillings for the two cycloaddition partners
and the odd-site radical fragment in the separate hydrogen-shift model. -/
structure ModelAssumptions (m n j : ℕ) : Prop where
  donorChain : ClosedShellChain m
  acceptorChain : ClosedShellChain n
  radicalSize : 3 ≤ j
  radicalOdd : j % 2 = 1

theorem model_exists : ∃ m n j, ModelAssumptions m n j ∧ CycloAllowed .thermal .supra m n ∧
    ¬ HydrogenShiftAllowed .supra j ∧ HydrogenShiftAllowed .antara j :=
  ⟨4, 2, 7, ⟨by decide, by decide, by decide, by decide⟩, diels_alder_thermal, hydrogen_shift_one_seven⟩

/-- The independently computed frontier overlaps recover the component count.
The hydrogen-shift cycle contains the migrating σ pair and (j−1)/2 π pairs. -/
theorem modelAssumptions_bridge {m n j : ℕ} (h : ModelAssumptions m n j) (f : Face) :
    let cyclo : List Component :=
      [⟨m / 2, .supra, Nat.div_pos h.donorChain.1 (by decide)⟩,
       ⟨n / 2, f, Nat.div_pos h.acceptorChain.1 (by decide)⟩]
    let shift : List Component :=
      [⟨1, .supra, by decide⟩, ⟨(j - 1) / 2, f, by have := h.radicalSize; omega⟩]
    (CycloAllowed .thermal f m n ↔ cyclo.countP Component.counted % 2 = 1) ∧
    (CycloAllowed .photo f m n ↔ ¬ cyclicClosedShell cyclo) ∧
    (HydrogenShiftAllowed f j ↔ shift.countP Component.counted % 2 = 1) := by
  dsimp only
  rw [woodward_hoffmann_count, count_parity, count_parity,
    cyclo_parity _ _ h.donorChain h.acceptorChain, cyclo_parity _ _ h.donorChain h.acceptorChain]
  have hme := h.donorChain.2
  have hne := h.acceptorChain.2
  have hjo := h.radicalOdd
  cases f <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Face.twists, Activation.promotion, hydrogen_shift_supra_iff hjo,
    hydrogen_shift_antara_iff hjo] <;> omega

end
end ChemPaperLib.OrganicAndInorganic.CycloadditionSigmatropicRules
