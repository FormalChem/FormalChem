module

public import Chemlib.SpectroscopyAndPhotochemistry.TermSymbols
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Weak-field Zeeman effect in LS coupling

Angular momenta are measured in units of ℏ. The projection of the magnetic moment
(in units of μ_B, with the sign convention for the electron energy shift) on J
determines the first-order coupling. We use exact rational arithmetic for the
dimensionless factors and line positions, and real numbers for energies and
frequencies. The line sets describe magnetic selection rules, without intensities.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect

open Finset Chemlib.SpectroscopyAndPhotochemistry.TermSymbols

/-- j(j+1) for the doubled quantum number n. -/
def casimir (n : ℕ) : ℚ := (n / 2 : ℚ) * (n / 2 + 1)

private theorem cast_casimir (n : ℕ) : (casimir n : ℝ) = casimirValue n := by
  simp [casimir, casimirValue]

/-- Orbital and spin projections L·J and S·J on a coupled level, in units of ℏ². -/
def orbitalDotJ (t : Term) (j : ℕ) : ℚ :=
  (casimir j + casimir (2 * t.L) - casimir t.twoS) / 2

/-- Spin projection numerator from angular momentum coupling. -/
def spinDotJ (t : Term) (j : ℕ) : ℚ :=
  (casimir j + casimir t.twoS - casimir (2 * t.L)) / 2

/-- Both scalar projections follow from the operator expansion of J=L+S on
a joint Casimir eigenstate. Only same-axis orbital/spin commutation is needed. -/
theorem projection_eigenstate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X Y : Fin 3 → Module.End ℝ V) (comm : ∀ i, Commute (X i) (Y i))
    (t : Term) (j : ℕ) (v : V)
    (hL : operatorDot X X v = casimirValue (2 * t.L) • v)
    (hS : operatorDot Y Y v = casimirValue t.twoS • v)
    (hJ : operatorDot (X + Y) (X + Y) v = casimirValue j • v) :
    operatorDot X (X + Y) v = (orbitalDotJ t j : ℝ) • v ∧
      operatorDot Y (X + Y) v = (spinDotJ t j : ℝ) • v := by
  have expand (U : Fin 3 → Module.End ℝ V) :
      operatorDot U (X + Y) = operatorDot U X + operatorDot U Y := by
    simp [operatorDot, mul_add, sum_add_distrib]
  have swap : operatorDot Y X = operatorDot X Y := by
    unfold operatorDot
    exact sum_congr rfl fun i _ => (comm i).eq.symm
  rw [totalCasimir_expansion X Y comm] at hJ
  simp only [LinearMap.add_apply, hL, hS] at hJ
  simp only [expand, LinearMap.add_apply, swap, hL, hS, orbitalDotJ, spinDotJ,
    Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat, cast_casimir, Nat.cast_mul,
    Nat.cast_ofNat]
  constructor <;> linear_combination (norm := module) (1 / 2 : ℝ) • hJ

/-- Coefficient of the projection of L+2S on J. The quotient is used for J>0. -/
def landeFactor (t : Term) (j : ℕ) : ℚ :=
  (orbitalDotJ t j + 2 * spinDotJ t j) / casimir j

private theorem casimir_ne_zero {j : ℕ} (hj : 0 < j) : casimir j ≠ 0 := by
  unfold casimir
  positivity

/-- The contracted moment (L+2S)·J acts by g_J J(J+1) on the coupled level. -/
theorem moment_projection {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X Y : Fin 3 → Module.End ℝ V) (comm : ∀ i, Commute (X i) (Y i))
    (t : Term) {j : ℕ} (hj : 0 < j) (v : V)
    (hL : operatorDot X X v = casimirValue (2 * t.L) • v)
    (hS : operatorDot Y Y v = casimirValue t.twoS • v)
    (hJ : operatorDot (X + Y) (X + Y) v = casimirValue j • v) :
    operatorDot (X + (Y + Y)) (X + Y) v =
      ((landeFactor t j : ℝ) * casimirValue j) • v := by
  have addLeft (A B C : Fin 3 → Module.End ℝ V) :
      operatorDot (A + B) C = operatorDot A C + operatorDot B C := by
    simp [operatorDot, add_mul, sum_add_distrib]
  obtain ⟨orb, spin⟩ := projection_eigenstate X Y comm t j v hL hS hJ
  have factor := div_mul_cancel₀ (orbitalDotJ t j + 2 * spinDotJ t j) (casimir_ne_zero hj)
  change landeFactor t j * casimir j = _ at factor
  rw [← cast_casimir, ← Rat.cast_mul, factor]
  simp only [addLeft, LinearMap.add_apply, orb, spin, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  module

/-- Landé factor in terms of angular momentum quantum numbers. -/
theorem lande_formula (t : Term) {j : ℕ} (hj : 0 < j) :
    landeFactor t j = 1 + (casimir j + casimir t.twoS - casimir (2 * t.L)) /
      (2 * casimir j) := by
  unfold landeFactor orbitalDotJ spinDotJ
  field_simp [casimir_ne_zero hj]
  ring

/-- The coupling ladder of every singlet forces J=L. -/
theorem singlet_twoJ {t : Term} {j : ℕ} (hs : t.twoS = 0) (hj : j ∈ allowedTwoJ t) :
    j = 2 * t.L := by
  have bounds := (mem_allowedTwoJ t j).1 hj
  simp [lowestTwoJ, Nat.dist, hs] at bounds
  omega

/-- Landé factor with zero spin. -/
theorem lande_pure_orbital (t : Term) {j : ℕ} (hs : t.twoS = 0)
    (ha : j ∈ allowedTwoJ t) (hj : 0 < j) : landeFactor t j = 1 := by
  rw [lande_formula t hj, ← singlet_twoJ hs ha, hs]
  simp [casimir]

/-- Landé factor with zero orbital angular momentum. -/
theorem lande_pure_spin (t : Term) {j : ℕ} (hl : t.L = 0)
    (ha : j ∈ allowedTwoJ t) (hj : 0 < j) : landeFactor t j = 2 := by
  have bounds := (mem_allowedTwoJ t j).1 ha
  simp [lowestTwoJ, Nat.dist, hl] at bounds
  have eq : j = t.twoS := by omega
  rw [lande_formula t hj, ← eq, hl]
  norm_num [show casimir 0 = 0 by norm_num [casimir]]
  field_simp [casimir_ne_zero hj]
  ring

/-- Landé factor for equal spin and orbital angular momenta. -/
theorem lande_equal_orbital_spin (t : Term) {j : ℕ} (he : 2 * t.L = t.twoS)
    (hj : 0 < j) : landeFactor t j = 3 / 2 := by
  rw [lande_formula t hj, he, add_sub_cancel_right]
  field_simp [casimir_ne_zero hj]
  ring

/-- Factors and admissible J values of the sodium ground and excited doublets. -/
theorem sodium_term_factors :
    1 ∈ allowedTwoJ ⟨0, 1⟩ ∧ landeFactor ⟨0, 1⟩ 1 = 2 ∧
    1 ∈ allowedTwoJ ⟨1, 1⟩ ∧ landeFactor ⟨1, 1⟩ 1 = 2 / 3 ∧
    3 ∈ allowedTwoJ ⟨1, 1⟩ ∧ landeFactor ⟨1, 1⟩ 3 = 4 / 3 := by
  norm_num [mem_allowedTwoJ, lowestTwoJ, Nat.dist, Nat.ModEq, landeFactor, orbitalDotJ,
    spinDotJ, casimir]

/-- Landé factors of singlet P and D terms. -/
theorem singlet_p_d_factors :
    2 ∈ allowedTwoJ ⟨1, 0⟩ ∧ landeFactor ⟨1, 0⟩ 2 = 1 ∧
    4 ∈ allowedTwoJ ⟨2, 0⟩ ∧ landeFactor ⟨2, 0⟩ 4 = 1 := by
  norm_num [mem_allowedTwoJ, lowestTwoJ, Nat.dist, Nat.ModEq, landeFactor, orbitalDotJ,
    spinDotJ, casimir]

/-- Enumerate twice the magnetic quantum number by ascending unit steps in M. -/
private def magneticIndex (j : ℕ) : ℕ ↪ ℤ where
  toFun i := 2 * (i : ℤ) - j
  inj' := by intro a b h; dsimp at h; omega

private theorem magneticIndex_apply (j i : ℕ) : magneticIndex j i = 2 * (i : ℤ) - j := rfl

/-- Allowed doubled magnetic quantum numbers. -/
@[no_expose] def magneticTwoM (j : ℕ) : Finset ℤ := (range (j + 1)).map (magneticIndex j)

/-- Membership criterion for magnetic projections. -/
theorem mem_magneticTwoM (j : ℕ) (m : ℤ) :
    m ∈ magneticTwoM j ↔ -(j : ℤ) ≤ m ∧ m ≤ j ∧ (m + j) % 2 = 0 := by
  simp only [magneticTwoM, mem_map, mem_range, magneticIndex_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨((m + j) / 2).toNat, by omega, by omega⟩

/-- Number of magnetic sublevels. -/
theorem magneticSublevel_count (j : ℕ) : (magneticTwoM j).card = j + 1 := by
  simp [magneticTwoM]

/-- First-order energy displacement for the doubled magnetic label m=2M_J. -/
noncomputable def energyShift (g muB B : ℝ) (m : ℤ) : ℝ := g * muB * B * (m / 2)

/-- Energy spacing of adjacent projections. -/
theorem adjacent_spacing (g muB B : ℝ) (m : ℤ) :
    energyShift g muB B (m + 2) - energyShift g muB B m = g * muB * B := by
  unfold energyShift
  push_cast
  ring

/-- Field scaling of the magnetic shift. -/
theorem field_scaling (g muB B a : ℝ) (m : ℤ) :
    energyShift g muB (a * B) m = a * energyShift g muB B m := by unfold energyShift; ring

/-- Number of distinct sublevel energies. -/
theorem distinct_energy_count (j : ℕ) {g muB B : ℝ} (h : g * muB * B ≠ 0) :
    ((magneticTwoM j).image (energyShift g muB B)).card = j + 1 := by
  rw [card_image_of_injective, magneticSublevel_count]
  intro a b hab
  have hcast : (a : ℝ) / 2 = b / 2 := mul_left_cancel₀ h hab
  exact_mod_cast (show (a : ℝ) = b by linarith)

/-- Span between extreme magnetic projections. -/
theorem endpoint_span (j : ℕ) (g muB B : ℝ) :
    -(j : ℤ) ∈ magneticTwoM j ∧ (j : ℤ) ∈ magneticTwoM j ∧
    energyShift g muB B j - energyShift g muB B (-j) = j * (g * muB * B) := by
  simp only [mem_magneticTwoM, energyShift, Int.cast_natCast, Int.cast_neg]
  exact ⟨by omega, by omega, by ring⟩

/-- The magnetic shifts have zero sum. -/
theorem zero_center_shift (j : ℕ) (g muB B : ℝ) :
    ∑ m ∈ magneticTwoM j, energyShift g muB B m = 0 := by
  rw [magneticTwoM, sum_map]
  let f := fun i : ℕ => energyShift g muB B (magneticIndex j i)
  change ∑ i ∈ range (j + 1), f i = 0
  have reflect := sum_range_reflect f (j + 1)
  have opposite : ∑ i ∈ range (j + 1), f (j + 1 - 1 - i) = -∑ i ∈ range (j + 1), f i := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have le : i ≤ j := by simpa using mem_range.mp hi
    simp [f, energyShift, magneticIndex_apply, Nat.cast_sub le]
    ring
  linarith

/-- Within an LS term, a positive-J level with nonzero Zeeman spacing has
2J+1 distinct energies. Every magnetic label below the top has a successor
whose energy differs by precisely that spacing. -/
theorem weak_field_splitting (t : Term) (j : ℕ) (muB B : ℝ)
    (hne : (landeFactor t j : ℝ) * muB * B ≠ 0) :
    let g : ℝ := landeFactor t j
    ((magneticTwoM j).image (energyShift g muB B)).card = j + 1 ∧
    ∀ m ∈ magneticTwoM j, m < j → m + 2 ∈ magneticTwoM j ∧
      energyShift g muB B (m + 2) - energyShift g muB B m = g * muB * B := by
  refine ⟨distinct_energy_count j hne, ?_⟩
  intro m hm hlt
  rw [mem_magneticTwoM] at hm
  exact ⟨(mem_magneticTwoM j (m + 2)).mpr (by omega), adjacent_spacing _ _ _ _⟩

/-- Magnetic E1 selection, using doubled labels. Differences -2, 0 and 2
correspond to σ⁻, π and σ⁺, respectively (upper minus lower convention). -/
def dipolePairs (u l : ℕ) : Finset (ℤ × ℤ) :=
  ((magneticTwoM u) ×ˢ (magneticTwoM l)).filter fun p => p.1 - p.2 ∈ ({-2, 0, 2} : Finset ℤ)

/-- Frequency shifts in units of μ_B B/h. -/
def lineShift (gu gl : ℚ) (p : ℤ × ℤ) : ℚ := (gu * p.1 - gl * p.2) / 2

/-- Allowed shifts of spectral lines. -/
def lineShifts (u l : ℕ) (gu gl : ℚ) : Finset ℚ := (dipolePairs u l).image (lineShift gu gl)

/-- Physical frequencies from exact dimensionless displacements. -/
noncomputable def frequencies (nu scale : ℝ) (shifts : Finset ℚ) : Finset ℝ :=
  shifts.image fun (x : ℚ) => nu + (x : ℝ) * scale

/-- Frequency of a transition between split levels. -/
theorem transition_frequency (nu muB B h : ℝ) (gu gl : ℚ) (p : ℤ × ℤ) :
    nu + (lineShift gu gl p : ℝ) * (muB * B / h) =
      nu + (energyShift gu muB B p.1 - energyShift gl muB B p.2) / h := by
  simp [lineShift, energyShift]
  ring

/-- Number of distinct transition frequencies. -/
theorem frequency_count (nu : ℝ) {scale : ℝ} (h : scale ≠ 0) (s : Finset ℚ) :
    (frequencies nu scale s).card = s.card := by
  unfold frequencies
  apply card_image_of_injective
  intro a b hab
  exact_mod_cast (mul_right_cancel₀ h (add_left_cancel hab) : (a : ℝ) = b)

/-- For matching integral/half-integral ladders other than 0 → 0, all three
magnetic differences occur. In particular this covers |ΔJ| ≤ 1 E1 transitions. -/
private theorem magnetic_difference_exists {u l : ℕ} (parity : u % 2 = l % 2)
    (nonzero : 0 < u + l) {d : ℤ} (hd : d ∈ ({-2, 0, 2} : Finset ℤ)) :
    ∃ p ∈ dipolePairs u l, p.1 - p.2 = d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have make (a b : ℤ) (ha : a ∈ magneticTwoM u) (hb : b ∈ magneticTwoM l) (he : a - b = d) :
      ∃ p ∈ dipolePairs u l, p.1 - p.2 = d := by
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, by simpa [he] using hd⟩, he⟩
  by_cases even : u % 2 = 0
  · by_cases hu : 2 ≤ u
    · apply make d 0 <;> (try rw [mem_magneticTwoM]) <;> omega
    · apply make 0 (-d) <;> (try rw [mem_magneticTwoM]) <;> omega
  · rcases hd with rfl | rfl | rfl
    · apply make (-1) 1 <;> (try rw [mem_magneticTwoM]) <;> omega
    · apply make 1 1 <;> (try rw [mem_magneticTwoM]) <;> omega
    · apply make 1 (-1) <;> (try rw [mem_magneticTwoM]) <;> omega

/-- Equal factors collapse the magnetic components into the normal pattern. -/
theorem equal_factor_shifts {u l : ℕ} (parity : u % 2 = l % 2) (nonzero : 0 < u + l)
    (g : ℚ) : lineShifts u l g g = {-g, 0, g} := by
  have shift (p : ℤ × ℤ) : lineShift g g p = g * ((p.1 - p.2 : ℤ) : ℚ) / 2 := by
    simp [lineShift, mul_sub]
  ext x
  constructor
  · rintro hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have hd := (mem_filter.mp hp).2
    change p.1 - p.2 ∈ ({-2, 0, 2} : Finset ℤ) at hd
    simp only [mem_insert, mem_singleton] at hd ⊢
    rw [shift]
    rcases hd with h | h | h
    · exact Or.inl (by rw [h]; push_cast; ring)
    · exact Or.inr (Or.inl (by rw [h]; norm_num))
    · exact Or.inr (Or.inr (by rw [h]; norm_num))
  · intro hx
    have occurs (d : ℤ) (hd : d ∈ ({-2, 0, 2} : Finset ℤ)) :
        g * (d : ℚ) / 2 ∈ lineShifts u l g g := by
      obtain ⟨p, hp, he⟩ := magnetic_difference_exists parity nonzero hd
      exact mem_image.mpr ⟨p, hp, by rw [shift, he]⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · convert occurs (-2) (by decide) using 1
      norm_num
      ring
    · simpa using occurs 0 (by decide)
    · convert occurs 2 (by decide) using 1
      norm_num

/-- The scale multiplying each line position is μ_B B/h. The three frequencies
are distinct whenever their common adjacent displacement is nonzero. -/
theorem normal_triplet {u l : ℕ} (parity : u % 2 = l % 2) (nonzero : 0 < u + l)
    (g : ℚ) (nu scale : ℝ) (hne : (g : ℝ) * scale ≠ 0) :
    frequencies nu scale (lineShifts u l g g) =
      {nu - g * scale, nu, nu + g * scale} ∧
    (frequencies nu scale (lineShifts u l g g)).card = 3 := by
  rw [equal_factor_shifts parity nonzero]
  have lines : frequencies nu scale {-g, 0, g} = {nu - g * scale, nu, nu + g * scale} := by
    simp [frequencies, sub_eq_add_neg]
  rw [lines]
  refine ⟨rfl, ?_⟩
  have hm : nu - g * scale ≠ nu := by intro eq; apply hne; linarith
  have hp : nu ≠ nu + g * scale := by intro eq; apply hne; linarith
  have hmp : nu - g * scale ≠ nu + g * scale := by intro eq; apply hne; linarith
  simp [hm, hp, hmp]

/-- A singlet J=0 endpoint has only M=0, so its displacement is zero even
though the positive-J projection formula has a vanishing denominator there. -/
private theorem singlet_moment (t : Term) {j : ℕ} (hs : t.twoS = 0)
    (hj : j ∈ allowedTwoJ t) {m : ℤ} (hm : m ∈ magneticTwoM j) :
    landeFactor t j * (m : ℚ) = m := by
  by_cases hz : j = 0
  · have bounds := (mem_magneticTwoM j m).mp hm
    have hm0 : m = 0 := by omega
    simp [hm0]
  · rw [lande_pure_orbital t hs hj (Nat.pos_of_ne_zero hz), one_mul]

/-- Normal Zeeman triplet for a singlet transition. -/
theorem singlet_triplet (upper lower : Term) {u l : ℕ}
    (hu : upper.twoS = 0) (hl : lower.twoS = 0)
    (au : u ∈ allowedTwoJ upper) (al : l ∈ allowedTwoJ lower)
    (nonzero : 0 < u + l) (nu scale : ℝ) (hne : scale ≠ 0) :
    let lines := frequencies nu scale (lineShifts u l (landeFactor upper u) (landeFactor lower l))
    lines = {nu - scale, nu, nu + scale} ∧ lines.card = 3 := by
  dsimp only
  have same : lineShifts u l (landeFactor upper u) (landeFactor lower l) = lineShifts u l 1 1 := by
    apply image_congr
    intro p hp
    obtain ⟨hpu, hpl⟩ := mem_product.mp (mem_filter.mp hp).1
    simp [lineShift, singlet_moment upper hu au hpu, singlet_moment lower hl al hpl]
  have parity : u % 2 = l % 2 := by
    rw [singlet_twoJ hu au, singlet_twoJ hl al]
    omega
  rw [same]
  simpa using normal_triplet parity nonzero 1 nu scale (by simpa using hne)

/-- Sodium D₁: all four magnetic pairs survive the selection rule. -/
theorem sodium_D1_shifts :
    let s := lineShifts 1 1 (landeFactor ⟨1, 1⟩ 1) (landeFactor ⟨0, 1⟩ 1)
    s = {-(4 / 3), -(2 / 3), 2 / 3, 4 / 3} ∧ s.card = 4 := by decide +kernel

/-- Sodium D₂: six of the eight magnetic pairs satisfy the selection rule. -/
theorem sodium_D2_shifts :
    let s := lineShifts 3 1 (landeFactor ⟨1, 1⟩ 3) (landeFactor ⟨0, 1⟩ 1)
    s = {-(5 / 3), -1, -(1 / 3), 1 / 3, 1, 5 / 3} ∧ s.card = 6 := by decide +kernel

/-- Sodium D₁ frequencies for k = μ_B B/h. -/
theorem sodium_D1_frequencies (nu k : ℝ) (hk : k ≠ 0) :
    let lines := frequencies nu k (lineShifts 1 1 (landeFactor ⟨1, 1⟩ 1) (landeFactor ⟨0, 1⟩ 1))
    lines = {nu - 4 / 3 * k, nu - 2 / 3 * k, nu + 2 / 3 * k, nu + 4 / 3 * k} ∧ lines.card = 4 := by
  dsimp only
  constructor
  · rw [sodium_D1_shifts.1]
    simp [frequencies, sub_eq_add_neg]
  · rw [frequency_count nu hk, sodium_D1_shifts.2]

/-- Sodium D₂ frequencies for k = μ_B B/h. -/
theorem sodium_D2_frequencies (nu k : ℝ) (hk : k ≠ 0) :
    let lines := frequencies nu k (lineShifts 3 1 (landeFactor ⟨1, 1⟩ 3) (landeFactor ⟨0, 1⟩ 1))
    lines = {nu - 5 / 3 * k, nu - k, nu - 1 / 3 * k, nu + 1 / 3 * k, nu + k, nu + 5 / 3 * k} ∧
      lines.card = 6 := by
  dsimp only
  constructor
  · rw [sodium_D2_shifts.1]
    simp [frequencies, sub_eq_add_neg]
  · rw [frequency_count nu hk, sodium_D2_shifts.2]

end FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect
