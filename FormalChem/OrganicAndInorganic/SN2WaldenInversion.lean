import FormalChem.Structure.Stereochemistry
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-!
# Concerted backside substitution

In carbon-centred Cartesian coordinates, one umbrella coordinate runs from -1 to 1.
Three spectator bonds share a transverse radius and change height together. The
outgoing and incoming axial distances change in opposite directions. A symmetric
quartic double well represents the energy along this idealized path. Its maximum
locates the transition state; this energy profile is a model input.

The ordered volume uses the same three spectator slots and one exchanging slot at
both endpoints. A permutation lists the four distinct ligands in decreasing CIP
priority. Actual priority assignments are inputs: replacing a ligand may change
them. Positive ordered volume is R in the right-handed coordinate convention.

In an ideal dilute mixture each distinguishable substrate-nucleophile pair has
the same encounter coefficient. Reversible encounter and return fluxes balance
in the quasi-equilibrium approximation. Crossing consumes one activated complex.
Concentrations and coefficients refer to one fixed medium and temperature.
-/

namespace FormalChem.OrganicAndInorganic.SN2WaldenInversion

open FormalChem.Structure.Stereochemistry (orient orient_perm orient_eq_diffDet diffDet)
open scoped Matrix BigOperators NNReal

noncomputable section

abbrev Point := Fin 3 → ℝ
abbrev Frame := Fin 4 → Point

def axial (z : ℝ) : Point := ![0, 0, z]

def leaving (a t : ℝ) : Point := axial (a * (2 + t))

def incoming (b t : ℝ) : Point := axial (-b * (2 - t))

/-- Spectator positions with transverse radius r and common height z. -/
def spectators (r z : ℝ) : Fin 3 → Point :=
  ![![r, 0, z], ![-r / 2, Real.sqrt 3 * r / 2, z], ![-r / 2, -Real.sqrt 3 * r / 2, z]]

def frame (r z w : ℝ) : Frame :=
  ![spectators r z 0, spectators r z 1, spectators r z 2, axial w]

def substrate (r h a : ℝ) : Frame := frame r (h * (-1)) (leaving a (-1) 2)

def product (r h b : ℝ) : Frame := frame r (h * 1) (incoming b 1 2)

/-- Normalized double-well energy with minima at the two endpoint geometries. -/
def energy (t : ℝ) : ℝ := (1 - t ^ 2) ^ 2

theorem transition_energy_strict_max {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hne : t ≠ 0) :
    energy t < energy 0 := by
  obtain ⟨hl, hu⟩ := ht
  have hab := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + t by linarith)
  have hs := sq_pos_of_ne_zero hne
  change (1 - t ^ 2) ^ 2 < (1 - (0 : ℝ) ^ 2) ^ 2
  nlinarith [mul_pos hs (show 0 < 2 - t ^ 2 by nlinarith)]

theorem backside_axial_collinear (a b t : ℝ) :
    Collinear ℝ ({incoming b t, 0, leaving a t} : Set Point) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, axial 1, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · use -b * (2 - t)
    ext i
    fin_cases i <;> simp [incoming, axial]
  · exact ⟨0, by simp⟩
  · use a * (2 + t)
    ext i
    fin_cases i <;> simp [leaving, axial]

theorem axial_sites_straddle_carbon {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : incoming b t 2 < 0 ∧ 0 < leaving a t 2 := by
  change -b * (2 - t) < 0 ∧ 0 < a * (2 + t)
  obtain ⟨hl, hu⟩ := ht
  exact ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (by linarith), mul_pos ha (by linarith)⟩

/-- Three equal-length vectors that sum to zero have pairwise dot product -q/2,
where q is their common squared length. -/
theorem equatorial_gram_of_balance {u v w : Point} {q : ℝ} (balance : u + v + w = 0)
    (hu : dotProduct u u = q) (hv : dotProduct v v = q) (hw : dotProduct w w = q) :
    dotProduct u v = -q / 2 ∧ dotProduct v w = -q / 2 ∧ dotProduct w u = -q / 2 := by
  have sum_at (x : Point) : dotProduct u x + dotProduct v x + dotProduct w x = 0 := by
    rw [← add_dotProduct, ← add_dotProduct, balance, zero_dotProduct]
  have h₁ := sum_at u
  have h₂ := sum_at v
  have h₃ := sum_at w
  rw [hu, dotProduct_comm v u] at h₁
  rw [hv, dotProduct_comm w v] at h₂
  rw [hw, dotProduct_comm u w] at h₃
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem equatorial_gram (r : ℝ) (i j : Fin 3) :
    dotProduct (spectators r 0 i) (spectators r 0 j) =
      if i = j then r ^ 2 else -(r ^ 2) / 2 := by
  let v := spectators r 0
  have balance : v 0 + v 1 + v 2 = 0 := by
    ext k
    fin_cases k <;> norm_num [v, spectators] <;> ring
  have lengths (k : Fin 3) : dotProduct (v k) (v k) = r ^ 2 := by
    fin_cases k <;> norm_num [v, spectators, dotProduct, Fin.sum_univ_succ] <;>
      ring_nf <;> norm_num [Real.sq_sqrt] <;> ring
  obtain ⟨h01, h12, h20⟩ := equatorial_gram_of_balance balance (lengths 0) (lengths 1) (lengths 2)
  change dotProduct (v i) (v j) = _
  fin_cases i <;> fin_cases j <;> first
    | exact lengths _
    | assumption
    | rwa [dotProduct_comm]

/-- The axial sites straddle the origin on its z-axis, and the three nonzero
equatorial bonds lie in its xy-plane at mutual angles of 120 degrees. -/
def TrigonalBipyramid (nu lg : Point) (eqs : Fin 3 → Point) : Prop :=
  Collinear ℝ ({nu, 0, lg} : Set Point) ∧ nu = axial (nu 2) ∧ lg = axial (lg 2) ∧
  nu 2 < 0 ∧ 0 < lg 2 ∧
  ∃ r : ℝ, 0 < r ∧ (∀ i, eqs i 2 = 0) ∧
    ∀ i j, dotProduct (eqs i) (eqs j) = if i = j then r ^ 2 else -(r ^ 2) / 2

/-- On the umbrella path, collinearity holds everywhere, while full bipyramidal
geometry occurs exactly at the planar crossing. This criterion is independent
of the energy chosen to describe the path. -/
theorem trigonalBipyramid_iff_planar_crossing {r h a b : ℝ} (t : ℝ)
    (hr : 0 < r) (hh : h ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    TrigonalBipyramid (incoming b t) (leaving a t) (spectators r (h * t)) ↔ t = 0 := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, planar, _⟩
    exact (mul_eq_zero.mp (show h * t = 0 from planar 0)).resolve_left hh
  · rintro rfl
    rw [mul_zero]
    have hs := axial_sites_straddle_carbon ha hb (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by
      constructor <;> norm_num)
    refine ⟨backside_axial_collinear a b 0, rfl, rfl, hs.1, hs.2, r, hr, ?_, equatorial_gram r⟩
    intro i
    fin_cases i <;> rfl

theorem transitionState_trigonalBipyramid {r h a b : ℝ}
    (hr : 0 < r) (hh : h ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    ∃! t ∈ Set.Icc (-1 : ℝ) 1,
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, energy s ≤ energy t) ∧
      TrigonalBipyramid (incoming b t) (leaving a t) (spectators r (h * t)) := by
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨0, ⟨hzero, ?_, ?_⟩, ?_⟩
  · intro s hmem
    rcases eq_or_ne s 0 with rfl | hn
    · rfl
    · exact (transition_energy_strict_max hmem hn).le
  · exact (trigonalBipyramid_iff_planar_crossing 0 hr hh ha hb).mpr rfl
  · rintro s ⟨hmem, hmax, _⟩
    by_contra hn
    exact (transition_energy_strict_max hmem hn).not_ge (hmax 0 hzero)

theorem frame_determinant (r z w : ℝ) :
    orient (frame r z w) = 3 * Real.sqrt 3 * r ^ 2 / 2 * (w - z) := by
  rw [orient_eq_diffDet]
  norm_num [diffDet, Chemlib.Structure.TetrahedralChirality.diffDet, Matrix.det_fin_three, frame, spectators, axial]
  ring

/-- The magnitudes may differ because the two axial bond lengths are independent. -/
theorem walden_inversion {r h a b : ℝ} (hr : 0 < r) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    0 < orient (substrate r h a) ∧ orient (product r h b) < 0 := by
  simp only [substrate, product, frame_determinant]
  change 0 < 3 * Real.sqrt 3 * r ^ 2 / 2 * (a * (2 + -1) - h * -1) ∧
    3 * Real.sqrt 3 * r ^ 2 / 2 * (-b * (2 - 1) - h * 1) < 0
  have hc : 0 < 3 * Real.sqrt 3 * r ^ 2 / 2 := by positivity
  exact ⟨mul_pos hc (by linarith), mul_neg_of_pos_of_neg hc (by linarith)⟩

/-- CIP-ordered frames have opposite descriptors if one volume is positive and
the other negative. A coplanar frame has neither descriptor. -/
def OppositeDescriptors (p q : Frame) : Prop :=
  (0 < orient p ∧ orient q < 0) ∨ (orient p < 0 ∧ 0 < orient q)

theorem descriptor_inverts_iff_same_parity {p q : Frame}
    (hp : 0 < orient p) (hq : orient q < 0) (initial finalOrder : Equiv.Perm (Fin 4)) :
    OppositeDescriptors (p ∘ initial) (q ∘ finalOrder) ↔
      Equiv.Perm.sign initial = Equiv.Perm.sign finalOrder := by
  unfold OppositeDescriptors
  rw [orient_perm, orient_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign initial) with hi | hi <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign finalOrder) with hf | hf <;>
    norm_num [hi, hf, hp, hq, not_lt_of_gt hp, not_lt_of_gt hq]

/-- Four strict priorities at each endpoint still allow R to remain R. -/
theorem priority_swap_retains_R {r h a b : ℝ}
    (hr : 0 < r) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    0 < orient (substrate r h a) ∧ 0 < orient (product r h b ∘ Equiv.swap 2 3) := by
  obtain ⟨hp, hq⟩ := walden_inversion hr hh ha hb
  rw [orient_perm, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  exact ⟨hp, by simpa using hq⟩

/-- Sum the elementary encounter contributions of all pairs of subpopulations.
Each entry is a nonnegative partial concentration of the same reactant. -/
def encounterFlux {m n : ℕ} (association : ℝ) (s : Fin m → ℝ≥0) (u : Fin n → ℝ≥0) : ℝ :=
  ∑ i, ∑ j, association * (s i : ℝ) * (u j : ℝ)

def concentration {n : ℕ} (c : Fin n → ℝ≥0) : ℝ := ∑ j, (c j : ℝ)

theorem encounter_flux_factorizes {m n : ℕ} (association : ℝ)
    (s : Fin m → ℝ≥0) (u : Fin n → ℝ≥0) :
    encounterFlux association s u = association * concentration s * concentration u := by
  simp only [encounterFlux, concentration, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The equilibrium population follows from equality of the two exchange fluxes. -/
theorem activated_concentration {m n : ℕ} {association dissociation activated : ℝ}
    {s : Fin m → ℝ≥0} {u : Fin n → ℝ≥0} (hd : 0 < dissociation)
    (balance : dissociation * activated = encounterFlux association s u) :
    activated = (association / dissociation) * concentration s * concentration u := by
  rw [encounter_flux_factorizes] at balance
  field_simp [hd.ne']
  linarith only [balance]

/-- Product flux counts crossings from the activated population. -/
def productFlux (crossing activated : ℝ) : ℝ := crossing * activated

theorem second_order_rate_law {m n : ℕ} {association dissociation activated : ℝ}
    (crossing : ℝ) {s : Fin m → ℝ≥0} {u : Fin n → ℝ≥0} (hd : 0 < dissociation)
    (balance : dissociation * activated = encounterFlux association s u) :
    productFlux crossing activated =
      (crossing * association / dissociation) * concentration s * concentration u := by
  rw [productFlux, activated_concentration hd balance]
  ring

/-- Independent dilution of the two reactants scales the physical flux by both factors. -/
theorem independent_concentration_scaling {m n : ℕ}
    {association dissociation activated diluted : ℝ} (crossing : ℝ)
    (x y : ℝ≥0) (s : Fin m → ℝ≥0) (u : Fin n → ℝ≥0) (hd : 0 < dissociation)
    (balance : dissociation * activated = encounterFlux association s u)
    (scaled : dissociation * diluted = encounterFlux association (fun i => x * s i)
      (fun j => y * u j)) :
    productFlux crossing diluted = (x : ℝ) * y * productFlux crossing activated := by
  rw [second_order_rate_law crossing hd scaled, second_order_rate_law crossing hd balance]
  simp only [concentration, NNReal.coe_mul, ← Finset.mul_sum]
  ring

private theorem positive_effective_coefficient {association dissociation crossing : ℝ}
    (ha : 0 < association) (hd : 0 < dissociation) (hc : 0 < crossing) :
    0 < crossing * association / dissociation := div_pos (mul_pos hc ha) hd

structure ModelAssumptions {m n : ℕ} (r h a b association dissociation crossing activated : ℝ)
    (s : Fin m → ℝ≥0) (u : Fin n → ℝ≥0) : Prop where
  radius_pos : 0 < r
  height_pos : 0 < h
  leaving_pos : 0 < a
  incoming_pos : 0 < b
  association_pos : 0 < association
  dissociation_pos : 0 < dissociation
  crossing_pos : 0 < crossing
  exchange_balance : dissociation * activated = encounterFlux association s u

/-- A unit partial concentration of each reactant gives a populated transition state. -/
theorem modelAssumptions_satisfiable :
    ModelAssumptions 1 1 1 1 1 1 1 1 (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
  constructor <;> norm_num [encounterFlux, Fin.sum_univ_succ]

theorem modelAssumptions_bridge {m n : ℕ}
    {r h a b association dissociation crossing activated : ℝ}
    {s : Fin m → ℝ≥0} {u : Fin n → ℝ≥0}
    (model : ModelAssumptions r h a b association dissociation crossing activated s u)
    (initial finalOrder : Equiv.Perm (Fin 4)) :
    (∃! t ∈ Set.Icc (-1 : ℝ) 1, (∀ v ∈ Set.Icc (-1 : ℝ) 1, energy v ≤ energy t) ∧
      TrigonalBipyramid (incoming b t) (leaving a t) (spectators r (h * t))) ∧
    (0 < orient (substrate r h a) ∧ orient (product r h b) < 0) ∧
    (OppositeDescriptors (substrate r h a ∘ initial) (product r h b ∘ finalOrder) ↔
      Equiv.Perm.sign initial = Equiv.Perm.sign finalOrder) ∧
    0 < crossing * association / dissociation ∧
    productFlux crossing activated =
      (crossing * association / dissociation) * concentration s * concentration u := by
  have hv := walden_inversion model.radius_pos model.height_pos model.leaving_pos model.incoming_pos
  exact ⟨transitionState_trigonalBipyramid model.radius_pos model.height_pos.ne' model.leaving_pos
      model.incoming_pos,
    hv, descriptor_inverts_iff_same_parity hv.1 hv.2 initial finalOrder,
    positive_effective_coefficient model.association_pos model.dissociation_pos model.crossing_pos,
    second_order_rate_law crossing model.dissociation_pos model.exchange_balance⟩

end

end FormalChem.OrganicAndInorganic.SN2WaldenInversion
