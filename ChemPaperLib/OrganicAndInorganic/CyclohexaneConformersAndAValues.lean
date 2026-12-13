import ChemPaperLib.Foundations.Premises
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Ideal cyclohexane, ring inversion and the A value

The integer coordinates describe regular tetrahedral bond directions up to a
common length scale. In the boat, one end carbon has been reflected across the
plane of the four side carbons. Torsions are unsigned angles between oriented
plane normals. Reading a ring bond in both directions gives twelve readings of
six endocyclic torsions. An eclipsed bond here counts one endocyclic C-C-C-C
torsion, irrespective of the number of hydrogen pairs seen down the same bond.

The two chairs have the same torsional contribution. A single substituent has
one site on a fixed face at a fixed carbon, with an additive interaction for
each same-face 1,3-diaxial contact. Concentrations are canonical equilibrium
weights for two states with the same multiplicity and a positive total amount.

## ModelAssumptions

- **Dimensions and positivity**: Inherited `R` (`J·mol⁻¹·K⁻¹`, `R_pos : 0 < R`) and `T` (`K`, `T_pos : 0 < T`); `total` is total conformer concentration (`mol·m⁻³` or amount in `mol`, `total_pos : 0 < total`), `common` and `perContact` are molar free energies (`J·mol⁻¹`), and `chair : Bool` and `carbon : Carbon` (`Fin 6`) are dimensionless discrete selectors.
- **Model choices**: Ring geometry uses exact ideal tetrahedral integer coordinates (`skeleton`, `skeleton_tetrahedral`) with equal torsional baselines in both chairs and two eclipsed C–C bonds in the ideal boat (`boat_has_two_eclipsed_bonds`). Substituent free energy (`chairEnergy`) is strictly additive in same-face 1,3-diaxial contacts (`contacts`), and equilibrium populations (`concentration`) follow a two-state canonical Boltzmann law (`weight`) with equal state multiplicities.
- **Validity window**: No independent dimensionless validity threshold is modeled in `ModelAssumptions`; thermodynamic identities hold for all `R > 0`, `T > 0`, `total > 0`, and real `perContact`, with Boltzmann population ratios governed by the dimensionless exponent `-(G - H) / (R * T)` in `equilibrium_ratio`.
- **Failure modes**: Non-additive substituent energies break the factor-of-two contact gap in `diaxial_energy_gap` and `modelAssumptions_bridge`; `total ≤ 0` breaks `equilibrium_concentrations`, and `R = 0` or `T = 0` makes the `R * T` divisor degenerate in `aValue_eq_energyDifference` (while `R ≤ 0` or `T ≤ 0` leaves the physical thermal window `0 < R, 0 < T` required by `ModelAssumptions`). Independently of additive `chairEnergy`, the geometric theorems (`chair_torsion`, `boat_torsion`, `ringFlip_exchanges_sites`, `ringFlip_bijective`, `chair_site_counts`) still hold, `equilibrium_concentrations` holds for all real `R, T` whenever `0 < total`, and the generic two-state identity `aValue_eq_energyDifference` still holds whenever `0 < R`, `0 < T`, and `0 < total`.
- **Prerequisite structure**: `ModelAssumptions` (6 local fields; `extends ThermalState`).
-/

namespace ChemPaperLib.OrganicAndInorganic.CyclohexaneConformersAndAValues

open ChemPaperLib.Foundations.Premises

abbrev Carbon := Fin 6
abbrev Vector3 := ℤ × ℤ × ℤ

def displacement (a b : Vector3) : Vector3 :=
  (b.1 - a.1, b.2.1 - a.2.1, b.2.2 - a.2.2)

def dot (a b : Vector3) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def cross (a b : Vector3) : Vector3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2,
    a.1 * b.2.1 - a.2.1 * b.1)

/-- The four side carbons lie in the plane -x-2y+z = -6.
The end carbons are opposite in the chair and on the same side in the boat. -/
def skeleton (boat : Bool) : Carbon → Vector3
  | 0 => if boat then (2, 4, -2) else (0, 0, 0)
  | 1 => (3, 3, 3)
  | 2 => (0, 6, 6)
  | 3 => (-3, 9, 3)
  | 4 => (-6, 6, 0)
  | 5 => (-3, 3, -3)

def ringBond (boat : Bool) (i : Carbon) : Vector3 :=
  displacement (skeleton boat i) (skeleton boat (i + 1))

def planeNormal (a b c : Vector3) : Vector3 :=
  cross (displacement a b) (displacement b c)

/-- Squared norms and dot product in the Gram matrix of the two plane normals. -/
def normalGram (a b c d : Vector3) : ℤ × ℤ × ℤ :=
  let u := planeNormal a b c
  let v := planeNormal b c d
  (dot u u, dot v v, dot u v)

/-- The label i refers to the central bond from i to i+1 in either reading. -/
def ringGram (boat reverse : Bool) (i : Carbon) : ℤ × ℤ × ℤ :=
  let p := skeleton boat
  let a := p (i + 5)
  let b := p i
  let c := p (i + 1)
  let d := p (i + 2)
  if reverse then normalGram d c b a else normalGram a b c d

noncomputable def gramAngle (g : ℤ × ℤ × ℤ) : ℝ :=
  Real.arccos (g.2.2 / Real.sqrt ((g.1 : ℝ) * g.2.1))

noncomputable def torsion (boat reverse : Bool) (i : Carbon) : ℝ :=
  gramAngle (ringGram boat reverse i)

private theorem gram_coordinates : ∀ (boat rev : Bool) (i : Carbon),
    ringGram boat rev i =
      (648, 648, if boat = true ∧ (i = 1 ∨ i = 4) then 648 else 324) := by decide

private theorem sixty : gramAngle (648, 648, 324) = Real.pi / 3 := by
  unfold gramAngle
  norm_num
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private theorem zeroAngle : gramAngle (648, 648, 648) = 0 := by
  norm_num [gramAngle, Real.arccos_one]

theorem chair_torsion (i : Carbon) (rev : Bool) : torsion false rev i = Real.pi / 3 := by
  simpa [torsion, gram_coordinates] using sixty

/-- Forgetting orientation gives six distinct physical bonds. Reversal
preserves the angle in both geometries. -/
theorem ring_torsions_up_to_reversal :
    (Finset.univ.image (fun s : Carbon × Bool => ({s.1, s.1 + 1} : Finset Carbon))).card = 6 ∧
      ∀ (boat : Bool) (i : Carbon), torsion boat true i = torsion boat false i :=
  ⟨by decide, fun boat i => by simp [torsion, gram_coordinates]⟩

theorem boat_torsion (i : Carbon) (rev : Bool) :
    torsion true rev i = if i = 1 ∨ i = 4 then 0 else Real.pi / 3 := by
  by_cases h : i = 1 ∨ i = 4 <;> simp [torsion, gram_coordinates, h, zeroAngle, sixty]

/-- The chair axis is normal to the two alternating carbon triangles.
Central inversion gives the other ideal chair, up to an in-plane rotation. -/
def chairPoint (inverted : Bool) (i : Carbon) : Vector3 :=
  if inverted then -(skeleton false i) else skeleton false i

def axis : Vector3 := (-1, -1, 1)

/-- The high triangle points axially up, the low triangle axially down. -/
def axialUp (inverted : Bool) (i : Carbon) : Bool :=
  decide (0 < dot axis (displacement (chairPoint inverted (i + 3)) (chairPoint inverted i)))

/-- A local site consists of a carbon and its bond kind (true for axial). -/
abbrev Site := Carbon × Bool

/-- Outward ring bond from i to j in a chair. -/
def outward (c : Bool) (i j : Carbon) : Vector3 :=
  displacement (chairPoint c i) (chairPoint c j)

/-- The axial bond is parallel to the chair axis. Completing the tetrahedron
by zero vector sum gives the equatorial bond. -/
def hydrogenBond (c : Bool) (s : Site) : Vector3 :=
  let axial : Vector3 := if axialUp c s.1 then (-3, -3, 3) else (3, 3, -3)
  if s.2 then axial else -(outward c s.1 (s.1 + 5) + outward c s.1 (s.1 + 1) + axial)

def siteUp (inverted : Bool) (s : Site) : Bool :=
  decide (0 < dot axis (hydrogenBond inverted s))

/-- Turning up the end carbon reflects the local tetrahedra at that carbon
and its two neighbors. The normal (-1,-2,1) has squared norm six, so the
reflection subtracts one third of the dot product times the normal.
All incident chair vectors have coordinates divisible by three. -/
private def boatReflection (v : Vector3) : Vector3 :=
  let k := dot v (-1, -2, 1) / 3
  (v.1 + k, v.2.1 + 2 * k, v.2.2 - k)

def hydrogenPoint (boat : Bool) (s : Site) : Vector3 :=
  let v := hydrogenBond false s
  skeleton boat s.1 + (if boat && (s.1 == 0 || s.1 == 1 || s.1 == 5) then boatReflection v else v)

/-- All C-C and scaled C-H directions have squared length 27. Distinct
outward bonds at a vertex have dot product -9, i.e. cosine -1/3. -/
theorem skeleton_tetrahedral : ∀ (boat : Bool) (i : Carbon) (k : Bool),
    let h := displacement (skeleton boat i) (hydrogenPoint boat (i, k))
    let other := displacement (skeleton boat i) (hydrogenPoint boat (i, !k))
    let f := ringBond boat i
    let b := displacement (skeleton boat i) (skeleton boat (i + 5))
    dot f f = 27 ∧ dot h h = 27 ∧ dot f b = -9 ∧
      dot h f = -9 ∧ dot h b = -9 ∧ dot h other = -9 := by decide

/-- A hydrogen pair across a ring bond: carbon of origin and one hydrogen
choice at each end of the bond. -/
abbrev VicinalPair := Carbon × Bool × Bool

def hydrogenGram (boat : Bool) (s : VicinalPair) : ℤ × ℤ × ℤ :=
  let j := s.1 + 1
  normalGram (hydrogenPoint boat (s.1, s.2.1)) (skeleton boat s.1)
    (skeleton boat j) (hydrogenPoint boat (j, s.2.2))

noncomputable def hydrogenTorsion (boat : Bool) (s : VicinalPair) : ℝ :=
  gramAngle (hydrogenGram boat s)

private theorem hydrogen_normals : ∀ (boat : Bool) (s : VicinalPair),
    (hydrogenGram boat s).1 = 648 ∧ (hydrogenGram boat s).2.1 = 648 := by decide

private theorem hydrogen_angles (boat : Bool) (s : VicinalPair) (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ Real.pi) (u : ℤ) (hu : Real.cos t = (u : ℝ) / 648) :
    hydrogenTorsion boat s = t ↔ (hydrogenGram boat s).2.2 = u := by
  obtain ⟨h1, h2⟩ := hydrogen_normals boat s
  have bounded : ∀ (b : Bool) (p : VicinalPair),
      -648 ≤ (hydrogenGram b p).2.2 ∧ (hydrogenGram b p).2.2 ≤ 648 := by decide
  obtain ⟨hl, hh⟩ := bounded boat s
  unfold hydrogenTorsion gramAngle
  rw [h1, h2]
  norm_num
  constructor
  · intro h
    have hc := congrArg Real.cos h
    have lower : (-648 : ℝ) ≤ ((hydrogenGram boat s).2.2 : ℝ) := by exact_mod_cast hl
    have upper : ((hydrogenGram boat s).2.2 : ℝ) ≤ 648 := by exact_mod_cast hh
    rw [Real.cos_arccos (by linarith) (by linarith), hu] at hc
    exact_mod_cast (show ((hydrogenGram boat s).2.2 : ℝ) = u by linarith)
  · intro h
    rw [h, ← hu, Real.arccos_cos ht ht']

private theorem hydrogen_angle_count (boat : Bool) (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ Real.pi) (u : ℤ) (hu : Real.cos t = (u : ℝ) / 648) :
    Set.ncard {s : VicinalPair | hydrogenTorsion boat s = t} =
      (Finset.univ.filter (fun s : VicinalPair => (hydrogenGram boat s).2.2 = u)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext s
  simpa only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    using hydrogen_angles boat s t ht ht' u hu

/-- All twelve directed skeletal readings are gauche. The 24 H-C-C-H
pairs have a different distribution: eighteen gauche and six anti. -/
theorem chair_directed_readings :
    Fintype.card (Carbon × Bool) = 12 ∧
    (∀ s : Carbon × Bool, torsion false s.2 s.1 = Real.pi / 3) ∧
    Set.ncard {s : VicinalPair | hydrogenTorsion false s = Real.pi / 3} = 18 ∧
    Set.ncard {s : VicinalPair | hydrogenTorsion false s = Real.pi} = 6 := by
  refine ⟨by decide, fun s => chair_torsion s.1 s.2, ?_, ?_⟩
  · rw [hydrogen_angle_count false _ (by positivity) (by linarith [Real.pi_pos]) 324
      (by norm_num [Real.cos_pi_div_three])]
    decide
  · rw [hydrogen_angle_count false _ Real.pi_pos.le le_rfl (-648) (by norm_num)]
    decide

/-- Two distinct ring bonds eclipse in the ideal boat. Counting H-C-C-H
pairs individually gives four eclipses. -/
theorem boat_has_two_eclipsed_bonds :
    {i : Carbon | torsion true false i = 0} = ({1, 4} : Set Carbon) ∧
    Set.ncard {i : Carbon | torsion true false i = 0} = 2 ∧
    Set.ncard {s : VicinalPair | hydrogenTorsion true s = 0} = 4 := by
  have he : {i : Carbon | torsion true false i = 0} = ({1, 4} : Set Carbon) := by
    ext i
    by_cases h : i = 1 ∨ i = 4 <;> simp [boat_torsion, h, (by positivity : Real.pi / 3 ≠ 0)] <;> tauto
  refine ⟨he, by rw [he, Set.ncard_pair (by decide : (1 : Carbon) ≠ 4)], ?_⟩
  rw [hydrogen_angle_count true 0 le_rfl Real.pi_pos.le 648 (by norm_num)]
  decide

/-- Transport keeps the carbon label and selects the bond on the old face. -/
def ringFlip (inverted : Bool) (s : Site) : Site :=
  (s.1, siteUp inverted s == axialUp (!inverted) s.1)

theorem ringFlip_preserves_carbon_and_face : ∀ (c : Bool) (s : Site),
    (ringFlip c s).1 = s.1 ∧ siteUp (!c) (ringFlip c s) = siteUp c s := by decide

theorem ringFlip_exchanges_sites : ∀ (c : Bool) (s : Site),
    (ringFlip c s).2 = !s.2 := by decide

theorem ringFlip_involutive : ∀ (c : Bool) (s : Site), ringFlip (!c) (ringFlip c s) = s := by
  decide

theorem ringFlip_bijective (c : Bool) :
    Function.Bijective (ringFlip c) ∧ Function.Bijective (fun i : Carbon => (ringFlip c (i, true)).1) := by
  have hl : Function.LeftInverse (ringFlip (!c)) (ringFlip c) := ringFlip_involutive c
  have hr : Function.RightInverse (ringFlip (!c)) (ringFlip c) := by
    intro s
    simpa only [Bool.not_not] using ringFlip_involutive (!c) s
  exact ⟨⟨hl.injective, hr.surjective⟩, Function.bijective_id⟩

/-- The axial directions are exactly the ones parallel to the chair axis.
The geometric classification yields six axial and six equatorial hydrogens
in each of the two chairs. -/
theorem chair_site_counts : ∀ (c : Bool) (axial : Bool),
    (∀ s : Site, cross (hydrogenBond c s) axis = 0 ↔ s.2 = true) ∧
    (Finset.univ.filter (fun s : Site =>
      decide (cross (hydrogenBond c s) axis = 0) = axial)).card = 6 := by decide

noncomputable section

def weight (R T G : ℝ) : ℝ := Real.exp (-G / (R * T))

/-- Concentration of the state of energy G, with H the other state energy. -/
def concentration (R T total G H : ℝ) : ℝ :=
  total * weight R T G / (weight R T G + weight R T H)

private theorem weight_pos (R T G : ℝ) : 0 < weight R T G := Real.exp_pos _

theorem equilibrium_concentrations (R T total G H : ℝ) (hn : 0 < total) :
    0 < concentration R T total G H ∧
    concentration R T total G H + concentration R T total H G = total := by
  have hg := weight_pos R T G
  have hh := weight_pos R T H
  constructor
  · exact div_pos (mul_pos hn hg) (add_pos hg hh)
  · unfold concentration
    rw [add_comm (weight R T H) (weight R T G), ← add_div, ← mul_add]
    exact mul_div_cancel_right₀ _ (add_pos hg hh).ne'

theorem equilibrium_ratio (R T total G H : ℝ) (hn : 0 < total) :
    concentration R T total G H / concentration R T total H G =
      Real.exp (-(G - H) / (R * T)) := by
  have hg := weight_pos R T G
  have hh := weight_pos R T H
  unfold concentration
  rw [add_comm (weight R T H) (weight R T G),
    show -(G - H) / (R * T) = -G / (R * T) - -H / (R * T) by ring, Real.exp_sub]
  change _ = weight R T G / weight R T H
  field_simp [hn.ne', hh.ne', (add_pos hg hh).ne']

theorem aValue_eq_energyDifference (R T total axial equatorial : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < total) :
    -(R * T) * Real.log (concentration R T total axial equatorial /
      concentration R T total equatorial axial) = axial - equatorial := by
  rw [equilibrium_ratio _ _ _ _ _ hn, Real.log_exp]
  field_simp [hR.ne', hT.ne']

/-- Other axial sites on the substituent face one carbon removed along the ring. -/
def contacts (c : Bool) (s : Site) : Finset Carbon :=
  Finset.univ.filter fun j =>
    s.2 = true ∧ (j = s.1 + 2 ∨ j = s.1 + 4) ∧ axialUp c j = siteUp c s

def chairEnergy (common perContact : ℝ) (c : Bool) (s : Site) : ℝ :=
  common + (contacts c s).card * perContact

theorem diaxial_energy_gap (common perContact : ℝ) (c : Bool) (i : Carbon) :
    (contacts c (i, true)).card = 2 ∧ (contacts (!c) (ringFlip c (i, true))).card = 0 ∧
    chairEnergy common perContact c (i, true) -
      chairEnergy common perContact (!c) (ringFlip c (i, true)) = 2 * perContact := by
  have counts : ∀ (b : Bool) (j : Carbon), (contacts b (j, true)).card = 2 ∧
      (contacts (!b) (ringFlip b (j, true))).card = 0 := by decide
  obtain ⟨ha, he⟩ := counts c i
  exact ⟨ha, he, by simp [chairEnergy, ha, he]⟩

structure ModelAssumptions extends ThermalState where
  total : ℝ
  common : ℝ
  perContact : ℝ
  chair : Bool
  carbon : Carbon
  total_pos : 0 < total

/-- A concrete positive-temperature, positive-concentration model. -/
def exampleModel : ModelAssumptions :=
  { R := 1, T := 1, total := 1, common := 0, perContact := 1, chair := false, carbon := 0
    R_pos := one_pos, T_pos := one_pos, total_pos := one_pos }

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    let axial := chairEnergy m.common m.perContact m.chair (m.carbon, true)
    let equatorial := chairEnergy m.common m.perContact (!m.chair) (ringFlip m.chair (m.carbon, true))
    let ca := concentration m.R m.T m.total axial equatorial
    let ce := concentration m.R m.T m.total equatorial axial
    0 < ca ∧ 0 < ce ∧ ca + ce = m.total ∧
      -(m.R * m.T) * Real.log (ca / ce) = axial - equatorial ∧
      axial - equatorial = 2 * m.perContact := by
  dsimp only
  exact ⟨(equilibrium_concentrations _ _ _ _ _ m.total_pos).1,
    (equilibrium_concentrations _ _ _ _ _ m.total_pos).1,
    (equilibrium_concentrations _ _ _ _ _ m.total_pos).2,
    aValue_eq_energyDifference _ _ _ _ _ m.R_pos m.T_pos m.total_pos,
    (diaxial_energy_gap _ _ _ _).2.2⟩

end

end ChemPaperLib.OrganicAndInorganic.CyclohexaneConformersAndAValues
