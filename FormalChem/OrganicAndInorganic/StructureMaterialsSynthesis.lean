module

public import Chemlib.Foundations.Premises
public import FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis
public import FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation
public import FormalChem.OrganicAndInorganic.ChelateEffect
public import FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues
public import FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale
public import FormalChem.OrganicAndInorganic.HammettMicroscopic
public import FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity
public import FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction
public import FormalChem.MaterialsAndSolidState.CrystalPacking
public import FormalChem.MaterialsAndSolidState.Crystallography
public import FormalChem.MaterialsAndSolidState.CurieWeiss
public import FormalChem.MaterialsAndSolidState.GriffithFracture
public import FormalChem.MaterialsAndSolidState.PointDefects
public import FormalChem.MaterialsAndSolidState.VoigtReussBounds

/-!
# Structural populations, kinetic response and material properties

## Physical scope

Boltzmann ratios are compared at matched reduced energy gaps. This is a correspondence
between populations, with no claim that rotamers create vacancies. Each vacant site
contributes one independent magnetic centre. The kinetic comparison uses an affine
barrier with a common slope and prefactor. Solvent and substituent effects are
separable only for the explicitly factored rate ratio. Cubic plane spacing is geometric
and implies no diffraction intensity. Fracture bounds use a scalar effective modulus
and a common crack geometry and surface energy.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis

open FormalChem.MaterialsAndSolidState Chemlib.Foundations.Premises

open CyclohexaneConformersAndAValues VSEPRGeometryPrediction in
/-- The angle between a ring bond and a hydrogen bond equals the VSEPR ground-state angle. -/
theorem ring_angle (boat : Bool) (i : Carbon) (k : Bool) (a b : Fin 4) (hab : a ≠ b) :
    let h := displacement (skeleton boat i) (hydrogenPoint boat (i, k))
    let f := ringBond boat i
    gramAngle (dot h h, dot f f, dot h f) =
      InnerProductGeometry.angle (tetrahedralSites a) (tetrahedralSites b) := by
  obtain ⟨hf, hh, _, hhf, _⟩ := skeleton_tetrahedral boat i k
  dsimp only
  rw [hf, hh, hhf, tetrahedral_minimum_angle.2 a b hab]
  norm_num [gramAngle, ← sq, Real.sqrt_sq]

open AlkaneConformationalAnalysis CyclohexaneConformersAndAValues in
/-- Two equivalent gauche states double the axial odds at an equal conformer energy gap. -/
theorem degenerate_conformer_ratio (M : ThermalState) {b s total : ℝ}
    (hs : 0 < s) (hb : s < b) (ht : 0 < total) (common : ℝ) (c : Bool) (i : Carbon) :
    let G := chairEnergy common (9 * s / 20) c (i, true)
    let H := chairEnergy common (9 * s / 20) (!c) (ringFlip c (i, true))
    (population b s M.R M.T 1 + population b s M.R M.T 2) / population b s M.R M.T 0 =
      2 * (concentration M.R M.T total G H / concentration M.R M.T total H G) := by
  dsimp only
  rw [total_gauche_to_anti_ratio hs hb M.R_pos M.T_pos, equilibrium_ratio _ _ _ _ _ ht,
    (diaxial_energy_gap common (9 * s / 20) c i).2.2]
  ring_nf

open PointDefects CurieWeiss CyclohexaneConformersAndAValues in
/-- Matched two-state odds determine the Curie slope for independent vacancy moments. -/
theorem vacancy_magnetization (M : ThermalState) {m k total : ℝ} (hk : 0 < k)
    (ht : 0 < total) (N H mu G F : ℝ) (matchGap : -(G - F) / M.R = H / (m * k)) :
    HasDerivAt (classicalMagnetization (schottkyExact m N H k M.T) mu k M.T)
      ((N / (1 + concentration M.R M.T total G F / concentration M.R M.T total F G) *
        mu ^ 2 / (3 * k)) / M.T) 0 := by
  rw [equilibrium_ratio _ _ _ _ _ ht, ← div_div (-(G - F)) M.R M.T,
    matchGap, div_div H (m * k) M.T,
    ← schottkyExact_eq]
  exact curie_law _ _ _ _ hk M.T_pos

open BellEvansPolanyiRelation ChelateEffect RadicalHalogenationSelectivity in
/-- A common saddle and affine response convert a macrocycle free-energy gain to selectivity. -/
theorem macrocycle_selectivity (M : ThermalState) (Hfree Hbound saddle : ℝ)
    (n q σ l c : ℕ) (hq : 0 < q) (hs : 0 < σ) (hl : 0 < l) (hc : 0 < c)
    {h : Halogen} (hp : 0 < h.prefactor) (α : ℝ) :
    let L := exchangeGibbs M.R M.T Hfree Hbound n q σ l
    let C := exchangeGibbs M.R M.T Hfree Hbound n q σ c
    Real.log (selectivity h α M.R M.T (saddle - L) (saddle - C)) =
      α * Real.log ((l : ℝ) / c) := by
  dsimp only
  rw [hammond_log hp (mul_pos M.R_pos M.T_pos), barrier_difference,
    macrocycle_gibbs_gain _ _ _ _ _ _ _ _ _ hq hs hl hc]
  rw [div_eq_iff (mul_pos M.R_pos M.T_pos).ne']
  ring

open HammettMicroscopic GrunwaldWinsteinSolventScale in
/-- With separable rate factors the solvent residual is the microscopic Hammett shift. -/
theorem substituent_residual (M : GrunwaldWinsteinSolventScale.GrunwaldWinsteinModel)
    (r : Reaction) (o s : Solvent) (t : ThermalState)
    {A q α : ℝ} (N σ : ℝ) {E φ : ℝ → ℝ} (hA : 0 < A)
    (hφ : ∀ x, HasDerivAt φ α x) (hE : ∀ u, HasDerivAt E (-q) u) :
    r.logRateRatio M.thermalEnergy o s +
        Real.logb 10 (microscopicSeriesRate A N t.R t.T E φ σ /
          microscopicSeriesRate A N t.R t.T E φ 0) -
        sensitivity M r * ionisingPower M o s -
        r.specificResponse / (M.thermalEnergy * Real.log 10) * (s.specific - o.specific) =
      N * q * α / (t.R * t.T * Real.log 10) * σ := by
  have h := (hammett_of_electrostatic_perturbation (N_A := N) (σ := σ)
    hA t.R_pos t.T_pos hφ hE).1
  rw [two_parameter_relation, show Real.logb 10 _ = _ from h]
  ring

open CrystalPacking Crystallography in
/-- The conventional face-centred cubic (110) plane spacing equals one contact diameter. -/
theorem face_centred_spacing {r : ℝ} (hr : 0 < r) :
    dSpacing (faceCentredParameter r • (1 : Lattice)) ![1, 1, 0] = 2 * r := by
  have hp : 0 < faceCentredParameter r := by unfold faceCentredParameter; positivity
  rw [dSpacing_scale _ (by simp) _ hp, dSpacing_cubic_110, faceCentredParameter]
  field_simp

open GriffithFracture VoigtReussBounds MeasureTheory in
/-- Voigt and Reuss moduli bracket the Griffith threshold at fixed crack length. -/
theorem composite_fracture_bounds {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : Phases} {A : Set (Field X Y)} (h : VoigtReussBounds.VoigtReussBoundsModel p)
    (ha : phaseConstants 1 1 ∈ A) (hr : 0 < reuss μ ν p) {a γ : ℝ}
    (hl : 0 < a) (hg : 0 ≤ γ) :
    criticalStress (effective μ ν p A) γ a ∈
      Set.Icc (criticalStress (reuss μ ν p) γ a) (criticalStress (voigt μ ν p) γ a) := by
  have lo := reuss_le_effective μ ν h ha
  have hi := effective_le_voigt μ ν h ha
  have mono : MonotoneOn (fun E => criticalStress E γ a) (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp only
    rw [criticalStress_eq hx γ hl, criticalStress_eq hy γ hl]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by norm_num)) hg)
      (mul_pos Real.pi_pos hl).le)
  exact ⟨mono hr (hr.trans_le lo) lo, mono (hr.trans_le lo) (hr.trans_le (lo.trans hi)) hi⟩

end FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis
