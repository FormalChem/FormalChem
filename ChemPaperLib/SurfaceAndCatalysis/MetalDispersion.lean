/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Foundations.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Metal dispersion and crystallite size

For monodisperse spheres the continuous exposed and total atom counts are area per
surface-atom footprint and volume per atomic volume, respectively. Counts need not be
integers. Catalyst-mass rates use a metal mass fraction, a metal molar mass, and
turnover frequency (events per exposed atom per unit time). Chemisorption assumes
saturation of the accessible metal with a known adsorbate-to-site ratio.

Two qualifications to CAT-SURF-015 matter. At positive diameter the right limit of
dispersion is one exactly at the critical diameter. Equating particle volume to one
atomic volume does not ensure this calibration: a unit-diameter sphere with atomic
volume π/6 and footprint 2π has dispersion 1/2. Also, metal loading divided by molar
mass gives moles per catalyst mass; converting this to atoms requires multiplication
by Avogadro's constant. Division gives a different result whenever exposed loading
is nonzero. The continuum laws apply physically only when the exposed count does
not exceed the total count.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (7 local fields — `atomicVolume`, `footprint`,
  `diameter`, `volume_pos`, `footprint_pos`, `diameter_pos`, `sites_le_atoms`; no parent).
- **Physical idealizations**: Identical spherical crystallites have continuous volume and surface
  atom counts.
- **Validity regime**: Positive geometric scales and a surface count at most the total keep
  dispersion in `(0,1]`.
- **Failure modes**: Below the critical diameter the continuous formula predicts more exposed
  atoms than total atoms.
- **Regime-independent results**: The area-to-volume ratio is six divided by positive diameter
  independently of atomic packing.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.MetalDispersion

noncomputable section

open ChemPaperLib.Foundations.Units (avogadroConstant avogadroConstant_pos)
open Filter Set
open scoped Topology

/-- Surface area and volume use the sphere diameter as length coordinate. -/
def sphereArea (d : ℝ) : ℝ := Real.pi * d ^ 2
/-- Volume of a sphere of diameter `d`. -/
def sphereVolume (d : ℝ) : ℝ := Real.pi * d ^ 3 / 6

/-- Surface area divided by the footprint of one exposed atom. -/
def surfaceAtoms (a d : ℝ) : ℝ := sphereArea d / a
/-- Particle volume divided by the volume per atom. -/
def totalAtoms (v d : ℝ) : ℝ := sphereVolume d / v
/-- Ratio of exposed to total atom counts. -/
def dispersion (v a d : ℝ) : ℝ := surfaceAtoms a d / totalAtoms v d
/-- Diameter at which the continuous model gives unit dispersion. -/
def criticalDiameter (v a : ℝ) : ℝ := 6 * v / a

/-- Surface area per unit metal mass at metal mass density ρ. -/
def specificSurfaceArea (ρ d : ℝ) : ℝ := sphereArea d / (ρ * sphereVolume d)

/-- Multiply sites per particle by particles per catalyst mass. The mass of one
particle is its atom count times the molar mass divided by Avogadro's constant. -/
def exposedPerMass (v a d loading molarMass : ℝ) : ℝ :=
  surfaceAtoms a d * (loading / (totalAtoms v d * molarMass / avogadroConstant.value))

/-- Saturated uptake in adsorbate molecules per catalyst mass; σ is molecules per site. -/
def uptake (σ v a d loading molarMass : ℝ) : ℝ :=
  σ * exposedPerMass v a d loading molarMass

/-- Events per unit catalyst mass and time for a size-dependent per-site frequency. -/
def massRate (tof : ℝ → ℝ) (v a d loading molarMass : ℝ) : ℝ :=
  tof d * exposedPerMass v a d loading molarMass

/-- Positive material and particle parameters with an available-atom budget. -/
structure ModelAssumptions where
  /-- Volume per metal atom. -/
  atomicVolume : ℝ
  /-- Surface area occupied by one exposed atom. -/
  footprint : ℝ
  /-- Crystallite diameter. -/
  diameter : ℝ
  volume_pos : 0 < atomicVolume
  footprint_pos : 0 < footprint
  diameter_pos : 0 < diameter
  sites_le_atoms : surfaceAtoms footprint diameter ≤ totalAtoms atomicVolume diameter

theorem sphereArea_div_volume {d : ℝ} (hd : 0 < d) :
    sphereArea d / sphereVolume d = 6 / d := by
  unfold sphereArea sphereVolume
  field_simp [Real.pi_ne_zero, hd.ne']

theorem dispersion_eq {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) :
    dispersion v a d = 6 * v / (a * d) := by
  unfold dispersion surfaceAtoms totalAtoms sphereArea sphereVolume
  field_simp [Real.pi_ne_zero, hv.ne', ha.ne', hd.ne']

private theorem dispersion_eq_critical_div {v a d : ℝ}
    (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) :
    dispersion v a d = criticalDiameter v a / d := by
  rw [dispersion_eq hv ha hd, criticalDiameter, div_div]

private theorem critical_pos {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    0 < criticalDiameter v a := div_pos (mul_pos (by norm_num) hv) ha

theorem dispersion_strictAntiOn {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    StrictAntiOn (dispersion v a) (Ioi 0) := by
  intro x hx y hy hxy
  rw [dispersion_eq_critical_div hv ha hx, dispersion_eq_critical_div hv ha hy]
  exact div_lt_div_of_pos_left (critical_pos hv ha) hx hxy

theorem dispersion_le_one_iff {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) :
    dispersion v a d ≤ 1 ↔ criticalDiameter v a ≤ d := by
  rw [dispersion_eq_critical_div hv ha hd, div_le_one hd]

/-- Limiting dispersion on approach from larger crystallites singles out exactly
one positive diameter, even if an independently chosen atomic diameter differs. -/
theorem dispersion_tendsto_one_iff {v a b : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (dispersion v a) (𝓝[>] b) (𝓝 1) ↔ b = criticalDiameter v a := by
  have hlim : Tendsto (dispersion v a) (𝓝[>] b) (𝓝 (criticalDiameter v a / b)) := by
    apply (tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) hb.ne').congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (dispersion_eq_critical_div hv ha (hb.trans hx)).symm
  constructor
  · intro h
    have he := (div_eq_iff hb.ne').mp (tendsto_nhds_unique hlim h)
    simpa using he.symm
  · rintro rfl
    simpa [div_self (critical_pos hv ha).ne'] using hlim

theorem dispersion_tendsto_zero {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    Tendsto (dispersion v a) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℝ => criticalDiameter v a / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  exact (dispersion_eq_critical_div hv ha hd).symm

/-- One atom by volume and an admissible surface fraction strictly below unity. -/
theorem singleAtomVolume_counterexample :
    totalAtoms (Real.pi / 6) 1 = 1 ∧ dispersion (Real.pi / 6) (2 * Real.pi) 1 = 1 / 2 := by
  constructor
  · simp [totalAtoms, sphereVolume, Real.pi_ne_zero]
  · rw [dispersion_eq (by positivity) (by positivity) (by norm_num)]
    field_simp [Real.pi_ne_zero]

theorem specificSurfaceArea_eq (ρ : ℝ) {d : ℝ} (hd : 0 < d) :
    specificSurfaceArea ρ d = 6 / (ρ * d) := by
  unfold specificSurfaceArea
  rw [mul_comm ρ, ← div_div, sphereArea_div_volume hd, div_div, mul_comm d ρ]

/-- Counting particles per mass gives the product of the exposed molar amount and
the (dimensioned) Avogadro constant from Foundations.Units. -/
theorem exposedPerMass_eq (v a d loading molarMass : ℝ) :
    exposedPerMass v a d loading molarMass =
      dispersion v a d * loading / molarMass * avogadroConstant.value := by
  simp only [exposedPerMass, dispersion, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- For positive molar mass the catalogue's division formula agrees with the count
exactly at zero exposed loading. In particular any positive exposed loading refutes it. -/
theorem avogadro_division_iff {v a d loading molarMass : ℝ} (hM : 0 < molarMass) :
    exposedPerMass v a d loading molarMass =
      dispersion v a d * loading / molarMass / avogadroConstant.value ↔
      dispersion v a d * loading = 0 := by
  rw [exposedPerMass_eq]
  have hN : 1 < avogadroConstant.value := by norm_num [avogadroConstant]
  let x := dispersion v a d * loading / molarMass
  change x * avogadroConstant.value = x / avogadroConstant.value ↔ _
  rw [eq_div_iff avogadroConstant_pos.ne', mul_assoc]
  constructor
  · intro h
    have hz : x * (avogadroConstant.value * avogadroConstant.value - 1) = 0 := by
      rw [mul_sub, h, mul_one, sub_self]
    have hsq : 1 < avogadroConstant.value * avogadroConstant.value := by nlinarith
    have hx := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hsq.ne')
    exact (div_eq_zero_iff.mp hx).resolve_right hM.ne'
  · intro hz
    simp [x, hz]

/-- The unit-loading, unit-molar-mass normalization gives half a mole of exposed
atoms per catalyst mass in the preceding single-atom-volume example. -/
private theorem avogadro_division_counterexample :
    exposedPerMass (Real.pi / 6) (2 * Real.pi) 1 1 1 ≠
      dispersion (Real.pi / 6) (2 * Real.pi) 1 * 1 / 1 / avogadroConstant.value := by
  rw [ne_eq, avogadro_division_iff (by norm_num), singleAtomVolume_counterexample.2]
  norm_num

/-- Recover dispersion by converting saturated uptake back to exposed sites and
normalizing by total metal atoms per catalyst mass. -/
theorem dispersion_from_chemisorption {σ loading molarMass : ℝ} (v a d : ℝ)
    (hσ : 0 < σ) (hw : 0 < loading) (hM : 0 < molarMass) :
    uptake σ v a d loading molarMass / σ / (loading / molarMass * avogadroConstant.value) =
      dispersion v a d := by
  rw [uptake, exposedPerMass_eq]
  field_simp [hσ.ne', hw.ne', hM.ne', avogadroConstant_pos.ne']

/-- Constant per-site TOF at fixed loading gives an inverse-diameter mass rate. -/
theorem structureInsensitive_rate {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d)
    (k loading molarMass : ℝ) :
    massRate (fun _ => k) v a d loading molarMass =
      (k * criticalDiameter v a * loading / molarMass * avogadroConstant.value) / d := by
  rw [massRate, exposedPerMass_eq, dispersion_eq_critical_div hv ha hd]
  simp only [div_eq_mul_inv]
  ring

/-- General structure-sensitive scaling: the size-normalized mass rate changes in
the same proportion as per-site TOF. Cross multiplication also covers zero TOFs. -/
theorem structureSensitive_rate_scaling {v a d₁ d₂ : ℝ}
    (hv : 0 < v) (ha : 0 < a) (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (tof : ℝ → ℝ) (loading molarMass : ℝ) :
    massRate tof v a d₂ loading molarMass * d₂ * tof d₁ =
      massRate tof v a d₁ loading molarMass * d₁ * tof d₂ := by
  simp only [massRate, exposedPerMass_eq, dispersion_eq_critical_div hv ha h₁,
    dispersion_eq_critical_div hv ha h₂]
  field_simp [h₁.ne', h₂.ne']

/-- For a per-site law k/dⁿ the mass-rate exponent is n+1. -/
theorem structureSensitive_powerLaw {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d)
    (n : ℕ) (k loading molarMass : ℝ) :
    massRate (fun x => k / x ^ n) v a d loading molarMass =
      (k * criticalDiameter v a * loading / molarMass * avogadroConstant.value) /
        d ^ (n + 1) := by
  rw [massRate, exposedPerMass_eq, dispersion_eq_critical_div hv ha hd, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨⟨Real.pi / 6, 2 * Real.pi, 1, by positivity, by positivity, by norm_num, ?_⟩⟩
  rw [singleAtomVolume_counterexample.1]
  unfold surfaceAtoms sphereArea
  rw [div_le_one (by positivity)]
  nlinarith [Real.pi_pos]

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    0 < dispersion m.atomicVolume m.footprint m.diameter ∧
      dispersion m.atomicVolume m.footprint m.diameter ≤ 1 ∧
      criticalDiameter m.atomicVolume m.footprint ≤ m.diameter := by
  have ht : 0 < totalAtoms m.atomicVolume m.diameter := by
    unfold totalAtoms sphereVolume
    exact div_pos (div_pos (mul_pos Real.pi_pos (pow_pos m.diameter_pos _)) (by norm_num))
      m.volume_pos
  have hs : 0 < surfaceAtoms m.footprint m.diameter := by
    exact div_pos (mul_pos Real.pi_pos (pow_pos m.diameter_pos _)) m.footprint_pos
  have hup : dispersion m.atomicVolume m.footprint m.diameter ≤ 1 :=
    (div_le_one ht).2 m.sites_le_atoms
  exact ⟨div_pos hs ht, hup,
    (dispersion_le_one_iff m.volume_pos m.footprint_pos m.diameter_pos).1 hup⟩

end

end ChemPaperLib.SurfaceAndCatalysis.MetalDispersion
