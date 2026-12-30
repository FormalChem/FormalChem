module

public import Chemlib.PolymerAndSoftMatter.OsmoticVirial
public import Chemlib.PolymerAndSoftMatter.StokesEinstein
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Depletion interaction in colloid–polymer mixtures

Two hard spheres of radius `R` exclude ideal depletant centers from spheres of radius
`a = R + σ`. Their overlap frees volume for the depletants. At constant osmotic pressure
`p`, the free-energy change is `-p` times this volume, relative to separated colloids.
The physical domain is `2 * R ≤ r`, where `r` is the center distance.

Within the attraction range, the potential well depth is strictly increasing in depletant
concentration; equivalently, the signed attractive potential is strictly decreasing in
depletant concentration.

Reference: S. Asakura and F. Oosawa, “On interaction between two bodies immersed in a
solution of macromolecules”, J. Chem. Phys. 22 (1954), 1255–1256.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.DepletionInteraction

open Set Filter
open scoped Topology

noncomputable section

/-- The midplane bisects the lens into equal caps. At axial distance `z` from
the center of one sphere, its disk has squared radius `a² - z²`. Clipping the
lower integration limit at the pole gives an empty cap beyond tangency. -/
def overlapVolume (a r : ℝ) : ℝ :=
  2 * ∫ z in min r (2 * a) / 2..a, Real.pi * (a ^ 2 - z ^ 2)

/-- Overlap volume as an integral of circular cross sections. -/
theorem overlapVolume_eq_disk_integral {a r : ℝ} (hr : r ≤ 2 * a) :
    overlapVolume a r = 2 * ∫ z in r / 2..a, Real.pi * (a ^ 2 - z ^ 2) := by
  simp [overlapVolume, min_eq_left hr]

private theorem disk_integral (a s : ℝ) :
    (2 * ∫ z in s / 2..a, Real.pi * (a ^ 2 - z ^ 2)) =
      Real.pi / 12 * (2 * a - s) ^ 2 * (4 * a + s) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..),
    intervalIntegral.integral_const, integral_pow]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Factored expression for the overlap volume. -/
theorem overlapVolume_factored {a r : ℝ} (hr : r ≤ 2 * a) :
    overlapVolume a r = Real.pi / 12 * (2 * a - r) ^ 2 * (4 * a + r) := by
  rw [overlapVolume_eq_disk_integral hr, disk_integral]

/-- Dimensionless representation of the overlap volume. -/
theorem overlapVolume_normalized {a r : ℝ} (ha : 0 < a) (hr : r ≤ 2 * a) :
    overlapVolume a r = (4 * Real.pi / 3) * a ^ 3 *
      (1 - 3 * r / (4 * a) + r ^ 3 / (16 * a ^ 3)) := by
  rw [overlapVolume_factored hr]
  field_simp [ha.ne']
  ring

/-- The overlap vanishes at contact of the exclusion spheres. -/
theorem overlapVolume_zero {a r : ℝ} (hr : 2 * a ≤ r) : overlapVolume a r = 0 := by
  simp [overlapVolume, min_eq_right hr]

private theorem overlapVolume_pos {a r : ℝ} (hr : 0 ≤ r) (hlt : r < 2 * a) :
    0 < overlapVolume a r := by
  rw [overlapVolume_factored hlt.le]
  have ha : 0 < a := by linarith
  have _hgap := sub_pos.mpr hlt
  positivity

/-- The ideal pressure is the molar van 't Hoff pressure evaluated at the mass
concentration `n * Mn / N_A` corresponding to number density `n`. -/
def pressure (m : Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel) (N_A n : ℝ) : ℝ :=
  Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressure m (n * m.Mn / N_A)

/-- Ideal osmotic pressure in terms of number density. -/
theorem pressure_eq_number_density (m :
    Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel) (N_A n : ℝ) :
    pressure m N_A n = n * (m.R / N_A) * m.T := by
  unfold pressure Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressure
  rw [div_eq_mul_inv (n * m.Mn), div_eq_mul_inv m.R]
  field_simp [m.Mn_pos.ne']

/-- Signed Asakura–Oosawa potential at center distance `r`. -/
def potential (p R σ r : ℝ) : ℝ := -p * overlapVolume (R + σ) r

/-- Well depth as a positive attraction strength. -/
def depth (p R σ r : ℝ) : ℝ := -potential p R σ r

/-- Overlap produces a negative potential. -/
theorem potential_neg {p R σ r : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hr : 2 * R ≤ r) (hlt : r < 2 * (R + σ)) : potential p R σ r < 0 :=
  mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (overlapVolume_pos (by linarith) hlt)

/-- The potential vanishes beyond the depletion range. -/
theorem potential_zero_of_gap {R σ h : ℝ} (p : ℝ) (hh : 2 * σ ≤ h) :
    potential p R σ (2 * R + h) = 0 := by
  rw [potential, overlapVolume_zero (by linarith), mul_zero]

/-- Continuity of the depletion potential. -/
theorem potential_continuous (p R σ : ℝ) : Continuous (potential p R σ) := by
  change Continuous (fun r : ℝ => -p * overlapVolume (R + σ) r)
  simp only [overlapVolume, disk_integral]
  fun_prop

/-- The potential joins continuously to zero at the cutoff. -/
theorem potential_continuousAt_cutoff (p R σ : ℝ) :
    ContinuousAt (fun h => potential p R σ (2 * R + h)) (2 * σ) :=
  ((potential_continuous p R σ).comp (continuous_const.add continuous_id)).continuousAt

private theorem potential_hasDerivAt {p R σ r : ℝ} (hr : r < 2 * (R + σ)) :
    HasDerivAt (potential p R σ)
      (p * Real.pi / 4 * (2 * (R + σ) - r) * (2 * (R + σ) + r)) r := by
  let a := R + σ
  have hpoly := ((((hasDerivAt_id r).const_sub (2 * a)).pow 2).mul
    ((hasDerivAt_id r).const_add (4 * a))).const_mul (-p * (Real.pi / 12))
  apply (hpoly.congr_deriv (by dsimp [a]; ring)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hr] with x hx
  change x < 2 * (R + σ) at hx
  rw [potential, overlapVolume_factored hx.le]
  dsimp [a]
  ring

private theorem slope_pos {p a r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hlt : r < 2 * a) :
    0 < p * Real.pi / 4 * (2 * a - r) * (2 * a + r) := by
  have ha : 0 < a := by linarith
  have _hgap := sub_pos.mpr hlt
  positivity

/-- The radial force is attractive in the overlap region. -/
theorem radialForce_neg {p R σ r : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hr : r ∈ Ioo (2 * R) (2 * (R + σ))) :
    -deriv (potential p R σ) r < 0 := by
  rw [(potential_hasDerivAt hr.2).deriv]
  exact neg_lt_zero.mpr (slope_pos hp (by linarith [hr.1]) hr.2)

/-- The potential rises with separation in the overlap region. -/
theorem potential_strictMono_distance {p R σ : ℝ} (hp : 0 < p) (hR : 0 < R) :
    StrictMonoOn (potential p R σ) (Icc (2 * R) (2 * (R + σ))) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (potential_continuous ..).continuousOn
  intro r hr
  rw [interior_Icc] at hr
  exact neg_lt_zero.mp (radialForce_neg hp hR hr)

/-- Well depth increases with depletant concentration. -/
theorem depth_strictMono_concentration (m :
    Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel)
    {N_A R σ r : ℝ} (hN : 0 < N_A) (hR : 0 < R)
    (hr : 2 * R ≤ r) (hlt : r < 2 * (R + σ)) :
    StrictMono (fun n => depth (pressure m N_A n) R σ r) := by
  intro n₁ n₂ hn
  simp only [depth, potential, neg_mul, neg_neg]
  apply mul_lt_mul_of_pos_right _ (overlapVolume_pos (by linarith) hlt)
  exact Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressure_strictMono m
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hn m.Mn_pos) hN)

/-- Higher depletant concentration lowers the potential. -/
theorem potential_strictAnti_concentration (m :
    Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel)
    {N_A R σ r : ℝ} (hN : 0 < N_A) (hR : 0 < R)
    (hr : 2 * R ≤ r) (hlt : r < 2 * (R + σ)) :
    StrictAnti (fun n => potential (pressure m N_A n) R σ r) := by
  intro n₁ n₂ hn
  exact neg_lt_neg_iff.mp (depth_strictMono_concentration m hN hR hr hlt hn)

/-- Well depth scales linearly with concentration. -/
theorem depth_linear_concentration (m :
    Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel) (N_A n R σ r : ℝ) :
    depth (pressure m N_A n) R σ r = n * depth (pressure m N_A 1) R σ r := by
  simp only [depth, potential, pressure_eq_number_density]
  ring

/-- The nonzero set in the physical gap coordinate (the cutoff itself has zero depth). -/
theorem attraction_range {p R σ : ℝ} (hp : 0 < p) (hR : 0 < R) :
    {h : ℝ | 0 ≤ h ∧ potential p R σ (2 * R + h) ≠ 0} = Ico 0 (2 * σ) := by
  ext h
  change (0 ≤ h ∧ _) ↔ 0 ≤ h ∧ h < 2 * σ
  refine ⟨fun ⟨hh, hu⟩ => ⟨hh, lt_of_not_ge (fun hge => hu (potential_zero_of_gap p hge))⟩,
    fun ⟨hh, _hlt⟩ => ⟨hh, (potential_neg hp hR (by linarith) (by linarith)).ne⟩⟩

/-- Attraction range for an ideal depletant. -/
theorem ideal_attraction_range (m :
    Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel) {N_A n R σ : ℝ}
    (hN : 0 < N_A) (hn : 0 < n) (hR : 0 < R) :
    {h : ℝ | 0 ≤ h ∧ potential (pressure m N_A n) R σ (2 * R + h) ≠ 0} = Ico 0 (2 * σ) := by
  apply attraction_range _ hR
  rw [pressure_eq_number_density]
  exact mul_pos (mul_pos hn (div_pos m.R_pos hN)) m.T_pos

/-- Identifying the ideal depletant's exclusion radius with its hydrodynamic
radius expresses the measured range directly in terms of the diffusion coefficient. -/
theorem range_from_diffusion (s :
    Chemlib.PolymerAndSoftMatter.StokesEinstein.StokesEinsteinModel) {p R : ℝ}
    (hp : 0 < p) (hR : 0 < R) :
    {h : ℝ | 0 ≤ h ∧ potential p R s.a (2 * R + h) ≠ 0} =
      Ico 0 (2 * Chemlib.PolymerAndSoftMatter.StokesEinstein.einsteinRadius s.k s.T s.eta
        (Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusionCoefficient
          s.k s.T s.eta s.a s.kappa)) := by
  rw [Chemlib.PolymerAndSoftMatter.StokesEinstein.einsteinRadius_identifies_radius
    s.k_pos s.T_pos s.eta_pos s.a_pos s.kappa_pos]
  exact attraction_range hp hR

/-- Both caps contribute at contact. -/
theorem contact_depth (p R : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    depth p R σ (2 * R) = 2 * p * Real.pi * σ ^ 2 * (R + 2 * σ / 3) := by
  rw [depth, potential, overlapVolume_factored (by linarith)]
  ring

/-- Thin-depletant limit at fixed positive colloid radius and pressure. -/
theorem contact_depth_thin_limit {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    Tendsto (fun σ => depth p R σ (2 * R) / (2 * p * Real.pi * σ ^ 2 * R))
      (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun σ : ℝ => 1 + 2 * σ / (3 * R)) := by fun_prop
  have hlim : Tendsto (fun σ : ℝ => 1 + 2 * σ / (3 * R)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (h.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi 0)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [contact_depth _ _ hσ.le]
  field_simp [hp.ne', hR.ne', hσ.ne', Real.pi_ne_zero]

end

end FormalChem.PolymerAndSoftMatter.DepletionInteraction
