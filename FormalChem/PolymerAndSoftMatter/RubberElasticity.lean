module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Chemlib.PolymerAndSoftMatter.GaussianChainSpring
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.MeanInequalities

/-!
# Affine network model of rubber elasticity

## RubberElasticityModel

Elastically active Gaussian strands follow the principal stretches affinely. The
reference average uses the upstream freely jointed endpoint ensemble, whose three
coordinate second moments are exactly equal. Only those moments enter the quadratic
Gaussian free energy. Mass density, strand molar mass and Avogadro's constant are
positive. Volume preservation and positive stretches are explicit hypotheses of
the minimum theorem. Uniaxial loading uses equal transverse stretches.

Reference: L. R. G. Treloar, *The Physics of Rubber Elasticity*, 3rd ed. (1975),
Ch. 4, eqs. (4.9), (4.18), and Ch. 5.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.RubberElasticity

open Chemlib.PolymerAndSoftMatter

open Chemlib.PolymerAndSoftMatter.FreelyJointedChain
  (mean endpoint squaredLength Path component_second_moment)
open Finset Filter Set
open scoped Topology

noncomputable section

/-- Material parameters for the ideal network. -/
structure RubberElasticityModel extends GaussianChainSpring.GaussianChainModel where
  /-- Network mass per unit volume. -/
  massDensity : ℝ
  /-- Molar mass per elastic strand. -/
  strandMolarMass : ℝ
  /-- Avogadro constant. -/
  avogadro : ℝ
  /-- Density is positive. -/
  massDensity_pos : 0 < massDensity
  /-- Strand molar mass is positive. -/
  strandMolarMass_pos : 0 < strandMolarMass
  /-- The Avogadro constant is positive. -/
  avogadro_pos : 0 < avogadro

/-- An admissible ideal network exists. -/
theorem RubberElasticityModel_nonempty : Nonempty RubberElasticityModel := by
  obtain ⟨chain⟩ := GaussianChainSpring.gaussianChainModel_nonempty
  exact ⟨⟨chain, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

variable (M : RubberElasticityModel)

/-- Number of elastic strands per volume. -/
def strandDensity := M.massDensity * M.avogadro / M.strandMolarMass

/-- Molar gas constant from microscopic constants. -/
def gasConstant := M.avogadro * M.kB

/-- Shear modulus in terms of strand density. -/
def shearModulus (ν kB T : ℝ) := ν * kB * T

/-- Shear modulus in terms of molar mass. -/
def molarModulus (ρ R T Mc : ℝ) := ρ * R * T / Mc

/-- The shear modulus is positive. -/
theorem shearModulus_pos {T : ℝ} (hT : 0 < T) : 0 < shearModulus (strandDensity M) M.kB T :=
  mul_pos (mul_pos (div_pos (mul_pos M.massDensity_pos M.avogadro_pos) M.strandMolarMass_pos)
    M.kB_pos) hT

/-- Microscopic and molar expressions for the modulus coincide. -/
theorem shearModulus_eq_molar (T : ℝ) :
    shearModulus (strandDensity M) M.kB T =
      molarModulus M.massDensity (gasConstant M) T M.strandMolarMass := by
  unfold shearModulus strandDensity molarModulus gasConstant
  ring

/-- The modulus increases with strand density. -/
theorem shearModulus_strictMono_density {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) :
    StrictMono (fun ν => shearModulus ν kB T) :=
  fun _ _ h => mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hk) hT

/-- Chain free energy evaluated at the norm of the affinely deformed endpoint. -/
def chainEnergy (T : ℝ) (s v : Fin 3 → ℝ) :=
  GaussianChainSpring.freeEnergy M.toGaussianChainModel T
    (Real.sqrt (squaredLength (fun i => s i * v i)))

/-- Change in Helmholtz free energy per unit reference volume. -/
def networkEnergy (T : ℝ) (s : Fin 3 → ℝ) := strandDensity M *
  mean M.segments (fun p => chainEnergy M T s (endpoint M.length p) -
    chainEnergy M T 1 (endpoint M.length p))

/-- Neo-Hookean strain energy in principal stretches. -/
def neoHookean (G a b c : ℝ) := G / 2 * (a ^ 2 + b ^ 2 + c ^ 2 - 3)

private lemma chainEnergy_change (T : ℝ) (s v : Fin 3 → ℝ) :
    chainEnergy M T s v - chainEnergy M T 1 v =
      (3 * M.kB * T / (2 * M.segments * M.length ^ 2)) *
        ∑ i, (s i ^ 2 - 1) * v i ^ 2 := by
  have work (u : Fin 3 → ℝ) : chainEnergy M T u v -
      GaussianChainSpring.freeEnergy M.toGaussianChainModel T 0 =
        (3 * M.kB * T / (2 * M.segments * M.length ^ 2)) *
          ∑ i, u i ^ 2 * v i ^ 2 := by
    rw [chainEnergy, GaussianChainSpring.stretching_work, squaredLength, Real.sq_sqrt
      (sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [mul_pow]
    ring
  have h := congrArg₂ (fun x y : ℝ => x - y) (work s) (work 1)
  simp only [Pi.one_apply, one_pow, one_mul] at h
  simp only [sub_mul, one_mul, sum_sub_distrib]
  linear_combination h

private lemma mean_quadratic (w : Fin 3 → ℝ) :
    mean M.segments (fun p => ∑ i, w i * endpoint M.length p i ^ 2) =
      ∑ i, w i * (M.segments * M.length ^ 2 / 3) := by
  calc
    _ = ∑ i, w i * mean M.segments (fun p => endpoint M.length p i ^ 2) := by
      unfold mean
      rw [sum_comm, sum_div]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum]
      ring
    _ = _ := by simp_rw [component_second_moment]

/-- Network averaging gives the neo-Hookean energy. -/
theorem networkEnergy_eq_neoHookean (T a b c : ℝ) :
    networkEnergy M T ![a, b, c] =
      neoHookean (shearModulus (strandDensity M) M.kB T) a b c := by
  unfold networkEnergy
  simp_rw [chainEnergy_change]
  rw [show ∀ (k : ℝ) (f : Path M.segments → ℝ),
        mean M.segments (fun p => k * f p) = k * mean M.segments f by
      intros; simp only [mean, ← mul_sum]; ring, mean_quadratic]
  have hN : (M.segments : ℝ) ≠ 0 := by exact_mod_cast M.segments_pos.ne'
  have hb := M.length_pos.ne'
  simp [Fin.sum_univ_succ, neoHookean, shearModulus]
  field_simp
  ring

private lemma sum_ge_three {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hvol : a * b * c = 1) : 3 ≤ a + b + c := by
  have hw : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h := Real.geom_mean_le_arith_mean3_weighted hw hw hw ha.le hb.le hc.le (by norm_num)
  rw [← Real.mul_rpow ha.le hb.le, ← Real.mul_rpow (mul_nonneg ha.le hb.le) hc.le,
    hvol, Real.one_rpow] at h
  linarith

/-- Incompressible strain energy is nonnegative. -/
theorem neoHookean_nonneg {G a b c : ℝ} (hG : 0 < G)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hvol : a * b * c = 1) :
    0 ≤ neoHookean G a b c := by
  apply mul_nonneg (by positivity : 0 ≤ G / 2)
  nlinarith [sum_ge_three ha hb hc hvol, sq_nonneg (a - 1), sq_nonneg (b - 1),
    sq_nonneg (c - 1)]

/-- Only unit stretches give zero strain energy. -/
theorem neoHookean_eq_zero_iff {G a b c : ℝ} (hG : 0 < G)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hvol : a * b * c = 1) :
    neoHookean G a b c = 0 ↔ a = 1 ∧ b = 1 ∧ c = 1 := by
  constructor
  · intro h
    have hz := (mul_eq_zero.mp h).resolve_left (by positivity : G / 2 ≠ 0)
    have hs := sum_ge_three ha hb hc hvol
    have _hsum : (a - 1)^2 + (b - 1)^2 + (c - 1)^2 ≤ 0 := by linarith only [hs, hz]
    have zero (x : ℝ) (hx : (x - 1)^2 ≤ 0) : x = 1 := by nlinarith [sq_nonneg (x - 1)]
    exact ⟨zero a (by nlinarith [sq_nonneg (b - 1), sq_nonneg (c - 1)]),
      zero b (by nlinarith [sq_nonneg (a - 1), sq_nonneg (c - 1)]),
      zero c (by nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1)])⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [neoHookean]

/-- The undeformed network minimizes energy. -/
theorem networkEnergy_minimum {T a b c : ℝ} (hT : 0 < T)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hvol : a * b * c = 1) :
    0 ≤ networkEnergy M T ![a, b, c] ∧
      (networkEnergy M T ![a, b, c] = 0 ↔ a = 1 ∧ b = 1 ∧ c = 1) := by
  rw [networkEnergy_eq_neoHookean]
  exact ⟨neoHookean_nonneg (shearModulus_pos M hT) ha hb hc hvol,
    neoHookean_eq_zero_iff (shearModulus_pos M hT) ha hb hc hvol⟩

/-- Transverse stretch under incompressible uniaxial loading. -/
def transverseStretch (x : ℝ) := (Real.sqrt x)⁻¹

private lemma transverse_sq {x : ℝ} (hx : 0 < x) : transverseStretch x ^ 2 = x⁻¹ := by
  rw [transverseStretch, inv_pow, Real.sq_sqrt hx.le]

/-- The uniaxial stretches preserve volume. -/
theorem uniaxial_incompressible {x : ℝ} (hx : 0 < x) :
    0 < transverseStretch x ∧ x * transverseStretch x * transverseStretch x = 1 := by
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hx), ?_⟩
  rw [mul_assoc, ← sq, transverse_sq hx, mul_inv_cancel₀ hx.ne']

/-- Incompressible uniaxial strain energy. -/
def uniaxialEnergy (G x : ℝ) := G / 2 * (x ^ 2 + 2 * x⁻¹ - 3)

/-- Uniaxial specialization of the neo-Hookean energy. -/
theorem neoHookean_uniaxial (G : ℝ) {x : ℝ} (hx : 0 < x) :
    neoHookean G x (transverseStretch x) (transverseStretch x) = uniaxialEnergy G x := by
  rw [neoHookean, transverse_sq hx, uniaxialEnergy]
  ring

/-- Force per undeformed cross-sectional area. -/
def nominalStress (G x : ℝ) := G * (x - (x ^ 2)⁻¹)

/-- Force per deformed cross-sectional area. -/
def trueStress (G x : ℝ) := x * nominalStress G x

/-- Nominal stress is the stretch derivative of energy. -/
theorem uniaxialEnergy_hasDerivAt (G : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (uniaxialEnergy G) (nominalStress G x) x := by
  apply (((((hasDerivAt_id x).pow 2).add ((hasDerivAt_inv hx.ne').const_mul
    2)).sub_const 3).const_mul
    (G / 2)).congr_deriv
  simp [nominalStress, id]
  ring

/-- Explicit true stress as a function of stretch. -/
theorem trueStress_eq (G : ℝ) {x : ℝ} (hx : 0 < x) :
    trueStress G x = G * (x ^ 2 - x⁻¹) := by
  unfold trueStress nominalStress
  rw [mul_left_comm]
  congr 1
  field_simp

/-- Tangent modulus for nominal stress. -/
theorem nominalStress_hasDerivAt (G : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (nominalStress G) (G * (1 + 2 / x ^ 3)) x := by
  apply (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).inv
    (pow_ne_zero _ hx.ne'))).const_mul G).congr_deriv
  simp only [Pi.pow_apply, id]
  apply congrArg (G * ·)
  field_simp
  ring

private lemma trueStress_hasDerivAt (G : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (trueStress G) (G * (2 * x + (x ^ 2)⁻¹)) x := by
  apply ((hasDerivAt_id x).mul (nominalStress_hasDerivAt G hx)).congr_deriv
  simp only [id, nominalStress]
  field_simp
  ring

/-- Nominal stress increases with stretch. -/
theorem nominalStress_strictMonoOn {G : ℝ} (hG : 0 < G) :
    StrictMonoOn (nominalStress G) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x hx => (nominalStress_hasDerivAt G hx).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(nominalStress_hasDerivAt G hx').deriv]
  positivity

/-- True stress increases with stretch. -/
theorem trueStress_strictMonoOn {G : ℝ} (hG : 0 < G) :
    StrictMonoOn (trueStress G) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x hx => (trueStress_hasDerivAt G hx).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(trueStress_hasDerivAt G hx').deriv]
  positivity

private lemma signs {f : ℝ → ℝ} (hm : StrictMonoOn f (Ioi 0)) (h1 : f 1 = 0)
    {x : ℝ} (hx : 0 < x) : (0 < f x ↔ 1 < x) ∧ (f x = 0 ↔ x = 1) ∧
      (f x < 0 ↔ 0 < x ∧ x < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h1] using hm.lt_iff_lt (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) hx
  · simpa only [h1] using hm.eq_iff_eq hx (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
  · simpa only [and_iff_right hx, h1] using hm.lt_iff_lt hx (Set.mem_Ioi.mpr (zero_lt_one :
      (0 : ℝ) < 1))

/-- Nominal stress changes sign at unit stretch. -/
theorem nominalStress_sign {G x : ℝ} (hG : 0 < G) (hx : 0 < x) :
    (0 < nominalStress G x ↔ 1 < x) ∧ (nominalStress G x = 0 ↔ x = 1) ∧
      (nominalStress G x < 0 ↔ 0 < x ∧ x < 1) :=
  signs (nominalStress_strictMonoOn hG) (by simp [nominalStress]) hx

/-- True stress changes sign at unit stretch. -/
theorem trueStress_sign {G x : ℝ} (hG : 0 < G) (hx : 0 < x) :
    (0 < trueStress G x ↔ 1 < x) ∧ (trueStress G x = 0 ↔ x = 1) ∧
      (trueStress G x < 0 ↔ 0 < x ∧ x < 1) :=
  signs (trueStress_strictMonoOn hG) (by simp [trueStress, nominalStress]) hx

/-- Uniaxial energy is strictly convex in positive stretch. -/
theorem uniaxialEnergy_strictConvexOn {G : ℝ} (hG : 0 < G) :
    StrictConvexOn ℝ (Ioi 0) (uniaxialEnergy G) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
    (fun x hx => (uniaxialEnergy_hasDerivAt G hx).continuousAt.continuousWithinAt)
  intro x hx y hy hxy
  have hx' : 0 < x := interior_subset hx
  have hy' : 0 < y := interior_subset hy
  rw [(uniaxialEnergy_hasDerivAt G hx').deriv, (uniaxialEnergy_hasDerivAt G hy').deriv]
  exact nominalStress_strictMonoOn hG hx' hy' hxy

/-- Small-strain modulus for uniaxial loading. -/
theorem youngModulus (G : ℝ) : HasDerivAt (nominalStress G) (3 * G) 1 := by
  convert nominalStress_hasDerivAt G zero_lt_one using 1
  ring

/-- The negative infinitesimal transverse strain per unit axial strain is one half. -/
theorem poissonRatio : -deriv transverseStretch 1 = 1 / 2 := by
  have hs := (Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)).inv (by simp)
  change -deriv (fun x : ℝ => Real.sqrt x)⁻¹ 1 = 1 / 2
  rw [hs.deriv]
  norm_num

/-- Linear stress response in the small-strain limit. -/
theorem hookean_limit {G : ℝ} (hG : 0 < G) :
    Tendsto (fun ε => nominalStress G (1 + ε) / (3 * G * ε)) (𝓝[≠] 0) (𝓝 1) := by
  have h := (youngModulus G).tendsto_slope_zero.div_const (3 * G)
  have h1 : nominalStress G 1 = 0 := by simp [nominalStress]
  simpa [h1, smul_eq_mul, div_eq_mul_inv, hG.ne', mul_comm, mul_left_comm, mul_assoc] using h

/-- The common temperature and strand-mass factor for the modulus and both stresses. -/
theorem molar_scaling (ρ R T Mc : ℝ) {x : ℝ} (hx : 0 < x) :
    molarModulus ρ R T Mc = (ρ * R) * (T / Mc) ∧
    nominalStress (molarModulus ρ R T Mc) x =
      (ρ * R * (x - (x ^ 2)⁻¹)) * (T / Mc) ∧
    trueStress (molarModulus ρ R T Mc) x =
      (ρ * R * (x ^ 2 - x⁻¹)) * (T / Mc) := by
  rw [trueStress_eq _ hx]
  unfold nominalStress molarModulus
  exact ⟨by ring, by ring, by ring⟩

/-- The modulus increases with temperature. -/
theorem modulus_temperature_strictMono {ρ R Mc : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hM : 0 < Mc) :
    StrictMono (fun T => molarModulus ρ R T Mc) :=
  fun _ _ h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (mul_pos hρ hR)) hM

/-- The modulus decreases with strand molar mass. -/
theorem modulus_molarMass_strictAntiOn {ρ R T : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hT : 0 < T) :
    StrictAntiOn (molarModulus ρ R T) (Ioi 0) :=
  fun _ h₁ _ _ h => div_lt_div_of_pos_left (mul_pos (mul_pos hρ hR) hT) h₁ h

private lemma nominalStress_strictMono_modulus {x : ℝ} (hx : 1 < x) :
    StrictMono (fun G => nominalStress G x) := by
  have hx' : 0 < x := zero_lt_one.trans hx
  have hp := (nominalStress_sign (G := 1) zero_lt_one hx').1.mpr hx
  simp only [nominalStress, one_mul] at hp
  exact fun _ _ h => mul_lt_mul_of_pos_right h hp

/-- Tensile stress increases with temperature. -/
theorem stress_temperature_strictMono {ρ R Mc x : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hM : 0 < Mc) (hx : 1 < x) :
    StrictMono (fun T => nominalStress (molarModulus ρ R T Mc) x) ∧
    StrictMono (fun T => trueStress (molarModulus ρ R T Mc) x) := by
  have h := (nominalStress_strictMono_modulus hx).comp (modulus_temperature_strictMono hρ hR hM)
  exact ⟨h, fun _ _ ht => mul_lt_mul_of_pos_left (h ht) (zero_lt_one.trans hx)⟩

/-- Tensile stress decreases with strand molar mass. -/
theorem stress_molarMass_strictAntiOn {ρ R T x : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hT : 0 < T) (hx : 1 < x) :
    StrictAntiOn (fun Mc => nominalStress (molarModulus ρ R T Mc) x) (Ioi 0) ∧
    StrictAntiOn (fun Mc => trueStress (molarModulus ρ R T Mc) x) (Ioi 0) := by
  have h := (nominalStress_strictMono_modulus hx).comp_strictAntiOn
    (modulus_molarMass_strictAntiOn hρ hR hT)
  exact ⟨h, fun _ h₁ _ h₂ hm => mul_lt_mul_of_pos_left (h h₁ h₂ hm) (zero_lt_one.trans hx)⟩

/-- Entropy per reference volume is the relaxed thermal entropy minus the
temperature derivative of the strain-dependent Helmholtz free energy. -/
def uniaxialEntropy (relaxedEntropy : ℝ → ℝ) (ν kB T x : ℝ) :=
  relaxedEntropy T - deriv (fun t => uniaxialEnergy (shearModulus ν kB t) x) T

/-- Entropy loss associated with uniaxial deformation. -/
theorem uniaxialEntropy_eq (relaxedEntropy : ℝ → ℝ) (ν kB T x : ℝ) :
    uniaxialEntropy relaxedEntropy ν kB T x =
      relaxedEntropy T - uniaxialEnergy (ν * kB) x := by
  have eqn : (fun t => uniaxialEnergy (shearModulus ν kB t) x) =
      fun t => uniaxialEnergy (ν * kB) x * t := by
    funext t
    unfold uniaxialEnergy shearModulus
    ring
  rw [uniaxialEntropy, eqn]
  congr 1
  simp

/-- A reversible adiabatic extension from the relaxed state raises temperature
when the relaxed thermal entropy increases strictly with absolute temperature. -/
theorem adiabatic_extension_heats {relaxedEntropy : ℝ → ℝ}
    (hS : StrictMonoOn relaxedEntropy (Ioi 0)) {ν kB T₀ T₁ x : ℝ}
    (hν : 0 < ν) (hk : 0 < kB) (h₀ : 0 < T₀) (h₁ : 0 < T₁) (hx : 1 < x)
    (had : uniaxialEntropy relaxedEntropy ν kB T₁ x =
      uniaxialEntropy relaxedEntropy ν kB T₀ 1) : T₀ < T₁ := by
  have hx' := zero_lt_one.trans hx
  obtain ⟨ht, hv⟩ := uniaxial_incompressible hx'
  have hW := neoHookean_nonneg (mul_pos hν hk) hx' ht ht hv
  have heq := neoHookean_eq_zero_iff (mul_pos hν hk) hx' ht ht hv
  have hpos := lt_of_le_of_ne hW (Ne.symm fun h => hx.ne' (heq.mp h).1)
  rw [neoHookean_uniaxial _ hx'] at hpos
  simp only [uniaxialEntropy_eq] at had
  have hrel : uniaxialEnergy (ν * kB) 1 = 0 := by norm_num [uniaxialEnergy]
  rw [hrel, sub_zero] at had
  exact (hS.lt_iff_lt h₀ h₁).mp (by linarith)

end
end FormalChem.PolymerAndSoftMatter.RubberElasticity
