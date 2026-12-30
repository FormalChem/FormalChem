module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Order.Filter.AtTopBot.Field
public import Chemlib.Electrochemistry.DebyeHuckelActivity

/-!
# Manning counterion condensation on polyelectrolytes

An infinitely long line charge carries one fixed charge per axial spacing `b`, in a
continuum solvent of permittivity `eps` at thermal energy `thermal`, with point
counterions of valence `z ≥ 1`, at infinite dilution and with no added salt.

The electrostatic coupling is set by the Bjerrum length `ℓ_B = e² / (4π eps thermal)`,
the distance at which the bare Coulomb energy of two unit charges equals the thermal
energy. We reuse the upstream Coulomb potential
`Chemlib.Electrochemistry.DebyeHuckelActivity.coulombPotential`: `ℓ_B` is exactly
the radius at which that potential of a charge `e²` reaches `thermal`
(`coulombPotential_bjerrumLength`). The dimensionless Manning parameter is `ξ = ℓ_B / b`,
and the condensation threshold is `z ξ = 1` (monovalent `z = 1`: `ξ = 1`).

## Results

* First principles: the cutoff radial configurational integral `∫_δ^R r^(1 - 2α) dr`
  with `α = z ξ` converges as `δ → 0⁺` when `α < 1` and diverges to `+∞` when `α ≥ 1`
  (logarithmically at `α = 1`, as a power for `α > 1`). Divergence of the partition
  weight at `δ → 0⁺` is what forces condensation above threshold.
* Two-state limiting-law condensed counterion count `θ*`, effective Manning parameter and
  effective spacing, with continuity at threshold, strict monotonicity and limits.
* Manning osmotic coefficient `φ(ξ)`, its continuity, strict decrease and range, and the
  two saturation invariants above threshold.

## Osmotic coefficients above threshold

Above the condensation threshold the *total* Manning osmotic coefficient is `φ = 1 / (2 z ξ)`,
which with `ξ = ℓ_B / b` equals `b / (2 z ℓ_B)` and therefore *does* depend on the bare
charge density `1 / b`. What is independent of `b` is (a) the osmotic coefficient read
against the effective (renormalized) parameter, `φ_free = φ(ξ_eff) = 1/2` with
`z ξ_eff = 1` (`freeCounterionOsmotic_eq_half`, `freeCounterionOsmotic_indep_above`), and
(b) the osmotic pressure per unit rod length `Π ∝ φ / (z b) = 1 / (2 z² ℓ_B)`
(`osmoticPressurePerLength_eq`, `osmoticPressurePerLength_indep_of_b`). The total `φ`, the
uncondensed-counterion coefficient `φ_free = 1/2` and the per-length pressure coefficient
`φ / (z b) = 1/(2 z² ℓ_B)` are three distinct quantities.

Reference: G. S. Manning, Limiting laws and counterion condensation in polyelectrolyte
solutions I, J. Chem. Phys. 51 (1969), 924-933.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.ManningCondensation

open Filter
open scoped Topology
open Chemlib.Electrochemistry.DebyeHuckelActivity (coulombPotential)

noncomputable section

/-! ## Bjerrum length and Manning parameter -/

/-- Bjerrum length `ℓ_B = e² / (4π eps thermal)`: the separation at which the bare Coulomb
energy of two unit charges equals the thermal energy. -/
def bjerrumLength (eps thermal e : ℝ) : ℝ := e ^ 2 / (4 * Real.pi * eps * thermal)

/-- Manning parameter `ξ = ℓ_B / b` for axial charge spacing `b`. -/
def manningParameter (eps thermal e b : ℝ) : ℝ := bjerrumLength eps thermal e / b

/-- The Bjerrum length is positive. -/
theorem bjerrumLength_pos (eps thermal e : ℝ) (hε : 0 < eps) (ht : 0 < thermal)
    (he : e ≠ 0) : 0 < bjerrumLength eps thermal e := by
  unfold bjerrumLength
  have hnum : 0 < e ^ 2 := by positivity
  have hden : 0 < 4 * Real.pi * eps * thermal := by positivity
  exact div_pos hnum hden

/-- Genuine reuse of the upstream Coulomb potential: the Bjerrum length is exactly the
radius at which the Coulomb potential of a charge `e²` equals the thermal energy. -/
theorem coulombPotential_bjerrumLength (eps thermal e : ℝ) (he : e ≠ 0) (hε : eps ≠ 0)
    (ht : thermal ≠ 0) :
    coulombPotential eps (e ^ 2) (bjerrumLength eps thermal e) = thermal := by
  unfold coulombPotential bjerrumLength
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have _he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  field_simp

/-- The Manning parameter is positive. -/
theorem manningParameter_pos (eps thermal e b : ℝ) (hε : 0 < eps) (ht : 0 < thermal)
    (he : e ≠ 0) (hb : 0 < b) : 0 < manningParameter eps thermal e b :=
  div_pos (bjerrumLength_pos eps thermal e hε ht he) hb

/-! ## Cutoff radial configurational integral and the condensation divergence

With `α = z ξ`, the radial Boltzmann weight of a counterion against the line charge gives a
configurational integral `∫_δ^R r^(1 - 2α) dr` over a cutoff shell `δ ≤ r ≤ R`. Its
behaviour as the inner cutoff `δ → 0⁺` decides condensation. -/

/-- Cutoff radial configurational integral `∫_δ^R r^(1 - 2α) dr` (`r^(·)` is `Real.rpow`). -/
def configIntegral (α δ R : ℝ) : ℝ := ∫ r in δ..R, r ^ (1 - 2 * α)

/-- Below threshold (`α < 1`) the integral converges as `δ → 0⁺` to the finite value
`R^(2(1-α)) / (2(1-α))`. -/
theorem configIntegral_converges_of_lt_one (α R : ℝ) (hα : α < 1) :
    Tendsto (fun δ => configIntegral α δ R) (𝓝[>] 0)
      (𝓝 (R ^ (2 * (1 - α)) / (2 * (1 - α)))) := by
  have hexp : (1 : ℝ) - 2 * α + 1 = 2 * (1 - α) := by ring
  have key : (fun δ : ℝ => configIntegral α δ R)
      = (fun δ => (R ^ (2 * (1 - α)) - δ ^ (2 * (1 - α))) / (2 * (1 - α))) := by
    funext δ
    simp only [configIntegral]
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - 2 * α)), hexp]
  rw [key]
  have hpos : (0 : ℝ) < 2 * (1 - α) := by linarith
  have ht0 : Tendsto (fun δ : ℝ => δ ^ (2 * (1 - α))) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (2 * (1 - α)) (Or.inr hpos.le)).tendsto
    have h0 : Tendsto (fun δ : ℝ => δ ^ (2 * (1 - α))) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hpos.ne'] using hc
    exact h0.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun δ : ℝ => R ^ (2 * (1 - α)) - δ ^ (2 * (1 - α))) (𝓝[>] 0)
      (𝓝 (R ^ (2 * (1 - α)) - 0)) := tendsto_const_nhds.sub ht0
  have := hsub.div_const (2 * (1 - α))
  simpa using this

/-- At threshold (`α = 1`) the integral diverges to `+∞` as `δ → 0⁺`: the weight is
`log (R / δ)`, which grows without bound. -/
theorem configIntegral_diverges_of_eq_one (R : ℝ) (hR : 0 < R) :
    Tendsto (fun δ => configIntegral 1 δ R) (𝓝[>] 0) atTop := by
  have heq : (fun δ : ℝ => configIntegral 1 δ R)
      =ᶠ[𝓝[>] 0] (fun δ => Real.log (R * δ⁻¹)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ
    simp only [configIntegral, show (1 : ℝ) - 2 * 1 = -1 from by norm_num, Real.rpow_neg_one]
    rw [integral_inv_of_pos hδ0 hR, div_eq_mul_inv]
  rw [tendsto_congr' heq]
  exact Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop hR tendsto_inv_nhdsGT_zero)

/-- Above threshold (`α > 1`) the integral diverges to `+∞` as `δ → 0⁺`: the inner-cutoff
term `δ^(2-2α)` blows up as a power. -/
theorem configIntegral_diverges_of_one_lt (α R : ℝ) (hR : 0 < R) (hα : 1 < α) :
    Tendsto (fun δ => configIntegral α δ R) (𝓝[>] 0) atTop := by
  set p := 2 * α - 2 with hp_def
  have hp : 0 < p := by rw [hp_def]; linarith
  have heq : (fun δ : ℝ => configIntegral α δ R)
      =ᶠ[𝓝[>] 0] (fun δ => ((δ ^ p)⁻¹ + -(R ^ (-p))) / p) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ
    have h0 : (0 : ℝ) ∉ Set.uIcc δ R := by
      intro hmem
      rcases Set.mem_uIcc.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hne : (1 : ℝ) - 2 * α ≠ -1 := by intro h; linarith
    have hep : (1 : ℝ) - 2 * α + 1 = -p := by rw [hp_def]; ring
    have hpne : p ≠ 0 := hp.ne'
    have hδp0 : δ ^ p ≠ 0 := (Real.rpow_pos_of_pos hδ0 p).ne'
    simp only [configIntegral]
    rw [integral_rpow (Or.inr ⟨hne, h0⟩), hep, Real.rpow_neg hδ0.le p]
    field_simp
    ring
  rw [tendsto_congr' heq]
  have hδp : Tendsto (fun δ : ℝ => δ ^ p) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc := (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto
      have h0 : Tendsto (fun δ : ℝ => δ ^ p) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hp.ne'] using hc
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hδ) p)
  have hinv : Tendsto (fun δ : ℝ => (δ ^ p)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hδp
  have hadd : Tendsto (fun δ : ℝ => (δ ^ p)⁻¹ + -(R ^ (-p))) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-(R ^ (-p))) hinv
  exact hadd.atTop_div_const hp

/-- Condensation is forced above threshold: for `α = z ξ ≥ 1` the configurational weight
diverges as the inner cutoff shrinks, so a finite counterion fraction must condense. -/
theorem configIntegral_diverges_of_one_le (α R : ℝ) (hR : 0 < R) (hα : 1 ≤ α) :
    Tendsto (fun δ => configIntegral α δ R) (𝓝[>] 0) atTop := by
  rcases eq_or_lt_of_le hα with h | h
  · rw [← h]; exact configIntegral_diverges_of_eq_one R hR
  · exact configIntegral_diverges_of_one_lt α R hR h

/-! ## Condensed fraction and effective charge saturation

The two-state limiting law: counterions condense until the effective Manning parameter is
pinned at the threshold value `1 / z`. `θ*` counts condensed z-valent counterions per bare
monomer charge.
The neutralised charge fraction above threshold is z θ* = 1 - 1/(zξ). -/

/-- Condensed z-valent counterions per bare monomer charge `θ*`: `0` below threshold, `(1/z)(1 -
1/(zξ))` above. For `z = 1`
this is `1 - 1/ξ = 1 - b/ℓ_B`. -/
def condensedFraction (z ξ : ℝ) : ℝ := if z * ξ ≤ 1 then 0 else (1 / z) * (1 - 1 / (z * ξ))

/-- Effective (renormalised) Manning parameter `ξ_eff`: `ξ` below threshold, pinned at the
threshold value `1 / z` above. -/
def effectiveManning (z ξ : ℝ) : ℝ := if z * ξ ≤ 1 then ξ else 1 / z

/-- Effective charge spacing `b_eff = ℓ_B / ξ_eff`, from Bjerrum length `ℓB` and bare
spacing `b` (so `ξ = ℓB / b`). -/
def effectiveSpacing (ℓB b z : ℝ) : ℝ := ℓB / effectiveManning z (ℓB / b)

/-- No counterions condense up to threshold. -/
theorem condensedFraction_of_le_one (z ξ : ℝ) (h : z * ξ ≤ 1) :
    condensedFraction z ξ = 0 := by
  unfold condensedFraction
  split_ifs
  rfl

/-- Condensed fraction above threshold. -/
theorem condensedFraction_of_one_lt (z ξ : ℝ) (h : 1 < z * ξ) :
    condensedFraction z ξ = (1 / z) * (1 - 1 / (z * ξ)) := by
  unfold condensedFraction
  split_ifs with h'
  · exact absurd h' (not_le.mpr h)
  · rfl

/-- Monovalent condensed fraction `θ* = 1 - 1/ξ`. -/
theorem condensedFraction_monovalent (ξ : ℝ) (h : 1 < ξ) :
    condensedFraction 1 ξ = 1 - 1 / ξ := by
  rw [condensedFraction_of_one_lt 1 ξ (by simpa using h)]; simp

/-- Monovalent condensed fraction in terms of bare spacing: `θ* = 1 - b/ℓ_B`. -/
theorem condensedFraction_monovalent_spacing (ℓB b : ℝ) (hb : 0 < b) (h : b < ℓB) :
    condensedFraction 1 (ℓB / b) = 1 - b / ℓB := by
  rw [condensedFraction_monovalent _ ((one_lt_div₀ hb).mpr h), one_div_div]

/-- The bare Manning parameter persists up to threshold. -/
theorem effectiveManning_of_le_one (z ξ : ℝ) (h : z * ξ ≤ 1) :
    effectiveManning z ξ = ξ := by
  unfold effectiveManning
  split_ifs
  rfl

/-- Condensation pins the effective parameter at inverse valence. -/
theorem effectiveManning_of_one_lt (z ξ : ℝ) (h : 1 < z * ξ) :
    effectiveManning z ξ = 1 / z := by
  unfold effectiveManning
  split_ifs with h'
  · exact absurd h' (not_le.mpr h)
  · rfl

/-- Above threshold the effective Manning parameter saturates at `1 / z`, independent of
`ξ` and hence of the bare charge spacing. -/
theorem effectiveManning_indep_above (z ξ₁ ξ₂ : ℝ) (h1 : 1 < z * ξ₁) (h2 : 1 < z * ξ₂) :
    effectiveManning z ξ₁ = effectiveManning z ξ₂ := by
  rw [effectiveManning_of_one_lt z ξ₁ h1, effectiveManning_of_one_lt z ξ₂ h2]

/-- Charge spacing is unchanged up to threshold. -/
theorem effectiveSpacing_of_le_one (ℓB b z : ℝ) (hb : 0 < b) (hℓ : 0 < ℓB)
    (h : z * (ℓB / b) ≤ 1) : effectiveSpacing ℓB b z = b := by
  unfold effectiveSpacing
  rw [effectiveManning_of_le_one z _ h]
  field_simp

/-- Above threshold the effective spacing saturates at `z ℓ_B`, independent of the bare
spacing `b`. -/
theorem effectiveSpacing_of_one_lt (ℓB b z : ℝ) (hz : 0 < z) (h : 1 < z * (ℓB / b)) :
    effectiveSpacing ℓB b z = z * ℓB := by
  unfold effectiveSpacing
  rw [effectiveManning_of_one_lt z _ h]
  field_simp

/-- Monovalent effective spacing renormalises to the Bjerrum length: `b_eff = ℓ_B`. -/
theorem effectiveSpacing_monovalent_eq_bjerrum (ℓB b : ℝ) (h : 1 < ℓB / b) :
    effectiveSpacing ℓB b 1 = ℓB := by
  rw [effectiveSpacing_of_one_lt ℓB b 1 one_pos (by simpa using h)]; ring

/-- Above threshold effective spacing is independent of bare spacing. -/
theorem effectiveSpacing_indep_above (ℓB b₁ b₂ z : ℝ) (hz : 0 < z)
    (h1 : 1 < z * (ℓB / b₁)) (h2 : 1 < z * (ℓB / b₂)) :
    effectiveSpacing ℓB b₁ z = effectiveSpacing ℓB b₂ z := by
  rw [effectiveSpacing_of_one_lt ℓB b₁ z hz h1, effectiveSpacing_of_one_lt ℓB b₂ z hz h2]

/-- `θ*(ξ)` is strictly increasing above threshold (`ξ > 1/z`). -/
theorem condensedFraction_strictMonoOn (z : ℝ) (hz : 0 < z) :
    StrictMonoOn (condensedFraction z) (Set.Ioi (1 / z)) := by
  intro x hx y hy hxy
  have hzx : 1 < z * x := by
    have h := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hx) hz
    rwa [mul_one_div, div_self hz.ne'] at h
  have hzy : 1 < z * y := by
    have h := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hy) hz
    rwa [mul_one_div, div_self hz.ne'] at h
  rw [condensedFraction_of_one_lt z x hzx, condensedFraction_of_one_lt z y hzy]
  have hzx0 : 0 < z * x := by linarith
  have hlt : 1 / (z * y) < 1 / (z * x) :=
    one_div_lt_one_div_of_lt hzx0 (mul_lt_mul_of_pos_left hxy hz)
  have h1z : 0 < 1 / z := by positivity
  exact mul_lt_mul_of_pos_left (by linarith) h1z

/-- Continuity of `θ*` at the threshold `z ξ₀ = 1`: the two branches meet at `θ* = 0`. -/
theorem condensedFraction_tendsto_threshold (z ξ₀ : ℝ) (hz : 0 < z) (hthr : z * ξ₀ = 1) :
    Tendsto (condensedFraction z) (𝓝 ξ₀) (𝓝 0) := by
  rw [← nhdsLE_sup_nhdsGT ξ₀, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have heqL : (condensedFraction z) =ᶠ[𝓝[≤] ξ₀] (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hle : z * ξ ≤ 1 := by
        calc z * ξ ≤ z * ξ₀ := mul_le_mul_of_nonneg_left (Set.mem_Iic.mp hξ) hz.le
          _ = 1 := hthr
      exact condensedFraction_of_le_one z ξ hle
    rw [tendsto_congr' heqL]; exact tendsto_const_nhds
  · have heqR : (condensedFraction z) =ᶠ[𝓝[>] ξ₀] (fun ξ => (1 / z) * (1 - 1 / (z * ξ))) := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hgt : 1 < z * ξ := by
        have h := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hξ) hz
        rwa [hthr] at h
      exact condensedFraction_of_one_lt z ξ hgt
    rw [tendsto_congr' heqR]
    have hden : z * ξ₀ ≠ 0 := by rw [hthr]; norm_num
    have hz1 : Tendsto (fun ξ : ℝ => z * ξ) (𝓝 ξ₀) (𝓝 (z * ξ₀)) :=
      tendsto_const_nhds.mul tendsto_id
    have hinv : Tendsto (fun ξ : ℝ => 1 / (z * ξ)) (𝓝 ξ₀) (𝓝 (1 / (z * ξ₀))) :=
      tendsto_const_nhds.div hz1 hden
    have hmain : Tendsto (fun ξ : ℝ => (1 / z) * (1 - 1 / (z * ξ))) (𝓝 ξ₀)
        (𝓝 ((1 / z) * (1 - 1 / (z * ξ₀)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    have hval : (1 / z) * (1 - 1 / (z * ξ₀)) = 0 := by rw [hthr]; norm_num
    rw [hval] at hmain
    exact hmain.mono_left nhdsWithin_le_nhds

/-- Right-threshold limit: `θ* → 0⁺` as `z ξ → 1⁺`. -/
theorem condensedFraction_tendsto_threshold_right (z ξ₀ : ℝ) (hz : 0 < z) (hthr : z * ξ₀ = 1) :
    Tendsto (condensedFraction z) (𝓝[>] ξ₀) (𝓝 0) :=
  (condensedFraction_tendsto_threshold z ξ₀ hz hthr).mono_left nhdsWithin_le_nhds

/-- High-coupling limit: `θ* → 1/z` as `ξ → ∞`. -/
theorem condensedFraction_tendsto_atTop (z : ℝ) (hz : 0 < z) :
    Tendsto (condensedFraction z) atTop (𝓝 (1 / z)) := by
  have heq : (condensedFraction z) =ᶠ[atTop] (fun ξ => (1 / z) * (1 - 1 / (z * ξ))) := by
    filter_upwards [eventually_gt_atTop (1 / z)] with ξ hξ
    have hgt : 1 < z * ξ := by
      have h := mul_lt_mul_of_pos_left hξ hz
      rwa [mul_one_div, div_self hz.ne'] at h
    exact condensedFraction_of_one_lt z ξ hgt
  rw [tendsto_congr' heq]
  have hmul : Tendsto (fun ξ : ℝ => z * ξ) atTop atTop := Tendsto.const_mul_atTop hz tendsto_id
  have hinv : Tendsto (fun ξ : ℝ => 1 / (z * ξ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hmul
  have hmain : Tendsto (fun ξ : ℝ => (1 / z) * (1 - 1 / (z * ξ))) atTop
      (𝓝 ((1 / z) * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
  simpa using hmain

/-! ## Manning osmotic coefficient limiting law

The counterion osmotic coefficient `φ(ξ)`: the colligative activity of the counterions
relative to their number, from the Manning limiting law. -/

/-- Manning osmotic coefficient `φ(ξ) = 1 - ½ z ξ` below threshold, `1 / (2 z ξ)` above. -/
def osmoticCoefficient (z ξ : ℝ) : ℝ :=
  if z * ξ ≤ 1 then 1 - (1 / 2) * (z * ξ) else 1 / (2 * (z * ξ))

/-- Osmotic pressure per unit rod length, in thermal units. Electroneutrality gives
`1 / (z b)` counterions per unit length, with `ξ = ℓB / b`. -/
def osmoticPressurePerLength (z ℓB b : ℝ) : ℝ := osmoticCoefficient z (ℓB / b) / (z * b)

/-- Osmotic coefficient up to threshold. -/
theorem osmoticCoefficient_of_le_one (z ξ : ℝ) (h : z * ξ ≤ 1) :
    osmoticCoefficient z ξ = 1 - (1 / 2) * (z * ξ) := by
  unfold osmoticCoefficient
  split_ifs
  rfl

/-- Osmotic coefficient above threshold. -/
theorem osmoticCoefficient_of_one_lt (z ξ : ℝ) (h : 1 < z * ξ) :
    osmoticCoefficient z ξ = 1 / (2 * (z * ξ)) := by
  unfold osmoticCoefficient
  split_ifs with h'
  · exact absurd h' (not_le.mpr h)
  · rfl

/-- At threshold `z ξ = 1` both branches give `φ = 1/2`. -/
theorem osmoticCoefficient_threshold_eq_half (z ξ : ℝ) (h : z * ξ = 1) :
    osmoticCoefficient z ξ = 1 / 2 := by
  rw [osmoticCoefficient_of_le_one z ξ h.le, h]; norm_num

/-- Continuity of `φ` at threshold `z ξ₀ = 1`: the two branches meet at `φ = 1/2`. -/
theorem osmoticCoefficient_tendsto_threshold (z ξ₀ : ℝ) (hz : 0 < z) (hthr : z * ξ₀ = 1) :
    Tendsto (osmoticCoefficient z) (𝓝 ξ₀) (𝓝 (1 / 2)) := by
  rw [← nhdsLE_sup_nhdsGT ξ₀, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have heqL : (osmoticCoefficient z) =ᶠ[𝓝[≤] ξ₀] (fun ξ => 1 - (1 / 2) * (z * ξ)) := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hle : z * ξ ≤ 1 := by
        calc z * ξ ≤ z * ξ₀ := mul_le_mul_of_nonneg_left (Set.mem_Iic.mp hξ) hz.le
          _ = 1 := hthr
      exact osmoticCoefficient_of_le_one z ξ hle
    rw [tendsto_congr' heqL]
    have h1 : Tendsto (fun ξ : ℝ => z * ξ) (𝓝 ξ₀) (𝓝 (z * ξ₀)) :=
      tendsto_const_nhds.mul tendsto_id
    have h2 : Tendsto (fun ξ : ℝ => 1 - (1 / 2) * (z * ξ)) (𝓝 ξ₀)
        (𝓝 (1 - (1 / 2) * (z * ξ₀))) := tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
    rw [show (1 : ℝ) - (1 / 2) * (z * ξ₀) = 1 / 2 by rw [hthr]; norm_num] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have heqR : (osmoticCoefficient z) =ᶠ[𝓝[>] ξ₀] (fun ξ => 1 / (2 * (z * ξ))) := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hgt : 1 < z * ξ := by
        have h := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hξ) hz
        rwa [hthr] at h
      exact osmoticCoefficient_of_one_lt z ξ hgt
    rw [tendsto_congr' heqR]
    have hden : (2 : ℝ) * (z * ξ₀) ≠ 0 := by rw [hthr]; norm_num
    have h1 : Tendsto (fun ξ : ℝ => 2 * (z * ξ)) (𝓝 ξ₀) (𝓝 (2 * (z * ξ₀))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_id)
    have h2 : Tendsto (fun ξ : ℝ => 1 / (2 * (z * ξ))) (𝓝 ξ₀) (𝓝 (1 / (2 * (z * ξ₀)))) :=
      tendsto_const_nhds.div h1 hden
    rw [show (1 : ℝ) / (2 * (z * ξ₀)) = 1 / 2 by rw [hthr]; norm_num] at h2
    exact h2.mono_left nhdsWithin_le_nhds

/-- `φ` is strictly decreasing on `(0, ∞)`. -/
theorem osmoticCoefficient_strictAntiOn (z : ℝ) (hz : 0 < z) :
    StrictAntiOn (osmoticCoefficient z) (Set.Ioi 0) := by
  intro x hx y _hy hxy
  have _hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hzxy : z * x < z * y := mul_lt_mul_of_pos_left hxy hz
  rcases le_or_gt (z * x) 1 with hx1 | hx1
  · rcases le_or_gt (z * y) 1 with hy1 | hy1
    · rw [osmoticCoefficient_of_le_one z x hx1, osmoticCoefficient_of_le_one z y hy1]
      linarith
    · rw [osmoticCoefficient_of_le_one z x hx1, osmoticCoefficient_of_one_lt z y hy1]
      have _hzy0 : 0 < z * y := by linarith
      have ha : 1 / (2 * (z * y)) < 1 / 2 :=
        one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      linarith
  · have hy1 : 1 < z * y := by linarith
    rw [osmoticCoefficient_of_one_lt z x hx1, osmoticCoefficient_of_one_lt z y hy1]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- `φ(ξ) ∈ (0, 1)` for any positive coupling. -/
theorem osmoticCoefficient_mem_Ioo (z ξ : ℝ) (hz : 0 < z) (hξ : 0 < ξ) :
    osmoticCoefficient z ξ ∈ Set.Ioo 0 1 := by
  have hzξ : 0 < z * ξ := mul_pos hz hξ
  rcases le_or_gt (z * ξ) 1 with h | h
  · rw [osmoticCoefficient_of_le_one z ξ h, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  · rw [osmoticCoefficient_of_one_lt z ξ h, Set.mem_Ioo]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one₀ (by linarith)]
    linarith

/-! ### Saturation invariants above threshold

The two senses in which the system becomes independent of the bare charge density `1/b`. -/

/-- Saturation invariant (a): the uncondensed free-counterion osmotic coefficient, read
against the effective parameter, is `φ(ξ_eff) = 1/2`. -/
theorem freeCounterionOsmotic_eq_half (z ξ : ℝ) (hz : 0 < z) (h : 1 < z * ξ) :
    osmoticCoefficient z (effectiveManning z ξ) = 1 / 2 := by
  rw [effectiveManning_of_one_lt z ξ h]
  have hzz : z * (1 / z) = 1 := by rw [mul_one_div, div_self hz.ne']
  exact osmoticCoefficient_threshold_eq_half z (1 / z) hzz

/-- The free-counterion osmotic coefficient is independent of the bare charge spacing above
threshold: it is `1/2` for every above-threshold coupling. -/
theorem freeCounterionOsmotic_indep_above (z ξ₁ ξ₂ : ℝ) (hz : 0 < z)
    (h1 : 1 < z * ξ₁) (h2 : 1 < z * ξ₂) :
    osmoticCoefficient z (effectiveManning z ξ₁) =
      osmoticCoefficient z (effectiveManning z ξ₂) := by
  rw [freeCounterionOsmotic_eq_half z ξ₁ hz h1, freeCounterionOsmotic_eq_half z ξ₂ hz h2]

/-- Saturation invariant (b): above threshold the osmotic pressure per unit rod length is
`Π = φ / (z b) = 1 / (2 z² ℓ_B)`. -/
theorem osmoticPressurePerLength_eq (z ℓB b : ℝ) (hz : 0 < z) (hℓ : 0 < ℓB) (hb : 0 < b)
    (h : 1 < z * (ℓB / b)) : osmoticPressurePerLength z ℓB b = 1 / (2 * z ^ 2 * ℓB) := by
  unfold osmoticPressurePerLength
  rw [osmoticCoefficient_of_one_lt z (ℓB / b) h]
  field_simp

/-- The per-length osmotic pressure is strictly independent of the bare charge density
`1/b` above threshold. -/
theorem osmoticPressurePerLength_indep_of_b (z ℓB b₁ b₂ : ℝ) (hz : 0 < z) (hℓ : 0 < ℓB)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (h1 : 1 < z * (ℓB / b₁)) (h2 : 1 < z * (ℓB / b₂)) :
    osmoticPressurePerLength z ℓB b₁ = osmoticPressurePerLength z ℓB b₂ := by
  rw [osmoticPressurePerLength_eq z ℓB b₁ hz hℓ hb₁ h1,
    osmoticPressurePerLength_eq z ℓB b₂ hz hℓ hb₂ h2]

end

end FormalChem.PolymerAndSoftMatter.ManningCondensation
