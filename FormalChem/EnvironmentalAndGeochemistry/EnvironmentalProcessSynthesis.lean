module

public import FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix
public import FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels
public import FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning
public import FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction
public import FormalChem.EnvironmentalAndGeochemistry.KohlerActivation
public import FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum
public import FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps
public import FormalChem.ChemicalEngineering.DryingKinetics
public import FormalChem.ChemicalEngineering.ErgunPackedBed
public import FormalChem.ChemicalEngineering.FilmTheory
public import FormalChem.ChemicalEngineering.MembraneSeparation
public import FormalChem.ChemicalEngineering.PinchAnalysis
public import FormalChem.Electrochemistry.DonnanEquilibrium

/-!
# Coupled environmental and process responses

## Physical scope

The absorber has fixed total inorganic carbon, bulk gas pressure and film coefficients.
The aerosol model allocates a fixed steady inventory to a fixed number of droplets,
with the solute coefficient proportional to particulate mass. Biological oxygen load
scales with growth while the same resource limits both cultures. The dryer and bed
share a superficial velocity. Only usable geothermal heat is credited, assuming the
required temperature grade is met. Ionic solubility factors are ideal Donnan ratios.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.EnvironmentalAndGeochemistry.EnvironmentalProcessSynthesis

open FormalChem.ChemicalEngineering FormalChem.Electrochemistry Set
open scoped NNReal

open AquaticAndPourbaix FilmTheory in
/-- At fixed carbon inventory, higher pH increases the driving force for CO₂ absorption. -/
theorem absorption_increases {K₁ K₂ kg kl m p C x y i j u v F G : ℝ}
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hg : 0 < kg) (hl : 0 < kl) (hm : 0 < m)
    (hC : 0 < C) (hxy : x < y)
    (hx : SteadyInterface kg kl m p (C * alpha0 K₁ K₂ (10 ^ (-x))) i u F)
    (hy : SteadyInterface kg kl m p (C * alpha0 K₁ K₂ (10 ^ (-y))) j v G) :
    F < G := by
  rw [(overall_flux hg hl hm hx).1, (overall_flux hg hl hm hy).1]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (alpha0_strictAnti_pH h₁ h₂ hxy) hC) hm) p)
    (overallGas_bounds hg hl hm).1

open AtmosphericAndBoxModels GasParticlePartitioning KohlerActivation in
/-- Increasing sorbent loading lowers the activation threshold for a fixed box inventory. -/
theorem aerosol_threshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {d b : ι → ℝ} (hK : ConservativeExchange K) (hd : ∀ j, 0 ≤ d j)
    (hout : OutflowReachable K d) (hb : ∀ i, 0 ≤ b i) (hf : 0 < totalInflow b)
    {A k scale : ℝ} (ha : 0 < A) (hk : 0 < k) (hs : 0 < scale) :
    StrictAntiOn (fun x => criticalSupersaturation A
      (scale * (∑ i, steadyState K d b i) * boundFraction k x)) (Ioi 0) := by
  have hp : 0 < scale * ∑ i, steadyState K d b i := by
    rw [← littleLaw hf]
    exact mul_pos hs (mul_pos (residenceTime_pos hK hd hout hb hf) hf)
  intro x hx y hy hxy
  exact criticalSupersaturation_strictAnti ha
    (mul_pos hp (boundFraction_mem_Ioo hk hx).1) (mul_pos hp (boundFraction_mem_Ioo hk hy).1)
    (mul_lt_mul_of_pos_left (boundFraction_strictMonoOn_tsp hk hx hy hxy) hp)

open LiebigMinimum StreeterPhelps in
/-- Enriching a limiting resource deepens the sag when its response increases strictly. -/
theorem enrichment_deepens_sag {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    (rate : ι → ℝ≥0 → ℝ≥0) (s : ι → ℝ≥0) (i : ι) (y : ℝ≥0)
    (hi : IsLimiting rate s i) (hy : IsLimiting rate (Function.update s i y) i)
    (hgain : rate i (s i) < rate i y) {d a z c : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hz : 0 ≤ z) (hc : 0 < c)
    (hload : a * z < d * (c * growth rate s)) :
    criticalDeficit d a (c * growth rate s) z <
      criticalDeficit d a (c * growth rate (Function.update s i y)) z := by
  let _ := Fintype.ofFinite ι
  have hg := limiting_growth_increment rate s i y hi hy
  have h := mul_lt_mul_of_pos_left (sub_pos.mp (hg.symm ▸
    (show (0 : ℝ) < (rate i y : ℝ) - rate i (s i) from sub_pos.mpr hgain))) hc
  exact criticalDeficit_load_strictMono hd ha hz hload
    (hload.trans (mul_lt_mul_of_pos_left h hd)) h

open DryingKinetics ErgunPackedBed in
/-- A shorter drying cycle is equivalent to a larger bed pressure gradient. -/
theorem drying_pressure_tradeoff (s : DryingKinetics.DryingKineticsModel)
    {x y e d mu rho v w : ℝ} (hx : s.critical ≤ x) (hy : y ∈ Ioc s.equilibrium s.critical)
    (hxy : y < x) (he : e ∈ Ioo 0 1) (hd : 0 < d) (hm : 0 < mu) (hr : 0 < rho)
    (hv : 0 < v) (hw : 0 < w) :
    totalTime s w x y < totalTime s v x y ↔ gradient e d mu rho v < gradient e d mu rho w :=
  ((totalTime_strictAnti_velocity s hx hy hxy).lt_iff_gt hw hv).trans
    ((gradient_strictMono_velocity he hd hm hr).lt_iff_lt hv.le hw.le).symm

open PinchAnalysis GeothermalConduction in
/-- The surface heat budget sets a lower bound on supplementary hot utility. -/
theorem supplementary_heat {p : Problem} {δ : ℝ} (n : Network p δ)
    {u : Fields} {k H L area extra : ℝ} (hL : 0 ≤ L) (s : Steady u k H L)
    (supply : total n.heated ≤ extra + area * u.flux 0) :
    hotTarget p δ - area * (u.flux L + H * L) ≤ extra := by
  rw [← surface_flux_eq_basal_plus_production hL s, sub_le_iff_le_add]
  exact (network_utility_lower_bounds n).1.trans supply

open MembraneSeparation DonnanEquilibrium in
/-- Opposite Donnan partition factors square the ionic contribution to selectivity. -/
theorem donnan_selectivity {s : ℝ} (hs : 0 < s) (q Dp Dn : ℝ) :
    permeability Dp (partitionRatio s q) / permeability Dn (partitionRatio s (-q)) =
      (Dp / Dn) * partitionRatio s q ^ 2 := by
  rw [idealSelectivity_factorization, partitionRatio_neg hs, div_inv_eq_mul, sq]

end FormalChem.EnvironmentalAndGeochemistry.EnvironmentalProcessSynthesis
