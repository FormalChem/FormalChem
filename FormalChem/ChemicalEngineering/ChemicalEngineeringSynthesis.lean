module

public import FormalChem.ChemicalEngineering.ReactionEnthalpy
public import FormalChem.ChemicalEngineering.AdiabaticReactor
public import FormalChem.ChemicalEngineering.PinchAnalysis
public import FormalChem.ChemicalEngineering.ErgunPackedBed
public import FormalChem.ChemicalEngineering.MembraneSeparation
public import FormalChem.ChemicalEngineering.Separations
public import FormalChem.ChemicalEngineering.McCabeThiele
public import FormalChem.ChemicalEngineering.UnderwoodReflux
public import Chemlib.ChemicalEngineering.Reactors
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.ChemTactics

/-!
# Reactor, utility and separation design bounds

## Physical scope

Each comparison uses its own steady model. Reaction enthalpy is per unit converted feed,
with constant positive feed capacity and zero reaction heat capacity. Residence times
compare isothermal first-order reactors at equal conversion. Two linear thermal resistances
carry the entire hot utility duty in series. A uniform bed consumes part of a fixed pressure
budget upstream of a local binary membrane at fixed feed composition. Fenske stages are
continuous equivalents at total reflux. The finite column uses saturated liquid feed.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.ChemicalEngineeringSynthesis

open Set

open ReactionEnthalpy AdiabaticReactor in
/-- Zero reaction heat capacity fixes the upper temperature bound at the inlet heat release. -/
theorem inlet_heat_bound {ι : Type*} [Fintype ι] (cp : ι → ℝ → ℝ) (H ν : ι → ℝ)
    {k : ℝ → ℝ} {τ C T₀ T : ℝ} (hT : 0 < T₀) (hτ : 0 < τ) (hk : 0 < k T)
    (hC : 0 < C) (hc : ∀ i, ContinuousOn (cp i) (uIcc T₀ T))
    (hz : ∀ t ∈ uIcc T₀ T, deltaCp cp ν t = 0)
    (he : reactionEnthalpy cp T₀ H ν T₀ < 0)
    (hs : AdiabaticReactor.residual k τ (reactionEnthalpy cp T₀ H ν T) C T₀ T = 0) :
    0 < T ∧ T ∈ Ioo T₀ (T₀ + adiabaticRise (reactionEnthalpy cp T₀ H ν T₀) C) := by
  rw [reactionEnthalpy_const_deltaCp_affine cp T₀ H ν 0 T hc hz, zero_mul, add_zero] at hs
  have hb := steady_temperature_bounds hτ hk he hC hs
  exact ⟨hT.trans hb.1, hb⟩

open AdiabaticReactor Chemlib.ChemicalEngineering.Reactors in
/-- Plug flow attains the stirred tank conversion in strictly less residence time. -/
theorem plug_flow_time {τ k : ℝ} (hτ : 0 < τ) (hk : 0 < k) :
    tauPFRFirstOrder k (massConversion τ k) < τ := by
  have hx := massConversion_mem hτ hk
  rw [tauPFRFirstOrder_eq hk hx]
  refine lt_of_lt_of_eq (tauPFR_lt_tauCSTR (sub_nonneg.mpr hx.2.le)
    (sub_lt_self 1 hx.1) ?_ ?_ ?_) ((residence_time_iff hτ hk hx.2).mpr rfl)
  · exact fun c hc => mul_pos hk ((sub_pos.mpr hx.2).trans_le hc.1)
  · exact fun _ _ _ _ h => mul_lt_mul_of_pos_left h hk
  · exact (continuous_const.mul continuous_id).continuousOn

open PinchAnalysis Chemlib.Foundations Chemlib.Foundations.LinearTransportLaw in
/-- The extra temperature drop across two utility films equals resistance times pinch loss. -/
theorem utility_drop_excess {M N : Type*} [LinearTransportLaw M] [LinearTransportLaw N]
    (a : M) (b : N) (ha : 0 < L a) (hb : 0 < L b)
    {p : Problem} {d t x y : ℝ} (n : Network p d) (hp : IsPinch p d t)
    (hx : J a x = total n.heated) (hy : J b y = total n.heated) :
    x + y - (L a)⁻¹ * hotTarget p d - (L b)⁻¹ * hotTarget p d =
      ((L a)⁻¹ + (L b)⁻¹) * (crossing n t + coolingAbove n t + heatingBelow n t) := by
  rw [series_resistance a b ha hb hx hy, (pinch_utility_penalty n hp).1]
  ring

open ErgunPackedBed MembraneSeparation in
/-- Faster bed flow reduces permeate enrichment while both pressure ratios exceed one. -/
theorem bed_flow_penalty {e d μ ρ u v len P low α x : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hm : 0 < μ) (hr : 0 < ρ) (hu : 0 < u) (huv : u < v)
    (hl : 0 < len) (hp : 0 < low) (ha : 1 < α) (hx : x ∈ Ioo 0 1)
    (hv : low < P - len * gradient e d μ ρ v) :
    permeateFraction α x ((P - len * gradient e d μ ρ v) / low) <
      permeateFraction α x ((P - len * gradient e d μ ρ u) / low) := by
  have hg := gradient_strictMono_velocity he hd hm hr hu.le (hu.trans huv).le huv
  have h := div_lt_div_of_pos_right (sub_lt_sub_left (mul_lt_mul_of_pos_left hg hl) P)
    (show 0 < low by chemlib_pos)
  have h1 := (one_lt_div hp).mpr hv
  exact permeateFraction_strictMonoOn ha hx h1 (h1.trans h) h

open MembraneSeparation Separations in
/-- At fixed volatility, the total-reflux equivalent of membrane enrichment grows with pressure. -/
theorem equivalent_stages_increase {α β x p q : ℝ} (ha : 1 < α) (hb : 1 < β)
    (hx : x ∈ Ioo 0 1) (hp : 1 < p) (hpq : p < q) :
    fenskeNmin β x (permeateFraction α x p) < fenskeNmin β x (permeateFraction α x q) := by
  have hq := hp.trans hpq
  exact fenskeNmin_strictMono_xD hb hx.1 (permeateFraction_spec ha hp hx).1
    (permeateFraction_spec ha hq hx).1 (permeateFraction_strictMonoOn ha hx hp hq hpq)

open McCabeThiele UnderwoodReflux Separations in
/-- Above the binary Underwood threshold, a first successful contact exists and obeys Fenske. -/
theorem finite_column_bound (c : Column) {R : ℝ} (hR : 0 ≤ R)
    (hu : minReflux (binaryModel c.vol c.feed c.vol_gt_one
      ⟨c.bottoms_pos.trans c.bottoms_lt_feed, c.feed_lt_distillate.trans c.distillate_lt_one⟩)
      (binaryFraction c.distillate) 1 < R) :
    ∃ n ≥ fenskeStages c.vol c.bottoms c.distillate,
      c.traj (Column.weight R) n ≤ c.bottoms ∧
      ∀ j < n, c.bottoms < c.traj (Column.weight R) j := by
  rw [binary_eq_mccabeThiele] at hu
  exact ⟨_, c.stageCount_ge_fenske hR hu, c.stageCount_spec hR hu⟩

end FormalChem.ChemicalEngineering.ChemicalEngineeringSynthesis
