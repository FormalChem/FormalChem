module

public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Bridges.StoichiometricSystemInterface
public import Chemlib.ChemicalEngineering.Reactors
public import FormalChem.ChemicalEngineering.ReactionEnthalpy
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adiabatic first-order CSTR

Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., ch. 12.
Flows and signed stoichiometric coefficients are normalized per mole of inlet
limiting reactant consumed at full conversion. The ideal tank has constant
density, constant species heat capacities, zero reaction heat-capacity change,
and no shaft work or heat transfer. Stability refers to the slope criterion
for the scalar thermal balance with positive thermal inertia.

With ΔHᵣ = products minus reactants and ΔCₚ = 0, the energy balance reads
T = T₀ − (ΔHᵣ/Cₚ,tot) X. For Cₚ,tot > 0 the rise increases strictly with X only for
ΔHᵣ < 0, when T − T₀ = |ΔHᵣ| X / Cₚ,tot; ΔHᵣ > 0 gives cooling.

## AdiabaticReactorModel

- **Premise structure**: `AdiabaticReactorModel` gives inlet state, kinetics and thermal response.
- **Physical idealizations**: An insulated well-mixed tank with constant species heat capacities.
- **Validity regime**: Positive residence time and inertia, exothermic conversion.
- **Failure modes**: The scalar transient excludes independent concentration dynamics.
- **Regime-independent results**: The outlet balance allows nonzero reaction ΔCp.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.AdiabaticReactor

open Set Filter ReactionEnthalpy
open scoped Topology
noncomputable section

/-- Signed full-conversion temperature change. -/
def adiabaticRise (ΔH C : ℝ) : ℝ := -ΔH / C

/-- Normalized inlet heat-capacity flow. -/
def feedCapacity {ι : Type*} [Fintype ι] (θ cp : ι → ℝ) : ℝ := ∑ i, θ i * cp i

/-- Zero outlet-minus-inlet enthalpy flow is equivalent to the energy line.
The outlet species flows are θᵢ + X νᵢ. -/
theorem enthalpy_balance_iff {ι : Type*} [Fintype ι] (θ ν cp H₀ : ι → ℝ)
    (T₀ T X : ℝ) (hC : 0 < feedCapacity θ cp) (hΔ : ∑ i, ν i * cp i = 0) :
    ((∑ i, (θ i + X * ν i) * molarEnthalpy (fun _ => cp i) T₀ (H₀ i) T) -
      ∑ i, θ i * H₀ i) = 0 ↔
      T = T₀ + adiabaticRise (referenceEnthalpy H₀ ν) (feedCapacity θ cp) * X := by
  let Cp := fun i (_ : ℝ) => cp i
  change reactionEnthalpy Cp T₀ H₀ (fun i => θ i + X * ν i) T - referenceEnthalpy H₀ θ = 0 ↔ _
  rw [hess_add, hess_smul, reactionEnthalpy_eq_reference_add_integral Cp T₀ H₀ θ T
    (fun _ => continuousOn_const), reactionEnthalpy_eq_reference_add_integral Cp T₀ H₀ ν T
    (fun _ => continuousOn_const)]
  change referenceEnthalpy H₀ θ + (∫ _ in T₀..T, feedCapacity θ cp) +
    X * (referenceEnthalpy H₀ ν + ∫ _ in T₀..T, ∑ i, ν i * cp i) - _ = 0 ↔ _
  simp only [hΔ, intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero, adiabaticRise]
  field_simp [hC.ne']
  constructor <;> intro h <;> linarith

/-- An exothermic reaction raises the temperature. -/
theorem exothermic_rise {ΔH C : ℝ} (hH : ΔH < 0) (hC : 0 < C) :
    0 < adiabaticRise ΔH C ∧
      (∀ X : ℝ, adiabaticRise ΔH C * X = |ΔH| * X / C) ∧
      StrictMono (fun X => adiabaticRise ΔH C * X) := by
  have hp := div_pos (neg_pos.mpr hH) hC
  exact ⟨hp, fun X => by rw [abs_of_neg hH]; unfold adiabaticRise; ring,
    fun _ _ h => mul_lt_mul_of_pos_left h hp⟩

/-- Endothermic temperature falls strictly with conversion. -/
theorem endothermic_temperature_strictAnti {ΔH C : ℝ} (T₀ : ℝ) (hH : 0 < ΔH) (hC : 0 < C) :
    StrictAnti (fun X => T₀ + adiabaticRise ΔH C * X) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_neg_left h (div_neg_of_neg_of_pos
    (by linarith) hC)) _

/-- Increasing heat capacity reduces the temperature rise. -/
theorem rise_strictAnti_capacity {ΔH : ℝ} (hH : ΔH < 0) :
    StrictAntiOn (adiabaticRise ΔH) (Ioi 0) :=
  fun _ ha _ _ hab => div_lt_div_of_pos_left (neg_pos.mpr hH) ha hab

/-- First-order material balance at the outlet temperature. -/
def massConversion (τ k : ℝ) : ℝ := τ * k / (1 + τ * k)

/-- The mass-balance conversion lies in the physical interval. -/
theorem massConversion_mem {τ k : ℝ} (hτ : 0 < τ) (hk : 0 < k) :
    massConversion τ k ∈ Ioo 0 1 := by
  have hp := mul_pos hτ hk
  exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Residence time criterion for a given conversion. -/
theorem residence_time_iff {τ k X : ℝ} (hτ : 0 < τ) (hk : 0 < k) (hX : X < 1) :
    Chemlib.ChemicalEngineering.Reactors.tauCSTR (fun c => k * c) (1 - X) 1 = τ ↔ X =
      massConversion τ k := by
  have hd : 0 < 1 + τ * k := by positivity
  simp only [Chemlib.ChemicalEngineering.Reactors.tauCSTR, sub_sub_cancel, massConversion]
  rw [div_eq_iff (mul_pos hk (sub_pos.mpr hX)).ne', eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

/-- Heat generation minus heat removal, per mole of limiting reactant fed. -/
def residual (k : ℝ → ℝ) (τ ΔH C T₀ T : ℝ) : ℝ :=
  (-ΔH) * massConversion τ (k T) - C * (T - T₀)

/-- Intersections characterize steady operation. -/
theorem intersection_iff {k : ℝ → ℝ} {τ ΔH C T₀ T : ℝ} (hH : ΔH < 0) (hC : 0 < C) :
    residual k τ ΔH C T₀ T = 0 ↔ massConversion τ (k T) = (T - T₀) / adiabaticRise ΔH C := by
  rw [eq_div_iff (exothermic_rise hH hC).1.ne']
  unfold residual adiabaticRise
  field_simp [hC.ne']
  constructor <;> intro h <;> linarith

/-- A physical conversion solves both upstream balances at temperature T
exactly when the two heat curves intersect there. -/
theorem coupled_balances_iff {ι : Type*} [Fintype ι] (θ ν cp H₀ : ι → ℝ)
    (k : ℝ → ℝ) {τ T₀ T : ℝ} (hτ : 0 < τ) (hk : 0 < k T)
    (hC : 0 < feedCapacity θ cp) (hΔ : ∑ i, ν i * cp i = 0)
    (hH : referenceEnthalpy H₀ ν < 0) :
    (∃ X ∈ Ioo (0 : ℝ) 1,
      Chemlib.ChemicalEngineering.Reactors.tauCSTR (fun c => k T * c) (1 - X) 1 = τ ∧
      (∑ i, (θ i + X * ν i) * molarEnthalpy (fun _ => cp i) T₀ (H₀ i) T) -
        ∑ i, θ i * H₀ i = 0) ↔ residual k τ (referenceEnthalpy H₀ ν) (feedCapacity θ cp) T₀ T =
          0 := by
  rw [intersection_iff hH hC, eq_div_iff (exothermic_rise hH hC).1.ne']
  constructor
  · rintro ⟨X, hX, hmass, henergy⟩
    rw [← (residence_time_iff hτ hk hX.2).mp hmass]
    linarith only [(enthalpy_balance_iff θ ν cp H₀ T₀ T X hC hΔ).mp henergy]
  · intro h
    have hX := massConversion_mem hτ hk
    exact ⟨_, hX, (residence_time_iff hτ hk hX.2).mpr rfl,
      (enthalpy_balance_iff θ ν cp H₀ T₀ T _ hC hΔ).mpr (by linarith only [h])⟩

/-- Bounds on the steady outlet temperature. -/
theorem steady_temperature_bounds {k : ℝ → ℝ} {τ ΔH C T₀ T : ℝ}
    (hτ : 0 < τ) (hk : 0 < k T) (hH : ΔH < 0) (hC : 0 < C)
    (hs : residual k τ ΔH C T₀ T = 0) : T ∈ Ioo T₀ (T₀ + adiabaticRise ΔH C) := by
  have h := massConversion_mem hτ hk
  rw [(intersection_iff hH hC).mp hs] at h
  have hp := (exothermic_rise hH hC).1
  exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right hp).mp h.1), by linarith [(div_lt_one hp).mp h.2]⟩

private theorem continuousOn_residual {k : ℝ → ℝ} {τ ΔH C T₀ : ℝ} {s : Set ℝ}
    (hτ : 0 < τ) (hk : ∀ t ∈ s, 0 < k t) (hc : ContinuousOn k s) :
    ContinuousOn (residual k τ ΔH C T₀) s := by
  have h := (continuousOn_const (c := τ)).mul hc
  exact (continuousOn_const.mul (h.div (continuousOn_const.add h)
    (fun t ht => (show 0 < 1 + τ * k t by have := hk t ht; positivity).ne'))).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))

/-- Existence of a steady operating point. -/
theorem exists_steady {k : ℝ → ℝ} {τ ΔH C T₀ : ℝ} (hτ : 0 < τ) (hH : ΔH < 0) (hC : 0 < C)
    (hk : ∀ t ∈ Icc T₀ (T₀ + adiabaticRise ΔH C), 0 < k t)
    (hc : ContinuousOn k (Icc T₀ (T₀ + adiabaticRise ΔH C))) :
    ∃ t ∈ Ioo T₀ (T₀ + adiabaticRise ΔH C), residual k τ ΔH C T₀ t = 0 := by
  have hp := (exothermic_rise hH hC).1
  have hab : T₀ ≤ T₀ + adiabaticRise ΔH C := by linarith
  apply intermediate_value_Ioo' hab (continuousOn_residual hτ hk hc)
  have hl := (massConversion_mem hτ (hk _ (left_mem_Icc.mpr hab))).1
  have hr := (massConversion_mem hτ (hk _ (right_mem_Icc.mpr hab))).2
  have he : C * adiabaticRise ΔH C = -ΔH := by unfold adiabaticRise; field_simp
  simp only [residual, add_sub_cancel_left, he, sub_self, mul_zero, sub_zero]
  exact ⟨sub_neg.mpr (by simpa using mul_lt_mul_of_pos_left hr (neg_pos.mpr hH)),
    mul_pos (neg_pos.mpr hH) hl⟩

/-- A pointwise strict upper bound on generation slopes suffices for uniqueness;
in particular any uniform upper bound strictly below C suffices. -/
theorem unique_heat_intersection {G : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hc : ContinuousOn G (Icc a b)) (hlo : 0 < G a) (hhi : G b < C * (b - a))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ G t ∧ deriv G t < C) :
    ∃! t, t ∈ Ioo a b ∧ G t = C * (t - a) := by
  let f := fun t => G t - C * (t - a)
  have hf : ContinuousOn f (Icc a b) :=
    hc.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hm : StrictAntiOn f (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hf
    rw [interior_Icc]
    intro t ht
    have d := (hd t ht).1.hasDerivAt.sub (((hasDerivAt_id t).sub_const a).const_mul C)
    have df : HasDerivAt f (deriv G t - C * 1) t := d
    rw [df.deriv, mul_one]
    exact sub_neg.mpr (hd t ht).2
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' hab.le hf (show 0 ∈ Ioo (f b) (f a)
    from ⟨sub_neg.mpr hhi, by simpa [f] using hlo⟩)
  refine ⟨t, ⟨ht, sub_eq_zero.mp he⟩, ?_⟩
  rintro y ⟨hy, ey⟩
  exact hm.injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self ht) ((sub_eq_zero.mpr
    ey).trans he.symm)

/-- The engineering uniqueness test in terms of the supremum of G′ over
the open operating interval. -/
theorem unique_heat_intersection_of_sup_lt {G : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hc : ContinuousOn G (Icc a b)) (hlo : 0 < G a) (hhi : G b < C * (b - a))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ G t) (hbdd : BddAbove (deriv G '' Ioo a b))
    (hsup : sSup (deriv G '' Ioo a b) < C) :
    ∃! t, t ∈ Ioo a b ∧ G t = C * (t - a) :=
  unique_heat_intersection hab hc hlo hhi fun t ht =>
    ⟨hd t ht, (le_csSup hbdd (mem_image_of_mem _ ht)).trans_lt hsup⟩

private theorem negative_left_of_positive_slope {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hb : f b = 0) (hd : HasDerivAt f d b) (hp : 0 < d) :
    ∃ t ∈ Ioo a b, f t < 0 := by
  obtain ⟨t, ht, hs⟩ := ((show ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b from Ioo_mem_nhdsLT hab).and
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually (lt_mem_nhds hp))).exists
  rw [slope_def_field, hb, sub_zero] at hs
  exact ⟨t, ht, (div_pos_iff.mp hs).resolve_left (fun h => (sub_neg.mpr ht.2).not_gt h.2) |>.1⟩

private theorem zero_between_upcrossings {f : ℝ → ℝ} {a b da db : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Ioo a b)) (ha : f a = 0) (hb : f b = 0)
    (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b) (pa : 0 < da) (pb : 0 < db) :
    ∃ t ∈ Ioo a b, f t = 0 := by
  obtain ⟨u, hu, hs⟩ := ((show ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b from Ioo_mem_nhdsGT hab).and
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hda).2.eventually (lt_mem_nhds pa))).exists
  rw [slope_def_field, ha, sub_zero] at hs
  obtain ⟨v, hv, hn⟩ := negative_left_of_positive_slope hab hb hdb pb
  exact isPreconnected_Ioo.intermediate_value hv hu hc
    ⟨hn.le, ((div_pos_iff_of_pos_right (sub_pos.mpr hu.1)).mp hs).le⟩

/-- At consecutive transverse intersections the two generation-minus-removal
slopes have opposite signs. Smoothness away from the intersections can be
weakened to continuity. -/
theorem consecutive_stability {G R : ℝ → ℝ} {a b ga ra gb rb : ℝ} (hab : a < b)
    (hc : ContinuousOn (fun t => G t - R t) (Ioo a b))
    (ha : G a = R a) (hb : G b = R b) (hgap : ∀ t ∈ Ioo a b, G t ≠ R t)
    (dga : HasDerivAt G ga a) (dra : HasDerivAt R ra a)
    (dgb : HasDerivAt G gb b) (drb : HasDerivAt R rb b) (ta : ga ≠ ra) (tb : gb ≠ rb) :
    (ga < ra ∧ rb < gb) ∨ (ra < ga ∧ gb < rb) := by
  have gap {f : ℝ → ℝ} (h : ∀ t ∈ Ioo a b, f t ≠ 0) : ¬ ∃ t ∈ Ioo a b, f t = 0 :=
    fun ⟨t, ht, hz⟩ => h t ht hz
  rcases lt_or_gt_of_ne ta with la | la <;> rcases lt_or_gt_of_ne tb with lb | lb
  · exfalso
    apply gap (f := fun t => R t - G t) (fun t ht => sub_ne_zero.mpr (hgap t ht).symm)
    exact zero_between_upcrossings hab (by simpa only [Pi.neg_def, neg_sub] using hc.neg)
      (sub_eq_zero.mpr ha.symm) (sub_eq_zero.mpr hb.symm)
      (dra.sub dga) (drb.sub dgb) (sub_pos.mpr la) (sub_pos.mpr lb)
  · exact Or.inl ⟨la, lb⟩
  · exact Or.inr ⟨la, lb⟩
  · exfalso
    apply gap (f := fun t => G t - R t) (fun t ht => sub_ne_zero.mpr (hgap t ht))
    exact zero_between_upcrossings hab hc (sub_eq_zero.mpr ha) (sub_eq_zero.mpr hb)
      (dga.sub dra) (dgb.sub drb) (sub_pos.mpr la) (sub_pos.mpr lb)

/-- Positive net heating at the feed fixes the orientation of the first
transverse intersection. Together with consecutive_stability this orients
any finite ordered sequence of transverse steady states. -/
theorem first_steady_stable {G R : ℝ → ℝ} {a b g r : ℝ} (hab : a < b)
    (hc : ContinuousOn (fun t => G t - R t) (Icc a b)) (ha : R a < G a)
    (hb : G b = R b) (hgap : ∀ t ∈ Ioo a b, G t ≠ R t)
    (dg : HasDerivAt G g b) (dr : HasDerivAt R r b) (ht : g ≠ r) : g < r := by
  apply lt_of_not_ge
  intro h
  obtain ⟨v, hv, hn⟩ := negative_left_of_positive_slope (f :=
    fun t => G t - R t) hab (sub_eq_zero.mpr hb)
    (dg.sub dr) (sub_pos.mpr (lt_of_le_of_ne h ht.symm))
  obtain ⟨t, hm, he⟩ := intermediate_value_Ioo' hv.1.le (hc.mono (Icc_subset_Icc_right hv.2.le))
    (show 0 ∈ Ioo (G v - R v) (G a - R a) from ⟨hn, sub_pos.mpr ha⟩)
  exact hgap t ⟨hm.1, hm.2.trans hv.2⟩ (sub_eq_zero.mp he)

/-- Arrhenius rate with activation temperature B = Eₐ/R. -/
def arrhenius (A B T : ℝ) : ℝ := A * Real.exp (-B / T)

/-- A dimensionless tank with τ = C = T₀ = 1 and ΔHᵣ = −1. -/
def exampleRate := arrhenius (729 / 2) (8 * Real.log 3)

private theorem rate_at_reciprocal {T : ℝ} {n : ℕ} (h : (8 : ℝ) / T = n) :
    exampleRate T = (729 / 2) / (3 : ℝ) ^ n := by
  unfold exampleRate arrhenius
  rw [show -(8 * Real.log 3) / T = -((n : ℝ) * Real.log 3) by rw [← h]; ring,
    Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  ring

private theorem example_values :
    exampleRate (8/7) = 1/6 ∧ exampleRate (4/3) = 1/2 ∧ exampleRate (8/5) = 3/2 := by
  norm_num [rate_at_reciprocal (n := 7) (T := 8/7) (by norm_num),
    rate_at_reciprocal (n := 6) (T := 4/3) (by norm_num),
    rate_at_reciprocal (n := 5) (T := 8/5) (by norm_num)]

private theorem example_residual_deriv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (residual exampleRate 1 (-1) 1 1)
      (exampleRate t * (8 * Real.log 3) / (t ^ 2 * (1 + exampleRate t) ^ 2) - 1) t := by
  have dk : HasDerivAt exampleRate (exampleRate t * (8 * Real.log 3) / t ^ 2) t := by
    apply ((((hasDerivAt_const t (-(8 * Real.log 3))).div (hasDerivAt_id t) ht).exp).const_mul
      (729 / 2)).congr_deriv
    unfold exampleRate arrhenius
    dsimp
    ring
  have hp : 0 < exampleRate t := mul_pos (by norm_num) (Real.exp_pos _)
  have dd := (dk.div (dk.const_add 1) (by linarith : 1 + exampleRate t ≠ 0)).sub
    ((hasDerivAt_id t).sub_const 1)
  unfold residual massConversion
  simp only [neg_neg, one_mul]
  apply dd.congr_deriv
  field_simp [ht, (by linarith : 1 + exampleRate t ≠ 0)]
  ring

/- On the physical interval the steady-state equation can be written as a
level set of the logarithm of the required pre-exponential factor. Its
derivative has a quadratic numerator, so Rolle excludes a fourth root. -/
private def logPrefactor (B t : ℝ) : ℝ := Real.log (t - 1) - Real.log (2 - t) + B / t

private theorem logPrefactor_deriv {B t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
    HasDerivAt (logPrefactor B) (1 / (t - 1) + 1 / (2 - t) - B / t ^ 2) t := by
  have d := ((((hasDerivAt_id t).sub_const 1).log (sub_pos.mpr ht.1).ne').sub
    (((hasDerivAt_id t).const_sub 2).log (sub_pos.mpr ht.2).ne')).add
    ((hasDerivAt_const t B).div (hasDerivAt_id t) (by change t ≠ 0; linarith [ht.1]))
  apply d.congr_deriv
  dsimp
  ring

private theorem no_four_intersections {B a b c d : ℝ} (ha : 1 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d < 2) (hB : 0 < B)
    (eab : logPrefactor B a = logPrefactor B b) (ebc : logPrefactor B b = logPrefactor B c)
    (ecd : logPrefactor B c = logPrefactor B d) : False := by
  have critical {u v : ℝ} (hu : 1 < u) (huv : u < v) (hv : v < 2)
      (he : logPrefactor B u = logPrefactor B v) :
      ∃ z ∈ Ioo u v, (1+B)*z^2 - 3*B*z + 2*B = 0 := by
    have inside {z : ℝ} (hz : z ∈ Icc u v) : z ∈ Ioo (1 : ℝ) 2 :=
      ⟨hu.trans_le hz.1, hz.2.trans_lt hv⟩
    obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero huv
      (fun z hz => (logPrefactor_deriv (B := B) (inside hz)).continuousAt.continuousWithinAt) he
    have ⟨h₁,h₂⟩ := inside (Ioo_subset_Icc_self hz)
    rw [(logPrefactor_deriv (B := B) ⟨h₁,h₂⟩).deriv] at hz'
    field_simp [(sub_pos.mpr h₁).ne', (sub_pos.mpr h₂).ne', (by linarith : z ≠ 0)] at hz'
    exact ⟨z, hz, by linarith only [hz']⟩
  obtain ⟨x, hx, ex⟩ := critical ha hab (by linarith) eab
  obtain ⟨y, hy, ey⟩ := critical (by linarith) hbc (by linarith) ebc
  obtain ⟨z, hz, ez⟩ := critical (by linarith) hcd hd ecd
  have secant {p q : ℝ} (hpq : p < q)
      (ep : (1+B)*p^2 - 3*B*p + 2*B = 0) (eq : (1+B)*q^2 - 3*B*q + 2*B = 0) :
      (1+B)*(q+p) = 3*B := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (q-p)*((1+B)*(q+p)-3*B) = 0 by linear_combination eq -
      ep)).resolve_left
    exact (sub_pos.mpr hpq).ne'
  have xy := hx.2.trans hy.1
  have yz := hy.2.trans hz.1
  have order : (1+B)*(y+x) < (1+B)*(z+y) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  linarith only [order, secant xy ex ey, secant yz ey ez]

private theorem example_level {t : ℝ} (hs : residual exampleRate 1 (-1) 1 1 t = 0) :
    t ∈ Ioo (1 : ℝ) 2 ∧ logPrefactor (8 * Real.log 3) t = Real.log (729 / 2) := by
  have hp : 0 < exampleRate t := mul_pos (by norm_num) (Real.exp_pos _)
  have ht := steady_temperature_bounds (by norm_num) hp (by norm_num) (by norm_num) hs
  norm_num [adiabaticRise] at ht
  refine ⟨ht, ?_⟩
  have hratio : exampleRate t = (t - 1) / (2 - t) := by
    simp only [residual, massConversion, neg_neg, one_mul, sub_eq_zero] at hs
    rw [eq_div_iff (sub_pos.mpr ht.2).ne']
    linarith [(div_eq_iff (by linarith : 1 + exampleRate t ≠ 0)).mp hs]
  have hlog := congrArg Real.log hratio
  rw [exampleRate, arrhenius, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp,
    Real.log_div (sub_pos.mpr ht.1).ne' (sub_pos.mpr ht.2).ne'] at hlog
  rw [neg_div] at hlog
  unfold logPrefactor
  linarith

/-- Exact rational steady temperatures and strict slope stability (stable,
unstable, stable) for A = 729/2 and Eₐ/R = 8 log 3. -/
theorem arrhenius_three_steady :
    let f := residual exampleRate 1 (-1) 1 1
    (∀ t : ℝ, f t = 0 ↔ t = 8/7 ∨ t = 4/3 ∨ t = 8/5) ∧
    (8/7 : ℝ) < 4/3 ∧ (4/3 : ℝ) < 8/5 ∧
    deriv f (8/7) < 0 ∧ 0 < deriv f (4/3) ∧ deriv f (8/5) < 0 := by
  dsimp only
  obtain ⟨k₁,k₂,k₃⟩ := example_values
  have roots : residual exampleRate 1 (-1) 1 1 (8/7) = 0 ∧
      residual exampleRate 1 (-1) 1 1 (4/3) = 0 ∧ residual exampleRate 1 (-1) 1 1 (8/5) = 0 := by
    norm_num [residual, massConversion, k₁, k₂, k₃]
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩, by norm_num, by norm_num, ?_⟩
  · obtain ⟨ht',et⟩ := example_level ht
    have ea := (example_level roots.1).2
    have eb := (example_level roots.2.1).2
    have ec := (example_level roots.2.2).2
    have hB : 0 < 8 * Real.log 3 := by positivity
    rcases lt_trichotomy t (8/7) with h | h | h
    · exact (no_four_intersections ht'.1 h (by norm_num) (by norm_num) (by norm_num)
        hB (et.trans ea.symm) (ea.trans eb.symm) (eb.trans ec.symm)).elim
    · exact Or.inl h
    rcases lt_trichotomy t (4/3) with h' | h' | h'
    · exact (no_four_intersections (by norm_num) h h' (by norm_num) (by norm_num)
        hB (ea.trans et.symm) (et.trans eb.symm) (eb.trans ec.symm)).elim
    · exact Or.inr (Or.inl h')
    rcases lt_trichotomy t (8/5) with h'' | h'' | h''
    · exact (no_four_intersections (by norm_num) (by norm_num) h' h'' (by norm_num)
        hB (ea.trans eb.symm) (eb.trans et.symm) (et.trans ec.symm)).elim
    · exact Or.inr (Or.inr h'')
    · exact (no_four_intersections (by norm_num) (by norm_num) (by norm_num) h'' ht'.2
        hB (ea.trans eb.symm) (eb.trans ec.symm) (ec.trans et.symm)).elim
  · rintro (rfl | rfl | rfl)
    exacts [roots.1, roots.2.1, roots.2.2]
  · rw [(example_residual_deriv (t := 8/7) (by norm_num)).deriv,
      (example_residual_deriv (t := 4/3) (by norm_num)).deriv,
      (example_residual_deriv (t := 8/5) (by norm_num)).deriv, k₁, k₂, k₃]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num <;>
      linarith [Real.log_three_lt_d9, Real.log_three_gt_d9]

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge
open Chemlib.ChemicalEngineering.Reactors

/-- Inlet conditions and kinetic data at the trial outlet temperature. -/
structure AdiabaticReactorModel extends Chemlib.Foundations.Premises.ThermalState where
  /-- Outlet temperature. -/
  outlet : Premises.PositiveTemperature
  /-- Residence time. -/
  tau : Quantity (base .time)
  /-- Temperature-dependent rate coefficient. -/
  k : ℝ → ℝ
  /-- Reaction enthalpy. -/
  enthalpy : Quantity MolarEnergy
  /-- Heat capacity. -/
  capacity : Quantity MolarEntropy
  /-- Thermal inertia. -/
  inertia : ℝ
  tau_pos : 0 < tau.value
  rate_pos : 0 < k outlet.T
  exothermic : enthalpy.value < 0
  capacity_pos : 0 < capacity.value
  inertia_pos : 0 < inertia

/-- A first-order tank with unit residence time and a half-conversion steady state. -/
theorem AdiabaticReactorModel_nonempty : Nonempty AdiabaticReactorModel :=
  ⟨⟨thermalStateOf 1 zero_lt_one, ⟨3 / 2, by norm_num⟩, ⟨1⟩, fun _ => 1, ⟨-1⟩, ⟨1⟩,
    1, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one⟩⟩

variable (s : AdiabaticReactorModel)

/-- Full-conversion rise as a temperature difference. -/
def temperatureRise : Quantity (base .temperature) :=
  Quantity.cast (by dim_eq) (-s.enthalpy / s.capacity)

/-- The ratio of actual and maximum temperature rises equals steady conversion. -/
theorem steady_rise_ratio
    (h : residual s.k s.tau.value s.enthalpy.value s.capacity.value s.T s.outlet.T = 0) :
    (sameDimRatio (⟨s.outlet.T - s.T⟩ : Quantity (base .temperature))
      (temperatureRise s)).value = massConversion s.tau.value (s.k s.outlet.T) :=
  ((intersection_iff s.exothermic s.capacity_pos).mp h).symm

/-- The first-order outlet solves the Chemlib tank residence-time equation. -/
theorem tank_residence :
    tauCSTR (fun c => s.k s.outlet.T * c)
      (1 - massConversion s.tau.value (s.k s.outlet.T)) 1 = s.tau.value :=
  (residence_time_iff s.tau_pos s.rate_pos (massConversion_mem s.tau_pos s.rate_pos).2).mpr rfl

/-- For nonzero reaction heat capacity the sensible term uses the outlet inventory. -/
theorem outlet_enthalpy_balance {M S J : Type*} [Fintype S] [Fintype J]
    [StoichiometricSystem M S J] (m : M) (v : J → ℝ) (θ cp h : S → ℝ) (X : ℝ) :
    let out := θ + StoichiometricSystem.change m (X • v)
    (∑ i, out i * molarEnthalpy (fun _ => cp i) s.T (h i) s.outlet.T) -
      ∑ i, θ i * h i =
        X * referenceEnthalpy h (StoichiometricSystem.change m v) +
          feedCapacity out cp * (s.outlet.T - s.T) := by
  simp only [StoichiometricSystem.change_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    molarEnthalpy, intervalIntegral.integral_const, referenceEnthalpy, feedCapacity,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Linearized perturbation for the scalar balance at a steady state of slope g. -/
def perturbation (g u t : ℝ) := u * Real.exp (g / s.inertia * t)

/-- Positive inertia fixes the sign of the linearized growth rate. -/
theorem perturbation_dynamics (g u t : ℝ) :
    HasDerivAt (perturbation s g u) (g / s.inertia * perturbation s g u t) t ∧
      (g / s.inertia < 0 ↔ g < 0) := by
  constructor
  · apply (((hasDerivAt_id' t).const_mul (g / s.inertia)).exp.const_mul u).congr_deriv
    unfold perturbation
    ring
  · rw [div_lt_iff₀ s.inertia_pos, zero_mul]

end
end FormalChem.ChemicalEngineering.AdiabaticReactor
