module

public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermInterface
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.Thermodynamics.ActivityCoefficients
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gibbs adsorption isotherm and surface excess

Adamson and Gast, *Physical Chemistry of Surfaces*, 6th ed. (1997), Ch. 2. A planar
interface carries a Gibbs dividing surface in local equilibrium with the bulk phases.
Temperature `T`, surface tension `γ`, interfacial area `A`, chemical potentials `μ i`
and surface amounts `n i` evolve along a quasi-static path parametrized by a real
variable. `rt` denotes the product `R * T`. Curved interfaces (Laplace pressure) and
micellar aggregation are out of scope.

## Chemical-potential vs activity and concentration forms

The surface Gibbs–Duhem equation (`surface_gibbsDuhem`) yields the isothermal Gibbs
adsorption isotherm `dγ = -Γ dμ` along a quasi-static path (`surface_gibbs_adsorption_isotherm`,
`single_solute_isotherm`). In terms of chemical potential, `∂γ/∂μ = -Γ` carries **no**
`1/(R T)` factor; `surfaceExcess_wrt_chemicalPotential` takes the chemical-potential
slope `gμ = -Γ` as an explicit hypothesis and rewrites `Γ = -gμ = -deriv γμ μ₀`.
The `1/(R T)` factor appears when changing variables to activity, log-activity, or
ideal-dilute concentration through `μ = μ° + R T log a`, proved via the chain rule in
`surfaceExcess_wrt_activity`, `surfaceExcess_wrt_logActivity`, and
`surfaceExcess_wrt_concentration`.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Thermodynamics.GibbsAdsorption

open Set Filter
open Chemlib.SurfaceAndCatalysis
open scoped Topology BigOperators
open Chemlib.Thermodynamics.ActivityCoefficients (activity chemicalPotential_activity)

noncomputable section

/-- Surface excess of component `i`: surface amount per unit interfacial area. -/
def surfaceExcess (n A : ℝ) : ℝ := n / A

/-- Relative surface excess of the solute (index 2) with respect to the solvent
(index 1), `Γ₂ - ((c₂ᵅ - c₂ᵝ)/(c₁ᵅ - c₁ᵝ)) Γ₁`. -/
def relExcess (Γ₁ Γ₂ Δc₁ Δc₂ : ℝ) : ℝ := Γ₂ - (Δc₂ / Δc₁) * Γ₁

/-- Szyszkowski surface tension `γ(c) = γ₀ - R T Γ_max log(1 + K c)`. -/
def szyszkowskiTension (γ₀ rt Γmax K c : ℝ) : ℝ := γ₀ - rt * Γmax * Real.log (1 + K * c)

/-- Langmuir surface excess `Γ(c) = Γ_max K c / (1 + K c)`. -/
def langmuirExcess (Γmax K c : ℝ) : ℝ := Γmax * LangmuirIsotherm.coverage K c

/-! ## Surface Gibbs–Duhem equation -/

/-- From the surface free energy `F^σ = γ A + ∑ μ_i n_i^σ` together with the
fundamental differential `dF^σ = -S^σ dT + γ dA + ∑ μ_i dn_i^σ`, differentiating the
Euler relation and equating the two expressions for `dF^σ` gives the surface
Gibbs–Duhem equation `A dγ + S^σ dT + ∑ n_i^σ dμ_i = 0`. -/
theorem surface_gibbsDuhem {k : ℕ} {F γ A S : ℝ → ℝ} {μ n : Fin k → ℝ → ℝ}
    {t dγ dA dT : ℝ} {dμ dn : Fin k → ℝ}
    (hγ : HasDerivAt γ dγ t) (hA : HasDerivAt A dA t)
    (hμ : ∀ i, HasDerivAt (μ i) (dμ i) t) (hn : ∀ i, HasDerivAt (n i) (dn i) t)
    (hEuler : F =ᶠ[𝓝 t] fun s => γ s * A s + ∑ i, μ i s * n i s)
    (hF : HasDerivAt F (-(S t * dT) + γ t * dA + ∑ i, μ i t * dn i) t) :
    A t * dγ + S t * dT + ∑ i, n i t * dμ i = 0 := by
  have hsum : HasDerivAt (fun s => ∑ i, μ i s * n i s)
      (∑ i, (dμ i * n i t + μ i t * dn i)) t :=
    HasDerivAt.fun_sum fun i _ => (hμ i).mul (hn i)
  have hRHS : HasDerivAt (fun s => γ s * A s + ∑ i, μ i s * n i s)
      (dγ * A t + γ t * dA + ∑ i, (dμ i * n i t + μ i t * dn i)) t :=
    (hγ.mul hA).add hsum
  have key := hF.unique (hRHS.congr_of_eventuallyEq hEuler)
  rw [Finset.sum_add_distrib] at key
  have hcomm : (∑ i, n i t * dμ i) = ∑ i, dμ i * n i t :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hcomm]
  linear_combination -key

/-- At constant temperature the surface Gibbs–Duhem equation reduces to the Gibbs
adsorption isotherm `dγ = -∑ Γ_i dμ_i` with `Γ_i = n_i^σ / A`. -/
theorem surface_gibbs_adsorption_isotherm {k : ℕ} {A S : ℝ → ℝ} {n : Fin k → ℝ → ℝ}
    {t dγ dT : ℝ} {dμ : Fin k → ℝ}
    (hApos : 0 < A t) (hdT : dT = 0)
    (hgd : A t * dγ + S t * dT + ∑ i, n i t * dμ i = 0) :
    dγ = -∑ i, surfaceExcess (n i t) (A t) * dμ i := by
  subst hdT
  have hsum : (∑ i, surfaceExcess (n i t) (A t) * dμ i) = (∑ i, n i t * dμ i) / A t := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [surfaceExcess, div_mul_eq_mul_div]
  rw [hsum]
  field_simp [hApos.ne']
  linear_combination hgd

/-- Single-solute specialization: at constant temperature `dγ = -Γ dμ`, so the
surface excess is `Γ = n^σ / A`. -/
theorem single_solute_isotherm {A S n : ℝ → ℝ} {t dγ dT dμ : ℝ}
    (hApos : 0 < A t) (hdT : dT = 0)
    (hgd : A t * dγ + S t * dT + n t * dμ = 0) :
    dγ = -(surfaceExcess (n t) (A t) * dμ) := by
  subst hdT
  rw [surfaceExcess]
  field_simp [hApos.ne']
  linear_combination hgd

/-! ## Gibbs dividing-surface invariance -/

/-- The relative surface excess is invariant under a shift of the dividing surface
`Γ_i ↦ Γ_i + (c_iᵅ - c_iᵝ) δz`. -/
theorem relExcess_shift_invariant {Γ₁ Γ₂ Δc₁ Δc₂ δz : ℝ} (hΔ : Δc₁ ≠ 0) :
    relExcess (Γ₁ + Δc₁ * δz) (Γ₂ + Δc₂ * δz) Δc₁ Δc₂ = relExcess Γ₁ Γ₂ Δc₁ Δc₂ := by
  simp only [relExcess]
  field_simp
  ring

/-- With the solvent excess eliminated (`Γ₁ = 0`) the relative surface excess reduces
to the measured solute excess. -/
theorem relExcess_solvent_free {Γ₂ Δc₁ Δc₂ : ℝ} :
    relExcess 0 Γ₂ Δc₁ Δc₂ = Γ₂ := by
  simp [relExcess]

/-- A dividing surface can always be chosen so the solvent excess vanishes; there the
shifted solute excess equals the (shift-invariant) relative surface excess. -/
theorem exists_solvent_free_surface {Γ₁ Γ₂ Δc₁ Δc₂ : ℝ} (hΔ : Δc₁ ≠ 0) :
    ∃ δz : ℝ, Γ₁ + Δc₁ * δz = 0 ∧ Γ₂ + Δc₂ * δz = relExcess Γ₁ Γ₂ Δc₁ Δc₂ := by
  refine ⟨-Γ₁ / Δc₁, ?_, ?_⟩
  · field_simp
    ring
  · simp only [relExcess]
    field_simp
    ring

/-! ## Single-solute activity and concentration forms

These reuse the activity chemical potential `μ(a) = μ(aRef) + R T log(a/aRef)` of
`Chemlib.Thermodynamics.ActivityCoefficients`; its derivative interface
`∀ p > 0, HasDerivAt mu (rt/p) p` is exactly the upstream hypothesis, so the chain
rule below is genuinely built on the activity model. -/

/-- Genuine reuse of `Chemlib.Thermodynamics.ActivityCoefficients.chemicalPotential_activity`: the
activity
chemical potential has closed form and derivative `rt / a`. -/
theorem activity_chemicalPotential_deriv {mu : ℝ → ℝ} {rt a aRef : ℝ}
    (hd : ∀ p : ℝ, 0 < p → HasDerivAt mu (rt / p) p) (ha : 0 < a) (hr : 0 < aRef) :
    HasDerivAt mu (rt / a) a ∧
      mu a = mu aRef + rt * Real.log (activity a aRef) :=
  ⟨hd a ha, chemicalPotential_activity hd ha hr⟩

/-- **Chemical-potential form.** Taking the isothermal chemical-potential slope
`hiso : gμ = -Γ` as a hypothesis, rewrites `Γ = -gμ = -deriv γμ μ₀` (with **no**
`1/(R T)` factor). -/
theorem surfaceExcess_wrt_chemicalPotential {γμ : ℝ → ℝ} {μ₀ Γ gμ : ℝ}
    (hγμ : HasDerivAt γμ gμ μ₀) (hiso : gμ = -Γ) :
    Γ = -gμ ∧ Γ = -deriv γμ μ₀ := by
  refine ⟨by rw [hiso]; ring, ?_⟩
  rw [hγμ.deriv, hiso]; ring

/-- **Activity form.** Through `μ = μ° + R T log a` the chain rule gives
`∂γ/∂a = -Γ R T / a`, hence `Γ = -(a/(R T))(∂γ/∂a)_T`. -/
theorem surfaceExcess_wrt_activity {γa γμ mu : ℝ → ℝ} {rt a Γ ga : ℝ}
    (hrt : 0 < rt) (ha : 0 < a)
    (hd : ∀ p : ℝ, 0 < p → HasDerivAt mu (rt / p) p)
    (hγμ : HasDerivAt γμ (-Γ) (mu a))
    (hcomp : γa =ᶠ[𝓝 a] fun x => γμ (mu x))
    (hγa : HasDerivAt γa ga a) :
    ga = -Γ * rt / a ∧ Γ = -(a / rt) * ga := by
  have hchain : HasDerivAt (fun x => γμ (mu x)) (-Γ * (rt / a)) a := hγμ.comp a (hd a ha)
  have hval : ga = -Γ * (rt / a) := hγa.unique (hchain.congr_of_eventuallyEq hcomp)
  refine ⟨by rw [hval]; ring, ?_⟩
  rw [hval]; field_simp

/-- **Logarithmic-activity form.** With `x = log a` the chain rule gives
`∂γ/∂ln a = -Γ R T`, hence `Γ = -(1/(R T))(∂γ/∂ln a)_T`. -/
theorem surfaceExcess_wrt_logActivity {γu γμ mu : ℝ → ℝ} {rt u Γ gu : ℝ}
    (hrt : 0 < rt)
    (hd : ∀ p : ℝ, 0 < p → HasDerivAt mu (rt / p) p)
    (hγμ : HasDerivAt γμ (-Γ) (mu (Real.exp u)))
    (hcomp : γu =ᶠ[𝓝 u] fun x => γμ (mu (Real.exp x)))
    (hγu : HasDerivAt γu gu u) :
    gu = -(Γ * rt) ∧ Γ = -(1 / rt) * gu := by
  have hne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have hmuexp : HasDerivAt (fun x => mu (Real.exp x)) rt u := by
    have h := (hd (Real.exp u) (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u)
    have hval : rt / Real.exp u * Real.exp u = rt := by field_simp
    rwa [hval] at h
  have hchain : HasDerivAt (fun x => γμ (mu (Real.exp x))) (-Γ * rt) u := hγμ.comp u hmuexp
  have hval : gu = -Γ * rt := hγu.unique (hchain.congr_of_eventuallyEq hcomp)
  refine ⟨by rw [hval]; ring, ?_⟩
  rw [hval]; field_simp

/-- **Ideal dilute concentration form.** In the dilute limit the activity coincides
with concentration (`μ = μ° + R T log c`), so the activity derivation specializes to
`Γ = -(c/(R T))(∂γ/∂c)_T`. -/
theorem surfaceExcess_wrt_concentration {γc γμ muc : ℝ → ℝ} {rt c Γ gc : ℝ}
    (hrt : 0 < rt) (hc : 0 < c)
    (hd : ∀ p : ℝ, 0 < p → HasDerivAt muc (rt / p) p)
    (hγμ : HasDerivAt γμ (-Γ) (muc c))
    (hcomp : γc =ᶠ[𝓝 c] fun x => γμ (muc x))
    (hγc : HasDerivAt γc gc c) :
    gc = -Γ * rt / c ∧ Γ = -(c / rt) * gc :=
  surfaceExcess_wrt_activity hrt hc hd hγμ hcomp hγc

/-! ## Sign equivalences and interval monotonicity -/

private lemma sign_scale {Γ g k : ℝ} (hk : 0 < k) (hg : g = -(Γ * k)) :
    (0 < Γ ↔ g < 0) ∧ (Γ < 0 ↔ 0 < g) ∧ (Γ = 0 ↔ g = 0) := by
  subst hg
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; nlinarith [mul_pos h hk]
    · intro h; nlinarith
  · constructor
    · intro h; nlinarith [mul_pos (neg_pos.mpr h) hk]
    · intro h; nlinarith
  · rw [neg_eq_zero, mul_eq_zero]
    simp [hk.ne']

/-- Positive adsorption lowers the surface tension: the surface excess is positive
exactly when both the chemical-potential and the concentration derivatives of the
surface tension are negative (and the analogous equivalences for negative and zero
excess). Here `gμ = ∂γ/∂μ = -Γ` and `gc = ∂γ/∂c = -Γ R T / c`. -/
theorem surfaceExcess_sign {rt c Γ gμ gc : ℝ} (hrt : 0 < rt) (hc : 0 < c)
    (hμ : gμ = -Γ) (hcc : gc = -Γ * rt / c) :
    ((0 < Γ ↔ gμ < 0) ∧ (Γ < 0 ↔ 0 < gμ) ∧ (Γ = 0 ↔ gμ = 0)) ∧
      ((0 < Γ ↔ gc < 0) ∧ (Γ < 0 ↔ 0 < gc) ∧ (Γ = 0 ↔ gc = 0)) :=
  ⟨sign_scale one_pos (by rw [hμ]; ring),
    sign_scale (div_pos hrt hc) (by rw [hcc]; ring)⟩

/-- Derivative-sign monotonicity helper: over any closed interval, a strictly negative
derivative gives strict anti-monotonicity (interpreted as positive surface excess when
combined with `surfaceExcess_sign`). -/
theorem surface_tension_strictAntiOn_of_pos_excess {γ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, deriv γ x < 0) :
    StrictAntiOn γ (Set.Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) hcont (by rw [interior_Icc]; exact hderiv)

/-- Derivative-sign monotonicity helper: over any closed interval, a strictly positive
derivative gives strict monotonicity (interpreted as negative surface excess when
combined with `surfaceExcess_sign`). -/
theorem surface_tension_strictMonoOn_of_neg_excess {γ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, 0 < deriv γ x) :
    StrictMonoOn γ (Set.Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hcont (by rw [interior_Icc]; exact hderiv)

/-! ## Szyszkowski–Langmuir concrete witness -/

private lemma szyszkowski_hasDerivAt {γ₀ rt Γmax K c : ℝ} (hden : 0 < 1 + K * c) :
    HasDerivAt (fun x => szyszkowskiTension γ₀ rt Γmax K x)
      (-(rt * Γmax * K / (1 + K * c))) c := by
  have hlin : HasDerivAt (fun x : ℝ => 1 + K * x) K c := by
    simpa using ((hasDerivAt_id c).const_mul K).const_add 1
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + K * x)) ((1 + K * c)⁻¹ * K) c := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hden.ne').comp c hlin
  have hfull : HasDerivAt (fun x => szyszkowskiTension γ₀ rt Γmax K x)
      (-(rt * Γmax * ((1 + K * c)⁻¹ * K))) c := by
    simp only [szyszkowskiTension]
    exact (hlog.const_mul (rt * Γmax)).const_sub γ₀
  convert hfull using 1
  ring

/-- The Szyszkowski surface tension `γ(c) = γ₀ - R T Γ_max log(1 + K c)` satisfies the
Gibbs adsorption isotherm `Γ = -(c/(R T)) ∂γ/∂c` with the exact Langmuir surface excess
`Γ(c) = Γ_max K c / (1 + K c)`. -/
theorem szyszkowski_gibbs_isotherm {γ₀ rt Γmax K c : ℝ} (hrt : 0 < rt)
    (hden : 0 < 1 + K * c) :
    HasDerivAt (fun x => szyszkowskiTension γ₀ rt Γmax K x)
        (-(rt * Γmax * K / (1 + K * c))) c ∧
      langmuirExcess Γmax K c = -(c / rt) * (-(rt * Γmax * K / (1 + K * c))) := by
  refine ⟨szyszkowski_hasDerivAt hden, ?_⟩
  simp only [langmuirExcess, LangmuirIsotherm.coverage]
  field_simp [hrt.ne', hden.ne']

/-- The Langmuir surface excess stays strictly between `0` and the saturation value
`Γ_max` at every positive concentration. -/
theorem langmuirExcess_mem_Ioo {Γmax K c : ℝ} (hΓ : 0 < Γmax) (hK : 0 < K) (hc : 0 < c) :
    langmuirExcess Γmax K c ∈ Set.Ioo 0 Γmax := by
  exact ⟨mul_pos hΓ (LangmuirIsotherm.coverage_pos hK hc),
    mul_lt_of_lt_one_right hΓ (LangmuirIsotherm.coverage_lt_one hK hc)⟩

/-- At high concentration the Langmuir excess saturates at the monolayer value `Γ_max`. -/
theorem langmuirExcess_tendsto_atTop {Γmax K : ℝ} (hK : 0 < K) :
    Tendsto (langmuirExcess Γmax K) atTop (𝓝 Γmax) := by
  change Tendsto (fun c => Γmax * LangmuirIsotherm.coverage K c) atTop (𝓝 Γmax)
  simpa only [mul_one] using (LangmuirIsotherm.coverage_tendsto_one hK).const_mul Γmax

/-- The Szyszkowski surface tension is strictly decreasing in concentration on `[0, ∞)`. -/
theorem szyszkowski_strictAntiOn {γ₀ rt Γmax K : ℝ} (hrt : 0 < rt) (hΓ : 0 < Γmax)
    (hK : 0 < K) :
    StrictAntiOn (fun c => szyszkowskiTension γ₀ rt Γmax K c) (Set.Ici 0) := by
  have hmaps : Set.MapsTo (fun c : ℝ => 1 + K * c) (Set.Ici 0) {0}ᶜ := by
    intro x hx
    have hx0 : (0:ℝ) ≤ x := hx
    have hpos : (0:ℝ) < 1 + K * x := by positivity
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact hpos.ne'
  have hlogc : ContinuousOn (fun c : ℝ => Real.log (1 + K * c)) (Set.Ici 0) :=
    Real.continuousOn_log.comp (by fun_prop) hmaps
  have hcont : ContinuousOn (fun c => szyszkowskiTension γ₀ rt Γmax K c) (Set.Ici 0) := by
    simp only [szyszkowskiTension]
    exact continuousOn_const.sub (continuousOn_const.mul hlogc)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont ?_
  rw [interior_Ici]
  intro x hx
  have hx0 : (0:ℝ) < x := hx
  have hden : (0:ℝ) < 1 + K * x := by positivity
  rw [(szyszkowski_hasDerivAt hden).deriv]
  have : (0:ℝ) < rt * Γmax * K / (1 + K * x) := by positivity
  linarith

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.SurfaceAndCatalysis.IsothermClass

/-- The negative logarithmic pressure slope of surface tension is RT times
the occupied surface density for a Langmuir gas interface. -/
theorem szyszkowski_pressure_response (γ₀ : ℝ) (state : ThermalState)
    (site : LangmuirSite) (p : PositivePressure) (cap : Quantity (base .amount - Area)) :
    let rt : Quantity MolarEnergy := ⟨state.R * state.T⟩
    let excess := AdsorptionIsotherm.coverage site p.P • cap
    (-p.P) * deriv (szyszkowskiTension γ₀ rt.value cap.value site.K) p.P =
      (Quantity.cast (by dim_eq) (rt * excess) : Quantity (Energy - Area)).value := by
  have hr := mul_pos state.R_pos state.T_pos
  have hd := add_pos one_pos (mul_pos site.K_pos p.P_pos)
  have h := szyszkowski_gibbs_isotherm (γ₀ := γ₀) (Γmax := cap.value) hr hd
  change -p.P * deriv (szyszkowskiTension γ₀ (state.R * state.T) cap.value site.K) p.P =
    state.R * state.T * (LangmuirIsotherm.coverage site.K p.P * cap.value)
  rw [h.1.deriv, mul_comm (LangmuirIsotherm.coverage _ _), ← langmuirExcess, h.2]
  field_simp [state.R_pos, state.T_pos]

end
end FormalChem.Thermodynamics.GibbsAdsorption
