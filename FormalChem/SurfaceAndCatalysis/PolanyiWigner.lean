module

public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.SurfaceAndCatalysis.ThermalDesorption
public import Chemlib.SurfaceAndCatalysis.EyringTST
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Event counts for Polanyi–Wigner desorption

Coverage is a site fraction, not a molecule fraction. With `M` lattice sites, `N_occ`
occupied sites and `m` sites held by one adsorbed molecule, the integer count `N_mol` of
molecules and the fractional coverage `θ = N_occ / M` are tied by the site-conservation
relation `N_occ = m * N_mol`; converting between them is a multiplication by `m` and a
division by `M`, never a change of the physical population. A molecular event is counted
once per adsorbate, freeing `m` sites, whereas a recombination event is counted once per
unordered occupied edge and frees two. The recombinative channel is thus second order,
and it takes the mean-field pair occupancy `θ²` as an input boundary: pair statistics
correlated beyond the product of single-site occupancies are not derived here.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SurfaceAndCatalysis.PolanyiWigner

open Chemlib.SurfaceAndCatalysis.ThermalDesorption
open Chemlib.SurfaceAndCatalysis.EyringTST (gibbsRate)
open Chemlib.Kinetics.ArrheniusLaw (arrhenius)

noncomputable section

/-- Per-site rate for `m`-dentate molecular desorption, with `M` the number of lattice
sites, `m` the number of sites one molecule occupies and `θ = N_occ / M` the fractional
coverage of occupied sites. Site conservation gives `N_occ = m * N_mol`, so the lattice
holds `M θ / m` molecules at coverage `θ`; each molecule desorbs at rate `k` and frees
`m` sites, and dividing the freed sites per unit time by `M` leaves the first-order
per-site rate `m · (k · (M θ / m)) / M = k θ`. -/
def multidentateDesorptionRatePerSite (M m : ℕ) (k θ : ℝ) : ℝ :=
  (m : ℝ) * (k * ((M : ℝ) * θ / m)) / M

/-- A multidentate adsorbate can desorb with first-order kinetics. -/
theorem multidentate_desorption_is_first_order {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (k θ : ℝ) : multidentateDesorptionRatePerSite M m k θ = k * θ := by
  unfold multidentateDesorptionRatePerSite
  field_simp

/-- The discrete site count and the mean-field coverage describe the same lattice:
if the occupied sites satisfy `N_occ = m * N_mol` and the coverage is `θ = N_occ / M`,
then the rate built from the integer molecule count, `m · (k · N_mol) / M`, equals both
`multidentateDesorptionRatePerSite M m k θ` and `k θ`. -/
theorem discrete_multidentate_desorption_rate {M m N_mol N_occ : ℕ} (hM : 0 < M) (hm : 0 < m)
    (k θ : ℝ) (hocc : N_occ = m * N_mol) (hθ : θ = (N_occ : ℝ) / M) :
    (m : ℝ) * (k * (N_mol : ℝ)) / M = multidentateDesorptionRatePerSite M m k θ ∧
      (m : ℝ) * (k * (N_mol : ℝ)) / M = k * θ := by
  rw [multidentate_desorption_is_first_order hM hm, and_self, hθ, hocc, Nat.cast_mul]
  ring

/-- Each occupied edge reacts at rate `k_pair` and releases two sites; the pair
occupancy is the mean-field product `θ ^ 2` of the single-site coverage. -/
@[nolint unusedArguments]
def recombinativeRatePerSite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k_pair θ : ℝ) : ℝ :=
  2 * ((G.edgeFinset.card : ℝ) * θ ^ 2) * k_pair / (Fintype.card V : ℝ)

-- The lattice counting identity retains the vertex equality decision procedure.
set_option linter.unusedDecidableInType false in
/-- Counting edge endpoints on a regular lattice gives the coordination factor. -/
@[nolint unusedArguments]
theorem twice_card_edges_eq_coordination_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (hreg : G.IsRegularOfDegree z) :
    2 * G.edgeFinset.card = z * Fintype.card V := by
  simp [← G.sum_degrees_eq_twice_card_edges, hreg.degree_eq, Nat.mul_comm]

/-- Recombination of two adsorbates gives second-order desorption. -/
theorem recombinative_desorption_is_second_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (hreg : G.IsRegularOfDegree z)
    (hV : 0 < Fintype.card V) (k_pair θ : ℝ) :
    recombinativeRatePerSite G k_pair θ = (z : ℝ) * k_pair * θ ^ 2 := by
  have hcount : 2 * (G.edgeFinset.card : ℝ) = (z : ℝ) * Fintype.card V := by
    exact_mod_cast twice_card_edges_eq_coordination_mul_card G z hreg
  unfold recombinativeRatePerSite
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hV.ne')).2
  linear_combination k_pair * θ ^ 2 * hcount

/-- Agreement of the Eyring and Gibbs rate formulas. -/
theorem eyring_firstOrder_rate_eq_gibbsRate {kB h R T E θ : ℝ} :
    arrhenius (kB * T / h) E R T * θ = gibbsRate kB h R T E * θ := by
  simp [arrhenius, gibbsRate, neg_div]

/-- The edge count multiplies the per-pair prefactor by `z` on the linear ramp. -/
theorem recombinative_tpd_ode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (hreg : G.IsRegularOfDegree z)
    (hV : 0 < Fintype.card V) (hz : 0 < z)
    {c E ν_pair β R T₀ t : ℝ} (hc : 0 < c) (hν : 0 < ν_pair) (hβ : 0 < β)
    (hR : 0 < R) (hT₀ : 0 < T₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s => secondCoverage c E ((z : ℝ) * ν_pair) β R T₀ (T₀ + β * s))
      (-recombinativeRatePerSite G (arrhenius ν_pair E R (T₀ + β * t))
        (secondCoverage c E ((z : ℝ) * ν_pair) β R T₀ (T₀ + β * t))) t := by
  rw [recombinative_desorption_is_second_order G z hreg hV]
  simpa only [secondRate, arrhenius, mul_assoc] using
    (secondOrder_tpd_ode (E := E) hc (mul_pos (Nat.cast_pos.mpr hz) hν) hβ hR hT₀ ht)

/-- A two-site lattice of positive coordination realizes both event counts. -/
theorem desorption_lattice_nonempty :
    ∃ G : SimpleGraph (Fin 2), ∃ _ : DecidableRel G.Adj,
      G.IsRegularOfDegree 1 ∧ ∀ k θ : ℝ,
        multidentateDesorptionRatePerSite 2 2 k θ = k * θ ∧
        recombinativeRatePerSite G k θ = k * θ ^ 2 := by
  refine ⟨⊤, inferInstance, ?_⟩
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))
  refine ⟨hreg, fun k θ => ⟨multidentate_desorption_is_first_order (by decide) (by decide) k θ, ?_⟩⟩
  simpa using recombinative_desorption_is_second_order _ 1 hreg (by decide) k θ

open Chemlib.Kinetics.ActivatedRateClass
open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Desorption frequency per site for a molar activated step. -/
def activatedFlux {X : Type*} [ActivatedRateLaw X] (step : X) (state : ThermalState)
    (M m : ℕ) (θ : Quantity Dimensionless) : Quantity Frequency :=
  let rt : Quantity MolarEnergy := Quantity.cast (by dim_eq)
    ((⟨state.R⟩ : Quantity MolarEntropy) * (⟨state.T⟩ : Quantity (base .temperature)))
  ⟨multidentateDesorptionRatePerSite M m (ActivatedRateLaw.rate step rt.value) θ.value⟩

/-- The molecular event count cancels denticity even with an activated rate. -/
theorem activatedFlux_eq {X : Type*} [ActivatedRateLaw X] (step : X) (state : ThermalState)
    {M m : ℕ} (hM : 0 < M) (hm : 0 < m) (θ : Quantity Dimensionless) :
    (activatedFlux step state M m θ).value =
      ActivatedRateLaw.rate step (state.R * state.T) * θ.value :=
  multidentate_desorption_is_first_order hM hm _ _

end
end FormalChem.SurfaceAndCatalysis.PolanyiWigner
