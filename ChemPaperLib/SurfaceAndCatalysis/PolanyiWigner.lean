import ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption
import ChemPaperLib.SurfaceAndCatalysis.EyringTST
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Event counts for Polanyi–Wigner desorption

Coverage counts occupied sites. A molecular event is counted once per adsorbate,
whereas a recombination event is counted once per unordered occupied edge.
The pair occupancy probability is taken to be θ² (mean-field assumption).
-/

namespace ChemPaperLib.SurfaceAndCatalysis.PolanyiWigner

open ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption
open ChemPaperLib.SurfaceAndCatalysis.EyringTST (gibbsRate)
open ChemPaperLib.Kinetics.ArrheniusLaw (arrhenius)

noncomputable section

/-- Each of the `M θ / m` molecules desorbs at rate `k`, freeing `m` sites. -/
def multidentateDesorptionRatePerSite (M m : ℕ) (k θ : ℝ) : ℝ :=
  (m : ℝ) * (k * ((M : ℝ) * θ / m)) / M

theorem multidentate_desorption_is_first_order {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (k θ : ℝ) : multidentateDesorptionRatePerSite M m k θ = k * θ := by
  unfold multidentateDesorptionRatePerSite
  field_simp

/-- Each occupied edge reacts at rate `k_pair` and releases two sites. -/
def recombinativeRatePerSite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k_pair θ : ℝ) : ℝ :=
  2 * ((G.edgeFinset.card : ℝ) * θ ^ 2) * k_pair / (Fintype.card V : ℝ)

/-- Counting edge endpoints on a regular lattice gives the coordination factor. -/
theorem twice_card_edges_eq_coordination_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (hreg : G.IsRegularOfDegree z) :
    2 * G.edgeFinset.card = z * Fintype.card V := by
  simp [← G.sum_degrees_eq_twice_card_edges, hreg.degree_eq, Nat.mul_comm]

theorem recombinative_desorption_is_second_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (hreg : G.IsRegularOfDegree z)
    (hV : 0 < Fintype.card V) (k_pair θ : ℝ) :
    recombinativeRatePerSite G k_pair θ = (z : ℝ) * k_pair * θ ^ 2 := by
  have hcount : 2 * (G.edgeFinset.card : ℝ) = (z : ℝ) * Fintype.card V := by
    exact_mod_cast twice_card_edges_eq_coordination_mul_card G z hreg
  unfold recombinativeRatePerSite
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hV.ne')).2
  linear_combination k_pair * θ ^ 2 * hcount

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

end
end ChemPaperLib.SurfaceAndCatalysis.PolanyiWigner
