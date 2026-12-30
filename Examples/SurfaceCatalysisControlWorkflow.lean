/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.Kinetics.SurfaceCatalysis
public import FormalChem.SurfaceAndCatalysis.SabatierOptimum

@[expose] public section

namespace Examples.SurfaceCatalysisControlWorkflow

open FormalChem.Kinetics.SurfaceCatalysis
open FormalChem.SurfaceAndCatalysis.SabatierOptimum
open Chemlib.Kinetics.ArrheniusLaw (arrhenius_pos)

-- For equal barrier slopes the maximum occurs when both waiting times
-- coincide. Each step then carries half of the turnover sensitivity.
example (m : FormalChem.SurfaceAndCatalysis.SabatierOptimum.SabatierOptimumModel)
    (symmetry : m.b = m.a) (x : ℝ) (peak : ∀ y, tof m y ≤ tof m x) :
    let k : Fin 2 → ℝ := ![rateOne m x, rateTwo m x]
    let w : Fin 2 → ℝ := fun _ => 1
    seriesRate 1 w k = tof m x ∧ ∀ i, degree (seriesRate 1 w) k i = 1 / 2 := by
  have equal := (rate_ratio_iff_optimum m x).mpr ((global_maximum_iff m x).mp peak)
  rw [symmetry, div_self m.a_pos.ne'] at equal
  have hp : 0 < rateTwo m x := arrhenius_pos m.A₂_pos
  have rates := (div_eq_one_iff_eq hp.ne').mp equal
  intro k w
  have hk (i : Fin 2) : k i = rateTwo m x := by fin_cases i <;> simp [k, rates]
  constructor
  · rw [tof_eq_inv_wait, seriesRate, Fin.sum_univ_two, hk, hk, waitingTime, rates]
    simp [w]
  · intro i
    rw [series_degree one_pos (fun _ => one_pos) (fun j => hp.trans_eq (hk j).symm),
      Fin.sum_univ_two, hk, hk, hk]
    change (1 / rateTwo m x) / (1 / rateTwo m x + 1 / rateTwo m x) = 1 / 2
    field_simp
    ring

end Examples.SurfaceCatalysisControlWorkflow
