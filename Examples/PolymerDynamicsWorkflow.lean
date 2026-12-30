/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.PolymerAndSoftMatter.ZimmDynamics
public import FormalChem.PolymerAndSoftMatter.ReptationDynamics

@[expose] public section

namespace Examples.PolymerDynamicsWorkflow

open Filter Topology FormalChem.PolymerAndSoftMatter
open ReptationDynamics

-- Compare models at the same chain length, temperature and friction.
-- The discrete Rouse time cancels between the two independently derived limits.
example (m : ZimmDynamics.ZimmDynamicsModel) {ν Ne a ζ : ℝ}
    (hν : 3 * ν < 2) (he : 0 < Ne) (ha : 0 < a) (hζ : 0 < ζ)
    (mesh : a ^ 2 = Ne * m.length ^ 2) :
    Tendsto (fun N : ℕ => 3 * strands N Ne * m.modeTime ν N 1 /
      renewalTime N Ne a (m.kB * m.T) ζ) atTop (𝓝 0) := by
  have hz := m.faster_than_rouse hν hζ
  have hr := discrete_rouse_to_renewal m.chain m.temperature_pos he ha hζ mesh
  have nonzero := hr.eventually_ne one_ne_zero
  have limit := hz.mul hr
  rw [zero_mul] at limit
  apply limit.congr'
  filter_upwards [nonzero] with N hn
  have h := (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hn).1).2
  field_simp

end Examples.PolymerDynamicsWorkflow
