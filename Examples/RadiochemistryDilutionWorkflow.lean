/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.NuclearAndRadiochemistry.RadiochemicalYield
public import FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding

@[expose] public section

namespace Examples.RadiochemistryDilutionWorkflow

open FormalChem.NuclearAndRadiochemistry
open RadiochemicalYield RadiationDoseShielding

-- Assume one isotropically emitted photon per decay in the bulk sample.
-- Use the same aliquot to infer carrier mass and predict the shielded dose rate.
example (a : IsotopeDilutionAssumptions) {flux transmission : ℝ → ℝ} {r μ x : ℝ}
    (balance : SphereBalance flux
      (Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity a.initial a.rate a.elapsed))
    (hr : 0 < r) (removal : HomogeneousRemoval transmission μ) (hx : 0 ≤ x)
    (conversion scatter : ℝ) :
    a.carrier = a.mass *
      (a.avogadro * Real.log 2 / (a.molarMass * a.halfLife) / a.measured - 1) ∧
    shieldedRate (doseRate conversion flux r) (transmission x) scatter =
      conversion * (a.counts / a.efficiency / a.fraction / (4 * Real.pi * r ^ 2)) *
        Real.exp (-(μ * x)) * buildupFactor scatter := by
  refine ⟨a.carrier_from_dilution, ?_⟩
  rw [shieldedRate_with_buildup removal hx, doseRate, fluence_of_sphere_balance balance hr,
    a.true_activity]

end Examples.RadiochemistryDilutionWorkflow
