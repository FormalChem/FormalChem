-- ROADMAP SPECIFICATION ONLY (not compiled by default lake build)
-- SPDX-License-Identifier: Apache-2.0

import Chemlib.Kinetics.Network
import Chemlib.Kinetics.MassAction
import Chemlib.Kinetics.RelaxationStability
import Chemlib.Dynamics.Flow

/-!
# Trajectory persistence for finite mass-action networks

Open roadmap statement template excluded from `lake build` and `formalization.yaml`.
The core target concerns individual trajectories. The general conjecture belongs
to the research track. Neither target assumes uniform absorption across initial states.
-/

namespace Roadmap.ChemicalReactionNetworks.PersistenceAndGlobalAttractor

open Chemlib.Kinetics Chemlib.Dynamics Chemlib.Kinetics.RelaxationStability

variable {S C R : Type*}

def persistent (x : ℝ → S → ℝ) : Prop :=
  ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℝ, ∀ t ≥ T, ε ≤ x t i

theorem persistent_const (a : S → ℝ) (ha : IsPos a) :
    persistent (fun _ => a) :=
  fun i => ⟨a i, ha i, 0, fun _ _ => le_rfl⟩

/-- Unit rates and unit concentrations give a stationary A ⇌ B trajectory. -/
theorem pair_witness :
    reversiblePair.IsWeaklyReversible ∧ reversiblePair.IsSingleLinkageClass ∧
    PosRates (fun _ : Fin 2 => 1) ∧
    IsPos (fun _ : Fin 2 => 1) ∧
    IsGlobalForwardSolution (reversiblePair.massActionVF (fun _ => 1))
      (fun _ => 1) (fun _ _ => 1) := by
  refine ⟨?_, ?_, fun _ => zero_lt_one, fun _ => zero_lt_one, ?_⟩
  · intro r
    fin_cases r
    · exact .single ⟨1, rfl, rfl⟩
    · exact .single ⟨0, rfl, rfl⟩
  · apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨reversiblePair.linkageClassOf 0, ?_⟩
    intro c
    induction c using Quotient.inductionOn with
    | _ i =>
      fin_cases i
      · rfl
      · apply Quotient.sound
        exact Relation.EqvGen.rel _ _ ⟨1, rfl, rfl⟩
  · have h : reversiblePair.massActionVF (fun _ => 1) (fun _ => 1) = 0 := by
      funext i
      fin_cases i <;> simp [ReactionNetwork.massActionVF_apply, reversiblePair,
        ReactionNetwork.rxnVec, monomial, Fin.sum_univ_two]
    exact ⟨⟨rfl, fun t _ => h.symm ▸ (hasDerivAt_const t (fun _ : Fin 2 => (1 : ℝ))).hasDerivWithinAt⟩,
      fun t _ => h.symm ▸ hasDerivAt_const t (fun _ : Fin 2 => (1 : ℝ))⟩

variable [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

/-- Foundation target for one linkage class. -/
theorem single_linkage_persistence (N : ReactionNetwork S C R)
    (hw : N.IsWeaklyReversible) (hc : N.IsSingleLinkageClass)
    (k : Rates R) (hk : PosRates k) (a : S → ℝ) (ha : IsPos a)
    (x : ℝ → S → ℝ) (hx : IsGlobalForwardSolution (N.massActionVF k) a x) :
    persistent x := by
  sorry

/-- Research conjecture for arbitrary linkage classes without complex balance. -/
theorem weakly_reversible_persistence_conjecture (N : ReactionNetwork S C R)
    (hw : N.IsWeaklyReversible) (k : Rates R) (hk : PosRates k)
    (a : S → ℝ) (ha : IsPos a) (x : ℝ → S → ℝ)
    (hx : IsGlobalForwardSolution (N.massActionVF k) a x) : persistent x := by
  sorry

end Roadmap.ChemicalReactionNetworks.PersistenceAndGlobalAttractor
