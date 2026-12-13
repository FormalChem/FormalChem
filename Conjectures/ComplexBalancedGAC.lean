import Chemlib.Kinetics.MassAction
import Chemlib.Dynamics.Flow

namespace Conjectures

open Chemlib.Kinetics Chemlib.Dynamics

/-- The global attractor conjecture for finite complex-balanced mass-action networks. -/
def ComplexBalancedGAC (S C R : Type*) [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] : Prop :=
  ∀ (N : ReactionNetwork S C R) (k : Rates R), PosRates k →
    (∃ c, N.IsComplexBalanced k c) → ∀ x₀, IsPos x₀ → ComplexBalancedGACAt N k x₀

end Conjectures
