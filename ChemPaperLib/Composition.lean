import ChemPaperLib.Composition.BlackBoxing
import ChemPaperLib.Composition.ControlReactionBridge
import ChemPaperLib.Composition.DecoratedCospans
import ChemPaperLib.Composition.ExperimentalFalsification
import ChemPaperLib.Composition.GraphicalLinearAlgebra
import ChemPaperLib.Composition.HypergraphCategory
import ChemPaperLib.Composition.Lumpability
import ChemPaperLib.Composition.MarkovComposition
import ChemPaperLib.Composition.MicroMacroBridges
import ChemPaperLib.Composition.NetworkMorphisms
import ChemPaperLib.Composition.OpenNetworks
import ChemPaperLib.Composition.PassiveNetworks
import ChemPaperLib.Composition.PetriNet
import ChemPaperLib.Composition.PlaceInvariants
import ChemPaperLib.Composition.RuleSchemes
import ChemPaperLib.Composition.SignalFlowGraphs
import ChemPaperLib.Composition.StochasticPetri
import ChemPaperLib.Composition.StoichiometricMonoid
import ChemPaperLib.Composition.SymmetricMonoidalNetworks
import ChemPaperLib.Composition.TInvariants
import ChemPaperLib.Composition.WiringDiagrams

/-!
# Composition domain entry point

Aggregate import for the `Composition` domain of `ChemPaperLib`. Importing this module
brings exactly the domain's modules and their transitive `ChemPaperLib` dependencies;
it does not import any other domain's modules directly.

Library modules must never import an aggregate: aggregates are import sinks for downstream
consumers only. `import ChemPaperLib` remains the whole-library entry point and is unchanged.
-/
