import ChemPaperLib.ChemicalEngineering.AdiabaticReactor
import ChemPaperLib.ChemicalEngineering.AxialDispersion
import ChemPaperLib.ChemicalEngineering.BubbleDewPoint
import ChemPaperLib.ChemicalEngineering.ConsecutiveReactions
import ChemPaperLib.ChemicalEngineering.ConversionSelectivity
import ChemPaperLib.ChemicalEngineering.DryingKinetics
import ChemPaperLib.ChemicalEngineering.EffectivenessNTU
import ChemPaperLib.ChemicalEngineering.EquilibriumConversion
import ChemPaperLib.ChemicalEngineering.ErgunPackedBed
import ChemPaperLib.ChemicalEngineering.FickDiffusion
import ChemPaperLib.ChemicalEngineering.FilmTheory
import ChemPaperLib.ChemicalEngineering.FlashCalculation
import ChemPaperLib.ChemicalEngineering.HagenPoiseuille
import ChemPaperLib.ChemicalEngineering.HeatExchangerLMTD
import ChemPaperLib.ChemicalEngineering.HenryLaw
import ChemPaperLib.ChemicalEngineering.McCabeThiele
import ChemPaperLib.ChemicalEngineering.MembraneSeparation
import ChemPaperLib.ChemicalEngineering.PinchAnalysis
import ChemPaperLib.ChemicalEngineering.ReactionEnthalpy
import ChemPaperLib.ChemicalEngineering.Reactors
import ChemPaperLib.ChemicalEngineering.ResidenceTimeDistribution
import ChemPaperLib.ChemicalEngineering.Separations
import ChemPaperLib.ChemicalEngineering.Transport
import ChemPaperLib.ChemicalEngineering.UnderwoodReflux

/-!
# ChemicalEngineering domain entry point

Aggregate import for the `ChemicalEngineering` domain of `ChemPaperLib`. Importing this module
brings exactly the domain's modules and their transitive `ChemPaperLib` dependencies;
it does not import any other domain's modules directly.

Library modules must never import an aggregate: aggregates are import sinks for downstream
consumers only. `import ChemPaperLib` remains the whole-library entry point and is unchanged.
-/
