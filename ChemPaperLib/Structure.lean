import ChemPaperLib.Structure.AdjacencySpectrum
import ChemPaperLib.Structure.AlkaneIsomers
import ChemPaperLib.Structure.AutomorphismActions
import ChemPaperLib.Structure.BurnsideOrbits
import ChemPaperLib.Structure.CanonicalLabelling
import ChemPaperLib.Structure.CayleyPrufer
import ChemPaperLib.Structure.CharacterTables
import ChemPaperLib.Structure.ChiralityCriterion
import ChemPaperLib.Structure.ColourRefinement
import ChemPaperLib.Structure.ConnectivityIndex
import ChemPaperLib.Structure.CoulsonFormula
import ChemPaperLib.Structure.DegreeBoundedTrees
import ChemPaperLib.Structure.DegreeSequences
import ChemPaperLib.Structure.HosoyaIndex
import ChemPaperLib.Structure.MatchingPolynomial
import ChemPaperLib.Structure.McClelland
import ChemPaperLib.Structure.MolecularGraph
import ChemPaperLib.Structure.MolecularSpanningTrees
import ChemPaperLib.Structure.Planarity
import ChemPaperLib.Structure.PointGroupOperations
import ChemPaperLib.Structure.PolyaEnumeration
import ChemPaperLib.Structure.SachsTheorem
import ChemPaperLib.Structure.Stereochemistry
import ChemPaperLib.Structure.StereoisomerCounting
import ChemPaperLib.Structure.TreeIsomorphism
import ChemPaperLib.Structure.ValenceConstraints
import ChemPaperLib.Structure.WienerIndex

/-!
# Structure domain entry point

Aggregate import for the `Structure` domain of `ChemPaperLib`. Importing this module
brings exactly the domain's modules and their transitive `ChemPaperLib` dependencies;
it does not import any other domain's modules directly.

Library modules must never import an aggregate: aggregates are import sinks for downstream
consumers only. `import ChemPaperLib` remains the whole-library entry point and is unchanged.
-/
