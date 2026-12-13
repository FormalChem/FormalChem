import ChemPaperLib.Foundations.AlgebraicConnectivity
import ChemPaperLib.Foundations.BirkhoffVonNeumann
import ChemPaperLib.Foundations.CauchyBinet
import ChemPaperLib.Foundations.CollatzWielandt
import ChemPaperLib.Foundations.CourantFischer
import ChemPaperLib.Foundations.DimensionalAnalysis
import ChemPaperLib.Foundations.Farkas
import ChemPaperLib.Foundations.Gershgorin
import ChemPaperLib.Foundations.HoffmanWielandt
import ChemPaperLib.Foundations.JensenConvexity
import ChemPaperLib.Foundations.KKTDuality
import ChemPaperLib.Foundations.LatticeClosureIteration
import ChemPaperLib.Foundations.LogarithmicNorm
import ChemPaperLib.Foundations.Majorization
import ChemPaperLib.Foundations.MatrixInversionUpdate
import ChemPaperLib.Foundations.MatrixTree
import ChemPaperLib.Foundations.MotzkinTransposition
import ChemPaperLib.Foundations.PerronFrobenius
import ChemPaperLib.Foundations.Premises
import ChemPaperLib.Foundations.ReactionBalancing
import ChemPaperLib.Foundations.SchurComplement
import ChemPaperLib.Foundations.SeparationAndTangent
import ChemPaperLib.Foundations.Stoichiometry
import ChemPaperLib.Foundations.SylvesterInertia
import ChemPaperLib.Foundations.Units
import ChemPaperLib.Foundations.UnitsBridge
import ChemPaperLib.Foundations.WeylInequalities

/-!
# Foundations domain entry point

Aggregate import for the `Foundations` domain of `ChemPaperLib`. Importing this module
brings exactly the domain's modules and their transitive `ChemPaperLib` dependencies;
it does not import any other domain's modules directly.

Library modules must never import an aggregate: aggregates are import sinks for downstream
consumers only. `import ChemPaperLib` remains the whole-library entry point and is unchanged.
-/
