import ChemPaperLib.Meta.Status

/-!
# Meta domain entry point

Aggregate import for the `Meta` domain of `ChemPaperLib`. Importing this module
brings exactly the domain's modules and their transitive `ChemPaperLib` dependencies;
it does not import any other domain's modules directly.

Library modules must never import an aggregate: aggregates are import sinks for downstream
consumers only. `import ChemPaperLib` remains the whole-library entry point and is unchanged.
-/
