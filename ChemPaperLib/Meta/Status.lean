/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Init

/-!
# Formalization metadata and verification status

## ModelAssumptions

- **Premise structure**: `FormalizationMeta` (6 local fields — `id`, `domain`, `kind`, `status`,
  `axioms`, `reference`; no parent).
- **Physical idealizations**: The record classifies formalizations and introduces no physical law.
- **Validity regime**: All combinations of the finite status and axiom tags are representable. No
  numerical scale applies.
- **Failure modes**: A pending axiom profile prevents a positive flag even with a proved status.
- **Regime-independent results**: The flag is a Boolean conjunction computed solely from the two
  tags.
-/

namespace ChemPaperLib.Meta

/-- Subject area of a formalization entry. -/
inductive Domain
  | foundations | structure | quantumChemistry | thermodynamics | statisticalMechanics
  | kinetics | surfaceAndCatalysis | electrochemistry | materialsAndSolidState
  | organicAndInorganic | biochemistry | dynamics
  | analyticalChemistry | polymerAndSoftMatter | chemicalEngineering
  | spectroscopyAndPhotochemistry | nuclearAndRadiochemistry
  | computationalChemistry | environmentalAndGeochemistry | composition
  | megatheorems | «meta»
  deriving DecidableEq, Repr

/-- Role of an entry in the library. -/
inductive EntryKind
  | coreLibrary | paper | conjecture | comparator | megatheorem
  deriving DecidableEq, Repr

/-- Recorded stage of proof completion. -/
inductive ProofStatus
  | planned | inProgress | statementAudited | proved
  deriving DecidableEq, Repr

/-- Declared axiom dependencies of an entry. -/
inductive AxiomProfile
  | standardOnly | megatheorems | pendingProof
  deriving DecidableEq, Repr

/-- Registry metadata for a formalization entry. -/
structure FormalizationMeta where
  /-- Registry identifier. -/
  id : String
  /-- Subject classification. -/
  domain : Domain
  /-- Category of formalized artifact. -/
  kind : EntryKind
  /-- Recorded proof status. -/
  status : ProofStatus
  /-- Declared axiom profile. -/
  axioms : AxiomProfile
  /-- Optional source reference, empty by default. -/
  reference : String := ""
  deriving DecidableEq, Repr

/-- Whether the recorded status is proved and the axiom profile is not pending. -/
def FormalizationMeta.isKernelVerified (m : FormalizationMeta) : Bool :=
  m.status == .proved && m.axioms != .pendingProof

theorem isKernelVerified_proved_standard (m : FormalizationMeta)
    (hs : m.status = .proved) (ha : m.axioms = .standardOnly) :
    m.isKernelVerified = true := by
  simp [FormalizationMeta.isKernelVerified, hs, ha]

theorem isKernelVerified_pending_false (m : FormalizationMeta) (ha : m.axioms = .pendingProof) :
    m.isKernelVerified = false := by
  simp [FormalizationMeta.isKernelVerified, ha]

end ChemPaperLib.Meta
