import ChemPaperLib.SurfaceAndCatalysis.FowlerGuggenheim
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ammonia synthesis mechanisms

## ModelAssumptions

The equilibrium branch uses positive dimensionless hydrogen pressure, positive dissociative
adsorption constant and interior hydrogen coverage. Its logarithmic activity follows the
Fowler–Guggenheim isotherm on the positive pressure axis. The strict interaction bound
excludes a horizontal tangent. The rate coefficients are pressure independent.
The other mechanisms impose their own conditions locally.
-/

namespace Papers.NH3SynthesisMechanisms

open ChemPaperLib.SurfaceAndCatalysis

noncomputable section

/-- Logarithmic pressure response, evaluated where the rate is positive and differentiable. -/
def reactionOrder (r : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * deriv (fun q => Real.log (r q)) p

theorem reactionOrder_of_hasDerivAt {r : ℝ → ℝ} {p v : ℝ}
    (hr : 0 < r p) (hd : HasDerivAt r v p) :
    reactionOrder r p = p * (v / r p) := by
  rw [reactionOrder, (hd.log hr.ne').deriv]

structure ModelAssumptions where
  K : ℝ
  a : ℝ
  θ : ℝ → ℝ
  K_pos : 0 < K
  interaction : -4 < a
  interior : ∀ p, 0 < p → θ p ∈ Set.Ioo 0 1
  diff : ∀ p, 0 < p → DifferentiableAt ℝ θ p
  equilibrium : ∀ p, 0 < p →
    Real.log (Real.sqrt (K * p)) = FowlerGuggenheim.logActivity a (θ p)

/-- Every positive adsorption constant gives a noninteracting equilibrium branch. -/
theorem langmuir_branch_exists {K : ℝ} (hK : 0 < K) :
    ∃ M : ModelAssumptions, M.K = K ∧ M.a = 0 := by
  let θ := fun p => LangmuirIsotherm.coverage 1 (Real.sqrt (K * p))
  have interior (p : ℝ) (hp : 0 < p) : θ p ∈ Set.Ioo 0 1 :=
    let hs := Real.sqrt_pos.mpr (mul_pos hK hp)
    ⟨LangmuirIsotherm.coverage_pos one_pos hs, LangmuirIsotherm.coverage_lt_one one_pos hs⟩
  refine ⟨⟨K, 0, θ, hK, by norm_num, interior, ?_, ?_⟩, rfl, rfl⟩
  · intro p hp
    have hs := ((hasDerivAt_id' p).differentiableAt.const_mul K).sqrt (mul_pos hK hp).ne'
    have hd := hs.const_mul 1
    exact hd.div (hd.const_add 1) (show 1 + 1 * Real.sqrt (K * p) ≠ 0 by positivity)
  · intro p hp
    simpa [θ] using (FowlerGuggenheim.zero_interaction_iff_langmuir
      (Real.sqrt_pos.mpr (mul_pos hK hp)) one_pos (interior p hp)).mpr (by simp [θ])

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  (langmuir_branch_exists one_pos).elim fun M _ => ⟨M⟩

/-- Two free sites for pure dissociation, with a transition-state interaction b. -/
def dissRate (M : ModelAssumptions) (A b p : ℝ) : ℝ :=
  A * (1 - M.θ p) ^ 2 * Real.exp (-b * M.θ p)

/-- One free site and one hydrogen for the assisted channel. -/
def assistedRate (M : ModelAssumptions) (A b p : ℝ) : ℝ :=
  A * M.θ p * (1 - M.θ p) * Real.exp (-b * M.θ p)

/-- The two order functions are shared by the pressure derivatives and the separation bounds. -/
def diss (x a b : ℝ) : ℝ := -(x * (2 + b * (1 - x))) / (2 * (1 + a * x * (1 - x)))

def assisted (x a b : ℝ) : ℝ :=
  (1 - 2 * x - b * x * (1 - x)) / (2 * (1 + a * x * (1 - x)))

end
end Papers.NH3SynthesisMechanisms
