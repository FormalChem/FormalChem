import ChemPaperLib.SurfaceAndCatalysis.TriangularPairs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation

/-!
# Symmetric H hopping on the six-by-six triangular torus

An unordered nearest-neighbour bond rings at unit rate in dimensionless time.
It exchanges the occupations at its ends. The number of H atoms is fixed.
We study the expected H–H pair fraction under this pure diffusion process.
The Tafel rate is read from the occupancy without feeding reactions back into
the diffusion. For symmetric-exclusion duality see Carinci, Giardinà and Redig,
*Consistent particle systems and duality*, arXiv:1907.10583.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.TriangularPairDiffusion

open Finset
open scoped BigOperators

abbrev Site := ZMod 6 × ZMod 6
abbrev Shell := Fin 6
abbrev Profile := Shell → ℝ

/-- The three positive bond directions enumerate each unordered lattice bond once. -/
def direction : Fin 3 → Site := ![(1, 0), (0, 1), (1, -1)]

/-- The six rotation/reflection classes of nonzero separations. The diagonal
has a dummy label and is excluded from all counts and initial profiles. -/
def shell (r : Site) : Shell :=
  (![![0,0,1,2,1,0], ![0,3,4,4,3,0], ![1,4,5,4,1,3],
     ![2,4,4,2,4,4], ![1,3,1,4,5,4], ![0,0,3,4,4,3]] :
    Fin 6 → Fin 6 → Shell) r.1 r.2

def size : Shell → ℕ := ![6,6,3,6,12,2]

/-- A bond acts on a pair by transposing both endpoints. Its base is measured
from the first test site, so 0 and r are the two test sites. -/
def movedSeparation (r : Site) (b : Site × Fin 3) : Site :=
  let swap := Equiv.swap b.1 (b.1 + direction b.2)
  swap r - swap 0

/-- Counts for twelve marked endpoint moves, with blocked moves retained as
self-loops. Subtracting 12 on the diagonal gives the continuous-time generator. -/
def counts : Shell → Shell → ℕ :=
  ![![6,2,0,4,0,0], ![2,0,2,4,4,0], ![0,4,0,0,8,0],
    ![4,4,0,0,4,0], ![0,2,2,2,4,2], ![0,0,0,0,12,0]]

def bondCount (r : Site) (j : Shell) : ℕ :=
  ∑ b : Site × Fin 3, if shell (movedSeparation r b) = j then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Exact geometry of all 108 bond transpositions, including holds.
Subtracting 108 from this matrix gives the same generator as counts − 12 I. -/
theorem bond_counts : ∀ (r : Site), r ≠ 0 → ∀ j : Shell,
    bondCount r j = counts (shell r) j + if shell r = j then 96 else 0 := by decide

def isolated (p : Site) : Bool := decide ((p.1.val % 3) = (p.2.val % 3))
def rows (p : Site) : Bool := decide (p.1.val < 2)

def overlap (occ : Site → Bool) (j : Shell) : ℕ :=
  ∑ r : Site, if r ≠ 0 ∧ shell r = j then
    ∑ x : Site, if occ x && occ (x+r) then 1 else 0 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cell_counts : ∀ j : Shell,
    (univ.filter fun r : Site => r ≠ 0 ∧ shell r = j).card = size j ∧
    overlap isolated j = (![0,0,36,72,0,24] : Shell → ℕ) j ∧
    overlap rows j = (![48,24,12,24,24,0] : Shell → ℕ) j := by decide

noncomputable section

/-- Expected occupancy product, averaged over translations and the shell. -/
def initial (occ : Site → Bool) (j : Shell) : ℝ := overlap occ j / (36 * (size j : ℝ))

def rhs (v : Profile) (i : Shell) : ℝ := ∑ j, (counts i j : ℝ) * v j - 12 * v i

/-- Backward generator on every radial two-point observable, obtained by
summing over the 108 physical site exchanges. -/
theorem radial_generator (v : Profile) (r : Site) (hr : r ≠ 0) :
    ∑ b : Site × Fin 3, (v (shell (movedSeparation r b)) - v (shell r)) = rhs v (shell r) := by
  classical
  let dest := fun b : Site × Fin 3 => shell (movedSeparation r b)
  have hcount (j : Shell) : (∑ b, (if dest b = j then (1 : ℝ) else 0)) =
      (counts (shell r) j : ℝ) + (if shell r = j then 96 else 0) := by
    exact_mod_cast bond_counts r hr j
  have hsum : (∑ b, v (dest b)) = ∑ j, ((counts (shell r) j : ℝ) +
      (if shell r = j then 96 else 0)) * v j := by
    calc
      (∑ b, v (dest b)) = ∑ b, ∑ j : Shell, (if dest b = j then (1 : ℝ) else 0) * v j := by
        simp [ite_mul]
      _ = _ := by rw [sum_comm]; simp_rw [← sum_mul, hcount]
  change (∑ b, (v (dest b) - v (shell r))) = _
  rw [sum_sub_distrib, hsum]
  simp [rhs, add_mul, sum_add_distrib, ite_mul, nsmul_eq_mul]
  ring

private theorem rhs_vec (v : Profile) : rhs v =
    ![-6*v 0 + 2*v 1 + 4*v 3, 2*v 0-12*v 1+2*v 2+4*v 3+4*v 4,
      4*v 1-12*v 2+8*v 4, 4*v 0+4*v 1-12*v 3+4*v 4,
      2*v 1+2*v 2+2*v 3-8*v 4+2*v 5, 12*v 4-12*v 5] := by
  funext i
  fin_cases i <;> simp [rhs, counts, Fin.sum_univ_succ] <;> ring

theorem initial_profiles :
    initial isolated = ![0,0,1/3,1/3,0,1/3] ∧
    initial rows = ![2/9,1/9,1/9,1/9,1/18,0] := by
  constructor
  · funext j
    rw [initial, (cell_counts j).2.1]
    fin_cases j <;> norm_num [size]
  · funext j
    rw [initial, (cell_counts j).2.2]
    fin_cases j <;> norm_num [size]

def weighted (u v : Profile) : ℝ :=
  6*u 0*v 0 + 6*u 1*v 1 + 3*u 2*v 2 + 6*u 3*v 3 + 12*u 4*v 4 + 2*u 5*v 5

def mass (v : Profile) : ℝ := 6*v 0 + 6*v 1 + 3*v 2 + 6*v 3 + 12*v 4 + 2*v 5

/-- The shell generator is self-adjoint for the number of relative positions
per shell. Thus the same matrix evolves shell-averaged correlations forward. -/
theorem weighted_reversibility (u v : Profile) : weighted u (rhs v) = weighted (rhs u) v := by
  simp [weighted, rhs_vec]
  ring

theorem mass_rhs (v : Profile) : mass (rhs v) = 0 := by
  simp [mass, rhs_vec]
  ring

/-- Rational sum-of-squares certificate for a lower gap bound of 9/2 on the
six-shell space. Subtracting the common value v 4 removes the constant mode. -/
theorem shell_poincare (v : Profile) :
    (9 / 2 : ℝ) * (weighted v v - (mass v)^2 / 35) ≤ -weighted v (rhs v) := by
  let z := fun i => v i - v 4
  have h : -weighted v (rhs v) - (9/2)*(weighted v v - (mass v)^2/35) =
      (159*z 0 + 27*z 2 + 18*z 5 - 86*z 1 - 226*z 3)^2/1855 +
      (411*z 2 + 9*z 5 - 149*z 1 + 99*z 3)^2/7261 +
      3*(700*z 5 + 117*z 1 + 165*z 3)^2/95900 +
      23*(1283*z 1 - 865*z 3)^2/898100 + 938*(z 3)^2/1283 := by
    simp [weighted, mass, rhs_vec, z]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

end
end ChemPaperLib.SurfaceAndCatalysis.TriangularPairDiffusion
