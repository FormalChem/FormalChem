# Mathlib v4.36.0 (fc4f59e5)

## [Rectangular Cauchy–Binet and Gram determinants](CauchyBinet.lean)

```lean
namespace Matrix

variable {m : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι] {R : Type*} [CommRing R]

def minorIndex (s : Set.powersetCard ι m) : Fin m ↪o ι

theorem det_mul_eq_sum_minor_mul_minor (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ s : Set.powersetCard ι m,
      (A.submatrix id (minorIndex s)).det * (B.submatrix (minorIndex s) id).det

theorem det_mul_transpose_eq_sum_sq (A : Matrix (Fin m) ι R) :
    (A * Aᵀ).det = ∑ s : Set.powersetCard ι m, (A.submatrix id (minorIndex s)).det ^ 2

theorem det_transpose_mul_eq_sum_sq (A : Matrix ι (Fin m) R) :
    (Aᵀ * A).det = ∑ s : Set.powersetCard ι m, (A.submatrix (minorIndex s) id).det ^ 2

end Matrix
```

## [Counting eigenvalues in separated Gershgorin discs](Gershgorin.lean)

```lean
namespace Matrix.Gershgorin
open scoped Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

def rowRadius {K : Type*} [Norm K] (A : Matrix n n K) (i : n) : ℝ

def rowDiscs (A : Matrix n n ℂ) (S : Finset n) : Set ℂ

theorem separated_row_discs_count (A : Matrix n n ℂ) (S : Finset n)
    (hdis : Disjoint (rowDiscs A S) (rowDiscs A Sᶜ)) :
    (A.charpoly.roots.filter (· ∈ rowDiscs A S)).card = S.card

theorem separated_col_discs_count (A : Matrix n n ℂ) (S : Finset n)
    (hdis : Disjoint (rowDiscs Aᵀ S) (rowDiscs Aᵀ Sᶜ)) :
    (A.charpoly.roots.filter (· ∈ rowDiscs Aᵀ S)).card = S.card

theorem real_symm_posDef_of_strict_dominant {A : Matrix n n ℝ} (hs : A.IsSymm)
    (hdiag : ∀ i, 0 < A i i) (hdom : ∀ i, rowRadius A i < |A i i|) : A.PosDef

end Matrix.Gershgorin
```

## [Rearrangement over doubly stochastic matrices](HoffmanWielandt.lean)

```lean
namespace Monovary

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem doublyStochastic_rearrangement {f g : n → K} (hfg : Monovary f g)
    {D : Matrix n n K} (hD : D ∈ doublyStochastic K n) :
    (∑ i, ∑ j, D i j * (f i * g j)) ≤ ∑ i, f i * g i

theorem doublyStochastic_maximum {f g : n → K} (hfg : Monovary f g) :
    IsGreatest {r | ∃ D ∈ doublyStochastic K n, (∑ i, ∑ j, D i j * (f i * g j)) = r}
      (∑ i, f i * g i)

end Monovary
```

## Verification (zsh)

```zsh
common=$(git rev-parse --path-format=absolute --git-common-dir)
p=${MATHLIB_PACKAGES:-${common:h}/.lake/packages}
dirs=("$p"/{mathlib,batteries,Qq,aesop,proofwidgets,importGraph,LeanSearchClient,plausible,Cli}/.lake/build/lib/lean)
export LEAN_PATH="${(j/:/)dirs}"
(
for f in roadmap/mathlib_upstream/{CauchyBinet,Gershgorin,HoffmanWielandt}.lean; do
  lean -j 1 "$f" || exit $?
done
)
```
