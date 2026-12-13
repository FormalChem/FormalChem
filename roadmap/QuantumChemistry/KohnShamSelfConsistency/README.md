# Roadmap Topic: Finite-Basis Kohn–Sham Self-Consistency and Representability Boundaries

- **Roadmap Layer**: Layer 2–3 (Multi-Scale Physical & Chemical Models → Computational & Catalytic Mechanisms)
- **Target Domain**: `QuantumChemistry`
- **Topic Kind**: Foundation (rigorous mathematical analysis of finite-basis KS-DFT)
- **Status**: Open for claim

---

## 1. Scientific Motivation and Problem Definition

FormalChem already verifies discrete Hohenberg–Kohn uniqueness and Levy–Lieb constrained search on finite lattices ([`FormalChem/QuantumChemistry/HohenbergKohnAndHuckel.lean`](../../../FormalChem/QuantumChemistry/HohenbergKohnAndHuckel.lean)) alongside closed-shell Hartree–Fock / Roothaan–Hall equations ([`FormalChem/QuantumChemistry/RoothaanHall.lean`](../../../FormalChem/QuantumChemistry/RoothaanHall.lean)) and Rayleigh–Ritz / Brillouin stationarity ([`Chemlib/QuantumChemistry/VariationalPrinciple.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/QuantumChemistry/VariationalPrinciple.lean), [`Chemlib/QuantumChemistry/BrillouinTheorem.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/QuantumChemistry/BrillouinTheorem.lean)).

In computational chemistry, however, the workhorse method is **Kohn–Sham density functional theory (KS-DFT)**, whose central mathematical subtleties are:

1. **The Kohn–Sham fixed-point map and Euler–Lagrange stationarity**: Minimizing the total Kohn–Sham energy functional
   $$E_{\mathrm{KS}}(\Gamma) = \mathrm{Tr}(h \Gamma) + E_{\mathrm{Hxc}}(\rho(\Gamma))$$
   over idempotent $N$-electron one-particle density matrices $\Gamma$ (or fractional-occupation ensemble density matrices $0 \preceq \Gamma \preceq I$, $\mathrm{Tr}(\Gamma) = N$) yields the nonlinear self-consistent eigenvalue problem
   $$F(\rho(\Gamma))\, \phi_k = \varepsilon_k\, \phi_k, \qquad F(\rho) = h + \mathrm{diag}\!\left(\nabla E_{\mathrm{Hxc}}(\rho)\right).$$
2. **Aufbau principle vs fractional-occupation ensembles**: On finite lattices and in finite basis sets, integer-occupation pure-state Aufbau minimizers can fail to exist when the HOMO–LUMO gap closes; passing to the convex hull of ensemble density matrices restores existence and convexity (Cancès & Le Bris 2000; Lieb 1983).
3. **Sufficient conditions for SCF convergence and failure of naive iteration**: Fixed-point iteration (plain Roothaan–Kohn–Sham updates) can oscillate indefinitely even in a two-site model when the coupling-to-gap ratio exceeds a sharp threshold, whereas optimal damping (ODA) or strictly contracting damped updates under a positive HOMO–LUMO gap and Lipschitz effective potential guarantee monotonic energy descent or unique fixed-point convergence.

### Concrete Mathematical Objectives

1. **Ensemble Density-Matrix Domain & Energy Functional**: Formalize the compact convex set $\mathcal{K}_{n,N} = \{\Gamma \in \mathbb{R}^{n\times n} \mid \Gamma^\top = \Gamma,\, 0 \preceq \Gamma \preceq I,\, \mathrm{Tr}(\Gamma) = N\}$ of finite-basis spin-restricted ensemble density matrices and the site/basis density map $\rho(\Gamma)_i = \Gamma_{ii}$.
2. **Existence & First-Order Necessary Conditions (Aufbau / Euler–Lagrange)**: Prove existence of a global minimizer of $E_{\mathrm{KS}}$ on $\mathcal{K}_{n,N}$ for continuous $E_{\mathrm{Hxc}}$, and prove that any minimizer $\Gamma^*$ commutes with its effective Kohn–Sham Hamiltonian $F(\rho(\Gamma^*))$ and satisfies the Aufbau ordering on eigenvalues (ordering the real eigenvalues of $F(\rho(\Gamma^*))$ nondecreasingly with multiplicity as $\varepsilon_1 \le \dots \le \varepsilon_n$, every occupied eigenvalue $\le$ every unoccupied eigenvalue, and a strict HOMO–LUMO spectral gap $\varepsilon_N < \varepsilon_{N+1}$ forces idempotency $\Gamma^{*2} = \Gamma^*$).
3. **Damped-Iteration Monotonic Descent & Contraction Regime**:
   - For convex differentiable $E_{\mathrm{Hxc}}$ with $L$-Lipschitz gradient, prove that the optimal damping algorithm (ODA) step $\Gamma_{k+1} = (1 - \alpha_k)\Gamma_k + \alpha_k \tilde{\Gamma}_k$ achieves strict energy descent whenever $\Gamma_k$ is not a self-consistent stationary point.
   - Under a uniform positive spectral gap $\Delta_{\mathrm{gap}} > 0$ and small Lipschitz constant $L < c\,\Delta_{\mathrm{gap}}$, prove uniqueness of the Kohn–Sham fixed point via Banach contraction.
4. **Sharp Two-Site Counterexample to Naive SCF**: Construct an explicit 2-site model with $N = 1$ demonstrating (a) exact convergence under damping and (b) persistent period-2 oscillation of undamped fixed-point iteration when the Hartree repulsion exceeds the hopping gap.

---

## 2. Expected `ModelAssumptions`

The module's `ModelAssumptions` structure (with a same-file public satisfiability witness) must state cleanly:

1. **Finite Orthonormal Basis**: Finite spatial basis `Fin n` ($1 \le N < n$) after Löwdin orthonormalization (reusing [`FormalChem/QuantumChemistry/LowdinOrthogonalization.lean`](../../../FormalChem/QuantumChemistry/LowdinOrthogonalization.lean) where non-orthogonal overlap $S \succ 0$ is reduced to $I$).
2. **Core Hamiltonian**: Real symmetric one-electron core matrix $h = T + \mathrm{diag}(v_{\mathrm{ext}})$ ($h^\top = h$).
3. **Regularity of $E_{\mathrm{Hxc}}$**: Explicit separation between (i) general $C^1$ functionals (first-order stationarity), (ii) convex $L$-smooth functionals (ODA descent and global optimality), and (iii) strongly gapped small-coupling regimes (unique fixed point and contraction).
4. **Unit Conventions**: Atomic units ($\hbar = m_e = e = 4\pi\varepsilon_0 = 1$) stated explicitly in both code comments and the five-point `## ModelAssumptions` docstring.
5. **Scope Honesty**: Finite-basis spin-restricted formulation only—does not claim continuum Sobolev-space ($H^1(\mathbb{R}^3)$) kinetic operators, exact universal exchange–correlation functionals, or open-shell spin-polarized instabilities unless explicitly added in a follow-up module.

---

## 3. Existing Foundational Dependencies

| Existing File | Reusable Definitions / Results |
|---|---|
| [`FormalChem/QuantumChemistry/HohenbergKohnAndHuckel.lean`](../../../FormalChem/QuantumChemistry/HohenbergKohnAndHuckel.lean) | Finite-lattice `hamiltonian`, `density`, `energy`, `levyLieb`, `twoSiteH` |
| [`FormalChem/QuantumChemistry/RoothaanHall.lean`](../../../FormalChem/QuantumChemistry/RoothaanHall.lean) | Symmetric matrix `Model`, `fock_symmetric`, SCF subspace conventions |
| [`FormalChem/QuantumChemistry/LowdinOrthogonalization.lean`](../../../FormalChem/QuantumChemistry/LowdinOrthogonalization.lean) | Symmetric overlap orthogonalization $S^{-1/2}$ |
| [`Chemlib/QuantumChemistry/VariationalPrinciple.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/QuantumChemistry/VariationalPrinciple.lean) | Finite-dimensional Rayleigh–Ritz variational bounds |
| [`Chemlib/QuantumChemistry/BrillouinTheorem.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/QuantumChemistry/BrillouinTheorem.lean) | First-order orbital-rotation stationarity |

---

## 4. Non-Compiled Specification Sketch

> **Note**: This fenced Lean 4 block is a non-compiled specification sketch. A standalone `Suggested.lean` file is only attached under `roadmap/` once explicitly excluded from `lakefile.toml` build targets and repository source scanners.

```lean
-- ROADMAP SPECIFICATION ONLY (not compiled by default lake build)
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Roadmap.QuantumChemistry.KohnShamSelfConsistency

open Matrix
open scoped Matrix

abbrev RealMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Ensemble density matrices: real symmetric `Γ` with `0 ≤ Γ ≤ I` and `Tr(Γ) = N`. -/
def IsEnsembleDensityMatrix {n : ℕ} (N : ℕ) (Γ : RealMat n) : Prop :=
  Γᵀ = Γ ∧ Γ.PosSemidef ∧ (1 - Γ).PosSemidef ∧ Γ.trace = (N : ℝ)

/-- Site/basis diagonal density extracted from a density matrix. -/
def diagDensity {n : ℕ} (Γ : RealMat n) : Fin n → ℝ := fun i => Γ i i

/-- Finite-basis Kohn–Sham model with symmetric core Hamiltonian `core`,
Hartree–exchange–correlation energy `eHxc`, and its gradient `vHxc`. -/
structure KSModel (n : ℕ) where
  core : RealMat n
  core_symm : coreᵀ = core
  eHxc : (Fin n → ℝ) → ℝ
  vHxc : (Fin n → ℝ) → (Fin n → ℝ)
  grad_spec : ∀ ρ, HasGradientAt eHxc (vHxc ρ) ρ

/-- Effective Kohn–Sham Hamiltonian `F(ρ) = core + diag(vHxc ρ)`. -/
def ksHamiltonian {n : ℕ} (M : KSModel n) (ρ : Fin n → ℝ) : RealMat n :=
  M.core + Matrix.diagonal (M.vHxc ρ)

/-- Total Kohn–Sham energy `E_KS(Γ) = Tr(core * Γ) + E_Hxc(diagDensity Γ)`. -/
def ksEnergy {n : ℕ} (M : KSModel n) (Γ : RealMat n) : ℝ :=
  (M.core * Γ).trace + M.eHxc (diagDensity Γ)

/-- Target 1: Every ensemble minimizer commutes with its self-consistent Hamiltonian
`[F(ρ(Γ*)), Γ*] = 0` and minimizes the linearized energy `Tr(F(ρ(Γ*)) * Γ)`. -/
def MinimizerEulerLagrangeTarget {n : ℕ} (M : KSModel n) (N : ℕ) : Prop :=
  ∀ Γstar : RealMat n,
    IsEnsembleDensityMatrix N Γstar →
    (∀ Γ, IsEnsembleDensityMatrix N Γ → ksEnergy M Γstar ≤ ksEnergy M Γ) →
    ksHamiltonian M (diagDensity Γstar) * Γstar =
      Γstar * ksHamiltonian M (diagDensity Γstar) ∧
    ∀ Γ, IsEnsembleDensityMatrix N Γ →
      (ksHamiltonian M (diagDensity Γstar) * Γstar).trace ≤
        (ksHamiltonian M (diagDensity Γstar) * Γ).trace

/-- Strict HOMO–LUMO spectral gap between the `N`-th and `(N + 1)`-th eigenvalues
(0-indexed `ε ⟨N - 1, _⟩ < ε ⟨N, _⟩`) of a symmetric matrix `F`, ordered
nondecreasingly with multiplicity in an orthogonal eigenbasis `Q`. -/
def HasStrictHOMOLUMOGap {n : ℕ} (N : ℕ) (hN : 0 < N) (hNn : N < n) (F : RealMat n) : Prop :=
  ∃ (Q : RealMat n) (ε : Fin n → ℝ),
    Qᵀ * Q = 1 ∧
    F = Q * Matrix.diagonal ε * Qᵀ ∧
    Monotone ε ∧
    ε ⟨N - 1, Nat.lt_trans (Nat.sub_lt hN Nat.zero_lt_one) hNn⟩ < ε ⟨N, hNn⟩

/-- Target 2: Strictly positive HOMO–LUMO gap (`ε_{N-1} < ε_N` in 0-based
nondecreasing spectrum with multiplicity) forces idempotency `Γ* * Γ* = Γ*`
(pure-state single-determinant Aufbau minimizer). -/
def GapImpliesIdempotentTarget {n : ℕ} (M : KSModel n) (N : ℕ) (hN : 0 < N) (hNn : N < n) : Prop :=
  ∀ Γstar : RealMat n,
    IsEnsembleDensityMatrix N Γstar →
    (∀ Γ, IsEnsembleDensityMatrix N Γ →
      (ksHamiltonian M (diagDensity Γstar) * Γstar).trace ≤
        (ksHamiltonian M (diagDensity Γstar) * Γ).trace) →
    HasStrictHOMOLUMOGap N hN hNn (ksHamiltonian M (diagDensity Γstar)) →
    Γstar * Γstar = Γstar

end Roadmap.QuantumChemistry.KohnShamSelfConsistency
```

---

## 5. Acceptance Criteria

1. **Zero `sorry`, `standard_only` axioms**: Compiles cleanly under `scripts/check_repo.py` with full kernel axiom checks.
2. **Realizability and sharp failure witnesses**:
   - Concrete 2-site ($n = 2, N = 1$) satisfiability witness for `KSModel` with convex quadratic Hartree term $E_{\mathrm{Hxc}}(\rho) = \frac{U}{2}(\rho_0^2 + \rho_1^2)$;
   - Explicit counterexample proving that undamped fixed-point SCF oscillates in period 2 when $U$ exceeds the hopping gap threshold while damped ODA decreases `ksEnergy` monotonically.
3. **Reuse and honesty**: Reuses existing matrix/quantum foundations without duplicating `RoothaanHall` or `HohenbergKohnAndHuckel` definitions; clearly distinguishes finite-basis results from continuum KS-DFT literature (Lieb 1983; Cancès & Le Bris 2000; Cancès, Chakir & Maday 2010).
4. **Documentation and review**: Complete five-point `## ModelAssumptions` docstring and pass of all Stage 1 blocking rubrics in [`review/README.md`](../../../review/README.md) (plus dual-blind audit before `Chemlib/` promotion).
