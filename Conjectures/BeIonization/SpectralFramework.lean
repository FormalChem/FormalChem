import Conjectures.BeIonization.NeutralBeTrial
import Conjectures.BeIonization.HomogeneousBe7
import Conjectures.BeIonization.RadialRiccati
import Mathlib.Data.ENat.Basic

namespace BeIonization

/-- Explicit spectral interface for the nonrelativistic spin-1/2 fermionic
    Beryllium (Z = 4) Coulomb Hamiltonian H_{N,4} in Hartree atomic units.
    Fields 1, 2, 4, 5 are standard textbook/published spectral results;
    Field 3 (`quadratic_removal_constant_screen`) is the composite core lemma
    derived in this paper (quadratic-weight removal + Pauli/Ky Fan occupation
    for arbitrary N ≥ 4), whose complete analytic proof is given in the paper text. -/
structure AtomicSpectralModel where
  /-- Ground-state energy infimum E(N, 4) = inf σ(H_{N,4}) (E(0,4) = 0). -/
  E : ℕ → ℝ
  /-- Whether H_{N,4} admits a nonzero L² eigenfunction at some λ ≤ E(N-1, 4). -/
  HasEigenLeThreshold : ℕ → Prop
  /-- Spin-excluded scalar radial negative index NegIndex(h_{0,ℓ} - τ) ∈ ℕ∞ of the
      reduced 1D radial form on H¹₀(0,∞):
        q_{ℓ,τ}[u] = ∫₀^∞ (½|u'|² + (V_τ(r) + ℓ(ℓ+1)/(2r²))|u|²) dr,
      where a(r) = 1/2 + r² and V_τ(r) = -2/(r a(r)) - τ/a(r) - r²/(2 a(r)²).
      Valued in `ENat` (`ℕ∞`) because the tail potential -(τ + 1/2)/r² yields
      infinite negative index (`⊤`) at ℓ = 0 whenever τ > -3/8 (e.g. τ = 0).
      Convention (matching SYT 2026 §12.2): spin is EXCLUDED from `radialNegIndex`,
      so each scalar radial eigenvalue at angular momentum ℓ carries multiplicity
      2*(2*ℓ + 1) in L²(ℝ³; ℂ²) (in particular, at most 2 spin states for ℓ = 0). -/
  radialNegIndex : ℕ → ℝ → ENat

  /-- [Field 1 — Textbook: HVZ monotonicity]
      E(N, 4) ≤ E(N - 1, 4) for all N ≥ 2.
      Source: HVZ theorem (Teschl 2009, Thm 11.2; Nam 2012, arXiv:1009.2367; SYT 2026, Thm 3.1). -/
  hvz_mono : ∀ N : ℕ, 2 ≤ N → E N ≤ E (N - 1)

  /-- [Field 2 — Textbook: Rayleigh–Ritz variational principle for a closed-shell 1s²2s²
      orthogonal radial Slater determinant]
      For α > 0, γ > 0, E(4, 4) ≤ slater1s22s2Energy α γ (exact Hartree closed-shell
      Slater–Condon energy 2 e_{1s} + 2 e_{2s} + J_{1s,1s} + 4 J_{1s,2s} - 2 K_{1s,2s} + J_{2s,2s}).
      Source: Min-max principle (Teschl 2009, Thm 4.10) + Slater–Condon rules. -/
  rayleigh_ritz_1s2_2s2 :
    ∀ (α γ : ℝ), 0 < α → 0 < γ →
      E 4 ≤ BeIonization.NeutralBeTrial.slater1s22s2Energy α γ

  /-- [Field 3 — Composite core lemma derived in this paper: Quadratic-weight removal
      with constant screen & Pauli/Ky Fan occupation for arbitrary N ≥ 4]
      Combines cutoff quadratic-weight removal (β = 1/2, J = ∅, constant screen g;
      adapting SYT 2026 Prop. `prop:quadratic-removal`) with the spin-1/2 Pauli/Ky Fan
      occupation bound (generalizing SYT 2026 Lem. `lem:helium-dianion-occupation` to
      all N ≥ 4). Its complete analytic proof is given in the paper text. -/
  quadratic_removal_constant_screen :
    ∀ (N : ℕ) (U₀ g τ₀ τ₁ τ₂ ε : ℝ),
      4 ≤ N →
      E (N - 1) ≤ U₀ →
      τ₀ < τ₁ → τ₁ < τ₂ → 0 < ε →
      (∀ x : Fin N → EuclideanSpace ℝ (Fin 3),
        (∀ i j, i ≠ j → x i ≠ x j) →
        BeIonization.HomogeneousBe7.weightedRepulsionHalf x -
          4 * BeIonization.HomogeneousBe7.radiusSum x ≥ (N : ℝ) * g) →
      radialNegIndex 0 τ₀ = 0 →
      radialNegIndex 0 τ₁ ≤ (1 : ENat) →
      radialNegIndex 0 τ₂ ≤ (2 : ENat) →
      (∀ ℓ : ℕ, 1 ≤ ℓ → radialNegIndex ℓ τ₂ = 0) →
      (2 * τ₀ + 2 * τ₁ + ((N : ℝ) - 4) * τ₂ + (N : ℝ) * g) - (1 / 2 : ℝ) * U₀ ≥ ε →
      E N = E (N - 1) ∧ ¬ HasEigenLeThreshold N

  /-- [Field 4 — Textbook: Centrifugal monotonicity of radial negative index]
      For every τ ∈ ℝ and 1 ≤ ℓ, since ℓ(ℓ+1)/(2r²) ≥ 1/r²,
      radialNegIndex ℓ τ ≤ radialNegIndex 1 τ (in `ENat`).
      Source: Min-max monotonicity of semibounded quadratic forms (Teschl 2009). -/
  radial_index_mono_ell :
    ∀ (ℓ : ℕ) (τ : ℝ), 1 ≤ ℓ → radialNegIndex ℓ τ ≤ radialNegIndex 1 τ

  /-- [Field 5 — Published/Textbook: 1D Riccati / Sturm–Liouville supersolution index criterion]
      If `cert : RiccatiCert` satisfies `RiccatiCertValid cert`, then
      `radialNegIndex cert.ell (cert.tau : ℝ) ≤ (cert.cuts.length : ENat)`.
      Source: Completing the square / Barta–Sturm comparison on k+1 subintervals
      (SYT 2026, `12-helium-quadratic-certificates.tex:194-208`). -/
  riccati_supersolution :
    ∀ (cert : BeIonization.RadialRiccati.RiccatiCert),
      BeIonization.RadialRiccati.RiccatiCertValid cert →
      radialNegIndex cert.ell (cert.tau : ℝ) ≤ (cert.cuts.length : ENat)

end BeIonization
