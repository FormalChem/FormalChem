# An Improved Ionization Bound for Beryllium: $N_c(4) \le 6$

This directory contains the Lean 4 formalization suite (`Conjecture-Be-IonizationBound`, domain `QuantumChemistry`, status `proved`) for the improved negative-ionization bound of the nonrelativistic, spin-$\tfrac12$ beryllium Coulomb Hamiltonian: for every $N \ge 7$ the ground-state infimum satisfies $E(N,4) = E(N-1,4)$, and $H_{N,4}$ has no nonzero $L^2$ eigenfunction at any energy at or below $E(N-1,4)$. Since $N_c$ counts only strict energy lowering, this implies the bound $N_c(4) \le 6$; the implication is one-way, because $N_c(4) \le 6$ alone would still permit a threshold eigenfunction at some $N \ge 7$. The formal statement is therefore strictly stronger than the bound on $N_c$, and it says that $\mathrm{Be}^{3-}$, $\mathrm{Be}^{4-}, \ldots$ carry neither a bound state nor a threshold state.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **7 Lean 4 modules** with **23 registered public theorems** audited under the `standard_only` axiom profile (`{propext, Classical.choice, Quot.sound}`), compiling with **zero `sorry`**, **zero `admit`**, **zero declared `axiom`**, **zero `native_decide`** and **zero `ofReduceBool`**. Nineteen of the 23 theorems are unconditional; the four headline theorems of `Main.lean` are proved relative to the explicit spectral interface described in [Trust Boundary](#trust-boundary-what-the-kernel-checks-and-what-is-assumed) below.

---

## Statement of the Result

Write $H_{N,Z}$ for the nonrelativistic $N$-electron Coulomb Hamiltonian in Hartree atomic units acting on $\bigwedge^N L^2(\mathbb{R}^3;\mathbb{C}^2)$, with $E(N,Z) = \inf\sigma(H_{N,Z})$ and $E(0,Z)=0$, and let

$$N_c(Z) = \sup\{\,N \ge 1 : E(N,Z) < E(N-1,Z)\,\}.$$

For $Z = 4$ the four headline statements of [`Main.lean`](Main.lean) are:

| Declaration | Statement |
|---|---|
| `BeIonization.be_nonbinding_ge_seven` | $\forall N \ge 7$, $M.E\,N = M.E\,(N-1) \wedge \neg\,M.\texttt{HasEigenLeThreshold}\,N$ |
| `BeIonization.be_nonbinding_seven` | the case $N = 7$ |
| `BeIonization.be_nonbinding_eight` | the case $N = 8$ |
| `BeIonization.be_ionization_bound_le_six` | $M.E\,N < M.E\,(N-1) \Rightarrow N \le 6$ |

Each is quantified over an explicit spectral model $M : \texttt{AtomicSpectralModel}$ (see the trust boundary below).

The proof is a single $N$-uniform implementation of Lieb's removal strategy with the quadratic weight $r^2 + \tfrac12$ and a **constant** screen $g \equiv \tfrac47$. It uses no phase-space box tree and no ordered-radius moments. The four ingredients are:

1. **Exact Slater–Condon trial energy.** An explicit orthogonal $1s^22s^2$ single-determinant trial function with the exact rational energy
   $$-\frac{5340487529285657357740361}{369386059221814466028288} \approx -14.45774\ \text{Ha} \;<\; -\frac{289}{20}\ \text{Ha},$$
   together with the $1s/2s$ orthogonality statement as a Lebesgue integral over $(0,\infty)$ (`NeutralBeTrial.lean`).
2. **$11$-leaf bivariate Bernstein certificate** for a two-body coercivity polynomial, combined with Legendre–Laplace positive-semidefinite kernels and a Cauchy–Schwarz/AM–GM estimate. This yields the constant screen
   $$\frac{1}{2}\sum_{i \ne j} \frac{|x_i|^2 + |x_j|^2 + \tfrac12}{|x_i - x_j|} - 4\sum_i |x_i| \;\ge\; \frac{4N}{7}$$
   for **all** $N \ge 7$ simultaneously and every configuration of **pairwise distinct** $x_1, \ldots, x_N \in \mathbb{R}^3$ (`HomogeneousBe7.lean`, `BeIonization.HomogeneousBe7.constant_screen_ge_seven`).
3. **Four one-dimensional Riccati supersolution certificates**, comprising $160$ depth-zero rational Bernstein intervals, which pin the spin-excluded negative radial indices at three thresholds:
   - `certS0`: $\ell = 0$, $\tau = -102/25$, no cuts, index $0$;
   - `certS1`: $\ell = 0$, $\tau = -81/100$, one cut at $11/21$, index $\le 1$;
   - `certS2`: $\ell = 0$, $\tau = -2/5$, cuts at $1/2$ and $40/9$, index $\le 2$;
   - `certP0`: $\ell = 1$, $\tau = -2/5$, no cuts, index $0$.

   The validity of each certificate is a kernel-checked theorem (`RiccatiData.lean`), and the checker soundness lemma is `BeIonization.RadialRiccati.riccatiCertValid_of_check`.
4. **Fermionic Pauli/Ky Fan occupation count.** The resulting occupation margin is at least $+49/200\ \text{Ha} = +0.245\ \text{Ha}$ for all $N \ge 7$, with equality at $N = 7$, and it increases linearly with $N$ through the positive slope $\tau_2 + g = 6/35$.

---

## Trust Boundary: What the Kernel Checks and What Is Assumed

This section states the boundary exactly; the result is not a proof of the spectral theory of $H_{N,4}$ from zero assumptions.

**No Lean `axiom` is declared** anywhere in these seven modules. Instead, five statements of infinite-dimensional functional analysis are bundled into a Lean `structure` and passed to every headline theorem as an explicit hypothesis $M : \texttt{AtomicSpectralModel}$ ([`SpectralFramework.lean`](SpectralFramework.lean)). The Lean development does **not** construct $H_{N,4}$ as a self-adjoint operator on $\bigwedge^N L^2(\mathbb{R}^3;\mathbb{C}^2)$, and does not formalize the HVZ theorem, the min–max principle, or Sturm comparison theory for unbounded operators; `Mathlib` v4.36.0 does not provide that layer. The five fields are:

| Field | Content | Provenance |
|---|---|---|
| `hvz_mono` | $E(N,4) \le E(N-1,4)$ for $N \ge 2$ | HVZ theorem (Teschl 2009, Thm. 11.2; Nam 2012) — **standard, cited** |
| `rayleigh_ritz_1s2_2s2` | $E(4,4) \le \texttt{slater1s22s2Energy}\ \alpha\ \gamma$ for $\alpha, \gamma > 0$ | Min–max principle (Teschl 2009, Thm. 4.10) plus Slater–Condon rules — **standard, cited** |
| `quadratic_removal_constant_screen` | $\beta = \tfrac12$, no moments, constant screen; concludes $E(N,4) = E(N-1,4)$ and absence of threshold eigenfunctions | — **proved in the companion manuscript, not machine-checked** |
| `radial_index_mono_ell` | negative index of $q_{\ell,\tau}$ is $\le$ that of $q_{1,\tau}$ for $\ell \ge 1$ | Min–max monotonicity of semibounded quadratic forms (Teschl 2009) — **standard, cited** |
| `riccati_supersolution` | $\texttt{RiccatiCertValid}\ c \Rightarrow \texttt{radialNegIndex}\ c.\ell\ c.\tau \le \#(c.\text{cuts})$ | Barta–Sturm supersolution index criterion — **proved in the companion manuscript** |

Field 3 is the composite core lemma of this work: quadratic-weight removal with a constant screen ($\beta = \tfrac12$, $J = \emptyset$) adapted from Shelley–Yang–Tartakovsky (2026, Prop. `prop:quadratic-removal`), together with the spin-$\tfrac12$ Pauli/Ky Fan occupation bound generalized to all $N \ge 4$. Its complete analytic proof is given in the manuscript text ($\S$"The criterion"), rather than delegated to a citation; that analytic proof is **not** formalized in Lean. Field 5 is proved as a lemma in the manuscript (completing the square on $k+1$ subintervals) and is likewise not formalized.

Consequently:

- **Unconditional kernel content.** The following are theorems of Lean 4 with no hypotheses beyond the stated data: exact rational $1$D and $2$D Bernstein positivity criteria and their soundness (`Bernstein.lean`); exact rational $1s/2s$ orthogonality and the Slater–Condon energy with its bound $\le -289/20$ (`NeutralBeTrial.lean`); the Legendre–Laplace kernel decomposition, the Cauchy–Schwarz pair bound, and the constant-screen inequality for every admissible configuration of $N \ge 7$ three-dimensional particles (`HomogeneousBe7.lean`); the checker soundness `riccatiCertValid_of_check` and the four certificate validity proofs (`RadialRiccati.lean`, `RiccatiData.lean`). These are $19$ of the $23$ registered declarations.
- **Conditional kernel content.** The four headline theorems of `Main.lean` are kernel-verified **relative to** a model $M : \texttt{AtomicSpectralModel}$ satisfying the five fields above. The assembly — from the interface, the certified Riccati data and the certified screen to $N_c(4) \le 6$ — is fully machine-checked; the analytic content of fields 3 and 5 is not.
- **Scope of the claim.** The bound is $N_c(4) \le 6$. The cases $N = 6$ ($\mathrm{Be}^{2-}$) and $N = 5$ are left open and are **not** claimed; the manuscript reports a quantitative diagnosis of the obstruction at $N = 6$ but no formal statement about it. No lower bound $N_c(4) \ge 6$ is asserted.

---

## Registered Declarations

The 23 public theorems registered in [`formalization.yaml`](../../formalization.yaml), by defining module:

| Module | Registered declarations | Count |
|---|---|---:|
| `Conjectures.BeIonization.Bernstein` | `BeIonization.Bernstein.checkBernstein1D_sound`, `BeIonization.Bernstein.shiftPoly_eval`, `BeIonization.Bernstein.shiftPoly_nonneg`, `BeIonization.Bernstein.checkBernstein2D_sound`, `BeIonization.Bernstein.boxes_sound`, `BeIonization.Bernstein.checkSubdivided_sound` | 6 |
| `Conjectures.BeIonization.NeutralBeTrial` | `BeIonization.NeutralBeTrial.orthogonality_moments`, `BeIonization.NeutralBeTrial.orthogonality_1s_2s`, `BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq`, `BeIonization.NeutralBeTrial.neutral_be_upper_bound` | 4 |
| `Conjectures.BeIonization.HomogeneousBe7` | `BeIonization.HomogeneousBe7.minorant_square_nonneg`, `BeIonization.HomogeneousBe7.laplace_legendre_pair_bound`, `BeIonization.HomogeneousBe7.cauchy_pair_bound`, `BeIonization.HomogeneousBe7.constant_screen_ge_seven` | 4 |
| `Conjectures.BeIonization.RadialRiccati` | `BeIonization.RadialRiccati.riccatiCertValid_of_check` | 1 |
| `Conjectures.BeIonization.RiccatiData` | `BeIonization.RiccatiData.certS0_valid`, `BeIonization.RiccatiData.certS1_valid`, `BeIonization.RiccatiData.certS2_valid`, `BeIonization.RiccatiData.certP0_valid` | 4 |
| `Conjectures.BeIonization.Main` | `BeIonization.be_nonbinding_ge_seven`, `BeIonization.be_nonbinding_seven`, `BeIonization.be_nonbinding_eight`, `BeIonization.be_ionization_bound_le_six` | 4 |
| `Conjectures.BeIonization.SpectralFramework` | — (the record `AtomicSpectralModel` only; no theorem) | 0 |
| **Total** | | **23** |

Each of the 23 passes `scripts/verify_axioms.sh --profile standard_only`, which additionally verifies declaration ownership: every name is defined in the module it is registered under.

---

## Directory Layout

| Path | Contents |
|---|---|
| [`Bernstein.lean`](Bernstein.lean) | Integer-scaled $1$D and $2$D Bernstein positivity checks, De Casteljau subdivision, Taylor shift, and their soundness proofs |
| [`NeutralBeTrial.lean`](NeutralBeTrial.lean) | $1s/2s$ orthogonality as a Lebesgue integral, exact Slater–Condon energy for $(\alpha,\gamma) = (4,1)$, bound $\le -289/20$ |
| [`HomogeneousBe7.lean`](HomogeneousBe7.lean) | $11$-leaf bivariate certificate, Legendre–Laplace kernels, Cauchy estimate, constant screen for all $N \ge 7$ |
| [`RadialRiccati.lean`](RadialRiccati.lean) | `RiccatiCert`, reduced segment and tail polynomials, `checkRiccatiCert` and its soundness |
| [`SpectralFramework.lean`](SpectralFramework.lean) | The five-field record `AtomicSpectralModel`; declares no axiom |
| [`RiccatiData.lean`](RiccatiData.lean) | The four certificates as data and their kernel-checked validity proofs |
| [`Main.lean`](Main.lean) | Assembly of the four headline theorems |
| [`cert/`](cert/) | Machine-readable certificates: `homogeneous_leaves.json` (subdivision tree) and `riccati_certs.json` (rational knot tables) |
| [`paper/`](paper/) | Companion manuscript [`main.tex`](paper/main.tex) ($38$ pages), bibliography [`refs.bib`](paper/refs.bib), build script |

---

## Companion Manuscript

[`paper/main.tex`](paper/main.tex) is the $38$-page manuscript prepared for ChemRxiv. It gives the analytic proofs of the two non-standard interface fields (quadratic-weight removal with constant screen and Pauli/Ky Fan occupation; Barta–Sturm Riccati supersolution), the derivation of the four rational certificates, the $11$-leaf screen certificate, the diagnosis of the obstruction at $N = 6$, and the complete statement-level crosswalk between the paper's theorem numbering and the Lean declarations in this directory.

---

## Reproduction

From the repository root, with `elan` selecting `leanprover/lean4:v4.36.0` and the precompiled `Mathlib v4.36.0` oleans available:

```bash
# Build the seven modules in dependency order
lake build Conjectures.BeIonization.Main

# Audit the four headline theorems under the standard axiom profile
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.BeIonization.Main \
  BeIonization.be_nonbinding_ge_seven BeIonization.be_nonbinding_seven \
  BeIonization.be_nonbinding_eight BeIonization.be_ionization_bound_le_six

# Audit the remaining 19 declarations, for example
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.BeIonization.Bernstein \
  BeIonization.Bernstein.checkBernstein1D_sound BeIonization.Bernstein.shiftPoly_eval \
  BeIonization.Bernstein.shiftPoly_nonneg BeIonization.Bernstein.checkBernstein2D_sound \
  BeIonization.Bernstein.boxes_sound BeIonization.Bernstein.checkSubdivided_sound

# Full repository synchronization and axiom audit
python3 -B scripts/check_repo.py

# Rebuild the manuscript
bash Conjectures/BeIonization/paper/build.sh
```

The absence of forbidden commands can be confirmed directly:

```bash
rg -nw 'sorry|admit|axiom|native_decide|ofReduceBool' Conjectures/BeIonization -g '*.lean'
```

which returns no match (exit status `1`).

---

## Relation to Prior Bounds at $Z = 4$

| Bound | Value at $Z = 4$ | Method |
|---|---|---|
| Lieb (1984) $N_c(Z) < 2Z + 1$ | $N_c(4) \le 8$ | Linear weight $\lvert x_i\rvert$, triangle inequality, no moments |
| Nam (2012) $N_c(Z) < 1.22\,Z + 3Z^{1/3}$ | $\approx 9.64$ (weaker than Lieb at $Z=4$) | Quadratic weight, Lieb–Thirring |
| Benguria–González-Brantes (2025) | bosonic systems only | Coulomb uncertainty, Nam's scheme |
| **This work** | $N_c(4) \le 6$ | Quadratic weight $r^2 + \tfrac12$, constant screen $g = 4/7$, exact rational certificates |

Lieb's $2Z + 1$ bound remained the best available for $Z = 4$ for four decades: the later $Z$-asymptotic improvements are weaker than $2Z+1$ at $Z = 4$, or silent there. The bound $N_c(4) \le 6$ cuts two electrons from Lieb's bound.

---

## References

- E. H. Lieb, *Bound on the maximum negative ionization of atoms and molecules*, Phys. Rev. A **29** (1984), 3018–3028 ([doi:10.1103/PhysRevA.29.3018](https://doi.org/10.1103/PhysRevA.29.3018)).
- P. T. Nam, *New bounds on the maximum ionization of atoms*, Commun. Math. Phys. **312** (2012), 427–445 ([doi:10.1007/s00220-012-1479-y](https://doi.org/10.1007/s00220-012-1479-y)).
- P. T. Nam, *The ionization problem*, EMS Newsl. **118** (2020), 22–27.
- I. M. Sigal, *Geometric methods in the quantum many-body problem. Nonexistence of very negative ions*, Commun. Math. Phys. **85** (1982), 309–324; and *How many electrons can a nucleus bind?*, Ann. Phys. **157** (1984), 307–320.
- M. B. Ruskai, *Absence of discrete spectrum in highly negative ions. II. Extension to fermions*, Commun. Math. Phys. **85** (1982), 325–327.
- E. H. Lieb, I. M. Sigal, B. Simon, W. Thirring, *Approximate neutrality of large-Z ions*, Commun. Math. Phys. **116** (1988), 635–644.
- R. D. Benguria, J. M. González-Brantes, *Bound on the excess charge for bosonic systems interacting through Coulomb potentials*, arXiv:2511.07582 (2025).
- D. Hundertmark, N. Pattakos, M. R. Schulz, *On the excess charge problem of atoms*, arXiv:2504.18487 (2025).
- A. Shelley, C. Yang, D. M. Tartakovsky, *Sharp ionization bounds for helium and lithium* (2026); A. Shelley, D. M. Tartakovsky, *A bound helium dianion does not exist* (2026).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, Graduate Studies in Mathematics **99**, AMS, 2009.

## Attribution

Work on this module is credited to: Gemini, Claude, GPT, Keqin Hu (`Oasis Era`, `hkq@lvzhou.tech`).
Human academic responsibility: `Keqin Hu`.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
