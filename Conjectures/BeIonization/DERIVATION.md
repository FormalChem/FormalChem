# A Machine-Verified Derivation of the Beryllium Ionization Bound $N_c(4) \le 6$

**A GitHub-rendered companion to the Lean 4 formalization suite [`Conjectures/BeIonization/`](.) and the manuscript [`paper/main.tex`](paper/main.tex).**

This document reconstructs, step by step, the complete mathematical argument behind the formal statement

$$\forall N \ge 7:\quad E(N,4) = E(N-1,4) \ \wedge\ H_{N,4}\ \text{has no } L^2\text{ eigenfunction at energy } \lambda \le E(N-1,4),$$

which implies the improved negative-ionization bound $N_c(4) \le 6$ for the nonrelativistic, spin-$\tfrac12$ beryllium Coulomb Hamiltonian. Every analytic step is anchored to the unique fully qualified Lean name (FQN) that certifies it and to the source module in which that name is defined. Nothing below invents a theorem name or a numerical value: all declarations referenced here are among the 23 registered in [`formalization.yaml`](../../formalization.yaml) under the entry `Conjecture-Be-IonizationBound`, and all constants are taken verbatim from the sources.

---

## Executive Summary

Let $H_{N,Z}$ be the $N$-electron Coulomb Hamiltonian in Hartree atomic units on the fermionic space $\bigwedge^N L^2(\mathbb{R}^3;\mathbb{C}^2)$, with ground-state infimum $E(N,Z) = \inf \sigma(H_{N,Z})$, $E(0,Z) = 0$, and maximal bound electron number

$$N_c(Z) = \sup\{\, N \ge 1 : E(N,Z) < E(N-1,Z) \,\}.$$

For beryllium ($Z = 4$) the formalization proves that binding stops strictly before $N = 7$: for every $N \ge 7$ the ground-state energy stops descending ($E(N,4) = E(N-1,4)$) and no threshold or sub-threshold eigenfunction exists. This gives $N_c(4) \le 6$, cutting two electrons from the classical Lieb bound $N_c(Z) < 2Z+1$ (which reads $N_c(4) \le 8$).

The proof is a single $N$-uniform instance of Lieb's removal strategy carried with the **quadratic weight** $a(r) = r^2 + \tfrac12$ and a **constant screen** $g \equiv \tfrac47$ — no phase-space box tree and no ordered-radius moments. Four finite-dimensional, exact-rational certificates discharge the four hypotheses of a composite spectral criterion:

1. an exact Slater–Condon trial-energy arithmetic bound for neutral Be, `BeIonization.NeutralBeTrial.neutral_be_upper_bound` (`slater1s22s2Energy 4 1 ≤ -289/20`, [`NeutralBeTrial.lean`](NeutralBeTrial.lean#L74)), which transfers to the physical four-electron ground-state energy $E(4,4)$ (`M.E 4`) via the explicit model interface field `BeIonization.AtomicSpectralModel.rayleigh_ritz_1s2_2s2` ([`SpectralFramework.lean`](SpectralFramework.lean#L40)) and then to $E(N-1,4)$ for $N \ge 5$ via `BeIonization.AtomicSpectralModel.hvz_mono` ([`SpectralFramework.lean`](SpectralFramework.lean#L33));
2. an $11$-leaf bivariate Bernstein certificate (`BeIonization.HomogeneousBe7.constant_screen_ge_seven`) yielding the constant screen $\ge \tfrac{4N}{7}$ for all $N \ge 7$;
3. four one-dimensional Riccati supersolution certificates ($160$ rational Bernstein intervals: `BeIonization.RiccatiData.certS0_valid`, `BeIonization.RiccatiData.certS1_valid`, `BeIonization.RiccatiData.certS2_valid`, `BeIonization.RiccatiData.certP0_valid`), which yield the radial negative-index bounds at three thresholds via the explicit interface fields `BeIonization.AtomicSpectralModel.riccati_supersolution` ([`SpectralFramework.lean`](SpectralFramework.lean#L78)) and `BeIonization.AtomicSpectralModel.radial_index_mono_ell` ([`SpectralFramework.lean`](SpectralFramework.lean#L70));
4. a spin-$\tfrac12$ Pauli/Ky Fan occupation count that assembles the one-body data into an energy margin of $+\tfrac{49}{200} = +0.245$ Ha at $N = 7$, rising with slope $\tfrac{6}{35}$ in $N$.

In items 1–3, the exact-rational certificates themselves — namely the trial-energy arithmetic bound `slater1s22s2Energy 4 1 ≤ -289/20` (`BeIonization.NeutralBeTrial.neutral_be_upper_bound`), the constant screen `BeIonization.HomogeneousBe7.constant_screen_ge_seven`, and the four `RiccatiCertValid` certificates — are unconditional theorems of the Lean kernel. Passing the trial-energy bound to $E(4,4)$ (`M.E 4`), converting the Riccati certificates into radial negative-index bounds, and assembling all four hypotheses into $N_c(4) \le 6$ are kernel-verified **relative to** the explicit five-field spectral interface `BeIonization.AtomicSpectralModel` ([`SpectralFramework.lean`](SpectralFramework.lean)); the two non-textbook fields of that interface are proved analytically in [`paper/main.tex`](paper/main.tex) and are not themselves formalized. Section 2 states this trust boundary precisely.

---

## 1. Atomic Ionization Problem Statement

### 1.1 The Hamiltonian and its energies

In Hartree atomic units the nonrelativistic $N$-electron atom with nuclear charge $Z$ has Hamiltonian

$$H_{N,Z} = -\frac12 \sum_{i=1}^N \Delta_{x_i} - Z \sum_{i=1}^N \frac{1}{|x_i|} + \sum_{1 \le i < j \le N} \frac{1}{|x_i - x_j|},$$

the Friedrichs extension of the quadratic form $\mathfrak{q}_N$ on $\bigwedge^N H^1(\mathbb{R}^3;\mathbb{C}^2)$ (antisymmetric, spin-$\tfrac12$ fermions). We write $r_i = |x_i|$, $d_{ij} = |x_i - x_j|$, $R = \sum_i r_i$, and abbreviate $E(N) := E(N,4)$ with $E(0) = 0$. The hydrogenic ground state is $-Z^2/2$; the kinetic coefficient is $\tfrac12$. See [`paper/main.tex`](paper/main.tex) §2 for the equivalence with the unit-Laplacian and Rydberg normalizations: $N_c$ and all eigenfunction statements are normalization-invariant because they depend only on comparisons of energies and the signs of spectral gaps.

### 1.2 The negative ionization number

$N_c(Z)$ counts only **strict** energy lowering. The formal result is strictly stronger than $N_c(4) \le 6$: it asserts, for every $N \ge 7$, both the energy equality $E(N) = E(N-1)$ **and** the absence of any nonzero $L^2$ eigenfunction at energy $\le E(N-1)$. Thus $\mathrm{Be}^{3-}, \mathrm{Be}^{4-}, \dots$ carry neither a bound state nor a threshold state. The implication $N_c(4) \le 6$ is one-way: $N_c(4) \le 6$ alone would still permit a threshold eigenfunction at some $N \ge 7$.

The scalar negative index used throughout is, for a closed, densely defined, bounded-below form $q$ with self-adjoint operator $A$,

$$\mathrm{NegIndex}(q) = \mathrm{NegIndex}(A) := \dim \operatorname{Ran} \mathbf{1}_{(-\infty,0)}(A) \in \mathbb{N} \cup \{\infty\},$$

valued in $\mathbb{N}_\infty = \mathbb{N} \cup \{\infty\}$ because the radial tail potential forces an infinite index above a critical coupling (see §4.4). In Lean this is the field `radialNegIndex : ℕ → ℝ → ENat` of `AtomicSpectralModel`.

### 1.3 The four headline statements

The headline theorems live in [`Main.lean`](Main.lean), each quantified over an explicit spectral model `M : AtomicSpectralModel`:

| Lean FQN | Statement |
|---|---|
| `BeIonization.be_nonbinding_ge_seven` | $\forall N \ge 7,\ M.E\,N = M.E\,(N-1) \wedge \neg\, M.\mathtt{HasEigenLeThreshold}\,N$ |
| `BeIonization.be_nonbinding_seven` | the case $N = 7$ |
| `BeIonization.be_nonbinding_eight` | the case $N = 8$ |
| `BeIonization.be_ionization_bound_le_six` | $\forall N,\ M.E\,N < M.E\,(N-1) \Rightarrow N \le 6$ |

The last is the bound $N_c(4) \le 6$ in contrapositive form: binding ($E(N) < E(N-1)$) can occur only for $N \le 6$ (see [`Main.lean`](Main.lean) lines 55–59).

---

## 2. Explicit Model Assumptions and Spectral Framework Hypotheses

The Lean development does **not** construct $H_{N,4}$ as a self-adjoint operator on $\bigwedge^N L^2(\mathbb{R}^3;\mathbb{C}^2)$, and does not formalize the HVZ theorem, the min–max principle, or Sturm comparison for unbounded operators; Mathlib v4.36.0 does not supply that layer. Instead, five statements of infinite-dimensional functional analysis are bundled into a Lean `structure` and passed to every headline theorem as an explicit hypothesis `M : AtomicSpectralModel` ([`SpectralFramework.lean`](SpectralFramework.lean)). **No Lean `axiom` is declared anywhere in the suite.**

The record carries three data fields — `E : ℕ → ℝ` (the energies $E(N,4)$), `HasEigenLeThreshold : ℕ → Prop` (existence of an $L^2$ eigenfunction at $\lambda \le E(N-1,4)$), and `radialNegIndex : ℕ → ℝ → ENat` (the spin-excluded scalar radial negative index of the reduced 1D form, see §4.4) — and five hypothesis fields:

| Field (Lean) | Content | Provenance |
|---|---|---|
| `hvz_mono` | $E(N,4) \le E(N-1,4)$ for $N \ge 2$ | HVZ theorem — textbook (Teschl 2009, Thm. 11.2; Nam 2012) |
| `rayleigh_ritz_1s2_2s2` | $E(4,4) \le \mathtt{slater1s22s2Energy}\ \alpha\ \gamma$ for $\alpha,\gamma>0$ | Min–max + Slater–Condon — textbook |
| `quadratic_removal_constant_screen` | the composite removal + Pauli/Ky Fan criterion | **proved analytically in the manuscript, not machine-checked** |
| `radial_index_mono_ell` | $\mathrm{NegIndex}(q_{\ell,\tau}) \le \mathrm{NegIndex}(q_{1,\tau})$ for $\ell \ge 1$ | centrifugal min–max monotonicity — textbook |
| `riccati_supersolution` | $\mathtt{RiccatiCertValid}\ c \Rightarrow \mathrm{NegIndex}(q_{c.\ell, c.\tau}) \le \#c.\mathrm{cuts}$ | Barta–Sturm supersolution criterion — **proved in the manuscript** |

The exact Lean signatures appear in [`SpectralFramework.lean`](SpectralFramework.lean) lines 30–81.

**Field 3** (`quadratic_removal_constant_screen`, lines 50–64) is the composite core lemma of this work: cutoff quadratic-weight removal ($\beta = \tfrac12$, no moments, constant screen) adapted from Shelley–Yang–Tartakovsky (2026), fused with the spin-$\tfrac12$ Pauli/Ky Fan occupation bound generalized to all $N \ge 4$. Its full analytic proof is [`paper/main.tex`](paper/main.tex) §3 (Theorem `thm:criterion`); it is **not** formalized. **Field 5** (`riccati_supersolution`) is the index criterion of [`paper/main.tex`](paper/main.tex) §5 (`lem:multicut`), proved by completing the square on $k+1$ subintervals; likewise not formalized. The *hypothesis* $\mathtt{RiccatiCertValid}$ that Field 5 consumes **is** fully kernel-checked (§4.5).

**Scope of what is and is not claimed.** The unconditional kernel content (19 of the 23 declarations) comprises the exact-rational Bernstein criteria, the trial energy and orthogonality, the constant screen for all $N \ge 7$, the Riccati checker soundness and the four certificate validities. The four headline theorems of [`Main.lean`](Main.lean) are kernel-verified relative to `M`; the analytic content of Fields 3 and 5 is carried in the manuscript. The bound claimed is exactly $N_c(4) \le 6$: the cases $N = 5,6$ are left open and no lower bound $N_c(4) \ge 6$ is asserted.

---

## 3. Proof Architecture and Dependency Map

The seven modules form a strict dependency chain: a self-contained exact-arithmetic engine (`Bernstein`) supports the three independent certificate pillars (`NeutralBeTrial`, `HomogeneousBe7`, `RadialRiccati`/`RiccatiData`), which feed the spectral interface (`SpectralFramework`) and are assembled in `Main`.

```mermaid
flowchart TD
  B["Bernstein.lean: exact 1D/2D Bernstein positivity; De Casteljau subdivision, Taylor shift"]
  NT["NeutralBeTrial.lean: P1 Slater-Condon trial energy, slater1s22s2Energy 4 1 <= -289/20"]
  H7["HomogeneousBe7.lean: P2 11-leaf screen, >= 4N/7 for all N >= 7"]
  RR["RadialRiccati.lean: RiccatiCert, checker + soundness"]
  RD["RiccatiData.lean: P3 certS0, certS1, certS2, certP0 valid"]
  SF["SpectralFramework.lean: AtomicSpectralModel (5-field interface)"]
  M["Main.lean: be_nonbinding_ge_seven, be_ionization_bound_le_six"]

  B --> H7
  B --> RR
  RR --> RD
  NT --> SF
  H7 --> SF
  RR --> SF
  SF --> M
  RD --> M
```

The logical flow of the argument (independent of file structure) is:

```mermaid
flowchart TD
  TRIAL["Pillar P1: trial energy <= -289/20 Ha (to E(4,4) via Field 2; Hypothesis a)"]
  SCREEN["Pillar P2: constant screen sum >= 4N/7 (Hypothesis b)"]
  RIC["Pillar P3: four Riccati certificates, radial indices 0, <=1, <=2, 0 (via Field 5; Hypothesis c)"]
  CENT["Centrifugal monotonicity: index at l>=1 vanishes at tau_2 (Field 4)"]
  OCC["Pauli / Ky Fan occupation: margin = 49/200 at N=7 (Hypothesis d)"]
  CRIT["Composite removal + occupation criterion (Field 3 of the interface)"]
  MAIN["E(N) = E(N-1) and no threshold eigenfunction, all N >= 7"]
  NC["N_c(4) <= 6"]

  TRIAL --> CRIT
  SCREEN --> CRIT
  RIC --> CENT
  RIC --> OCC
  CENT --> OCC
  OCC --> CRIT
  CRIT --> MAIN
  MAIN --> NC
```

---

## 4. Step-by-Step Mathematical Derivation

Throughout, the fixed parameters assembled in [`Main.lean`](Main.lean) (lines 40–41) are

$$U_0 = -\frac{289}{20}, \quad g = \frac47, \quad \tau_0 = -\frac{102}{25}, \quad \tau_1 = -\frac{81}{100}, \quad \tau_2 = -\frac25, \quad \varepsilon = \frac{49}{200}.$$

### 4.0 The exact-arithmetic Bernstein engine

All positivity certificates reduce to one decidable fact: a polynomial with rational coefficients is nonnegative on a box because, after an affine change of variables onto $[0,\infty)$ (or onto the simplex in the 2D case) and clearing of positive integer denominators, every coefficient in a Bernstein-type basis is a nonnegative integer. This is implemented in [`Bernstein.lean`](Bernstein.lean) via homogeneous Horner evaluation (`horner`, `evalPolyReal`, `evalPoly2D`), an integer substitution map (`transform`) whose correctness is `transform_spec`, and denominator clearing (`clearDen`).

The soundness theorems registered for this module, each a theorem of the Lean kernel with no spectral hypotheses:

- `BeIonization.Bernstein.checkBernstein1D_sound` — if `checkBernstein1D p lo hi = true` then $p(x) \ge 0$ for all $x \in [\mathit{lo}, \mathit{hi}]$. Proof by pushing the check through `transform_spec` and `clearDen` ([`Bernstein.lean`](Bernstein.lean) lines 170–176).
- `BeIonization.Bernstein.checkBernstein2D_sound` — the bivariate analogue on a rectangle $[v_0,v_1]\times[w_0,w_1]$, using a per-row reduction (`clearGrid`) ([`Bernstein.lean`](Bernstein.lean) lines 239–250).
- `BeIonization.Bernstein.boxes_sound` — a cover of $[0,1]^2$ by rectangles, each passing `checkBernstein2D`, certifies nonnegativity on the whole square ([`Bernstein.lean`](Bernstein.lean) lines 254–260). This is the tiling backbone of Pillar P2.
- `BeIonization.Bernstein.shiftPoly_eval` and `BeIonization.Bernstein.shiftPoly_nonneg` — the Taylor-shift $p \mapsto p(\mathit{lo} + \cdot)$ satisfies `evalPolyReal (shiftPoly p lo) x = evalPolyReal p (lo + x)`, and if every shifted coefficient is nonnegative then $p(x) \ge 0$ for $x \ge \mathit{lo}$ ([`Bernstein.lean`](Bernstein.lean) lines 189–205). This certifies the Riccati *tail* on $[R_{\mathrm{end}}, \infty)$.
- `BeIonization.Bernstein.checkSubdivided_sound` — De Casteljau midpoint subdivision in homogeneous integer coordinates (`subdivide`), recursing to a given depth, certifies $p(t) \ge 0$ for $t \ge 0$ ([`Bernstein.lean`](Bernstein.lean) lines 276–299).

These six are exactly the registered declarations of module `Conjectures.BeIonization.Bernstein`.

### 4.1 The composite removal-and-occupation criterion (interface Field 3)

This is the spine of the argument: it converts the four certificate facts (a)–(d) into the two spectral conclusions. In Lean it is the hypothesis field `quadratic_removal_constant_screen` of `AtomicSpectralModel` ([`SpectralFramework.lean`](SpectralFramework.lean) lines 50–64); its analytic proof is [`paper/main.tex`](paper/main.tex) §3. The criterion states: for $N \ge 4$ and reals $U_0, g, \tau_0, \tau_1, \tau_2, \varepsilon$ with $\tau_0 < \tau_1 < \tau_2$, $\varepsilon > 0$, if

- **(a)** $E(N-1) \le U_0$;
- **(b)** $\displaystyle \sum_{i<j} \frac{r_i^2 + r_j^2 + \tfrac12}{d_{ij}} - 4R \ge Ng$ for all configurations with pairwise distinct coordinates;
- **(c)** $\mathrm{NegIndex}(q_{0,\tau_0}) = 0$, $\ \mathrm{NegIndex}(q_{0,\tau_1}) \le 1$, $\ \mathrm{NegIndex}(q_{0,\tau_2}) \le 2$, and $\mathrm{NegIndex}(q_{\ell,\tau_2}) = 0$ for all $\ell \ge 1$;
- **(d)** $\displaystyle 2\tau_0 + 2\tau_1 + (N-4)\tau_2 + Ng - \tfrac12 U_0 \ge \varepsilon$;

then $E(N) = E(N-1)$ and $H_{N,4}$ has no $L^2$ eigenfunction at energy $\le E(N-1)$.

The analytic proof has three parts. Put the quadratic weight $a(r) = r^2 + \beta$ with $\beta = \tfrac12$ and the weighted energy functional

$$M_{\beta,U}[u] = \frac12\sum_i \int a(r_i)\,|\nabla_i u|^2 + \int\Bigl[\sum_{i<j}\frac{r_i^2+r_j^2+\beta}{d_{ij}} - 4\sum_i\Bigl(r_i+\frac{\beta}{r_i}\Bigr) - \frac{3N}{2} - \beta U\Bigr]|u|^2.$$

**Part A (removal identity).** For an eigenfunction $H_{N,4}\Psi = E\Psi$ with $E \le E(N-1) \le U$, testing the eigenvalue equation against the cutoff weighted vectors $r_i^2\chi_R^2\Psi$ and $\chi_R^2\Psi$ (with the antisymmetry-restoring projection argument of [`paper/main.tex`](paper/main.tex) §3.2) and summing over $i$ with $\Delta_i(r_i^2)=6$ gives $\limsup_{R\to\infty} M_{\beta,U}[u_R] \le 0$, where $u_R = \chi_R\Psi$. The divergent-looking weight is never evaluated in the limit — only the cutoff error $\propto \int_{A_R}|\Psi|^2 \to 0$ is estimated.

**Part B (one-body decomposition).** With $\beta = \tfrac12$ the kinetic terms of $M_{\beta,U}$ and of the one-body form
$\langle v, h_0 v\rangle = \tfrac12\int a(|x|)|\nabla v|^2 - \int(2/|x| + \tfrac32)|v|^2$
cancel exactly, leaving the residual integrand $\sum_{i<j}(r_i^2+r_j^2+\tfrac12)/d_{ij} - 4R$. Hypothesis (b) bounds this by $Ng$, so $M_{\beta,U_0}[u] \ge \sum_i\langle u, (h_0+g)_i u\rangle - \tfrac12 U_0\|u\|^2$.

**Part C (Pauli/Ky Fan occupation).** With the three index bounds (c) and the spectral projections $\Pi_1 = \mathbf{1}_{(-\infty,\tau_1)}(h_0)$, $\Pi_{12} = \mathbf{1}_{(-\infty,\tau_2)}(h_0)$ of ranks $\le 1, \le 2$, the operator bound $h_0 \ge \tau_2 I - (\tau_2-\tau_1)\Pi_{12} - (\tau_1-\tau_0)\Pi_1$ holds. Tensoring with the spin space $\mathbb{C}^2$ doubles the ranks to $\le 2, \le 4$. Pairing against the one-particle density matrix $\gamma_u$ (with $0 \le \gamma_u \le \|u\|^2 I$ by Pauli exclusion and $\operatorname{Tr}\gamma_u = N\|u\|^2$) and using the Ky Fan bound $\operatorname{Tr}(P\gamma_u) \le \operatorname{rank}(P)\|u\|^2$ yields

$$\sum_{i=1}^N \langle u, (h_0+g)_i u\rangle \ge \bigl(2\tau_0 + 2\tau_1 + (N-4)\tau_2 + Ng\bigr)\|u\|^2.$$

Combining with Part B and hypothesis (d), $M_{\beta,U_0}[u_R] \ge \varepsilon\|u_R\|^2$ with $\|u_R\| \to 1$ — contradicting Part A. Hence no eigenfunction exists at or below the threshold; since $\sigma_{\mathrm{ess}}(H_{N,4}) = [E(N-1),\infty)$ by HVZ and $E(N) \le E(N-1)$ (Field 1), $E(N) = E(N-1)$.

### 4.2 Pillar P1 — the neutral beryllium trial function (Hypothesis a)

Hypothesis (a) for all $N \ge 5$ needs an upper bound $E(4,4) \le U_0 = -\tfrac{289}{20} = -14.45$ Ha. A single closed-shell $1s^2 2s^2$ determinant suffices. With $\alpha = 4$, $\gamma = 1$, take the radial orbitals

$$\phi_{1s}(r) = e^{-4r}, \qquad \phi_{2s}(r) = r\,e^{-r} - c\,e^{-4r}, \qquad c = \frac{24\alpha^3}{(\alpha+\gamma)^4} = \frac{1536}{625},$$

where $c$ is fixed by radial orthogonality. Two facts are kernel-checked in [`NeutralBeTrial.lean`](NeutralBeTrial.lean):

- `BeIonization.NeutralBeTrial.orthogonality_moments` — the rational identity $\mathtt{moment}\,3\,5 - \mathtt{projection}\,4\,1 \cdot \mathtt{moment}\,2\,8 = 0$ behind the choice of $c$, using $\int_0^\infty r^n e^{-ar}\,dr = n!/a^{n+1}$ ([`NeutralBeTrial.lean`](NeutralBeTrial.lean) lines 38–40).
- `BeIonization.NeutralBeTrial.orthogonality_1s_2s` — the same orthogonality as a genuine Lebesgue integral on $(0,\infty)$, $\int_{(0,\infty)} r^2\phi_{1s}\phi_{2s}\,dr = 0$, discharged via `Real.integral_rpow_mul_exp_neg_mul_Ioi` and integrability of each moment integrand ([`NeutralBeTrial.lean`](NeutralBeTrial.lean) lines 51–66).

The closed-shell Slater–Condon energy $E_{\text{trial}} = 2e_{1s} + 2e_{2s} + J_{1s,1s} + 4J_{1s,2s} - 2K_{1s,2s} + J_{2s,2s}$ is a rational function of $(\alpha,\gamma)$, encoded symbolically in `slater1s22s2Energy` (lists of primitives $\text{coeff}\cdot r^n e^{-br}$, with `coulomb` implementing the radial two-electron reduction). Two theorems close the pillar:

- `BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq` — the exact rational value

$$\mathtt{slater1s22s2Energy}\ 4\ 1 = -\frac{5340487529285657357740361}{369386059221814466028288} = -14.4577397981\ldots\ \text{Ha},$$

proved by `norm_num` after full expansion (`set_option maxHeartbeats 4000000`, [`NeutralBeTrial.lean`](NeutralBeTrial.lean) lines 68–72).
- `BeIonization.NeutralBeTrial.neutral_be_upper_bound` — the comparison $\mathtt{slater1s22s2Energy}\ 4\ 1 \le -\tfrac{289}{20}$ ([`NeutralBeTrial.lean`](NeutralBeTrial.lean) lines 74–76). The margin to the threshold is $\approx 0.0077$ Ha.

Via Field 2 (`rayleigh_ritz_1s2_2s2`) and Field 1 (`hvz_mono`), iterating $E(n) \le E(n-1)$ down to $4$ gives $E(N-1) \le E(4) \le -\tfrac{289}{20}$ for all $N \ge 5$; this chain is the private lemma `energy_le_neutral` in [`Main.lean`](Main.lean) (lines 8–13) feeding `hEnergy` at lines 18–22.

### 4.3 Pillar P2 — the constant screen for all $N \ge 7$ (Hypothesis b)

The screen theorem is `BeIonization.HomogeneousBe7.constant_screen_ge_seven` ([`HomogeneousBe7.lean`](HomogeneousBe7.lean) lines 434–464):

$$\forall N \ge 7,\quad \mathtt{weightedRepulsionHalf}\,x - 4\,\mathtt{radiusSum}\,x \ \ge\ N\cdot\frac47$$

for every configuration of pairwise distinct $x_1,\dots,x_N \in \mathbb{R}^3$, where $\mathtt{weightedRepulsionHalf}\,x = \sum_{i<j}(\|x_i\|^2+\|x_j\|^2+\tfrac12)/\|x_i-x_j\|$ and $\mathtt{radiusSum}\,x = \sum_i\|x_i\|$. It is built from three kernel-checked lemmas.

**(i) Two-body coercivity.** For a pair set $v = 4r_ir_j/(r_i+r_j)^2 \in [0,1]$, $w = (1+\langle\hat x_i,\hat x_j\rangle)/2 \in [0,1]$, the exact identities $(r_i^2+r_j^2)/s^2 = 1 - v/2$ and $d_{ij}^2/s^2 = 1 - vw$ ($s = r_i+r_j$) turn the pair bound $(r_i^2+r_j^2)/d_{ij} \ge (r_i+r_j)\,m(v,w)$ into the square positivity

$$Q(v,w) = \Bigl(1-\frac v2\Bigr)^2 - (1-vw)\,m(v,w)^2 \ \ge\ 0 \quad\text{on } [0,1]^2,$$

with $m$ the degree-$(4,1)$ Legendre minorant `minorant` ([`HomogeneousBe7.lean`](HomogeneousBe7.lean) lines 20–24). Scaling by $4\cdot10^6$ gives the integer grid polynomial `gridPoly` (bidegree $(9,7)$); `grid_eval` records the exact identity. Eleven rectangular leaves tiling $[0,1]^2$ each pass `checkBernstein2D` (the `leaf*` lemmas, each `by decide +kernel`), and `BeIonization.HomogeneousBe7.minorant_square_nonneg` assembles them by a case split over the tiling ([`HomogeneousBe7.lean`](HomogeneousBe7.lean) lines 86–124).

**(ii) Legendre–Laplace kernels.** Each nontrivial term of $m$ is summed over pairs by a positive semidefinite kernel. For $k \in \{1,2,4\}$ and Legendre degree $\ell \in \{1,2,3\}$,

$$K_{k,\ell}(x,y) = (r_x+r_y)\Bigl(\frac{4r_xr_y}{(r_x+r_y)^2}\Bigr)^k P_\ell(\langle\hat x,\hat y\rangle),$$

and `BeIonization.HomogeneousBe7.laplace_legendre_pair_bound` proves $\sum_{i<j}K_{k,\ell}(x_i,x_j) \ge -R$ with diagonal $K_{k,\ell}(x_i,x_i) = 2r_i$ ([`HomogeneousBe7.lean`](HomogeneousBe7.lean) lines 261–304). The proof writes $(r_x+r_y)^{-(2k-1)}$ as a Laplace integral $\tfrac{1}{(2k-2)!}\int_0^\infty u^{2k-2}e^{-u(r_x+r_y)}\,du$ (`laplace`), so the kernel is an integral of products of positive semidefinite factors; the Gram positivity is `laplace_psd` and the spherical-harmonic feature decomposition of $P_\ell$ on the unit sphere is `features_eq`/`feature_psd`. The diagonal/off-diagonal split uses `double_eq`.

**(iii) Homogeneous bound and the AM–GM step.** Summing the pair bound and applying (ii) to the four $P$-terms (coefficients summing to $0.636$) gives the private lemma `coercivity`:

$$\sum_{i<j}\frac{r_i^2+r_j^2}{d_{ij}} \ \ge\ \frac{791N - 1427}{1000}\,R = (\delta_N + 4)R, \qquad \delta_N = \frac{791N - 5427}{1000}.$$

The reciprocal-distance tangent/AM–GM estimate `BeIonization.HomogeneousBe7.cauchy_pair_bound` gives $\sum_{i<j} 1/d_{ij} \ge N^2(N-1)/(4R)$ (convexity of $d\mapsto 1/d$ at $a = 2R/N$ plus the triangle inequality, [`HomogeneousBe7.lean`](HomogeneousBe7.lean) lines 354–373). Adding $\tfrac12$ of it to `coercivity`,

$$\sum_{i<j}\frac{r_i^2+r_j^2+\tfrac12}{d_{ij}} - 4R \ \ge\ \delta_N R + \frac{N^2(N-1)}{8R}.$$

For $N \ge 7$, $\delta_N \ge \delta_7 = \tfrac{11}{100} > 0$, and AM–GM gives the final $\tfrac{4N}{7}$ after checking the positive discriminant $\tfrac12\delta_N(N-1) - \tfrac{16}{49} \ge \tfrac{17}{4900}$, which holds with equality at $N = 7$ (the rational $g = \tfrac47$ sits just below the maximal threshold $\sqrt{33/100}$ the step can deliver). This closes `constant_screen_ge_seven`.

### 4.4 The radial reduction and why $\tau = -\tfrac38$ is critical

The one-body operator $h_0$ with the weighted form $\tfrac12\int a|\nabla v|^2 - \int(2/r + \tfrac32)|v|^2$, $a = r^2 + \tfrac12$, is turned into a one-dimensional problem by the Liouville substitution $\psi = a^{1/2}\varphi$ ([`paper/main.tex`](paper/main.tex) §3.4, `lem:subst`). This produces the reduced radial potential

$$V_\tau(r) = -\frac{2}{r\,a(r)} - \frac{\tau}{a(r)} - \frac{r^2}{2\,a(r)^2}, \qquad a(r) = \frac12 + r^2,$$

exactly the potential encoded in the comment of `radialNegIndex` ([`SpectralFramework.lean`](SpectralFramework.lean) lines 19–28). The reduced radial form is

$$q_{\ell,\tau}[u] = \int_0^\infty\Bigl(\frac12|u'|^2 + \bigl(V_\tau(r) + \frac{\ell(\ell+1)}{2r^2}\bigr)|u|^2\Bigr)\,dr, \qquad u \in H^1_0(0,\infty),$$

with the key polynomial identity $V_\tau(r)\,a(r)^2 = -2r - \tfrac1r - (\tau+\tfrac12)r^2 - \tfrac{\tau}{2}$ that underlies every certificate. As $r \to \infty$, $V_\tau(r) = -(\tau+\tfrac12)r^{-2} - 2r^{-3} + O(r^{-4})$; the sharp 1D Hardy constant $\tfrac18$ makes $\tau = -\tfrac38$ critical. For $\tau < -\tfrac38$ the negative index is finite; for $\tau > -\tfrac38$ it is $+\infty = \top$ (hence the `ENat` typing of `radialNegIndex`). All four thresholds used here satisfy $\tau_j \le \tau_2 = -0.4 < -0.375$, strictly inside the finite regime. At $\ell \ge 1$ the centrifugal term pushes the critical value up to $\tfrac58$, far above $\tau_2$. The spin-excluded 3D index decomposes as $\mathrm{NegIndex}(h_0 - \tau) = \sum_{\ell\ge0}(2\ell+1)\,\mathrm{NegIndex}(q_{\ell,\tau})$.

### 4.5 Pillar P3 — four one-dimensional Riccati certificates (Hypothesis c)

Hypothesis (c) needs the radial negative indices at $\tau_0 = -\tfrac{102}{25}$, $\tau_1 = -\tfrac{81}{100}$, $\tau_2 = -\tfrac25$ (all for $\ell = 0$) and vanishing at $\ell = 1$, $\tau_2$. Each is certified by a Riccati/Barta supersolution

$$y(r) = \frac{\ell+1}{r} + \sum_{m=1}^{k}\frac{1}{r - c_m} + z(r) \ \text{ on } (0, R_{\mathrm{end}}), \qquad y(r) = \frac{\alpha_{\mathrm{tail}}}{r} \ \text{ on } [R_{\mathrm{end}}, \infty),$$

with $z$ continuous piecewise-affine through a rational knot table. If $y' + y^2 \le 2W_{\tau,\ell}$ holds a.e. away from the $k$ cut points and $y$ has simple poles of residue $1$ at the cuts, completing the square on the $k+1$ subintervals gives $q_{\ell,\tau}[u] \ge 0$ for all $u$ vanishing at the cuts, whence $\mathrm{NegIndex}(q_{\ell,\tau}) \le k$ ([`paper/main.tex`](paper/main.tex) §5, `lem:multicut`; this is interface Field 5 `riccati_supersolution`).

**The decidable certificate.** [`RadialRiccati.lean`](RadialRiccati.lean) encodes a certificate as `RiccatiCert` ($\ell$, $\tau$, cuts, $\alpha_{\mathrm{tail}}$, knots) and reduces the supersolution inequality on each knot interval to the nonnegativity of an exact-rational polynomial `riccatiSegmentPoly` (the reduced form $R_{\mathrm{seg}}$, obtained by multiplying $2W_{\tau,\ell} - (y'+y^2)$ by the positive factor $r\,a^2 Q^2$), and the tail to `riccatiTailPoly` on $[R_{\mathrm{end}},\infty)$ ([`RadialRiccati.lean`](RadialRiccati.lean) lines 36–51). The decidable structural predicate `structureAndJunctions` enforces the junction conditions (knot abscissae strictly increasing, each cut present as a knot with the pole-cancelling ordinate, head/tail ordinates fixed by the residue bookkeeping). The Boolean checker `checkRiccatiCert` combines `decide (structureAndJunctions s)`, a per-segment `checkBernstein1D`, and a `shiftPoly`-nonnegativity test of the tail. Its soundness is the sole registered theorem of the module:

- `BeIonization.RadialRiccati.riccatiCertValid_of_check` — `checkRiccatiCert cert = true` $\Rightarrow$ `RiccatiCertValid cert` ([`RadialRiccati.lean`](RadialRiccati.lean) lines 82–86), chaining `checkBernstein1D_sound` (segments) and `shiftPoly_nonneg` (tail).

**The four data certificates.** [`RiccatiData.lean`](RiccatiData.lean) supplies the knot tables (from `cert/riccati_certs.json`) and proves validity by `riccatiCertValid_of_check cert (by decide +kernel)` — a kernel reduction of the integer Bernstein/Taylor tests under `maxRecDepth 100000`, `maxHeartbeats 0`:

| FQN | $\ell$ | $\tau$ | cuts | $R_{\mathrm{end}}$ | $\alpha_{\mathrm{tail}}$ | intervals | conclusion |
|---|---|---|---|---|---|---|---|
| `BeIonization.RiccatiData.certS0_valid` | $0$ | $-\tfrac{102}{25}$ | — | $\tfrac74$ | $-\tfrac{31}{19}$ | $29$ | $\mathrm{NegIndex}(q_{0,\tau_0}) = 0$ |
| `BeIonization.RiccatiData.certS1_valid` | $0$ | $-\tfrac{81}{100}$ | $\tfrac{11}{21}$ | $10$ | $-\tfrac{3}{17}$ | $73$ | $\mathrm{NegIndex}(q_{0,\tau_1}) \le 1$ |
| `BeIonization.RiccatiData.certS2_valid` | $0$ | $-\tfrac25$ | $\tfrac12,\tfrac{40}{9}$ | $88$ | $\tfrac12$ | $55$ | $\mathrm{NegIndex}(q_{0,\tau_2}) \le 2$ |
| `BeIonization.RiccatiData.certP0_valid` | $1$ | $-\tfrac25$ | — | $\tfrac32$ | $\tfrac{5}{18}$ | $3$ | $\mathrm{NegIndex}(q_{1,\tau_2}) = 0$ |

The $160$ depth-zero intervals total across the four; a zero minimum Bernstein coefficient is attained on $10$ segments adjacent to a junction (so one certifies nonnegativity, not strict positivity). `certS2` sits at the critical tail exponent $\alpha_{\mathrm{tail}} = \tfrac12$, whose quartic tail $T_{\mathrm{tail}}(r) = \tfrac{1}{20}r^4 - 4r^3 + \tfrac{13}{20}r^2 - 2r + \tfrac{1}{16}$ turns nonnegative only beyond $r \approx 80$, forcing $R_{\mathrm{end}} = 88$. In [`Main.lean`](Main.lean) these feed `riccati_supersolution` (interface Field 5) at lines 24–36, and `radial_index_mono_ell` (Field 4) lifts the $\ell = 1$ vanishing to all $\ell \ge 1$ (`hHigher`, lines 37–38).

### 4.6 Assembly (Hypothesis d and the conclusion)

With all four hypotheses in hand, `be_nonbinding_ge_seven` ([`Main.lean`](Main.lean) lines 15–45) invokes `M.quadratic_removal_constant_screen` at the fixed parameters. Hypothesis (d) is the margin

$$2\tau_0 + 2\tau_1 + (N-4)\tau_2 + Ng - \frac12 U_0 = -\frac{191}{200} + \frac{6}{35}N \ \ge\ \frac{49}{200} = \varepsilon \quad (N \ge 7),$$

checked in Lean by `linarith only [hReal]` after casting $7 \le N$ to $\mathbb{R}$ (lines 44–45). The slope $\tau_2 + g = -\tfrac25 + \tfrac47 = \tfrac{6}{35} > 0$ makes the margin increase with $N$; only $N = 7$ is critical, where the contributions $-9.78$ (two lowest thresholds) $-1.2$ (top threshold) $+4$ (screen $Ng$) $+7.225$ ($-\tfrac12 U_0$) sum to $+0.245 = \tfrac{49}{200}$.

The criterion returns $E(N) = E(N-1) \wedge \neg\,\mathtt{HasEigenLeThreshold}\,N$ for every $N \ge 7$. The cases $N = 7, 8$ are the corollaries `be_nonbinding_seven`, `be_nonbinding_eight`. Finally `be_ionization_bound_le_six` ([`Main.lean`](Main.lean) lines 55–59) contraposes: if $E(N) < E(N-1)$ then $N \le 6$, since otherwise the energy equality at $N \ge 7$ would contradict the strict inequality. That is $N_c(4) \le 6$.

---

## 5. Complete Verified Theorem Index

All 23 declarations registered under `Conjecture-Be-IonizationBound` in [`formalization.yaml`](../../formalization.yaml), each with its role in the derivation above. Nineteen (modules `Bernstein`, `NeutralBeTrial`, `HomogeneousBe7`, `RadialRiccati`, `RiccatiData`) are unconditional kernel theorems; the four in `Main` are kernel-verified relative to `AtomicSpectralModel`.

| # | Fully qualified name | Module / file | Role |
|---:|---|---|---|
| 1 | `BeIonization.Bernstein.checkBernstein1D_sound` | [`Bernstein.lean`](Bernstein.lean) | 1D Bernstein check ⇒ nonnegativity on $[\mathit{lo},\mathit{hi}]$ |
| 2 | `BeIonization.Bernstein.shiftPoly_eval` | [`Bernstein.lean`](Bernstein.lean) | Taylor-shift evaluation identity |
| 3 | `BeIonization.Bernstein.shiftPoly_nonneg` | [`Bernstein.lean`](Bernstein.lean) | shifted coefficients ≥ 0 ⇒ tail nonnegativity on $[\mathit{lo},\infty)$ |
| 4 | `BeIonization.Bernstein.checkBernstein2D_sound` | [`Bernstein.lean`](Bernstein.lean) | 2D Bernstein check ⇒ nonnegativity on a rectangle |
| 5 | `BeIonization.Bernstein.boxes_sound` | [`Bernstein.lean`](Bernstein.lean) | rectangle cover ⇒ nonnegativity on $[0,1]^2$ |
| 6 | `BeIonization.Bernstein.checkSubdivided_sound` | [`Bernstein.lean`](Bernstein.lean) | De Casteljau subdivision ⇒ nonnegativity on $[0,\infty)$ |
| 7 | `BeIonization.NeutralBeTrial.orthogonality_moments` | [`NeutralBeTrial.lean`](NeutralBeTrial.lean) | rational moment identity fixing $c$ (P1) |
| 8 | `BeIonization.NeutralBeTrial.orthogonality_1s_2s` | [`NeutralBeTrial.lean`](NeutralBeTrial.lean) | $1s/2s$ orthogonality as a Lebesgue integral (P1) |
| 9 | `BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq` | [`NeutralBeTrial.lean`](NeutralBeTrial.lean) | exact rational trial energy (P1) |
| 10 | `BeIonization.NeutralBeTrial.neutral_be_upper_bound` | [`NeutralBeTrial.lean`](NeutralBeTrial.lean) | $E_{\text{trial}} \le -\tfrac{289}{20}$ — Hypothesis (a) |
| 11 | `BeIonization.HomogeneousBe7.minorant_square_nonneg` | [`HomogeneousBe7.lean`](HomogeneousBe7.lean) | $11$-leaf square positivity $Q \ge 0$ (P2) |
| 12 | `BeIonization.HomogeneousBe7.laplace_legendre_pair_bound` | [`HomogeneousBe7.lean`](HomogeneousBe7.lean) | PSD Legendre–Laplace kernel bound (P2) |
| 13 | `BeIonization.HomogeneousBe7.cauchy_pair_bound` | [`HomogeneousBe7.lean`](HomogeneousBe7.lean) | reciprocal-distance tangent/AM–GM estimate (P2) |
| 14 | `BeIonization.HomogeneousBe7.constant_screen_ge_seven` | [`HomogeneousBe7.lean`](HomogeneousBe7.lean) | screen $\ge \tfrac{4N}{7}$, $N \ge 7$ — Hypothesis (b) |
| 15 | `BeIonization.RadialRiccati.riccatiCertValid_of_check` | [`RadialRiccati.lean`](RadialRiccati.lean) | checker soundness for Riccati certificates (P3) |
| 16 | `BeIonization.RiccatiData.certS0_valid` | [`RiccatiData.lean`](RiccatiData.lean) | $\mathrm{NegIndex}(q_{0,\tau_0}) = 0$ (P3) |
| 17 | `BeIonization.RiccatiData.certS1_valid` | [`RiccatiData.lean`](RiccatiData.lean) | $\mathrm{NegIndex}(q_{0,\tau_1}) \le 1$ (P3) |
| 18 | `BeIonization.RiccatiData.certS2_valid` | [`RiccatiData.lean`](RiccatiData.lean) | $\mathrm{NegIndex}(q_{0,\tau_2}) \le 2$ (P3) |
| 19 | `BeIonization.RiccatiData.certP0_valid` | [`RiccatiData.lean`](RiccatiData.lean) | $\mathrm{NegIndex}(q_{1,\tau_2}) = 0$ (P3) |
| 20 | `BeIonization.be_nonbinding_ge_seven` | [`Main.lean`](Main.lean) | $\forall N \ge 7$: energy equality + no threshold eigenfunction |
| 21 | `BeIonization.be_nonbinding_seven` | [`Main.lean`](Main.lean) | the case $N = 7$ |
| 22 | `BeIonization.be_nonbinding_eight` | [`Main.lean`](Main.lean) | the case $N = 8$ |
| 23 | `BeIonization.be_ionization_bound_le_six` | [`Main.lean`](Main.lean) | $E(N) < E(N-1) \Rightarrow N \le 6$, i.e. $N_c(4) \le 6$ |

The record `AtomicSpectralModel` in [`SpectralFramework.lean`](SpectralFramework.lean) carries no registered theorem (it is data + hypotheses only), consistent with its absence from the 23.

---

## 6. Reproducibility

**Toolchain.** `Lean 4.36.0` with `Mathlib v4.36.0`, selected by `elan` via the repository toolchain pin. The suite compiles with zero `sorry`, zero `admit`, zero declared `axiom`, zero `native_decide` and zero `ofReduceBool`; the kernel-reduction certificates use `decide +kernel` (not `native_decide`), so no compiled code is trusted.

**Build and audit.** From the repository root:

```bash
# Build the seven modules in dependency order
lake build Conjectures.BeIonization.Main

# Audit the four headline theorems under the standard axiom profile
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.BeIonization.Main \
  BeIonization.be_nonbinding_ge_seven BeIonization.be_nonbinding_seven \
  BeIonization.be_nonbinding_eight BeIonization.be_ionization_bound_le_six

# Full repository synchronization and axiom audit
python3 -B scripts/check_repo.py
```

Each of the 23 declarations passes `scripts/verify_axioms.sh --profile standard_only`, confirming the axiom closure is contained in `{propext, Classical.choice, Quot.sound}` and that every registered name is defined in the module it is registered under.

**Absence of forbidden commands** can be confirmed directly:

```bash
rg -nw 'sorry|admit|axiom|native_decide|ofReduceBool' Conjectures/BeIonization -g '*.lean'
```

which returns no match (exit status `1`).

**Machine-readable certificate data** live in [`cert/`](cert/): `homogeneous_leaves.json` (the $11$-leaf subdivision tree of Pillar P2) and `riccati_certs.json` (the rational knot tables of the four Riccati certificates of Pillar P3). The companion manuscript [`paper/main.tex`](paper/main.tex) carries the full analytic proofs of interface Fields 3 and 5, the exact-arithmetic tables, and the diagnosis of the open obstruction at $N = 6$.

---

*This derivation is a reading companion; the authoritative artifacts are the Lean sources and [`formalization.yaml`](../../formalization.yaml). Where this document and the sources differ, the sources govern.*

