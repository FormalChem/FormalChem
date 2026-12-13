# Complete Mathematical Derivation and Formalization Map: Conditional Disproof of Müller's Lower-Bound Conjecture at Physical Spin $q = 2$, Conditional Two-Sided CHF Continuum Failure, and Conditional Power-Functional Thresholds ($\alpha_c = 1/2$ with External Endpoint)

> **Registry ID:** `Conjecture-Muller-AtomicQ2-PowerThreshold` | **Domain:** `QuantumChemistry` | **Status:** `proved` | **Axiom Profile:** `standard_only` (`propext`, `Classical.choice`, `Quot.sound`)
>
> **Formalization Suite:** 4 Lean 4 modules (3,607 lines, **149 kernel-verified theorems**, zero `sorry`, zero `native_decide`, zero custom axioms) under `leanprover/lean4:v4.36.0` / `Mathlib v4.36.0` with `-DautoImplicit=false -DrelaxedAutoImplicit=false`.
>
> **Companion Manuscript:** [`paper/main.tex`](paper/main.tex) and [`paper/sections/`](paper/sections/) | **Suite Overview:** [`README.md`](README.md)

---

## Executive Summary

This document provides a complete, GitHub-native mathematical derivation accompanying the companion manuscript [`paper/main.tex`](paper/main.tex) and the four Lean 4 modules in `Conjectures/MullerQ2Atomic/`. Every derivation step is explicitly anchored to its Lean 4 fully qualified name (FQN) and source line.

The suite resolves three closely linked problems in reduced density-matrix functional theory (RDMFT) at **physical electron spin $q = 2$** in the three-dimensional Coulomb continuum $L^2(\mathbb{R}^3; \mathbb{C}^2)$:

1. **Conditional Continuum Disproof of Müller's Lower-Bound Conjecture for a Single-Nucleus Atom ($M_{\mathrm{nuc}} = 1$, $N = 10$ Neon-like closed shell).**
   Under the explicit continuum-model interface [`NeonContinuumModel`](MullerQ2NeonContinuum.lean#L1006) and registered 105-digit directed-interval Sturmian endpoints, for every real (in particular every integer) nuclear charge $Z \ge Z_0 = 933{,}035{,}176{,}847$,
   $$E_{\mathrm{M}}(10, Z) - E_0(10, Z) \;\ge\; \frac{16210634797420223845659242421051492128862955704803961}{2500000000000000000000000000000000000000000000000000000} \;=\; 0.0064842539\ldots\ \mathrm{Ha} \;>\; 0.$$
   Thus the global infimum of the Müller functional lies **strictly above** the exact ground-state energy, refuting Müller's 1984 lower-bound conjecture $E_{\mathrm{M}}(N, V) \le E_0(N, V)$ in the single-nucleus atomic Coulomb setting ([`MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof`](MullerQ2NeonContinuum.lean#L1086)).

2. **Structural Mechanism: Shell-Multiplicity Counting Mismatch.**
   Inside a degenerate closed shell of $K$ spatial orbitals ($2K$ spin orbitals at $q = 2$), second-order pair correlation sums over $K(2K-1) = \binom{2K}{2}$ spin-orbital pair channels, whereas the convex-tangent Müller quadratic response decouples into $K$ independent orbital wells. Their ratio is identically $2K - 1$ ([`MullerQ2ShellMechanism.monopole_mp2_ratio`](MullerQ2ShellMechanism.lean#L104)) and the energy deficit is $K(K-1) F_0^2 / \Delta$ ([`MullerQ2ShellMechanism.monopole_muller_minus_mp2`](MullerQ2ShellMechanism.lean#L84)), which vanishes at $K = 1$ (helium) and is strictly positive for all $K \ge 2$ (beginning with the $2p$ subshell, $K = 3$, of the Neon-like atom).

3. **Two-Sided Continuum Failure of Corrected Hartree–Fock (CHF) at $q = 2$.**
   Under explicit continuum interfaces, $E_{\mathrm{CHF}}$ is **neither an upper nor a lower bound** to $E_0$:
   - **Below $E_0$ ($E_{\mathrm{CHF}} < E_0$):** certified via IMS localization and explicit ensemble 1-RDMs for stretched $\mathrm{H}_2^+$ at $R \in \{20, 24, 32, 48, 64\}$ (e.g., $E_0 - E_{\mathrm{CHF}} \ge 131708237 / 7884868320 \approx 0.016704\ \mathrm{Ha}$ at $R = 20$; [`CHFContinuumDisproof.chf_h2plus_continuum_at_twenty`](CHFContinuumDisproof.lean#L365)), for the single neutral hydrogen atom ($E_{\mathrm{CHF}} < -50004/100000 < -1/2 = E_0$; [`CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof`](CHFContinuumDisproof.lean#L439)), and for strictly neutral $\mathrm{H}_2$ at $R = 200{,}000$ ($E_0 - E_{\mathrm{CHF}} \ge 17749240953649020637 / 489681500000000000000000 \approx 3.6247 \times 10^{-5}\ \mathrm{Ha}$; [`CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof`](CHFContinuumDisproof.lean#L660)).
   - **Above $E_0$ ($E_{\mathrm{CHF}} > E_0$):** for two-electron He-like ions ($N = 2$), $E_{\mathrm{CHF}}(2, Z) = E_{\mathrm{HF}}(2, Z)$ for all $Z \ge 256$ ([`PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf`](PowerFunctionalSharpThreshold.lean#L667)) and $E_{\mathrm{CHF}}(2, Z) - E_0(2, Z) \ge 392 / 43046721 \approx 9.106 \times 10^{-6}\ \mathrm{Ha}$ for all $Z \ge 57{,}397$ ([`PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof`](PowerFunctionalSharpThreshold.lean#L861)).

4. **Sharp Critical Exponent $\alpha_c = 1/2$ for Power Functionals on Two-Electron He-Like Atoms.**
   For the family $E_{\mathrm{P}}[\gamma; \alpha] = \operatorname{Tr}(h^{(Z)}\gamma) + \tfrac{1}{2} D[\rho_\gamma] - \tfrac{1}{2} \mathcal{X}(\gamma^\alpha)$ inside [`HeLikeContinuumModel`](PowerFunctionalSharpThreshold.lean#L572), every $\alpha \in (1/2, 1)$ admits an explicit threshold $Z_0(\alpha)$ above which $E_{\mathrm{P}}(2, Z; \alpha) - E_0(2, Z) \ge 784 / 129140163$ ([`PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general`](PowerFunctionalSharpThreshold.lean#L894)), instantiated rationally at $\alpha = 3/4, 2/3, 3/5$, and at $\alpha = 1$ with gap $392 / 43046721$ for $Z \ge 57{,}397$. Combined with the external theorem $E_{\mathrm{M}}(2, Z) \le E_0(2, Z)$ at $\alpha = 1/2$ (Frank–Lieb–Seiringer–Siedentop 2007, Prop. 12), this proves that $\alpha_c = 1/2$ is sharp.

| Result | System | Regime / Threshold | Certified Rational Gap (Ha) | Top-Level Lean FQN |
|---|---|---|---:|---|
| Müller disproof ($E_{\mathrm{M}} > E_0$) | Ne-like atom ($N=10, q=2$) | $Z \ge 933{,}035{,}176{,}847$ | $\ge \frac{16210634\ldots 03961}{2.5 \times 10^{54}} \approx 6.484 \times 10^{-3}$ | [`MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof`](MullerQ2NeonContinuum.lean#L1086) |
| CHF below $E_0$ ($\mathrm{H}_2^+$) | $\mathrm{H}_2^+$ ($N=1, q=2$) | $R \in \{20, 24, 32, 48, 64\}$ | $> \frac{131708237}{7884868320} \approx 1.670 \times 10^{-2}$ ($R=20$) | [`CHFContinuumDisproof.chf_h2plus_continuum_at_twenty`](CHFContinuumDisproof.lean#L365) |
| CHF below $E_0$ (neutral H) | H atom ($N=1, Z=1, q=2$) | Exact ground state | $> \frac{4}{100000} = 4 \times 10^{-5}$ | [`CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof`](CHFContinuumDisproof.lean#L439) |
| CHF below $E_0$ (neutral $\mathrm{H}_2$) | $\mathrm{H}_2$ ($N=2, q=2$) | $R = 200{,}000$, $L = 50{,}000$ | $\ge \frac{17749240953649020637}{489681500000000000000000} \approx 3.625 \times 10^{-5}$ | [`CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof`](CHFContinuumDisproof.lean#L660) |
| CHF above $E_0$ (He-like) | He-like ($N=2, q=2$) | $Z \ge 57{,}397$ ($E_{\mathrm{CHF}}=E_{\mathrm{HF}}$ for $Z\ge 256$) | $\ge \frac{392}{43046721} \approx 9.106 \times 10^{-6}$ | [`PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof`](PowerFunctionalSharpThreshold.lean#L861) |
| Power threshold ($\alpha = 1$) | He-like ($N=2, q=2$) | $Z \ge 57{,}397$ | $\ge \frac{392}{43046721} \approx 9.106 \times 10^{-6}$ | [`PowerFunctionalSharpThreshold.power_functional_alpha_one`](PowerFunctionalSharpThreshold.lean#L871) |
| Power threshold ($\alpha = 3/4$) | He-like ($N=2, q=2$) | $Z \ge 298{,}243$ | $\ge \frac{784}{129140163} \approx 6.071 \times 10^{-6}$ | [`PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters`](PowerFunctionalSharpThreshold.lean#L946) |
| Power threshold ($\alpha = 2/3$) | He-like ($N=2, q=2$) | $Z \ge 1{,}561{,}785{,}796$ | $\ge \frac{784}{129140163} \approx 6.071 \times 10^{-6}$ | [`PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds`](PowerFunctionalSharpThreshold.lean#L957) |
| Power threshold ($\alpha = 3/5$) | He-like ($N=2, q=2$) | $Z \ge 48{,}010{,}279{,}012{,}118{,}003$ | $\ge \frac{784}{129140163} \approx 6.071 \times 10^{-6}$ | [`PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths`](PowerFunctionalSharpThreshold.lean#L968) |

> **Important epistemic qualifier:** Every continuum-energy theorem above is a **conditional theorem** in Lean 4: the Lean kernel verifies unconditionally that the stated conclusion follows from the explicit fields of the continuum-model interfaces and the registered rational interval endpoints. Nothing in this suite claims an unconditional Lean proof of continuum Schrödinger operator theory from first principles. See [Section 2](#2-explicit-model-assumptions--scope-boundaries) for the exact trust boundary.

---

## 1. 1-RDM Functional & Atomic Ionization Problem Statement

### 1.1 Atomic Isoelectronic Hamiltonian, Scaling, and Exact Ground-State Energy

We work in Hartree atomic units ($\hbar = m_e = e = 4\pi\varepsilon_0 = 1$; energies in Hartree $\mathrm{Ha}$, lengths in Bohr). Consider $N$ electrons with physical spin multiplicity $q = 2$ in the external Coulomb field of a single point nucleus ($M_{\mathrm{nuc}} = 1$) of nuclear charge $Z > 0$ — the atomic isoelectronic ion sequence $(N, Z)$ (and, for the molecular CHF disproofs in Section 4.3, the two-centre Born–Oppenheimer potential of $\mathrm{H}_2^+$ and $\mathrm{H}_2$ with unit nuclear charges $Z_1 = Z_2 = 1$ at separation $R$).

The non-relativistic electronic Hamiltonian on the antisymmetric $N$-electron Hilbert space $\bigwedge^N L^2(\mathbb{R}^3; \mathbb{C}^2)$ is

$$\mathcal{H}_{N,Z} \;=\; \sum_{i=1}^{N} h_i^{(Z)} \;+\; \sum_{1 \le i < j \le N} W_{ij}, \qquad h^{(Z)} \;=\; -\frac{1}{2}\Delta - \frac{Z}{|\mathbf{r}|}, \qquad W(\mathbf{r}, \mathbf{r}') \;=\; \frac{1}{|\mathbf{r} - \mathbf{r}'|}.$$

Its exact ground-state energy is

$$E_0(N, Z) \;=\; \inf_{\substack{\Psi \in \bigwedge^N L^2(\mathbb{R}^3; \mathbb{C}^2) \\ \|\Psi\| = 1}} \langle \Psi, \mathcal{H}_{N,Z} \Psi \rangle.$$

Rescaling spatial coordinates by $\mathbf{r} \mapsto \mathbf{r}/Z$ and setting the inverse-charge parameter $t := 1/Z$ pulls out an overall factor $Z^2$:

$$Z^{-2} \mathcal{H}_{N,Z} \;=\; \sum_{i=1}^{N} h_{1,i} \;+\; t \sum_{1 \le i < j \le N} W_{ij}, \qquad h_1 \;=\; -\frac{1}{2}\Delta - \frac{1}{|\mathbf{r}|}, \qquad T \;=\; -\Delta.$$

For two-electron He-like ions ($N = 2$), the shifted one-body core operator is

$$G \;:=\; h_1 + \frac{1}{2} \;=\; -\frac{1}{2}\Delta - \frac{1}{|\mathbf{r}|} + \frac{1}{2},$$

whose spectrum is $\{-1/(2n^2) + 1/2\}_{n \ge 1} \cup [1/2, \infty)$, with ground eigenvalue $0$ on $1s$, spectral gap $\lambda = 3/8$ to the $n = 2$ shell, and continuum threshold $1/2$. For the Neon-like closed shell ($N = 10$, configuration $1s^2 2s^2 2p^6$), the occupied spatial core projection $P$ has rank $5$ (spin-summed trace $5$, total electron count $10$), zeroth-order hydrogenic energy $E^{(0)} = 2(-1/2) + 8(-1/8) = -2$, and virtual gap $5/72 = (-1/18) - (-1/8)$ between the $n = 2$ shell and the $n = 3$ shell.

### 1.2 Admissible 1-RDMs and the RDMFT Functional Family

Let $\mathcal{A}_N$ denote the Coleman-admissible form domain of one-body reduced density matrices (1-RDMs):

$$\mathcal{A}_N \;=\; \left\{ \gamma \in \mathcal{B}\!\left(L^2(\mathbb{R}^3; \mathbb{C}^2)\right) : \; 0 \le \gamma \le \mathbb{1}, \; \operatorname{Tr}\gamma = N, \; \operatorname{Tr}(T\gamma) < \infty \right\}.$$

Given $\gamma \in \mathcal{A}_N$ with spin-summed density $\rho_\gamma(\mathbf{r}) = \sum_{\sigma \in \{\uparrow, \downarrow\}} \gamma(\mathbf{r}\sigma, \mathbf{r}\sigma)$, define the Hartree (direct) energy and the generalized exchange quadratic form by

$$D[\rho] \;=\; \iint \frac{\rho(\mathbf{r})\,\rho(\mathbf{r}')}{|\mathbf{r} - \mathbf{r}'|}\,\mathrm{d}\mathbf{r}\,\mathrm{d}\mathbf{r}', \qquad \mathcal{X}(A) \;=\; \sum_{\sigma, \sigma'} \iint \frac{|A(\mathbf{r}\sigma, \mathbf{r}'\sigma')|^2}{|\mathbf{r} - \mathbf{r}'|}\,\mathrm{d}\mathbf{r}\,\mathrm{d}\mathbf{r}',$$

with associated sesquilinear polarization $\mathcal{X}(A, B)$. In a natural spin-orbital decomposition $\gamma = \sum_i n_i |\phi_i\rangle\langle \phi_i|$ with $n_i \in [0, 1]$ and $\sum_i n_i = N$, the three RDMFT functionals investigated in this suite are:

1. **Hartree–Fock (HF) energy (restricted to rank-$N$ projections $P^2 = P = P^*$):**
   $$E_{\mathrm{HF}}[\gamma] \;=\; \operatorname{Tr}(h^{(Z)}\gamma) + \frac{1}{2} D[\rho_\gamma] - \frac{1}{2} \mathcal{X}(\gamma), \qquad E_{\mathrm{HF}}(N, Z) \;=\; \inf_{\substack{P \in \mathcal{A}_N \\ P^2 = P}} E_{\mathrm{HF}}[P].$$

2. **Müller functional** (Müller 1984; Buijse–Baerends 2002):
   $$E_{\mathrm{M}}[\gamma] \;=\; \operatorname{Tr}(h^{(Z)}\gamma) + \frac{1}{2} D[\rho_\gamma] - \frac{1}{2} \mathcal{X}\!\left(\gamma^{1/2}\right), \qquad E_{\mathrm{M}}(N, Z) \;=\; \inf_{\gamma \in \mathcal{A}_N} E_{\mathrm{M}}[\gamma].$$
   In natural spin orbitals, the exchange coefficient $n_i n_j$ is replaced by $\sqrt{n_i n_j}$. By Lieb–Wigner–Yanase concavity of $\gamma \mapsto \mathcal{X}(\gamma^{1/2})$, $E_{\mathrm{M}}$ is **convex** on $\mathcal{A}_N$, and because $\sqrt{n_i n_j} \ge n_i n_j$ on $[0, 1]$, $E_{\mathrm{M}}[\gamma] \le E_{\mathrm{HF}}[\gamma]$ with equality on idempotent projections.

3. **Corrected Hartree–Fock (CHF) functional** (Csányi–Arias 2000):
   $$E_{\mathrm{CHF}}[\gamma] \;=\; \operatorname{Tr}(h^{(Z)}\gamma) + \frac{1}{2} D[\rho_\gamma] - \frac{1}{2}\mathcal{X}(\gamma) - \frac{1}{2}\mathcal{X}\!\left(\gamma^{1/2}(\mathbb{1}-\gamma)^{1/2}\right), \qquad E_{\mathrm{CHF}}(N, Z) \;=\; \inf_{\gamma \in \mathcal{A}_N} E_{\mathrm{CHF}}[\gamma].$$
   In natural spin orbitals, the exchange weight is $n_i n_j + \sqrt{n_i(1-n_i)}\sqrt{n_j(1-n_j)}$. On every admissible 1-RDM, the finite-rank pointwise ordering holds ([`CHFContinuumDisproof.finite_rank_functional_ordering`](CHFContinuumDisproof.lean#L60)):
   $$E_{\mathrm{M}}[\gamma] \;\le\; E_{\mathrm{CHF}}[\gamma] \;\le\; E_{\mathrm{HF}}[\gamma].$$

4. **Power functionals** (Sharma et al. 2008): for $\alpha \in (0, 1]$,
   $$E_{\mathrm{P}}[\gamma; \alpha] \;=\; \operatorname{Tr}(h^{(Z)}\gamma) + \frac{1}{2} D[\rho_\gamma] - \frac{1}{2}\mathcal{X}(\gamma^\alpha), \qquad E_{\mathrm{P}}(N, Z; \alpha) \;=\; \inf_{\gamma \in \mathcal{A}_N} E_{\mathrm{P}}[\gamma; \alpha].$$
   The boundary $\alpha = 1/2$ is the Müller functional; $\alpha = 1$ is the unrestricted HF functional on $\mathcal{A}_N$ (CHF without its correction term). Because $0 \le \gamma \le \mathbb{1}$ implies $\gamma^{\alpha_1} \ge \gamma^{\alpha_2}$ for $\alpha_1 \le \alpha_2$, the map $\alpha \mapsto E_{\mathrm{P}}[\gamma; \alpha]$ is non-decreasing.

### 1.3 The Open Conjecture, Prior Results, and Integral Conventions

**Müller's lower-bound conjecture (1984):** Does $E_{\mathrm{M}}(N, V) \le E_0(N, V)$ hold for every $N$-fermion system in an external potential $V$?

- **Two-electron systems ($N = 2$):** Frank, Lieb, Seiringer, and Siedentop (2007, *Phys. Rev. A* **76**, 052517, Proposition 12) proved that $E_{\mathrm{M}}(2, Z) \le E_0(2, Z)$ holds unconditionally for two-electron atoms and developed the convexity and monotonicity framework used throughout.
- **Homogeneous electron gas:** Siedentop (2026, arXiv:2611.18018) determined the exact high-density correlation scales in the translation-invariant 3D electron gas, showing that the high-density lower bound holds in that homogeneous model at $q = 2$ and reverses once spin multiplicity reaches $q \ge 5$.
- **Multi-centre non-constructive counterexample:** Yang (2026, Zenodo DOI `10.5281/zenodo.24884935`) proved existence of a counterexample for $N = 3, q = 2$ in a multi-nuclear cavity of $M_{\mathrm{nuc}} > 3$ unit nuclei, without listing physical nuclear coordinates or a physical gap. That cavity mechanism is unavailable for a single nucleus ($M_{\mathrm{nuc}} = 1$).
- **Atomic single-nucleus problem ($M_{\mathrm{nuc}} = 1$, $q = 2$):** Resolved negatively here for the Neon-like closed shell ($N = 10$) via an explicit $1/Z$ continuum construction with rational gap and threshold, accompanied by the two-sided CHF disproof and the sharp He-like power-functional threshold $\alpha_c = 1/2$.

**Chemists' integral notation and distinction between $d$ and $F^0$:** For real normalized orbitals $\phi_a, \phi_b, \phi_c, \phi_d$,

$$(ab \mid cd) \;:=\; \iint \frac{\phi_a(\mathbf{r}_1)\phi_b(\mathbf{r}_1)\,\phi_c(\mathbf{r}_2)\phi_d(\mathbf{r}_2)}{|\mathbf{r}_1 - \mathbf{r}_2|}\,\mathrm{d}\mathbf{r}_1\,\mathrm{d}\mathbf{r}_2.$$

Two distinct hydrogenic $(1s, 2p_z)$ integrals enter Sections 4.3 and 4.4 and must never be conflated:
- The **transition (exchange-type) coupling** governing $1s^2 \to 2p_z^2$ double excitation and neutral H/$\mathrm{H}_2$ CHF mixing:
  $$d \;=\; (1s\,2p_z \mid 1s\,2p_z) \;=\; \frac{1}{3} G^1(1s, 2p) \;=\; \frac{112}{6561} \;\approx\; 0.01707057.$$
- The **direct inter-orbital repulsion** between $\phi_{1s}^2$ and $\phi_{2p_z}^2$:
  $$F^0(1s, 2p) \;=\; (1s\,1s \mid 2p_z\,2p_z) \;=\; \frac{59}{243} \;\approx\; 0.24279835.$$

---

## 2. Explicit Model Assumptions & Scope Boundaries

### 2.1 Four-Tier Evidence Architecture

To keep the logical trust boundary transparent, the formalization and companion manuscript separate four distinct tiers:

| Tier | Scope | Verification Mechanism | Status in This Source Distribution |
|---|---|---|---|
| **Tier A** | All 149 theorems across 4 Lean 4 modules: shell mechanism, 18-step operator-chain implications, exact rational arithmetic, CHF/IMS/cutoff assembly, power-functional rounding/Young/threshold proofs, non-vacuity witnesses | Lean `4.36.0` kernel; `standard_only` axioms (`propext`, `Classical.choice`, `Quot.sound`; 2 ring identities use `propext` alone) | **Included and directly replayable** via `lake build` & `scripts/check_repo.py` |
| **Tier B** | 105-digit, zero-quadrature directed-interval Sturmian endpoints for Neon ($l \le 14$ Galerkin + non-Galerkin residual, $15 \le l \le 100$ exact rational Hardy sum, $l > 100$ analytic tail $10201/224450000$) | Directed rational interval arithmetic (integer square roots, rational Sturmian matrix elements) | **Rational endpoints embedded in [`MullerQ2NeonContinuum.lean`](MullerQ2NeonContinuum.lean#L29-L73)**; external generator script/certificate not distributed (see [`paper/sections/11_data_availability.tex`](paper/sections/11_data_availability.tex)) |
| **Tier C** | Standard continuum PDE/operator theorems (translated Hardy inequality, Ky Fan variational principle, Lieb–Wigner–Yanase Müller convexity, IMS localization in Sobolev form domains, natural-orbital pair Coulomb positivity, spherical & spin averaging) plus FLSS (2007) Prop. 12 at $\alpha = 1/2$ | Cited mathematical physics literature (Frank–Lieb–Seiringer–Siedentop 2007; Cycon–Froese–Kirsch–Simon 1987; Kato 1995; Reed–Simon 1975); complemented outside Lean by a binary64 numerical replay (277 density matrices $\times$ 79 checks, 0 violations) | **Encoded explicitly as Lean interface structure fields** listed in Section 2.2 |
| **Tier D** | Exploratory finite-basis scans ($N \le 6$ molecules, partial-wave $N = 10, 28, 60$ tables, finite-$Z$ diagnostics at $Z = 300, 1000, 3000$, CHF/power scans) | Binary floating-point / finite-basis numerics | **Strictly excluded from every theorem**; illustrative only in [`paper/sections/08_exploratory.tex`](paper/sections/08_exploratory.tex) |

### 2.2 Complete Inventory of Lean Continuum Interfaces (24 Structures)

Mathlib v4.36.0 does not yet contain a library of unbounded multi-particle Schrödinger operators, Kato–Hardy form inequalities, or Ky Fan spectral truncation on $L^2(\mathbb{R}^3; \mathbb{C}^2)$. Accordingly, all continuum PDE/operator facts and external interval endpoints enter the Lean theorems transparently as fields of **24 explicitly typed `structure` interfaces**:

#### Neon Continuum Suite ([`MullerQ2NeonContinuum.lean`](MullerQ2NeonContinuum.lean)) — 10 Structures
- [`MullerSturmianData`](MullerQ2NeonContinuum.lean#L510): Registered Sturmian lower/upper endpoints for singles (`singlesLower`), Region I $l \le 14$ variational trial (`mullerVariationalLower`) and non-Galerkin residual (`mullerResidualUpper`), Region II $15 \le l \le 100$ (`finiteAngularUpper`), and Region III $l > 100$ analytic Hardy series (`tailContribution`, `tail_hardy`, `tail_sum`).
- [`ExactSturmianData`](MullerQ2NeonContinuum.lean#L614): Registered finite Sturmian Hylleraas trial endpoints (`singlesValue`, `doublesValue`, `singlesNorm`, `doublesNorm`, `singlesCost`, `doublesCost`, `cross`), ten-electron kinetic/pair Hardy bounds (`one_body`, `pair_diag`, `pair_hardy`).
- [`CoreCoulombData`](MullerQ2NeonContinuum.lean#L754): Translated Hardy bounds for the rank-five core ($\|V_P\|_\infty \le 2\sqrt{5\cdot 2}$, $\|K_P\|_{\mathrm{op}} \le \|K_P\|_{\mathrm{HS}} \le 2\sqrt{2}$).
- [`LocalizationData`](MullerQ2NeonContinuum.lean#L764): Scalar compressions at a spherical spin-reduced admissible density $\gamma$ ($\delta$, $e$, trace/op/HS norms, kinetic form $q_{\mathrm{grad}}^2/4 - (7/8)e \le \mathrm{costVirtual}$, core/virtual Hardy cross and quadratic terms, and exact energy expansion about `scaledCore t`).
- [`RoundingData`](MullerQ2NeonContinuum.lean#L805): Half-occupation spectral cut $R = \mathbb{1}_{(1/2, 1]}(\gamma)$ trace/norm fields ($\eta \le e$, $(1-\eta)w \le \delta$, $(5/72)e_R \le w$, kinetic form, forward/backward angular-rank injectivity at $\|\gamma - P\|_{\mathrm{op}} < 1/2$, and gradient norms).
- [`ResolvedForm`](MullerQ2NeonContinuum.lean#L846): Abstract real vector space with a symmetric positive semidefinite bilinear form $B$, candidate vector `point`, and resolvent solution `response` satisfying $B(\mathrm{response}, \mathrm{point}) = \mathrm{source}$.
- [`VirtualData`](MullerQ2NeonContinuum.lean#L861): Natural-orbital virtual decomposition ($\gamma = R - H + B$, $U = Q\sqrt{B}Q$), positive compression $\operatorname{Tr}(DU^2) \le \operatorname{Tr}(QDB)$, core leakage $\ge -(3/8)e_R\eta$, pair-Coulomb positivity, summability, and a `ResolvedForm` witness for the Lyapunov equation.
- [`SinglesData`](MullerQ2NeonContinuum.lean#L904): Singles projection $Y = QRP$, block cost bounds, diagonal Fock bound, quadratic exchange bound, and a `ResolvedForm` witness for the five shifted Fock resolvent equations.
- [`LowEnergyForms`](MullerQ2NeonContinuum.lean#L928): Bundles `LocalizationData`, `RoundingData`, and angular-multiplicity-conditioned `VirtualData` and `SinglesData` for a single candidate $\gamma$.
- [`NeonContinuumModel`](MullerQ2NeonContinuum.lean#L1006): Top-level continuum interface at charge $Z$ combining spherical/spin averaging (`averaging`), bare core energy (`bare_energy`), `LowEnergyForms` below `scaledCore (1/Z)`, exact antisymmetric Rayleigh quotient fields (`exactNormSq`, `exactOneBody`, `exactInteraction`, `exact_hydrogenic_lower`, `exact_coulomb_nonneg`), and the Hylleraas trial matching `ExactSturmianData`. **Proved inhabited (non-vacuous)** for all $Z \ge 10^6$ by [`MullerQ2NeonContinuum.neon_continuum_model_nonvacuous`](MullerQ2NeonContinuum.lean#L1383).

#### CHF Hydrogen Suite ([`CHFContinuumDisproof.lean`](CHFContinuumDisproof.lean)) — 6 Structures
- [`HydrogenIMSData`](CHFContinuumDisproof.lean#L155): Localized one- or many-electron quadratic-form data (`mass₁`, `mass₂`, `site₁`, `site₂`, `far₁`, `far₂`, `correction`, `interaction`) encoding mass partition, one-centre hydrogenic lower bounds $-\mathrm{mass}_i/2 \le \mathrm{site}_i$, remote nuclear bounds $\mathrm{far}_i \le \mathrm{mass}_i/(R/2 - L)$, IMS gradient bound $\mathrm{correction} \le N (\pi/(4L))^2 / 2$, and non-negative electron repulsion.
- [`HydrogenSTOData`](CHFContinuumDisproof.lean#L334): Opposite-spin half-filled $1s$ STO trial data (`oneBody`, `sameDirect`, `crossDirect`) linking `sameDirect` to the explicitly integrated radial integral over $(0, \infty)$ and `crossDirect` to `stoDirect R`.
- [`HydrogenCutoffData`](CHFContinuumDisproof.lean#L556): Single radially truncated hydrogen eigenfunction (unity on $[0, 64]$, linear to $0$ at $65$), recording mass loss, cut norm, gradient mass, $L^2$ distance, and localized expectation.
- [`HydrogenTransitionData`](CHFContinuumDisproof.lean#L588): Cutoff perturbation of the $1s/2p_z$ transition exchange integral via translated Hardy ($|\Delta_A| \le 4 a_{\mathrm{dist}}$, $|\Delta_B| \le 4 b_{\mathrm{dist}}$).
- [`CutoffHydrogenSite`](CHFContinuumDisproof.lean#L611): Combines cutoff $1s$ and $2p_z$ data on a single centre with density-difference Coulomb positivity $2 J_{ab} \le J_{aa} + J_{bb}$.
- [`NeutralH2TrialData`](CHFContinuumDisproof.lean#L650): Two disjointly supported `CutoffHydrogenSite` instances at $R = 200{,}000$ with intersite direct bound $\le 1/(200{,}000 - 130)$ and non-positive cross nuclear attraction.

#### He-Like Power-Functional & CHF Suite ([`PowerFunctionalSharpThreshold.lean`](PowerFunctionalSharpThreshold.lean)) — 8 Structures
- [`NaturalOrbitalData`](PowerFunctionalSharpThreshold.lean#L176): Two-electron natural-orbital rounding traces ($\delta$, $\delta_R$, $\varepsilon$, $u$, `leak`, `kineticR`, `potentialR`) below the bare $1s^2$ determinant energy $-1 + 5t/8$.
- [`RoundedEnergyData`](PowerFunctionalSharpThreshold.lean#L227): Energy differences (one-body, direct, exchange) between $\gamma$ and the rank-two rounded projection $R$.
- [`HardyExchangeData`](PowerFunctionalSharpThreshold.lean#L250): Translated-Hardy/Cauchy–Schwarz bound $\mathrm{exchange} \le \sqrt{\mathrm{hsSq} \cdot \mathrm{gradSq}}$.
- [`NaturalPowerExchangeData`](PowerFunctionalSharpThreshold.lean#L259): Cross and tail exchange bounds for $B_0^\alpha$ via $\mathrm{hsSq} \le \varepsilon^{2\alpha}$ and $\mathrm{gradSq} \le \varepsilon^{2\alpha - 1}(4u + 2\varepsilon)$.
- [`NaturalCHFExchangeData`](PowerFunctionalSharpThreshold.lean#L321): Splits CHF exchange change into the $\alpha = 1$ term plus the $\sqrt{n(1-n)}$ correction controlled by `HardyExchangeData`.
- [`FockReferenceData`](PowerFunctionalSharpThreshold.lean#L411): Fock expansion of any rank-two determinant about the coherent closed-shell $1s^2$ reference (`occupiedEnergy ≤ -49/100`, overlap $\le (4t)^2$, spectral/kinetic diagonal bounds, occupied residual $\le \sqrt{2}(17t^2 + 8t^2)$).
- [`TwoDeterminantData`](PowerFunctionalSharpThreshold.lean#L486): Orthonormal two-configuration span of coherent $1s^2$ and bare $2p_z^2$, with $|c - 112/6561| \le 8t$.
- [`HeLikeContinuumModel`](PowerFunctionalSharpThreshold.lean#L572): Top-level two-electron interface encoding `hf`, `chf`, `power`, `exactEnergy`, projector idempotence (`chf_projection`, `power_projection` for all $\alpha \in [1/2, 1]$), lower boundedness (`power_bounded`), monotonicity (`power_mono`), Fock/pair data, and natural-orbital rounding witnesses. **Proved inhabited (non-vacuous)** for all $Z \ge 256$ by [`PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty`](PowerFunctionalSharpThreshold.lean#L727).

### 2.3 Explicit Scope Boundaries and Non-Claims

1. **Threshold size $Z_0 = 933{,}035{,}176{,}847$ is a proof artefact, not a physical threshold.** It is dominated by the slack localization constant $1100^2 = 1{,}210{,}000$ multiplied by the total loss multiplier $5000$ ($c_{\mathrm{M}} = 6.05 \times 10^9$), divided by half the certified $Z^0$-order gap ($0.006484\ \mathrm{Ha}$). **No theorem in this suite makes any claim about the sign of $E_{\mathrm{M}}(10, Z) - E_0(10, Z)$ at $Z = 10$, $26$, or $92$.**
2. **External endpoint at $\alpha = 1/2$.** The lower bound $E_{\mathrm{M}}(2, Z) \le E_0(2, Z)$ for He-like atoms is cited from Frank–Lieb–Seiringer–Siedentop (2007, Proposition 12) and is not reproved inside Lean. Lean proves the ordering $E_{\mathrm{P}}(1/2) \le E_{\mathrm{P}}(\alpha) \le E_{\mathrm{HF}}$ and the strict violation $E_{\mathrm{P}}(\alpha) > E_0$ for every $\alpha \in (1/2, 1]$.
3. **Certified $\mathrm{H}_2^+$ radii.** While [`CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof`](CHFContinuumDisproof.lean#L346) is parametric in $(R, L)$, explicit rational gap certificates in Lean are proved for the five separations $R \in \{20, 24, 32, 48, 64\}$; no Lean certificate is claimed for $R$ outside that set.
4. **Standalone vs. conditional theorems.** Purely algebraic, arithmetic, and integral theorems (such as the monopole deficit, Sylvester positive semidefiniteness, Slater–Condon table, radial integrals, Young minimization, `pair_drop_exact`, and the two ring identities `virtual_projection_identity` / `singles_projection_identity`) depend on **no** continuum interface structure.

---

## 3. Proof Architecture & Dependency Map

The diagram below maps all logical dependencies across the four Lean 4 modules, showing how standalone algebraic/analytic theorems, external Sturmian endpoints, and continuum interfaces combine into the four main results.

```mermaid
flowchart TD
    subgraph M1["Module 1: MullerQ2ShellMechanism.lean (28 theorems)"]
        M1A["Monopole Shell Model: K(2K-1) vs K, deficit K(K-1)F0^2/Delta"]
        M1B["Resolvent Residual Bound & Sylvester PSD (Laplace integral)"]
        M1C["Centrifugal Comparison & High-l Telescoping Sum (l^-4 <= 1/(3L^3))"]
        M1D["Hydrogenic Slater-Condon Table (n <= 2) & Exact Ne/Li Arithmetic"]
    end

    subgraph M4["Module 4: MullerQ2NeonContinuum.lean (43 theorems)"]
        B0["External 105-digit Sturmian Endpoints + Angular Tail R_{>100} <= 10201/224450000"]
        BA1["Branch A (Steps 1-5): Spectral Gap 5/72 -> Norms -> Core Hardy -> Preloc -> delta <= 1100^2 t^2"]
        BA2["Branch A (Steps 6-8): Ky Fan Cut (op < 1/2) -> Angular Ranks -> Rounding Norms -> Exchange Mono"]
        BA3["Branch A (Steps 9-11): Virtual Compression (propext ring id) -> Loss 2266 t delta -> Lyapunov Sq."]
        BA4["Branch A (Steps 12-14): Singles Projection (propext ring id) -> Loss 2344 t delta -> Fock Sq."]
        BA5["Step 15: Muller Lower Bound (c_M = 5000 * 1100^2 = 6,050,000,000)"]
        BB1["Branch B (Steps 16-17): 10-Electron Hardy Pair Bound (189n + 18d) -> Exact Upper (c_exact = 37,002)"]
        JOIN["Step 18: Cutoff Z0 = 933,035,176,847 & Neon Disproof (gap >= 0.006484 Ha)"]
        NV1["Non-Vacuity: neon_continuum_model_nonvacuous"]
    end

    subgraph M2["Module 2: CHFContinuumDisproof.lean (43 theorems)"]
        C1["Occupation Split n^2 + n(1-n) = n & E_M <= E_CHF <= E_HF"]
        C2["IMS Gradient/Trig Identities + pi < 22/7 -> imsRationalLower"]
        C3["Exact Radial Moments: J_1s = 5/8, Transition d = 112/6561 > 1/64"]
        C4["H2+ Disproof (R in {20,24,32,48,64}): STO Ensemble vs IMS"]
        C5["Neutral H Atom Disproof: delta = 1/10000, E_CHF < -0.50004 < -1/2"]
        C6["Neutral H2 Disproof (R = 200,000): Cutoff r=64..65, Tails < 10^-18"]
    end

    subgraph M3["Module 3: PowerFunctionalSharpThreshold.lean (35 theorems)"]
        P1["Young Minimization: eps/16 - 5t eps^alpha >= -C(alpha) t^{1/(1-alpha)}"]
        P2["Natural-Orbital Rounding (Z >= 256): E_P >= E_HF - C Z^-p & E_CHF = E_HF"]
        P3["Coherent 1s Fock Lower Bound: E_HF >= E_ref - 10000 / Z^2"]
        P4["Two-Determinant 1s^2 -> 2pz^2 Upper Bound: E_0 <= E_ref - g (g = d^2/24)"]
        P5["He-Like CHF Disproof (Z >= 57,397, gap >= 392/43046721)"]
        P6["Power Threshold (alpha in (1/2,1]): Z0(alpha), Instantiations 3/4, 2/3, 3/5, 1"]
        P7["Endpoint Ordering E_P(1/2) <= E_P(alpha) <= E_HF + External FLSS 2007 Prop. 12"]
        NV2["Non-Vacuity: heLikeContinuumModel_nonempty"]
    end

    M1D -. "E^(0) = -2, E^(1) = 2455271/279936" .-> BA5
    M1B -. "Resolvent/Sylvester pattern" .-> BA3
    M1C -. "Centrifugal l^-4 telescoping" .-> B0

    BA1 --> BA2
    BA2 --> BA3
    BA2 --> BA4
    BA3 --> BA5
    BA4 --> BA5
    B0 --> BA5
    B0 --> BB1
    BA5 --> JOIN
    BB1 --> JOIN
    NV1 -. "Inhabits NeonContinuumModel" .-> JOIN

    C1 --> C4
    C2 --> C4
    C3 --> C4
    C1 --> C5
    C3 --> C5
    C1 --> C6
    C2 --> C6
    C3 --> C6

    C3 -. "d = 112/6561" .-> P4
    P1 --> P2
    P2 --> P5
    P3 --> P5
    P4 --> P5
    P2 --> P6
    P3 --> P6
    P4 --> P6
    P7 -. "Sharpness at alpha_c = 1/2" .-> P6
    NV2 -. "Inhabits HeLikeContinuumModel" .-> P6
```

---

## 4. Step-by-Step Mathematical Derivation

### 4.1 Shell-Multiplicity Mechanism and Hydrogenic Baselines (`MullerQ2ShellMechanism.lean`)

#### 4.1.1 Monopole Shell Counting: $K(2K-1)$ vs. $K$

Consider a degenerate closed shell of $K \ge 1$ spatial orbitals ($2K$ spin orbitals at $q = 2$), excitation gap $\Delta > 0$, and monopole exchange matrix element $F_0 > 0$.

1. **Exact second-order (MP2-type) monopole doubles energy:** Summing over all ordered spatial pairs $(m, n) \in \{1, \dots, K\}^2$ with spin factor $2$ minus the diagonal same-spin exchange subtraction $\delta_{mn}$ yields
   $$\mathrm{mp2}^{\mathrm{mono}}_K(\Delta, F_0) \;=\; -\frac{1}{2\Delta} \sum_{m=1}^{K} \sum_{n=1}^{K} F_0 (2 F_0 - F_0\,\delta_{mn}) \;=\; -\frac{K(2K-1)\,F_0^2}{2\Delta},$$
   counting all $\binom{2K}{2} = K(2K-1)$ unordered spin-orbital pairs.
   *Lean anchor:* [`MullerQ2ShellMechanism.mp2Monopole_eq`](MullerQ2ShellMechanism.lean#L34).

2. **Physical-spin Müller monopole quadratic form:** Expanding $\sqrt{n_i n_j}$ around the closed shell yields $K$ decoupled quadratic wells in the orbital amplitudes $t_m$:
   $$\mathrm{M}^{\mathrm{mono}}_K(t) \;=\; \sum_{m=1}^{K}\left(2\Delta\, t_m^2 - 2 F_0 t_m\right) \;=\; -\frac{K F_0^2}{2\Delta} + \sum_{m=1}^{K} 2\Delta \left(t_m - \frac{F_0}{2\Delta}\right)^2.$$
   Its global minimum $\mathrm{M}^{\mathrm{mono,opt}}_K(\Delta, F_0) = -K F_0^2 / (2\Delta)$ is uniquely attained at $t_m = F_0 / (2\Delta) > 0$.
   *Lean anchors:* [`MullerQ2ShellMechanism.mullerMonopole_square`](MullerQ2ShellMechanism.lean#L57), [`MullerQ2ShellMechanism.mullerMonopole_lower`](MullerQ2ShellMechanism.lean#L66), [`MullerQ2ShellMechanism.mullerMonopoleOpt_eq`](MullerQ2ShellMechanism.lean#L71), [`MullerQ2ShellMechanism.mullerMonopole_minimum`](MullerQ2ShellMechanism.lean#L76).

3. **Shell-multiplicity deficit and $2K - 1$ ratio:** Taking the difference and ratio gives
   $$\mathrm{M}^{\mathrm{mono,opt}}_K - \mathrm{mp2}^{\mathrm{mono}}_K \;=\; \frac{K(K-1) F_0^2}{\Delta}, \qquad \frac{\mathrm{mp2}^{\mathrm{mono}}_K}{\mathrm{M}^{\mathrm{mono,opt}}_K} \;=\; 2K - 1.$$
   The deficit vanishes identically at $K = 1$ (explaining why helium, $1s^2$, is protected at leading order) and is strictly positive for every $K \ge 2$ (in particular $K = 3$, ratio $5$, for the $2p$ subshell of Neon).
   *Lean anchors:* [`MullerQ2ShellMechanism.monopole_muller_minus_mp2`](MullerQ2ShellMechanism.lean#L84), [`MullerQ2ShellMechanism.monopole_gap_zero_at_K1`](MullerQ2ShellMechanism.lean#L90), [`MullerQ2ShellMechanism.monopole_gap_pos_of_two_le`](MullerQ2ShellMechanism.lean#L95), [`MullerQ2ShellMechanism.monopole_mp2_ratio`](MullerQ2ShellMechanism.lean#L104).

#### 4.1.2 Resolvent Residual, Sylvester Equation, and High-$l$ Centrifugal Comparison

Three operator-theoretic tools formalize the structure behind the Sturmian $Z^0$-order lower bound:

1. **Non-Galerkin resolvent residual bound:** Let $L : E \to E$ be a symmetric linear operator on a real inner product space satisfying coercivity $2\Delta \|x\|^2 \le \langle x, Lx \rangle$ ($\Delta > 0$), with exact solution $L T_{\mathrm{exact}} = K$ and arbitrary trial $T_0$, residual $R := K - L T_0$. Setting $d := T_{\mathrm{exact}} - T_0$, one has $L d = R$ and the exact identity
   $$\langle K, T_{\mathrm{exact}} \rangle \;=\; 2\langle K, T_0 \rangle - \langle T_0, L T_0 \rangle + \langle R, d \rangle.$$
   Expanding $0 \le \|R - 2\Delta d\|^2 = \|R\|^2 - 4\Delta \langle R, d \rangle + 4\Delta^2 \|d\|^2$ and applying $2\Delta \|d\|^2 \le \langle R, d \rangle$ yields $\langle R, d \rangle \le \|R\|^2 / (2\Delta)$, hence
   $$\langle K, T_{\mathrm{exact}} \rangle \;\le\; 2\langle K, T_0 \rangle - \langle T_0, L T_0 \rangle + \frac{\|R\|^2}{2\Delta},$$
   and multiplying by $-(2l+1) \le 0$ gives the rigorous channel-$l$ lower bound for the Müller energy.
   *Lean anchors:* [`MullerQ2ShellMechanism.resolvent_identity`](MullerQ2ShellMechanism.lean#L119), [`MullerQ2ShellMechanism.resolvent_residual_upper`](MullerQ2ShellMechanism.lean#L134), [`MullerQ2ShellMechanism.resolvent_muller_lower`](MullerQ2ShellMechanism.lean#L157).

2. **Sylvester (Lyapunov) minimization and positive semidefiniteness:** For diagonal $D = \operatorname{diag}(d_a)$ with $d_a > 0$ and matrix $K$, the entrywise solution $X_{ab} = K_{ab}/(d_a + d_b)$ solves $DX + XD = K$ and globally minimizes $\sum_{a,b} [(d_a + d_b) X_{ab}^2 - 2 K_{ab} X_{ab}]$ at $-\sum_{a,b} K_{ab}^2 / (d_a + d_b)$. Moreover, if $K \succeq 0$, the Laplace integral representation
   $$x^\top X x \;=\; \int_0^\infty \sum_{a,b} \left(e^{-d_a t} x_a\right) K_{ab} \left(e^{-d_b t} x_b\right)\,\mathrm{d}t \;\ge\; 0$$
   proves $X \succeq 0$.
   *Lean anchors:* [`MullerQ2ShellMechanism.sylvester_equation`](MullerQ2ShellMechanism.lean#L179), [`MullerQ2ShellMechanism.sylvester_minimum`](MullerQ2ShellMechanism.lean#L187), [`MullerQ2ShellMechanism.sylvester_posSemidef`](MullerQ2ShellMechanism.lean#L216).

3. **Centrifugal comparison and inverse-fourth telescoping:** Whenever $l(l+1) \ge 2 n_{\max}^2$ ($n_{\max} \ge 1$) and $r > 0$, completing the square $(n_{\max}^2 - r)^2 / (2 n_{\max}^2 r^2) \ge 0$ gives
   $$\frac{l(l+1)}{4 r^2} \;\le\; \frac{l(l+1)}{2 r^2} - \frac{1}{r} + \frac{1}{2 n_{\max}^2}.$$
   For summing high-$l$ tail bounds, the elementary inequality $(x+1)^{-4} \le \frac{1}{3x^3} - \frac{1}{3(x+1)^3}$ ($x > 0$) telescopes to
   $$\sum_{l = L + 1}^{N} \frac{1}{l^4} \;\le\; \frac{1}{3 L^3} - \frac{1}{3 N^3} \;\le\; \frac{1}{3 L^3} \qquad (1 \le L \le N).$$
   *Lean anchors:* [`MullerQ2ShellMechanism.centrifugal_comparison`](MullerQ2ShellMechanism.lean#L261), [`MullerQ2ShellMechanism.high_l_telescoping`](MullerQ2ShellMechanism.lean#L296), [`MullerQ2ShellMechanism.high_l_sum_bound`](MullerQ2ShellMechanism.lean#L307).

#### 4.1.3 Exact Hydrogenic Slater–Condon Table and Neon/Li First-Order Arithmetic

Using exact rational antiderivatives on the radial triangle $r < s$ (`slaterTriangle`), the ten $n \le 2$ hydrogenic Slater–Condon integrals at unit charge are certified by kernel reduction (`decide +kernel`):

| Integral | Exact Value | Integral | Exact Value |
|---|---:|---|---:|
| $F^0(1s, 1s)$ | $5/8$ | $F^0(2s, 2s)$ | $77/512$ |
| $F^0(1s, 2s)$ | $17/81$ | $F^0(2s, 2p)$ | $83/512$ |
| $G^0(1s, 2s)$ | $16/729$ | $G^1(2s, 2p)$ | $45/512$ |
| $F^0(1s, 2p)$ | $59/243$ | $F^0(2p, 2p)$ | $93/512$ |
| $G^1(1s, 2p)$ | $112/2187$ | $F^2(2p, 2p)$ | $45/512$ |

*Lean anchor:* [`MullerQ2ShellMechanism.hydrogenic_slater_condon_table`](MullerQ2ShellMechanism.lean#L373).

Substituting these into the spin-summed $1s^2$-core functional $E_{\mathrm{M}}^{(1)}(x, y)$ (per-spin occupations $x$ in $2s$, $y$ in $2p$) gives the exact closed-shell Neon baseline and the Li-like open-shell control:

- **Neon closed shell ($x = y = 1$):** $E^{(0)}_{\mathrm{Ne}} = 2(-1/2) + 2(-1/8) + 6(-1/8) = -2$ and
  $$E^{(1)}_{\mathrm{Ne}} \;=\; E_{\mathrm{M}}^{(1)}(1, 1) \;=\; \frac{2455271}{279936} \;\approx\; 8.7708297611.$$
  *Lean anchors:* [`MullerQ2ShellMechanism.mullerN2Core_eq`](MullerQ2ShellMechanism.lean#L419), [`MullerQ2ShellMechanism.neon_closed_shell_agrees`](MullerQ2ShellMechanism.lean#L439), [`MullerQ2ShellMechanism.neon_first_order_energy_exact`](MullerQ2ShellMechanism.lean#L444), [`MullerQ2ShellMechanism.neon_zeroth_order_energy_exact`](MullerQ2ShellMechanism.lean#L448).
- **Li-like $1s^2 (2s/2p)^1$ active-space control:** The one-valence-electron FCI matrix is diagonal with levels $E_{\mathrm{Li}, 2s}^{(1)} = 5965/5832$ and $E_{\mathrm{Li}, 2p}^{(1)} = 57397/52488$, so $E_{\mathrm{FCI, Li}}^{(1)} = 5965/5832 \approx 1.022805$. By contrast, the admissible fractional occupation pair $(x, y) = (1/3, 1/18)$ (satisfying $2x + 6y = 1$) gives $E_{\mathrm{M}}^{(1)}(1/3, 1/18) \le 69746161/70543872 \approx 0.988692 < 5965/5832$, demonstrating why open-shell $n=2$ first-order Müller energies drop strictly below the frozen-shell FCI energy.
  *Lean anchors:* [`MullerQ2ShellMechanism.li_fci_levels_exact`](MullerQ2ShellMechanism.lean#L460), [`MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal`](MullerQ2ShellMechanism.lean#L488), [`MullerQ2ShellMechanism.li_fci_energy_exact`](MullerQ2ShellMechanism.lean#L502), [`MullerQ2ShellMechanism.li_fci_ground_energy`](MullerQ2ShellMechanism.lean#L507), [`MullerQ2ShellMechanism.li_muller_strictly_below_fci`](MullerQ2ShellMechanism.lean#L535).

---

### 4.2 Main Theorem: Certified Neon-Like Continuum Counterexample (`MullerQ2NeonContinuum.lean`)

Define the common baseline energy for $N = 10$ ($1s^2 2s^2 2p^6$):

$$\mathsf{common}(Z) \;:=\; -2 Z^2 + \frac{2455271}{279936}\,Z, \qquad \mathsf{scaledCore}(t) \;:=\; -2 + \frac{2455271}{279936}\,t \qquad (t = 1/Z).$$

We prove a two-sided envelope valid for all $Z \ge Z_{\min} = 10^6$:

$$E_{\mathrm{M}}(10, Z) \;\ge\; \mathsf{common}(Z) + \ell_0 - \frac{c_{\mathrm{M}}}{Z}, \qquad E_0(10, Z) \;\le\; \mathsf{common}(Z) + u_0 + \frac{c_{\mathrm{exact}}}{Z},$$

with exact rational constants:
- $\ell_0 = -158930174164427832766110690767692735475956005423983075203 / 10^{55} \approx -15.893017416442783\ \mathrm{Ha}$,
- $u_0 = -159059859242807194556875964707061147412986909069621506891 / 10^{55} \approx -15.905985924280719\ \mathrm{Ha}$,
- $\ell_0 - u_0 = 16210634797420223845659242421051492128862955704803961 / (1.25 \times 10^{54}) \approx 0.01296850783793618\ \mathrm{Ha}$,
- $\mathrm{gap}_{\mathrm{cert}} := (\ell_0 - u_0)/2 = 16210634797420223845659242421051492128862955704803961 / (2.5 \times 10^{54}) > 6484/10^6\ \mathrm{Ha}$,
- $c_{\mathrm{M}} = 6{,}050{,}000{,}000$, $c_{\mathrm{exact}} = 37{,}002$.

*Lean anchors:* [`MullerQ2NeonContinuum.loss_constants`](MullerQ2NeonContinuum.lean#L75), [`MullerQ2NeonContinuum.offset_constants`](MullerQ2NeonContinuum.lean#L86).

#### 4.2.1 Branch A: The 15-Step Müller Lower-Bound Chain

By convexity of $E_{\mathrm{M}}$ (encoded in `NeonContinuumModel.averaging`), averaging over simultaneous spatial rotations and spin reflections reduces the minimization to spherically symmetric, spin-unpolarized per-spin densities $0 \le \gamma \le \mathbb{1}$ with $\operatorname{Tr}\gamma = 5$. Candidates with scaled energy above $\mathsf{scaledCore}(t)$ trivially satisfy the lower bound (since $\ell_0 < 0$ and $c_{\mathrm{M}} > 0$). Thus assume $E_{\mathrm{M}}^{\mathrm{scaled}}(\gamma) \le \mathsf{scaledCore}(t)$ and $0 < t \le 10^{-6}$.

Let $P$ be the rank-5 hydrogenic core projection onto $\{1s, 2s, 2p_x, 2p_y, 2p_z\}$ (so $\operatorname{Tr}(TP) = 1 + 1/4 + 3(1/4) = 2$), $Q = \mathbb{1} - P$, $D = h_1 + 1/8$, $e := \operatorname{Tr}(Q\gamma Q) \in [0, 5]$, $\delta := \operatorname{Tr}(D(\gamma - P)) = \mathrm{costVirtual} + \mathrm{costCoreHoles}$, and $A := \gamma^{1/2} - P$.

- **Step 1 — Spectral gap & shifted kinetic form:**
  The core-hole cost is non-negative and on $Q$ the hydrogenic gap is $(-1/18) - (-1/8) = 5/72$, so $(5/72) e \le \mathrm{costVirtual} \le \delta$. Hence
  $$\delta \ge 0, \qquad e \le \frac{72}{5}\delta < 15\delta, \qquad \frac{T}{4} - \frac{7}{8} \le h_1 - \left(-\frac{1}{8}\right) = D.$$
  *Lean anchors:* [`MullerQ2NeonContinuum.spectral_gap`](MullerQ2NeonContinuum.lean#L115), [`MullerQ2NeonContinuum.shifted_kinetic_form`](MullerQ2NeonContinuum.lean#L120).

- **Step 2 — Localization norms:**
  From $\|\gamma - P\|_1 \le 2e + 2\sqrt{5e}$ and $e \le 5$ (so $e \le \sqrt{5e}$), $\|A\|_{\mathrm{HS}}^2 \le 2e \le 30\delta$, $\|\nabla Q A\|_{\mathrm{HS}}^2 \le 4\delta + \frac{7}{2}e \le 56.5\delta \le 64\delta$, and $\|\nabla P A\|_{\mathrm{HS}}^2 \le 2\|A\|_{\mathrm{HS}}^2 \le 60\delta \le 64\delta$:
  $$\|\gamma - P\|_1 \le 4\sqrt{5e} \le 36\sqrt{\delta}, \qquad \|A\|_{\mathrm{HS}} \le 6\sqrt{\delta}, \qquad \|\nabla A\|_{\mathrm{HS}} \le 8\sqrt{\delta} + 8\sqrt{\delta} = 16\sqrt{\delta}.$$
  *Lean anchors:* [`MullerQ2NeonContinuum.localization_norms`](MullerQ2NeonContinuum.lean#L127), [`MullerQ2NeonContinuum.trace_sqrt_bound`](MullerQ2NeonContinuum.lean#L145).

- **Step 3 — Core Coulomb bounds:**
  Translated Hardy on the rank-5 core with $\operatorname{Tr}(TP) = 2$ gives $\|V_P\|_\infty \le 2\sqrt{5\cdot 2} = 2\sqrt{10} \le 7$ and $\|K_P\|_{\mathrm{op}} \le \|K_P\|_{\mathrm{HS}} \le 2\sqrt{2} \le 3$.
  *Lean anchor:* [`MullerQ2NeonContinuum.core_coulomb`](MullerQ2NeonContinuum.lean#L151).

- **Step 4 — Prelocalization:**
  Expanding the scaled energy difference $\Delta E = E_{\mathrm{M}}^{\mathrm{scaled}}(\gamma) - \mathsf{scaledCore}(t) \le 0$ at $P$:
  $$0 \;\ge\; 2\delta + t\,(4 j_{\mathrm{cross}} + 2 j_{\mathrm{quad}} - 2 x_{\mathrm{cross}} - x_{\mathrm{quad}}),$$
  where $|j_{\mathrm{cross}}| \le 7\|\gamma - P\|_1 \le 252\sqrt{\delta}$, $j_{\mathrm{quad}} \ge 0$, $|x_{\mathrm{cross}}| \le 3\|A\|_{\mathrm{HS}} \le 18\sqrt{\delta}$, and $x_{\mathrm{quad}} \le 2\|A\|_{\mathrm{HS}}\|\nabla A\|_{\mathrm{HS}} \le 192\delta$. Collecting coefficients ($4\cdot 7\cdot 36 + 2\cdot 3\cdot 6 = 1044$ and $2\cdot 6\cdot 16 = 192$) yields
  $$2\delta \;\le\; t\left(1044\sqrt{\delta} + 192\,\delta\right).$$
  *Lean anchor:* [`MullerQ2NeonContinuum.prelocalization`](MullerQ2NeonContinuum.lean#L167).

- **Step 5 — Quadratic localization & spectral cut:**
  For $0 < t \le 10^{-6}$, we have $192 t \le 1$, so $\delta \le 1044 t \sqrt{\delta}$, whence $\sqrt{\delta} \le 1044 t \le 1100 t$ and
  $$\delta \;\le\; 1100^2 t^2 \;=\; 1{,}210{,}000\,t^2.$$
  Since $1{,}210{,}000\,t \le 2$ for $t \le 10^{-6}$, we immediately obtain $\delta \le 2t$ and $\delta^2 \le 2 t \delta$. Furthermore, $e \le 15\delta \le 15 \cdot 1.21 \times 10^{-6} < 1/8$, so $\|\gamma - P\|_{\mathrm{op}} \le \|\gamma - P\|_{\mathrm{HS}} \le \sqrt{2e} < 1/2$.
  *Lean anchors:* [`MullerQ2NeonContinuum.prelocalization_quadratic`](MullerQ2NeonContinuum.lean#L187), [`MullerQ2NeonContinuum.localized_quadratic_loss`](MullerQ2NeonContinuum.lean#L209), [`MullerQ2NeonContinuum.localized_spectral_cut`](MullerQ2NeonContinuum.lean#L217).

- **Step 6 — Ky Fan rounding & angular multiplicities:**
  Define the spectral projection $R := \mathbb{1}_{(1/2, 1]}(\gamma)$ and write $\gamma = R - H + B$ with hole trace $\eta = \operatorname{Tr}(H) = \operatorname{Tr}(B)$. Because $\|\gamma - P\|_{\mathrm{op}} < 1/2$, both sector compressions between $P$ and $R$ are injective in every angular channel $l$, forcing $R$ to carry the exact core angular multiplicities $(2, 1, 0, 0, \dots)$ for $(l=0, 1, \ge 2)$. By Ky Fan's principle, $\eta \le e < 1/8$, so $1 - \eta \ge 1/2$. With $w = \operatorname{Tr}(D(R - P))$ satisfying $(1 - \eta)w \le \delta$, $(5/72)e_R \le w$, and $\mathrm{kinetic}_Q / 4 - (7/8)e_R \le w$:
  $$\eta \le 15\delta, \qquad w \le 2\delta, \qquad e_R \le 30\delta, \qquad \operatorname{Tr}(TQRQ) \le 113\delta.$$
  *Lean anchors:* [`MullerQ2NeonContinuum.rounding`](MullerQ2NeonContinuum.lean#L231), [`MullerQ2NeonContinuum.rounding_angular_multiplicities`](MullerQ2NeonContinuum.lean#L246).

- **Step 7 — Rounding norms:**
  Setting $b := B^{1/2}$ and using $\sqrt{\delta} \le 1100 t \le 1.1 \times 10^{-3}$, the bounds from Step 6 yield:
  $$\|R - P\|_{\mathrm{HS}} \le 8\sqrt{\delta}, \qquad \|\nabla R\|_{\mathrm{HS}} < 3, \qquad \|\nabla(R - P)\|_{\mathrm{HS}} \le 19\sqrt{\delta}, \qquad \|b\|_{\mathrm{HS}} \le 4\sqrt{\delta}, \qquad \|\nabla b\|_{\mathrm{HS}} \le 8\sqrt{\delta}.$$
  *Lean anchor:* [`MullerQ2NeonContinuum.rounding_norms`](MullerQ2NeonContinuum.lean#L255).

- **Step 8 — Exchange monotonicity:**
  In the natural-orbital basis of $\gamma$, every core occupation satisfies $\sqrt{n_i} \le 1$ while virtual amplitudes equal $\sqrt{n_i} = b_i$. Because pair-Coulomb exchange weights $(ij \mid ji) \ge 0$ are non-negative, rounding the core square-root amplitudes upward from $\sqrt{n_i}$ to $1$ can only increase $\mathcal{X}$, i.e.,
  $$\mathcal{X}(\gamma^{1/2}, \gamma^{1/2}) \;\le\; \mathcal{X}(R + b, R + b).$$
  *Lean anchor:* [`MullerQ2NeonContinuum.exchange_monotonicity`](MullerQ2NeonContinuum.lean#L277).

- **Step 9 — Virtual projection & compression identity:**
  Set $U := Q b Q$. In any unital ring $A$ with complementary idempotents $P + Q = 1$, $P^2 = P$, $Q^2 = Q$, we have the purely algebraic identity (requiring only `propext` in Lean):
  $$Q b^2 Q - (Q b Q)^2 \;=\; (Q b P)(P b Q),$$
  showing $Q B Q - U^2 \succeq 0$ and therefore $\operatorname{Tr}(D U^2) \le \operatorname{Tr}(Q D B)$. Since $D \ge -3/8$ on $P$ with leakage at most $e_R \eta$ and $\operatorname{Tr}(D H) \le w \eta$:
  $$2\operatorname{Tr}(D B) - 2\operatorname{Tr}(D H) \;\ge\; 2\operatorname{Tr}(D U^2) - 400\delta^2, \qquad \|b - Q b Q\|_{\mathrm{HS}} \le 2\sqrt{e_R\eta} \le 43\delta.$$
  *Lean anchors:* [`MullerQ2NeonContinuum.virtual_projection_identity`](MullerQ2NeonContinuum.lean#L292), [`MullerQ2NeonContinuum.virtual_projection`](MullerQ2NeonContinuum.lean#L303).

- **Step 10 — Virtual remainder bookkeeping:**
  Since $\|\nabla R\|_{\mathrm{HS}} < 3$, translated Hardy gives $\|V_R\|_\infty \le 2\sqrt{5 \cdot 3^2} \le 14$. Combined with $\delta^2 \le 2t\delta$, the direct cross loss is $\le 4\cdot 14\cdot 15\,\delta = 840\delta$, the exchange cross perturbation is $\le (2\cdot 19\cdot 4 + 3\cdot 43)\delta = 281\delta$, the pure virtual exchange is $\mathcal{X}(b,b) \le 2\cdot 4\cdot 8\,\delta = 64\delta$, and the one-body compression error is $\le 400\delta^2 \le 800 t\delta$. Summing gives
  $$400\delta^2 + t(-4 j_{\mathrm{cross}} - 2 j_{\mathrm{quad}} + 2\,\mathrm{crossDiff} + x_B) \;\le\; (800 + 840 + 2\cdot 281 + 64)\,t\delta \;=\; 2266\,t\delta.$$
  *Lean anchor:* [`MullerQ2NeonContinuum.virtual_remainder`](MullerQ2NeonContinuum.lean#L322).

- **Step 11 — Virtual (Lyapunov) square completion:**
  For the positive semidefinite Lyapunov bilinear form $B(u, u) = 2\operatorname{Tr}(D U^2)$ on $Q$ with resolvent response $r$ satisfying $B(r, u) = k_U = \operatorname{Tr}(K_P U)$ and $B(r, r) = m = \langle K_Q, L^{-1} K_Q \rangle$, expanding $B(u - t r, u - t r) \ge 0$ gives
  $$2\operatorname{Tr}(D U^2) - 2t\,\operatorname{Tr}(K_P U) \;\ge\; -t^2 m.$$
  *Lean anchor:* [`MullerQ2NeonContinuum.virtual_square_completion`](MullerQ2NeonContinuum.lean#L368).

- **Step 12 — Singles projection identities:**
  Let $Y := Q R P$. For any idempotents $P, Q, R$ in a ring $A$ with $P + Q = 1$, two purely algebraic identities (again using `propext` alone) hold:
  $$Q R Q - (Q R P)(P R Q) \;=\; (Q R Q)^2, \qquad P(1 - R)P - (P R Q)(Q R P) \;=\; \big(P(1-R)P\big)^2.$$
  Pairing these positive operator differences with $D|_Q \ge 0$ and $(-D)|_P \ge 0$ bounds the rounded one-body cost from below by the singles excitation form: $y_{\mathrm{cost}} \le r_{\mathrm{cost}}$.
  *Lean anchors:* [`MullerQ2NeonContinuum.singles_projection_identity`](MullerQ2NeonContinuum.lean#L377), [`MullerQ2NeonContinuum.singles_projection`](MullerQ2NeonContinuum.lean#L409).

- **Step 13 — Singles remainder bookkeeping:**
  With $\|V_P\|_\infty \le 7$, $\|K_P\|_{\mathrm{op}} \le 3$, and diagonal block trace norm $\le 2 e_R \le 60\delta$, the diagonal Fock term satisfies $-2\,\mathrm{fockDiagonal} \le 2(2\cdot 7 + 3)(60\delta) = 2040\delta$, and the quadratic exchange is $\le 2(8\sqrt{\delta})(19\sqrt{\delta}) = 304\delta$. Hence the singles loss is bounded by
  $$2(y_{\mathrm{cost}} - r_{\mathrm{cost}}) + t(-2\,\mathrm{fockDiagonal} + x_{\mathrm{quad}} - 2 j_{\mathrm{quad}}) \;\le\; (2040 + 304)\,t\delta \;=\; 2344\,t\delta.$$
  *Lean anchor:* [`MullerQ2NeonContinuum.singles_remainder`](MullerQ2NeonContinuum.lean#L416).

- **Step 14 — Singles square completion:**
  Applying $B(y + t r, y + t r) \ge 0$ to the positive shifted Fock form $B(y, y) = y_{\mathrm{cost}}$ with response $B(r, y) = \mathrm{force}$ and $s = -2 B(r, r) \le 0$ gives
  $$2 y_{\mathrm{cost}} + 4t\,\mathrm{force} \;\ge\; t^2 s.$$
  *Lean anchor:* [`MullerQ2NeonContinuum.singles_square_completion`](MullerQ2NeonContinuum.lean#L440).

- **Step 15 — Sturmian $Z^0$-order offsets, angular tail, and scaled Müller lower bound:**
  The virtual magnitude $m$ is decomposed across three angular-momentum regions:
  - **Region I ($l = 0, \dots, 14$):** 16-function Sturmian Galerkin lower bound (`mullerVariationalLower`) minus non-Galerkin resolvent residual (`mullerResidualUpper`).
  - **Region II ($15 \le l \le 100$):** Exact rational Hardy sum (`finiteAngularUpper`).
  - **Region III ($l > 100$):** Channel $l = j + 101$ obeys the Hardy–centrifugal bound
    $$c_j \;\le\; \frac{8 \cdot 3 \cdot (45/2)}{(j + 101)(j + 102)(2(j + 101) - 1)^2}.$$
    Using $2l - 1 \ge (2 - 1/101)l$ for $l \ge 101$, $l(l+1) \ge l^2$, and the telescoping majorant $1/l^4 \le \frac{1}{3(l-1)^3} - \frac{1}{3 l^3}$ gives the exact rational infinite tail
    $$\sum_{j=0}^{\infty} c_j \;\le\; \frac{8 \cdot 3 \cdot (45/2)}{3 (2 - 1/101)^2 \cdot 100^3} \;=\; \frac{10201}{224450000} \;\approx\; 4.5449 \times 10^{-5}\ \mathrm{Ha}.$$
  Combining the three regions certifies $\ell_0 \le s - m$. Finally, since $2266 + 2344 = 4610 \le 5000$ and $\delta \le 1100^2 t^2$, the total $O(t^3)$ loss is bounded by $c_{\mathrm{M}} t^3$ with $c_{\mathrm{M}} = 5000 \cdot 1100^2 = 6{,}050{,}000{,}000$. Rescaling by $Z^2$ and taking the infimum over all $\gamma$ yields:
  $$E_{\mathrm{M}}(10, Z) \;\ge\; \mathsf{common}(Z) + \ell_0 - \frac{c_{\mathrm{M}}}{Z} \qquad (Z \ge 10^6).$$
  *Lean anchors:* [`MullerQ2NeonContinuum.angular_tail_constant`](MullerQ2NeonContinuum.lean#L450), [`MullerQ2NeonContinuum.angular_tail_sum`](MullerQ2NeonContinuum.lean#L466), [`MullerQ2NeonContinuum.muller_sturmian_offsets`](MullerQ2NeonContinuum.lean#L531), [`MullerQ2NeonContinuum.muller_angular_tail`](MullerQ2NeonContinuum.lean#L544), [`MullerQ2NeonContinuum.muller_lower_scaled`](MullerQ2NeonContinuum.lean#L553), [`MullerQ2NeonContinuum.NeonContinuumModel.muller_lower`](MullerQ2NeonContinuum.lean#L1042).

#### 4.2.2 Branch B: The Exact-Energy Upper Bound (Steps 16–17)

Let $\Psi_{\mathrm{trial}} = \Phi_0 + t \chi$ ($\chi \perp \Phi_0$) be the finite Sturmian Hylleraas trial wave function with squared norm increment $n = \|\chi\|^2$, one-body excitation cost $d = \langle \chi, (H_0 - E^{(0)})\chi \rangle$, Coulomb overlap $\mathrm{cross} = 2\operatorname{Re}\langle \Phi_0, W \chi \rangle$, Hylleraas functional value $A = d + \mathrm{cross}$, and trial interaction $W = \langle \chi, W \chi \rangle$.

- **Step 16 — Ten-electron Hardy pair bound:**
  Summing ten one-body bounds $h_1 \ge T/4 - 1$ and subtracting $E^{(0)} = -2$ shifts $-10 n$ to $-8 n$:
  $$\frac{1}{4} T_{\mathrm{tot}} - 8 n \;\le\; d \;\implies\; \frac{9}{2} T_{\mathrm{tot}} \;\le\; 18 d + 144 n.$$
  Because each of the $10$ electrons has $9$ distinct partners and each pair satisfies $W_{ij} \le n + (T_i + T_j)/2$ by translated Hardy, halving the ordered pair sum gives
  $$W \;=\; \frac{1}{2}\sum_{i \neq j} W_{ij} \;\le\; 45 n + \frac{9}{2} T_{\mathrm{tot}} \;\le\; 189 n + 18 d.$$
  *Lean anchors:* [`MullerQ2NeonContinuum.shifted_ten_electron_form`](MullerQ2NeonContinuum.lean#L573), [`MullerQ2NeonContinuum.exact_trial_interaction_bound`](MullerQ2NeonContinuum.lean#L579), [`MullerQ2NeonContinuum.ten_electron_pair_bound`](MullerQ2NeonContinuum.lean#L586).

- **Step 17 — Exact trial Rayleigh quotient & $c_{\mathrm{exact}} = 37{,}002$:**
  Expanding the unscaled Rayleigh quotient of $\Phi_0 + (1/Z)\chi$ gives the exact algebraic identity:
  $$Z^2 \frac{E^{(0)} + t^2(d + E^{(0)} n) + t(E^{(1)} + t\,\mathrm{cross} + t^2 W)}{1 + t^2 n} \;=\; \mathsf{common}(Z) + \frac{A + t(W - E^{(1)} n)}{1 + t^2 n}.$$
  For $0 \le t \le 1$, $n \ge 0$, $E^{(1)} \ge 0$, and $W \le B$, clearing the positive denominator $1 + t^2 n$ gives
  $$\frac{A + t(W - E^{(1)} n)}{1 + t^2 n} \;\le\; A + t\big(B + |A|\,n\big).$$
  Evaluating with the registered Sturmian trial endpoints ($n \le 179.182066\ldots$, $d \le 15.905986\ldots$, $A \le u_0 < 0$, $|A| \le 15.905986\ldots$) verifies $189 n + 18 d + |A| n \le 37{,}002 = c_{\mathrm{exact}}$ by exact rational arithmetic, yielding:
  $$E_0(10, Z) \;\le\; \mathsf{common}(Z) + u_0 + \frac{37{,}002}{Z} \qquad (Z \ge 10^6).$$
  *Lean anchors:* [`MullerQ2NeonContinuum.trial_receipt_constants`](MullerQ2NeonContinuum.lean#L648), [`MullerQ2NeonContinuum.exact_trial_certificate`](MullerQ2NeonContinuum.lean#L659), [`MullerQ2NeonContinuum.trial_rayleigh_identity`](MullerQ2NeonContinuum.lean#L690), [`MullerQ2NeonContinuum.normalized_offset_upper`](MullerQ2NeonContinuum.lean#L711), [`MullerQ2NeonContinuum.exact_trial_rayleigh_upper`](MullerQ2NeonContinuum.lean#L736), [`MullerQ2NeonContinuum.NeonContinuumModel.exact_upper`](MullerQ2NeonContinuum.lean#L1062).

#### 4.2.3 Join (Step 18): Arithmetic Closure and Cutoff $Z_0$

Subtracting Branch B from Branch A for $Z \ge 10^6$ gives
$$E_{\mathrm{M}}(10, Z) - E_0(10, Z) \;\ge\; (\ell_0 - u_0) - \frac{c_{\mathrm{M}} + c_{\mathrm{exact}}}{Z}.$$
Exact rational arithmetic verifies that $Z_0 = 933{,}035{,}176{,}847$ is the exact integer ceiling of $(c_{\mathrm{M}} + c_{\mathrm{exact}}) / \mathrm{gap}_{\mathrm{cert}}$:
$$\mathrm{gap}_{\mathrm{cert}} \cdot (Z_0 - 1) \;<\; 6{,}050{,}037{,}002 \;\le\; \mathrm{gap}_{\mathrm{cert}} \cdot Z_0.$$
Hence for every real (or integer) $Z \ge Z_0$, $(c_{\mathrm{M}} + c_{\mathrm{exact}})/Z \le \mathrm{gap}_{\mathrm{cert}} = (\ell_0 - u_0)/2$, leaving
$$E_{\mathrm{M}}(10, Z) - E_0(10, Z) \;\ge\; \mathrm{gap}_{\mathrm{cert}} \;>\; \frac{6484}{10^6} \;>\; 0.$$
*Lean anchors:* [`MullerQ2NeonContinuum.finite_charge_cutoff`](MullerQ2NeonContinuum.lean#L1081), [`MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof`](MullerQ2NeonContinuum.lean#L1086), [`MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat`](MullerQ2NeonContinuum.lean#L1105), [`MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic`](MullerQ2NeonContinuum.lean#L1110), [`MullerQ2NeonContinuum.neon_continuum_model_nonvacuous`](MullerQ2NeonContinuum.lean#L1383).

---

### 4.3 Companion Theorem I: Two-Sided Continuum Disproof of CHF (`CHFContinuumDisproof.lean`)

#### 4.3.1 Occupation Algebra, Functional Ordering, and Single-Site Self-Interaction

Let $w(n) := \sqrt{n(1-n)}$ (`chfWeight`). For $n \in [0, 1]$, we have $n^2 + w(n)^2 = n$ and $n \le \sqrt{n}$. By Cauchy–Schwarz on $(x, w(x))$ and $(y, w(y))$,
$$x y \;\le\; x y + w(x) w(y) \;\le\; \sqrt{x}\,\sqrt{y} \qquad (x, y \in [0, 1]),$$
which directly implies the universal finite-rank ordering $E_{\mathrm{M}}[\gamma] \le E_{\mathrm{CHF}}[\gamma] \le E_{\mathrm{HF}}[\gamma]$ whenever all exchange integrals $K_{ij} \ge 0$. For a single spatial orbital of total occupation $\rho \in (0, 1)$ shared equally between $\uparrow$ and $\downarrow$ (so each spin occupation is $\rho/2$) and on-site Coulomb repulsion $J > 0$, the net interaction energy in CHF is strictly negative:
$$\frac{\rho^2}{2} J - \left(\frac{\rho}{2}\right)^2 J - w\!\left(\frac{\rho}{2}\right)^2 J \;=\; \frac{\rho(\rho - 1)}{2} J \;<\; 0.$$
This self-interaction over-subtraction at fractional occupation is the root cause of every sub-$E_0$ CHF counterexample below.
*Lean anchors:* [`CHFContinuumDisproof.occupation_split`](CHFContinuumDisproof.lean#L24), [`CHFContinuumDisproof.occupation_polynomial`](CHFContinuumDisproof.lean#L29), [`CHFContinuumDisproof.occupation_le_sqrt`](CHFContinuumDisproof.lean#L31), [`CHFContinuumDisproof.finite_rank_functional_ordering`](CHFContinuumDisproof.lean#L60), [`CHFContinuumDisproof.single_site_self_interaction`](CHFContinuumDisproof.lean#L75), [`CHFContinuumDisproof.single_site_self_interaction_neg`](CHFContinuumDisproof.lean#L81).

#### 4.3.2 IMS Localization Identity and Hydrogenic Radial Integrals

1. **IMS partition of unity:** For differentiable functions $c_1^2 + c_2^2 = 1$ (specifically $c_1 = \cos\theta$, $c_2 = \sin\theta$), differentiation gives $c_1 c_1' + c_2 c_2' = 0$, eliminating the cross terms pointwise and upon integration over any measure space $(X, \mu)$:
   $$\frac{1}{2}\big(|\nabla(\cos\theta\, f)|^2 + |\nabla(\sin\theta\, f)|^2\big) + w\big((\cos\theta\, f)^2 + (\sin\theta\, f)^2\big) \;=\; \frac{1}{2}|\nabla f|^2 + w f^2 + \frac{1}{2} f^2 |\nabla \theta|^2.$$
   Choosing $\theta$ linear across a transition slab of half-width $L$ gives $|\nabla \theta|^2 \le (\pi / (4L))^2$. Combining one-centre hydrogenic lower bounds $-\mathrm{mass}_i/2$, remote nuclear attraction bounds $\mathrm{mass}_i/(R/2 - L)$, and non-negative repulsion inside [`HydrogenIMSData`](CHFContinuumDisproof.lean#L155) yields, for $N$ electrons,
   $$E_0 \;\ge\; N \cdot \mathrm{imsLower}(R, L) \;=\; N\left(-\frac{1}{2} - \frac{1}{R/2 - L} - \frac{\pi^2}{32 L^2}\right) \;\ge\; N\left(-\frac{1}{2} - \frac{1}{R/2 - L} - \frac{(22/7)^2}{32 L^2}\right),$$
   using $\pi < 22/7$.
   *Lean anchors:* [`CHFContinuumDisproof.ims_gradient_identity`](CHFContinuumDisproof.lean#L91), [`CHFContinuumDisproof.ims_differentiated_partition`](CHFContinuumDisproof.lean#L101), [`CHFContinuumDisproof.ims_trigonometric_gradient`](CHFContinuumDisproof.lean#L112), [`CHFContinuumDisproof.ims_trigonometric_partition_derivatives`](CHFContinuumDisproof.lean#L122), [`CHFContinuumDisproof.ims_pointwise_quadratic_form`](CHFContinuumDisproof.lean#L131), [`CHFContinuumDisproof.ims_integrated_quadratic_form`](CHFContinuumDisproof.lean#L193), [`CHFContinuumDisproof.hydrogen_ims_lower`](CHFContinuumDisproof.lean#L173), [`CHFContinuumDisproof.pi_lt_twenty_two_sevenths`](CHFContinuumDisproof.lean#L293), [`CHFContinuumDisproof.ims_rational_lower`](CHFContinuumDisproof.lean#L299).

2. **Exact improper radial integrals in Lean:** From the Gamma-function identity $\int_0^\infty r^n e^{-kr}\,\mathrm{d}r = n! / k^{n+1}$ ($k > 0$), Lean proves directly:
   $$J_{1s,1s} \;=\; \int_0^\infty \left(4 r e^{-2r} - 4 r^2 e^{-4r} - 4 r e^{-4r}\right)\mathrm{d}r \;=\; \frac{5}{8},$$
   $$d \;=\; \frac{1}{9}\left(\frac{\int_0^\infty r^5 e^{-3r}\,\mathrm{d}r}{3/2} + \frac{\int_0^\infty r^4 e^{-3r}\,\mathrm{d}r}{(3/2)^2}\right) \;=\; \frac{112}{6561}.$$
   *Lean anchors:* [`CHFContinuumDisproof.hydrogen_radial_moment`](CHFContinuumDisproof.lean#L211), [`CHFContinuumDisproof.hydrogen_1s_direct_radial_integral`](CHFContinuumDisproof.lean#L225), [`CHFContinuumDisproof.hydrogen_transition_radial_integral`](CHFContinuumDisproof.lean#L253).

#### 4.3.3 Subcase A: Stretched $\mathrm{H}_2^+$ ($E_{\mathrm{CHF}} < E_0$)

Take the Coleman-admissible opposite-spin ensemble 1-RDM
$$\gamma \;=\; \frac{1}{2}|1s_L \uparrow\rangle\langle 1s_L \uparrow| + \frac{1}{2}|1s_R \downarrow\rangle\langle 1s_R \downarrow|.$$
Because the two spin orbitals have opposite spins, inter-site exchange vanishes identically; because each has occupation $1/2$, $w(1/2)^2 = 1/4 = (1/2)^2$, so the CHF correction doubles the on-site exchange subtraction. With $J_{LL} = 5/8$, $\mathrm{stoAttraction}(R) = 1/R - (1 + 1/R)e^{-2R}$, and $\mathrm{stoDirect}(R) = 1/R - e^{-2R}(1/R + 11/8 + 3R/4 + R^2/6)$,
$$E_{\mathrm{trial}}(R) \;=\; -\frac{1}{2} - \frac{5}{32} - \frac{3}{4R} + e^{-2R}\left(\frac{21}{32} + \frac{3}{4R} - \frac{3R}{16} - \frac{R^2}{24}\right) \;<\; -\frac{21}{32} - \frac{3}{4R} \qquad (R \ge 4).$$
Comparing against $\mathrm{imsRationalLower}(R, L)$ certifies strictly positive gaps $E_0 - E_{\mathrm{CHF}} > 0$ at five separations:

| $R$ | Localization half-width $L$ | Certified lower bound on $\mathrm{imsLower}(R,L) - E_{\mathrm{trial}}(R)$ (Ha) | Lean FQN |
|---:|---:|---:|---|
| $20$ | $386/125$ | $131708237 / 7884868320 \approx 0.016704$ | [`CHFContinuumDisproof.sto_ims_gap_20`](CHFContinuumDisproof.lean#L311) |
| $24$ | $707/200$ | $29633357279 / 663455575888 \approx 0.044665$ | [`CHFContinuumDisproof.sto_ims_gap_24`](CHFContinuumDisproof.lean#L315) |
| $32$ | $4369/1000$ | $107971667674057 / 1392474320506752 \approx 0.077539$ | [`CHFContinuumDisproof.sto_ims_gap_32`](CHFContinuumDisproof.lean#L319) |
| $48$ | $5873/1000$ | $211289472720437 / 1960748946993088 \approx 0.107760$ | [`CHFContinuumDisproof.sto_ims_gap_48`](CHFContinuumDisproof.lean#L323) |
| $64$ | $904/125$ | $12169 / 100000 = 0.121690$ | [`CHFContinuumDisproof.sto_ims_gap_64`](CHFContinuumDisproof.lean#L327) |

*Lean anchors:* [`CHFContinuumDisproof.sto_spin_trial_expansion`](CHFContinuumDisproof.lean#L270), [`CHFContinuumDisproof.sto_trial_formula`](CHFContinuumDisproof.lean#L276), [`CHFContinuumDisproof.sto_trial_strict_upper`](CHFContinuumDisproof.lean#L282), [`CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof`](CHFContinuumDisproof.lean#L346), [`CHFContinuumDisproof.chf_h2plus_continuum_at_twenty`](CHFContinuumDisproof.lean#L365).

#### 4.3.4 Subcase B: Single Neutral Hydrogen Atom ($N = 1, Z = 1$)

Mix $1s$ ($e_a = -1/2$) and $2p_z$ ($e_b = -1/8$) symmetrically across spins with occupations $a = (1-\delta)/2$ and $b = \delta/2$ per spin ($\delta \in [0, 1]$). Expanding the CHF energy gives
$$E_{\mathrm{trial}}(\delta) \;=\; (1-\delta)e_a + \delta e_b + \delta(1-\delta)\left(J_{ab} - \frac{J_{aa} + J_{bb}}{2}\right) - 2\left(\frac{(1-\delta)\delta}{4} + w(a)w(b)\right)K.$$
By Coulomb positivity on $\rho_a - \rho_b$, $2 J_{ab} \le J_{aa} + J_{bb}$, so the direct term is $\le 0$. Choosing $\delta = 1/10000$ yields $2 w(a) w(b) \ge 1/200$, and using $K = d = 112/6561 > 1/64$ gives
$$E_{\mathrm{trial}}\!\left(\frac{1}{10000}\right) \;\le\; -\frac{1}{2} + \frac{3}{80000} - \frac{1}{12800} \;=\; -\frac{320026}{640000} \;<\; -\frac{50004}{100000} \;<\; -\frac{1}{2} \;=\; E_0(\mathrm{H}).$$
*Lean anchors:* [`CHFContinuumDisproof.hydrogen_trial_expansion`](CHFContinuumDisproof.lean#L384), [`CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper`](CHFContinuumDisproof.lean#L423), [`CHFContinuumDisproof.neutral_hydrogen_exact_ground`](CHFContinuumDisproof.lean#L431), [`CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof`](CHFContinuumDisproof.lean#L439).

#### 4.3.5 Subcase C: Strictly Neutral $\mathrm{H}_2$ at $R = 200{,}000$

To construct an electrically neutral two-electron molecule with strictly disjoint orbital supports on two centres separated by $R = 200{,}000$, multiply hydrogenic $1s$ and $2p_z$ by a radial cutoff equal to $1$ for $r \le 64$ and linear to $0$ at $r = 65$:
1. **Exact radial survival tails:** Integrating by parts via `radial_survival_integral` certifies
   $$\int_{64}^\infty 4 r^2 e^{-2r}\,\mathrm{d}r \;=\; (1 + 128 + 8192)e^{-128}, \qquad \int_{64}^\infty \frac{r^4 e^{-r}}{24}\,\mathrm{d}r \;=\; \left(1 + 64 + \frac{64^2}{2} + \frac{64^3}{6} + \frac{64^4}{24}\right)e^{-64}.$$
   From $e > 8/3$ (so $e^{-n} \le (3/8)^n$), both tails are strictly below $10^{-18}$.
   *Lean anchors:* [`CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral`](CHFContinuumDisproof.lean#L502), [`CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral`](CHFContinuumDisproof.lean#L522), [`CHFContinuumDisproof.exp_neg_nat_upper`](CHFContinuumDisproof.lean#L530), [`CHFContinuumDisproof.hydrogen_cutoff_tail_bounds`](CHFContinuumDisproof.lean#L540).
2. **Cutoff perturbation & exchange preservation:** Each truncated orbital shifts in one-body energy by at most $10^{-18}\ \mathrm{Ha}$ and in $L^2$ norm by at most $2 \times 10^{-9}$. By translated Hardy, the truncated transition exchange satisfies $|K_{\mathrm{cut}} - 112/6561| \le 4(2\times 10^{-9}) + 4(2\times 10^{-9}) = 1.6 \times 10^{-8}$, preserving $K_{\mathrm{cut}} \ge 1/64$ because $112/6561 > 1/64$. Hence each single-centre site has CHF energy $\le -500040624999999999 / 10^{18}\ \mathrm{Ha}$.
   *Lean anchors:* [`CHFContinuumDisproof.hydrogen_cutoff_errors`](CHFContinuumDisproof.lean#L569), [`CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth`](CHFContinuumDisproof.lean#L599), [`CHFContinuumDisproof.hydrogen_cutoff_exchange_lower`](CHFContinuumDisproof.lean#L601), [`CHFContinuumDisproof.cutoff_hydrogen_site_upper`](CHFContinuumDisproof.lean#L626).
3. **Intersite separation & IMS closure:** Since both sites are supported inside balls of radius $65$, the triangle inequality gives $|\mathbf{x} - \mathbf{y}|^{-1} \le 1/(200{,}000 - 130)$ (`neutral_h2_intersite_kernel`), while intersite exchange vanishes and cross nuclear attraction is $\le 0$. Comparing against $2\,\mathrm{imsRationalLower}(200{,}000, 50{,}000)$ certifies
   $$E_0(\mathrm{H}_2) - E_{\mathrm{CHF}}(\mathrm{H}_2) \;\ge\; \frac{17749240953649020637}{489681500000000000000000} \;\approx\; 3.62465 \times 10^{-5}\ \mathrm{Ha} \;>\; 0.$$
   *Lean anchors:* [`CHFContinuumDisproof.neutral_h2_intersite_kernel`](CHFContinuumDisproof.lean#L638), [`CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof`](CHFContinuumDisproof.lean#L660), [`CHFContinuumDisproof.neutral_h2_gap_positive`](CHFContinuumDisproof.lean#L680).

#### 4.3.6 Subcase D: Opposite Direction — He-Like Atoms ($E_{\mathrm{CHF}} > E_0$)

In Section 4.4 below, natural-orbital rounding at $N = 2$ proves $E_{\mathrm{CHF}}(2, Z) = E_{\mathrm{HF}}(2, Z)$ for all $Z \ge 256$ ([`PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf`](PowerFunctionalSharpThreshold.lean#L667)), and combining the Fock reference lower bound with the two-determinant upper bound gives
$$E_{\mathrm{CHF}}(2, Z) - E_0(2, Z) \;\ge\; \frac{392}{43046721} \;\approx\; 9.106 \times 10^{-6}\ \mathrm{Ha} \;>\; 0 \qquad (Z \ge 57{,}397).$$
*Lean anchors:* [`PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof`](PowerFunctionalSharpThreshold.lean#L861), [`PowerFunctionalSharpThreshold.chf_he_like_gap_positive`](PowerFunctionalSharpThreshold.lean#L877).

Together, Subcases A–D prove that $E_{\mathrm{CHF}}$ and $E_0$ are **incomparable** at $q = 2$: CHF can lie strictly below or strictly above the exact ground-state energy in the continuum.

---

### 4.4 Companion Theorem II: Sharp Critical Exponent $\alpha_c = 1/2$ for Power Functionals (`PowerFunctionalSharpThreshold.lean`)

Consider the two-electron He-like isoelectronic sequence ($N = 2, q = 2, K = 1$) in $1/Z$-scaled coordinates ($t = 1/Z$, $G = h_1 + 1/2$).

#### 4.4.1 Step P1–P2: Low-Energy Localization and Natural-Orbital Rounding

Any admissible 1-RDM $\gamma$ with scaled energy below the bare $1s^2$ determinant value $-1 + 5t/8$ has shifted excess $\delta = \operatorname{Tr}(G\gamma) \ge 0$ satisfying $\delta \le t(5/8 + \sqrt{8\delta + 8})$. Using $\sqrt{8\delta + 8} \le \delta + 3$, for $t \le 1/256$ ($Z \ge 256$) this implies $\delta \le 4t$.
*Lean anchor:* [`PowerFunctionalSharpThreshold.low_energy_excess`](PowerFunctionalSharpThreshold.lean#L101).

Let $R$ be the rank-two projection onto the two leading natural orbitals of $\gamma$, with tail $B_0 = (\mathbb{1} - R)\gamma$, tail trace $\varepsilon = \operatorname{Tr}(B_0)$, and tail energy $u = \operatorname{Tr}(G B_0)$. Three finite-rank spectral lemmas underpin the continuum compressions:
- **Tail power trace:** For $p > 1$ and $0 \le n_i \le \varepsilon$, $\sum n_i^p k_i \le \varepsilon^{p-1} \sum n_i k_i$ (`tail_power_trace`).
- **Ky Fan rank-two trace bound:** Splitting a trace-2 projection across head and tail preserves $\sum_{\mathrm{head}} h_i p_i + \sum_{\mathrm{tail}} t_j q_j \le \sum_{\mathrm{head}} h_i$ (`leading_two_trace_bound`).
- **CHF correction trace weights:** For $n_i \in [0, 1]$, $n_i(1-n_i)$ is bounded by both $n_i$ (on the tail) and $1 - n_i$ (on the head) (`chf_correction_trace_weights`).

*Lean anchors:* [`PowerFunctionalSharpThreshold.tail_power_trace`](PowerFunctionalSharpThreshold.lean#L115), [`PowerFunctionalSharpThreshold.leading_two_trace_bound`](PowerFunctionalSharpThreshold.lean#L136), [`PowerFunctionalSharpThreshold.chf_correction_trace_weights`](PowerFunctionalSharpThreshold.lean#L156).

Inside [`NaturalOrbitalData`](PowerFunctionalSharpThreshold.lean#L176), for $t \le 1/256$: $\varepsilon \le 1/5$, $\delta_R = \operatorname{Tr}(G R) \le 5t$, $\varepsilon \le 4u$, $\operatorname{Tr}(TR) \le 5$, and $\|V_R\|_\infty \le 7$.

#### 4.4.2 Step P3–P4: Exchange Bounds, Young Minimization, and Rounding Lower Bounds

For $\alpha \in [1/2, 1]$, setting $B = B_0^\alpha$ gives $\|B\|_{\mathrm{HS}} \le \varepsilon^\alpha$, cross exchange $\le 2\sqrt{\operatorname{Tr}(TR)}\|B\|_{\mathrm{HS}} \le 5\varepsilon^\alpha$, and tail exchange $\mathcal{X}(B) \le 7u$. Subtracting the rounded determinant energy $E_{\mathrm{HF}}[R]$ leaves:

1. **Power functional rounding lower bound ($\alpha \in [1/2, 1]$):**
   $$E_{\mathrm{P}}^{\mathrm{scaled}}[\gamma; \alpha] - E_{\mathrm{HF}}^{\mathrm{scaled}}[R] \;\ge\; \frac{u}{2} - t(7\varepsilon + 5\varepsilon^\alpha + 7u) \;\ge\; \frac{\varepsilon}{16} - 5t\,\varepsilon^\alpha.$$
   *Lean anchor:* [`PowerFunctionalSharpThreshold.power_natural_orbital_rounding`](PowerFunctionalSharpThreshold.lean#L303).

2. **Weighted AM–GM (Young) minimization ($\alpha \in (1/2, 1)$):**
   Applying weighted AM–GM with weights $(\alpha, 1 - \alpha)$ to $\varepsilon$ and $m = (80\alpha t)^{1/(1-\alpha)}$ yields, for all $\varepsilon \ge 0$,
   $$\frac{\varepsilon}{16} - 5t\,\varepsilon^\alpha \;\ge\; -C(\alpha)\,t^{1/(1-\alpha)}, \qquad C(\alpha) \;:=\; 5(1-\alpha)(80\alpha)^{\alpha/(1-\alpha)}.$$
   Multiplying by $Z^2$ with $t = 1/Z$ produces the power-law remainder with exponent $p(\alpha) := (2\alpha - 1)/(1 - \alpha) > 0$:
   $$E_{\mathrm{P}}(2, Z; \alpha) \;\ge\; E_{\mathrm{HF}}(2, Z) - C(\alpha)\,Z^{-p(\alpha)} \qquad (Z \ge 256, \; \tfrac{1}{2} < \alpha < 1).$$
   At $\alpha = 1$, the linear term $5t\varepsilon \le 20tu$ is absorbed directly into $u/2$ for $Z \ge 256$, forcing exact equality $E_{\mathrm{P}}(2, Z; 1) = E_{\mathrm{HF}}(2, Z)$.
   *Lean anchors:* [`PowerFunctionalSharpThreshold.power_young_minimum`](PowerFunctionalSharpThreshold.lean#L34), [`PowerFunctionalSharpThreshold.power_young_scaled`](PowerFunctionalSharpThreshold.lean#L65), [`PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding`](PowerFunctionalSharpThreshold.lean#L679), [`PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf`](PowerFunctionalSharpThreshold.lean#L701).

3. **CHF rounding lower bound ($Z \ge 256$):**
   For CHF, the additional correction block has $\mathrm{hsSq} \le 2\varepsilon \le 8u$ and $\mathrm{gradSq} \le \operatorname{Tr}(TR)\varepsilon + 4u + 2\varepsilon \le 32u$, contributing at most $16u$ by translated Hardy. Combined with the $\alpha = 1$ exchange bound ($5\varepsilon + 7u$),
   $$E_{\mathrm{CHF}}^{\mathrm{scaled}}[\gamma] - E_{\mathrm{HF}}^{\mathrm{scaled}}[R] \;\ge\; u\left(\frac{1}{2} - \frac{71}{Z}\right) \;\ge\; 0 \qquad (Z \ge 256),$$
   which proves $E_{\mathrm{CHF}}(2, Z) = E_{\mathrm{HF}}(2, Z)$ for all $Z \ge 256$.
   *Lean anchors:* [`PowerFunctionalSharpThreshold.chf_rounding_strict`](PowerFunctionalSharpThreshold.lean#L89), [`PowerFunctionalSharpThreshold.chf_rounding_nonneg`](PowerFunctionalSharpThreshold.lean#L95), [`PowerFunctionalSharpThreshold.chf_natural_orbital_rounding`](PowerFunctionalSharpThreshold.lean#L333), [`PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf`](PowerFunctionalSharpThreshold.lean#L667).

#### 4.4.3 Step P5: Coherent $1s^2$ Fock Reference Lower Bound and Two-Determinant Upper Bound

Let $E_{\mathrm{ref}} = Z^2 E_{\mathrm{HF}}^{\mathrm{scaled}}[U_\phi]$ be the Hartree–Fock energy of the coherent closed-shell determinant $U_\phi$ whose spatial orbital is proportional to $e^{-r}(1 + f(r)/Z)$, where $f$ is the first-order radial singles response satisfying the derivative bound verified in [`PowerFunctionalSharpThreshold.radial_response_slope_upper`](PowerFunctionalSharpThreshold.lean#L389):
$$\frac{5}{8} - \frac{3}{8r} - \frac{3}{16r^2} + e^{-2r}\left(\frac{1}{2} + \frac{3}{4r} + \frac{3}{16r^2}\right) \;\le\; \frac{5}{8} \qquad (r > 0).$$

1. **Lower bound on $E_{\mathrm{HF}}$ relative to $E_{\mathrm{ref}}$:** Expanding any determinant $R$ around $U_\phi$ inside [`FockReferenceData`](PowerFunctionalSharpThreshold.lean#L411) ($e = \operatorname{Tr}(Q_\phi R)$, $t \le 1/256$) gives $\mathrm{diagonal} \ge e/6 + \mathrm{kinetic}/32$, $|\mathrm{offDiagonal}| \le 2\sqrt{2}\cdot 25 t^2 \sqrt{e}$, and $\mathrm{exchange} \le \mathrm{kinetic} + 4e$. Completing the square $(\sqrt{e} - 200\sqrt{2}\,t^2)^2 \ge 0$ gives
   $$E_{\mathrm{HF}}^{\mathrm{scaled}}[R] - E_{\mathrm{HF}}^{\mathrm{scaled}}[U_\phi] \;\ge\; \frac{e}{8} - 50\sqrt{2}\,t^2\sqrt{e} \;\ge\; -10{,}000\,t^4 \;\implies\; E_{\mathrm{HF}}(2, Z) \;\ge\; E_{\mathrm{ref}} - \frac{10{,}000}{Z^2}.$$
   *Lean anchors:* [`PowerFunctionalSharpThreshold.hf_square_completion`](PowerFunctionalSharpThreshold.lean#L380), [`PowerFunctionalSharpThreshold.hf_reference_lower_scaled`](PowerFunctionalSharpThreshold.lean#L440), [`PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower`](PowerFunctionalSharpThreshold.lean#L647).

2. **Upper bound on $E_0$ via the two-determinant trial $U_\phi - s V$ ($V = 2p_z^2$):**
   The bare coupling between $1s^2$ and $2p_z^2$ is $d = 112/6561$ ([`PowerFunctionalSharpThreshold.pair_coupling_radial_formula`](PowerFunctionalSharpThreshold.lean#L362)), giving the exact pair-correlation drop
   $$g \;:=\; \frac{d^2}{24} \;=\; \frac{1568}{129140163} \;\approx\; 1.21418 \times 10^{-5}\ \mathrm{Ha}.$$
   Since $\|U_\phi - U_{1s}\| \le 8t$ and $\|W V\| \le 1$, the coherent off-diagonal matrix element satisfies $t c \ge t d / 2$ whenever $Z \ge 16/d \approx 937.3$. Evaluating the centered Rayleigh quotient at $s = t d / 6$ (with diagonal gap $\le 3$) gives
   $$\frac{(t d / 6)^2 \cdot 3 - 2(t d / 6)(t d / 2)}{1 + (t d / 6)^2} \;\le\; -\frac{(t d)^2}{24} \;\implies\; E_0(2, Z) \;\le\; E_{\mathrm{ref}} - g.$$
   *Lean anchors:* [`PowerFunctionalSharpThreshold.pair_drop_exact`](PowerFunctionalSharpThreshold.lean#L366), [`PowerFunctionalSharpThreshold.centered_rayleigh_quotient`](PowerFunctionalSharpThreshold.lean#L503), [`PowerFunctionalSharpThreshold.rayleigh_quotient_drop`](PowerFunctionalSharpThreshold.lean#L368), [`PowerFunctionalSharpThreshold.two_determinant_reference_upper`](PowerFunctionalSharpThreshold.lean#L510), [`PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper`](PowerFunctionalSharpThreshold.lean#L652).

#### 4.4.4 Step P6: Threshold Closure and Sharpness at $\alpha_c = 1/2$

Combining $E_{\mathrm{HF}} \ge E_{\mathrm{ref}} - 10{,}000/Z^2$, $E_0 \le E_{\mathrm{ref}} - g$, and $E_{\mathrm{P}}(\alpha) \ge E_{\mathrm{HF}} - C(\alpha) Z^{-p(\alpha)}$ yields:
- For **$Z \ge 57{,}397$**, we have $10{,}000 / Z^2 \le g/4$. At $\alpha = 1$ (and for CHF), where the $C Z^{-p}$ term vanishes, this directly gives
  $$E_{\mathrm{P}}(2, Z; 1) - E_0(2, Z) \;=\; E_{\mathrm{CHF}}(2, Z) - E_0(2, Z) \;\ge\; \frac{3}{4} g \;=\; \frac{392}{43046721}.$$
- For **every $\alpha \in (1/2, 1)$**, setting
  $$Z_0(\alpha) \;:=\; \max\!\left(57{,}397,\; \left(\frac{4 C(\alpha)}{g}\right)^{1/p(\alpha)}\right)$$
  ensures $C(\alpha) Z^{-p(\alpha)} \le g/4$ for all $Z \ge Z_0(\alpha)$, giving the uniform gap
  $$E_{\mathrm{P}}(2, Z; \alpha) - E_0(2, Z) \;\ge\; \frac{g}{2} \;=\; \frac{784}{129140163} \;>\; 0.$$
  Raising $C(\alpha) Z^{-p(\alpha)} \le g/4$ to integer powers certifies the four explicit rational cutoffs:

| $\alpha$ | $p(\alpha) = \frac{2\alpha-1}{1-\alpha}$ | $C(\alpha) = 5(1-\alpha)(80\alpha)^{\frac{\alpha}{1-\alpha}}$ | Certified Integer $Z_0(\alpha)$ | Uniform Gap (Ha) | Lean FQN |
|---|---:|---:|---:|---:|---|
| $3/4$ | $2$ | $270{,}000$ | $298{,}243$ | $784 / 129140163$ | [`PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters`](PowerFunctionalSharpThreshold.lean#L946) |
| $2/3$ | $1$ | $128{,}000 / 27$ | $1{,}561{,}785{,}796$ | $784 / 129140163$ | [`PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds`](PowerFunctionalSharpThreshold.lean#L957) |
| $3/5$ | $1/2$ | $96\sqrt{48}$ | $48{,}010{,}279{,}012{,}118{,}003$ | $784 / 129140163$ | [`PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths`](PowerFunctionalSharpThreshold.lean#L968) |
| $1$ | — | — | $57{,}397$ | $392 / 43046721$ | [`PowerFunctionalSharpThreshold.power_functional_alpha_one`](PowerFunctionalSharpThreshold.lean#L871) |

- **Endpoint ordering & sharpness at $\alpha_c = 1/2$:** From projector idempotence (`power_projection`), lower boundedness (`power_bounded`), and exponent monotonicity (`power_mono`), Lean verifies $E_{\mathrm{P}}(1/2) \le E_{\mathrm{P}}(\alpha) \le E_{\mathrm{HF}}$ across $[1/2, 1]$. Combined with the external theorem $E_{\mathrm{M}}(2, Z) = E_{\mathrm{P}}(2, Z; 1/2) \le E_0(2, Z)$ (Frank–Lieb–Seiringer–Siedentop 2007, Prop. 12), the critical exponent is sharply $\alpha_c = 1/2$.
  *Lean anchors:* [`PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf`](PowerFunctionalSharpThreshold.lean#L628), [`PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono`](PowerFunctionalSharpThreshold.lean#L635), [`PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf`](PowerFunctionalSharpThreshold.lean#L643), [`PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general`](PowerFunctionalSharpThreshold.lean#L894), [`PowerFunctionalSharpThreshold.power_gap_positive`](PowerFunctionalSharpThreshold.lean#L979), [`PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty`](PowerFunctionalSharpThreshold.lean#L727).

---

## 5. Complete Verified Theorem Index (All 149 Declarations)

Every declaration registered under `Conjecture-Muller-AtomicQ2-PowerThreshold` in [`formalization.yaml`](../../formalization.yaml#L1645-L1809) is indexed below, grouped by module and mathematical role. All 149 declarations compile under the `standard_only` axiom profile (`{propext, Classical.choice, Quot.sound}`; the two algebraic ring identities marked `propext` use `propext` alone).

### 5.1 `Conjectures.MullerQ2Atomic.MullerQ2ShellMechanism` (28 Theorems)

| Lean FQN | Source | Mathematical Role | Dependency Class |
|---|---|---|---|
| `MullerQ2ShellMechanism.mp2Monopole_eq` | [`MullerQ2ShellMechanism.lean#L34`](MullerQ2ShellMechanism.lean#L34) | Closed-shell monopole MP2 sum $= -K(2K-1)F_0^2/(2\Delta)$ | Standalone |
| `MullerQ2ShellMechanism.mullerMonopole_square` | [`MullerQ2ShellMechanism.lean#L57`](MullerQ2ShellMechanism.lean#L57) | Square-completion form of monopole Müller quadratic functional | Standalone |
| `MullerQ2ShellMechanism.mullerMonopole_lower` | [`MullerQ2ShellMechanism.lean#L66`](MullerQ2ShellMechanism.lean#L66) | Lower bound $-K F_0^2/(2\Delta) \le \mathrm{mullerMonopole}_K(t)$ | Standalone |
| `MullerQ2ShellMechanism.mullerMonopoleOpt_eq` | [`MullerQ2ShellMechanism.lean#L71`](MullerQ2ShellMechanism.lean#L71) | Value at stationary amplitude $t_m = F_0/(2\Delta)$ | Standalone |
| `MullerQ2ShellMechanism.mullerMonopole_minimum` | [`MullerQ2ShellMechanism.lean#L76`](MullerQ2ShellMechanism.lean#L76) | Positivity of optimizer and `IsLeast` attainment | Standalone |
| `MullerQ2ShellMechanism.monopole_muller_minus_mp2` | [`MullerQ2ShellMechanism.lean#L84`](MullerQ2ShellMechanism.lean#L84) | Exact shell-multiplicity deficit $= K(K-1)F_0^2/\Delta$ | Standalone |
| `MullerQ2ShellMechanism.monopole_gap_zero_at_K1` | [`MullerQ2ShellMechanism.lean#L90`](MullerQ2ShellMechanism.lean#L90) | Exact cancellation of deficit at $K = 1$ (He shell) | Standalone |
| `MullerQ2ShellMechanism.monopole_gap_pos_of_two_le` | [`MullerQ2ShellMechanism.lean#L95`](MullerQ2ShellMechanism.lean#L95) | Strict positivity of deficit for every $K \ge 2$ | Standalone |
| `MullerQ2ShellMechanism.monopole_mp2_ratio` | [`MullerQ2ShellMechanism.lean#L104`](MullerQ2ShellMechanism.lean#L104) | Exact ratio $\mathrm{mp2}^{\mathrm{mono}}_K / \mathrm{M}^{\mathrm{mono,opt}}_K = 2K - 1$ | Standalone |
| `MullerQ2ShellMechanism.resolvent_identity` | [`MullerQ2ShellMechanism.lean#L119`](MullerQ2ShellMechanism.lean#L119) | Exact cross-term identity for $L T_{\mathrm{exact}} = K$ about trial $T_0$ | Standalone |
| `MullerQ2ShellMechanism.resolvent_residual_upper` | [`MullerQ2ShellMechanism.lean#L134`](MullerQ2ShellMechanism.lean#L134) | Non-Galerkin residual upper bound $\langle K, T_{\mathrm{exact}}\rangle \le \cdots + \lVert R \rVert^2/(2\Delta)$ | Standalone |
| `MullerQ2ShellMechanism.resolvent_muller_lower` | [`MullerQ2ShellMechanism.lean#L157`](MullerQ2ShellMechanism.lean#L157) | Angular-channel $-(2l+1)$ Müller lower bound from residual | Standalone |
| `MullerQ2ShellMechanism.sylvester_equation` | [`MullerQ2ShellMechanism.lean#L179`](MullerQ2ShellMechanism.lean#L179) | Entrywise solution of $D X + X D = K$ | Standalone |
| `MullerQ2ShellMechanism.sylvester_minimum` | [`MullerQ2ShellMechanism.lean#L187`](MullerQ2ShellMechanism.lean#L187) | Global minimization of Sylvester quadratic energy | Standalone |
| `MullerQ2ShellMechanism.sylvester_posSemidef` | [`MullerQ2ShellMechanism.lean#L216`](MullerQ2ShellMechanism.lean#L216) | Laplace-integral proof that $K \succeq 0 \implies X \succeq 0$ | Standalone |
| `MullerQ2ShellMechanism.centrifugal_comparison` | [`MullerQ2ShellMechanism.lean#L261`](MullerQ2ShellMechanism.lean#L261) | Centrifugal lower bound $l(l+1)/(4r^2)$ for $l(l+1) \ge 2 n_{\max}^2$ | Standalone |
| `MullerQ2ShellMechanism.high_l_telescoping` | [`MullerQ2ShellMechanism.lean#L296`](MullerQ2ShellMechanism.lean#L296) | Telescoping upper bound $\sum_{l=L+1}^N l^{-4} \le \frac{1}{3L^3} - \frac{1}{3N^3}$ | Standalone |
| `MullerQ2ShellMechanism.high_l_sum_bound` | [`MullerQ2ShellMechanism.lean#L307`](MullerQ2ShellMechanism.lean#L307) | Uniform finite tail bound $\sum_{l=L+1}^N l^{-4} \le 1/(3L^3)$ | Standalone |
| `MullerQ2ShellMechanism.hydrogenic_slater_condon_table` | [`MullerQ2ShellMechanism.lean#L373`](MullerQ2ShellMechanism.lean#L373) | All 10 exact rational hydrogenic Slater–Condon integrals ($n \le 2$) | Standalone |
| `MullerQ2ShellMechanism.mullerN2Core_eq` | [`MullerQ2ShellMechanism.lean#L419`](MullerQ2ShellMechanism.lean#L419) | Exact rational formula for first-order $1s^2$-core Müller energy | Standalone |
| `MullerQ2ShellMechanism.neon_closed_shell_agrees` | [`MullerQ2ShellMechanism.lean#L439`](MullerQ2ShellMechanism.lean#L439) | Equality of Neon closed-shell Coulomb energy and `mullerN2Core 1 1` | Standalone |
| `MullerQ2ShellMechanism.neon_first_order_energy_exact` | [`MullerQ2ShellMechanism.lean#L444`](MullerQ2ShellMechanism.lean#L444) | Exact Neon first-order coefficient $= 2455271 / 279936$ | Standalone |
| `MullerQ2ShellMechanism.neon_zeroth_order_energy_exact` | [`MullerQ2ShellMechanism.lean#L448`](MullerQ2ShellMechanism.lean#L448) | Exact Neon zeroth-order coefficient $= -2$ | Standalone |
| `MullerQ2ShellMechanism.li_fci_levels_exact` | [`MullerQ2ShellMechanism.lean#L460`](MullerQ2ShellMechanism.lean#L460) | Exact Li active-space levels $5965/5832$ ($2s$) and $57397/52488$ ($2p$) | Standalone |
| `MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal` | [`MullerQ2ShellMechanism.lean#L488`](MullerQ2ShellMechanism.lean#L488) | Diagonality of the Li $1s^2$-core active-space Hamiltonian | Standalone |
| `MullerQ2ShellMechanism.li_fci_energy_exact` | [`MullerQ2ShellMechanism.lean#L502`](MullerQ2ShellMechanism.lean#L502) | Exact Li active-space FCI energy $= 5965/5832$ | Standalone |
| `MullerQ2ShellMechanism.li_fci_ground_energy` | [`MullerQ2ShellMechanism.lean#L507`](MullerQ2ShellMechanism.lean#L507) | Rayleigh-quotient `IsLeast` characterization of `liFCIEnergy` | Standalone |
| `MullerQ2ShellMechanism.li_muller_strictly_below_fci` | [`MullerQ2ShellMechanism.lean#L535`](MullerQ2ShellMechanism.lean#L535) | Admissible trial $(1/3, 1/18)$ certifying $E_{\mathrm{M}} < E_{\mathrm{FCI}}$ for Li | Standalone |

### 5.2 `Conjectures.MullerQ2Atomic.CHFContinuumDisproof` (43 Theorems)

| Lean FQN | Source | Mathematical Role | Dependency Class |
|---|---|---|---|
| `CHFContinuumDisproof.occupation_split` | [`CHFContinuumDisproof.lean#L24`](CHFContinuumDisproof.lean#L24) | Identity $n^2 + (\sqrt{n(1-n)})^2 = n$ on $[0, 1]$ | Standalone |
| `CHFContinuumDisproof.occupation_polynomial` | [`CHFContinuumDisproof.lean#L29`](CHFContinuumDisproof.lean#L29) | Polynomial identity $n^2 + n(1-n) = n$ | Standalone |
| `CHFContinuumDisproof.occupation_le_sqrt` | [`CHFContinuumDisproof.lean#L31`](CHFContinuumDisproof.lean#L31) | Inequality $n \le \sqrt{n}$ on $[0, 1]$ | Standalone |
| `CHFContinuumDisproof.finite_rank_functional_ordering` | [`CHFContinuumDisproof.lean#L60`](CHFContinuumDisproof.lean#L60) | Pointwise ordering $E_{\mathrm{M}} \le E_{\mathrm{CHF}} \le E_{\mathrm{HF}}$ for $K_{ij} \ge 0$ | Standalone |
| `CHFContinuumDisproof.single_site_self_interaction` | [`CHFContinuumDisproof.lean#L75`](CHFContinuumDisproof.lean#L75) | Single-site CHF interaction $= \rho(\rho - 1)J/2$ | Standalone |
| `CHFContinuumDisproof.single_site_self_interaction_neg` | [`CHFContinuumDisproof.lean#L81`](CHFContinuumDisproof.lean#L81) | Strict negativity of single-site CHF interaction for $\rho \in (0, 1)$ | Standalone |
| `CHFContinuumDisproof.ims_gradient_identity` | [`CHFContinuumDisproof.lean#L91`](CHFContinuumDisproof.lean#L91) | Pointwise IMS two-function gradient identity | Standalone |
| `CHFContinuumDisproof.ims_differentiated_partition` | [`CHFContinuumDisproof.lean#L101`](CHFContinuumDisproof.lean#L101) | Differentiated partition identity $c_1 c_1' + c_2 c_2' = 0$ | Standalone |
| `CHFContinuumDisproof.ims_trigonometric_gradient` | [`CHFContinuumDisproof.lean#L112`](CHFContinuumDisproof.lean#L112) | Trigonometric IMS orthogonality and norm identity | Standalone |
| `CHFContinuumDisproof.ims_trigonometric_partition_derivatives` | [`CHFContinuumDisproof.lean#L122`](CHFContinuumDisproof.lean#L122) | Derivatives of $\cos\theta(x)$ and $\sin\theta(x)$ | Standalone |
| `CHFContinuumDisproof.ims_pointwise_quadratic_form` | [`CHFContinuumDisproof.lean#L131`](CHFContinuumDisproof.lean#L131) | Pointwise IMS quadratic-form splitting with local potential $w$ | Standalone |
| `CHFContinuumDisproof.hydrogen_ims_lower` | [`CHFContinuumDisproof.lean#L173`](CHFContinuumDisproof.lean#L173) | Lower bound $N \cdot \mathrm{imsLower}(R, L) \le E$ from `HydrogenIMSData` | Conditional (`HydrogenIMSData`) |
| `CHFContinuumDisproof.ims_integrated_quadratic_form` | [`CHFContinuumDisproof.lean#L193`](CHFContinuumDisproof.lean#L193) | Integrated IMS quadratic-form identity on general measure space | Standalone |
| `CHFContinuumDisproof.hydrogen_radial_moment` | [`CHFContinuumDisproof.lean#L211`](CHFContinuumDisproof.lean#L211) | Improper integral $\int_0^\infty r^n e^{-kr}\,\mathrm{d}r = n!/k^{n+1}$ | Standalone |
| `CHFContinuumDisproof.hydrogen_1s_direct_radial_integral` | [`CHFContinuumDisproof.lean#L225`](CHFContinuumDisproof.lean#L225) | Exact $1s$ same-centre radial integral $= 5/8$ | Standalone |
| `CHFContinuumDisproof.hydrogen_transition_radial_integral` | [`CHFContinuumDisproof.lean#L253`](CHFContinuumDisproof.lean#L253) | Exact $1s/2p_z$ transition radial integral $= 112/6561$ | Standalone |
| `CHFContinuumDisproof.sto_spin_trial_expansion` | [`CHFContinuumDisproof.lean#L270`](CHFContinuumDisproof.lean#L270) | Opposite-spin half-filled STO CHF algebraic reduction | Standalone |
| `CHFContinuumDisproof.sto_trial_formula` | [`CHFContinuumDisproof.lean#L276`](CHFContinuumDisproof.lean#L276) | Closed-form $\mathrm{stoTrialEnergy}(R)$ with exponential remainder | Standalone |
| `CHFContinuumDisproof.sto_trial_strict_upper` | [`CHFContinuumDisproof.lean#L282`](CHFContinuumDisproof.lean#L282) | Strict rational upper bound $\mathrm{stoTrialEnergy}(R) < -21/32 - 3/(4R)$ ($R \ge 4$) | Standalone |
| `CHFContinuumDisproof.pi_lt_twenty_two_sevenths` | [`CHFContinuumDisproof.lean#L293`](CHFContinuumDisproof.lean#L293) | Elementary upper bound $\pi < 22/7$ | Standalone |
| `CHFContinuumDisproof.ims_rational_lower` | [`CHFContinuumDisproof.lean#L299`](CHFContinuumDisproof.lean#L299) | Rationalization $\mathrm{imsRationalLower}(R, L) \le \mathrm{imsLower}(R, L)$ | Standalone |
| `CHFContinuumDisproof.sto_ims_gap_20` | [`CHFContinuumDisproof.lean#L311`](CHFContinuumDisproof.lean#L311) | Certified rational $\mathrm{H}_2^+$ gap $> 131708237/7884868320$ at $R = 20$ | Standalone |
| `CHFContinuumDisproof.sto_ims_gap_24` | [`CHFContinuumDisproof.lean#L315`](CHFContinuumDisproof.lean#L315) | Certified rational $\mathrm{H}_2^+$ gap $> 29633357279/663455575888$ at $R = 24$ | Standalone |
| `CHFContinuumDisproof.sto_ims_gap_32` | [`CHFContinuumDisproof.lean#L319`](CHFContinuumDisproof.lean#L319) | Certified rational $\mathrm{H}_2^+$ gap $> 107971667674057/1392474320506752$ at $R = 32$ | Standalone |
| `CHFContinuumDisproof.sto_ims_gap_48` | [`CHFContinuumDisproof.lean#L323`](CHFContinuumDisproof.lean#L323) | Certified rational $\mathrm{H}_2^+$ gap $> 211289472720437/1960748946993088$ at $R = 48$ | Standalone |
| `CHFContinuumDisproof.sto_ims_gap_64` | [`CHFContinuumDisproof.lean#L327`](CHFContinuumDisproof.lean#L327) | Certified rational $\mathrm{H}_2^+$ gap $> 12169/100000$ at $R = 64$ | Standalone |
| `CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof` | [`CHFContinuumDisproof.lean#L346`](CHFContinuumDisproof.lean#L346) | Parametric $\mathrm{H}_2^+$ disproof $\inf E_{\mathrm{CHF}} < \inf E_0$ | Conditional (`HydrogenIMSData`, `HydrogenSTOData`) |
| `CHFContinuumDisproof.chf_h2plus_continuum_at_twenty` | [`CHFContinuumDisproof.lean#L365`](CHFContinuumDisproof.lean#L365) | Explicit $\mathrm{H}_2^+$ disproof instantiated at $R = 20, L = 386/125$ | Conditional (`HydrogenIMSData`, `HydrogenSTOData`) |
| `CHFContinuumDisproof.hydrogen_trial_expansion` | [`CHFContinuumDisproof.lean#L384`](CHFContinuumDisproof.lean#L384) | Algebraic expansion of spin-unpolarized $1s/2p_z$ CHF trial | Standalone |
| `CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper` | [`CHFContinuumDisproof.lean#L423`](CHFContinuumDisproof.lean#L423) | Strict bound `hydrogenTrial (1/10000) < -50004/100000` | Standalone |
| `CHFContinuumDisproof.neutral_hydrogen_exact_ground` | [`CHFContinuumDisproof.lean#L431`](CHFContinuumDisproof.lean#L431) | Infimum identification $\inf E_0(\mathrm{H}) = -1/2$ | Standalone |
| `CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof` | [`CHFContinuumDisproof.lean#L439`](CHFContinuumDisproof.lean#L439) | Neutral hydrogen CHF disproof $\inf E_{\mathrm{CHF}} < \inf E_0$ | Conditional (state-energy hypotheses) |
| `CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral` | [`CHFContinuumDisproof.lean#L502`](CHFContinuumDisproof.lean#L502) | Exact $1s$ survival tail integral beyond $r = 64$ | Standalone |
| `CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral` | [`CHFContinuumDisproof.lean#L522`](CHFContinuumDisproof.lean#L522) | Exact $2p$ survival tail integral beyond $r = 64$ | Standalone |
| `CHFContinuumDisproof.exp_neg_nat_upper` | [`CHFContinuumDisproof.lean#L530`](CHFContinuumDisproof.lean#L530) | Elementary rational exponential bound $e^{-n} \le (3/8)^n$ | Standalone |
| `CHFContinuumDisproof.hydrogen_cutoff_tail_bounds` | [`CHFContinuumDisproof.lean#L540`](CHFContinuumDisproof.lean#L540) | Both radial survival tails strictly below $10^{-18}$ | Standalone |
| `CHFContinuumDisproof.hydrogen_cutoff_errors` | [`CHFContinuumDisproof.lean#L569`](CHFContinuumDisproof.lean#L569) | Cutoff energy shift $\le 10^{-18}$ and $L^2$ distance $\le 2\times 10^{-9}$ | Conditional (`HydrogenCutoffData`) |
| `CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth` | [`CHFContinuumDisproof.lean#L599`](CHFContinuumDisproof.lean#L599) | Rational comparison $1/64 < 112/6561$ | Standalone |
| `CHFContinuumDisproof.hydrogen_cutoff_exchange_lower` | [`CHFContinuumDisproof.lean#L601`](CHFContinuumDisproof.lean#L601) | Truncated transition exchange lower bound $1/64 \le K_{\mathrm{cut}}$ | Conditional (`HydrogenTransitionData`) |
| `CHFContinuumDisproof.cutoff_hydrogen_site_upper` | [`CHFContinuumDisproof.lean#L626`](CHFContinuumDisproof.lean#L626) | Single cutoff site CHF energy $\le -500040624999999999/10^{18}$ | Conditional (`CutoffHydrogenSite`) |
| `CHFContinuumDisproof.neutral_h2_intersite_kernel` | [`CHFContinuumDisproof.lean#L638`](CHFContinuumDisproof.lean#L638) | Intersite Coulomb bound $1/\mathrm{dist}(x,y) \le 1/(200000 - 130)$ | Standalone |
| `CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof` | [`CHFContinuumDisproof.lean#L660`](CHFContinuumDisproof.lean#L660) | Neutral $\mathrm{H}_2$ disproof at $R = 200{,}000$ with rational gap | Conditional (`HydrogenIMSData`, `NeutralH2TrialData`) |
| `CHFContinuumDisproof.neutral_h2_gap_positive` | [`CHFContinuumDisproof.lean#L680`](CHFContinuumDisproof.lean#L680) | Positivity of rational neutral $\mathrm{H}_2$ gap constant | Standalone |

### 5.3 `Conjectures.MullerQ2Atomic.PowerFunctionalSharpThreshold` (35 Theorems)

| Lean FQN | Source | Mathematical Role | Dependency Class |
|---|---|---|---|
| `PowerFunctionalSharpThreshold.power_young_minimum` | [`PowerFunctionalSharpThreshold.lean#L34`](PowerFunctionalSharpThreshold.lean#L34) | Weighted AM–GM lower bound $\varepsilon/16 - 5t\varepsilon^\alpha \ge -C(\alpha)t^{1/(1-\alpha)}$ | Standalone |
| `PowerFunctionalSharpThreshold.power_young_scaled` | [`PowerFunctionalSharpThreshold.lean#L65`](PowerFunctionalSharpThreshold.lean#L65) | $Z^2$-rescaled Young lower bound $-C(\alpha) Z^{-p(\alpha)}$ | Standalone |
| `PowerFunctionalSharpThreshold.chf_rounding_strict` | [`PowerFunctionalSharpThreshold.lean#L89`](PowerFunctionalSharpThreshold.lean#L89) | Strict positivity $u(1/2 - 71/Z) > 0$ for $Z \ge 256, u > 0$ | Standalone |
| `PowerFunctionalSharpThreshold.chf_rounding_nonneg` | [`PowerFunctionalSharpThreshold.lean#L95`](PowerFunctionalSharpThreshold.lean#L95) | Non-negativity $u(1/2 - 71/Z) \ge 0$ for $Z \ge 256, u \ge 0$ | Standalone |
| `PowerFunctionalSharpThreshold.low_energy_excess` | [`PowerFunctionalSharpThreshold.lean#L101`](PowerFunctionalSharpThreshold.lean#L101) | Localization $\delta \le 4t$ below bare $1s^2$ energy ($t \le 1/256$) | Standalone |
| `PowerFunctionalSharpThreshold.tail_power_trace` | [`PowerFunctionalSharpThreshold.lean#L115`](PowerFunctionalSharpThreshold.lean#L115) | Finite-rank tail trace bound $\sum n_i^p k_i \le \varepsilon^{p-1}\sum n_i k_i$ | Standalone |
| `PowerFunctionalSharpThreshold.leading_two_trace_bound` | [`PowerFunctionalSharpThreshold.lean#L136`](PowerFunctionalSharpThreshold.lean#L136) | Finite-rank Ky Fan rank-two projection trace inequality | Standalone |
| `PowerFunctionalSharpThreshold.chf_correction_trace_weights` | [`PowerFunctionalSharpThreshold.lean#L156`](PowerFunctionalSharpThreshold.lean#L156) | Head/tail bounds on $\sum k_i n_i(1-n_i)$ | Standalone |
| `PowerFunctionalSharpThreshold.power_natural_orbital_rounding` | [`PowerFunctionalSharpThreshold.lean#L303`](PowerFunctionalSharpThreshold.lean#L303) | Rounding excess $\ge \varepsilon/16 - 5t\varepsilon^\alpha$ | Conditional (`NaturalOrbitalData`, `RoundedEnergyData`, `NaturalPowerExchangeData`) |
| `PowerFunctionalSharpThreshold.chf_natural_orbital_rounding` | [`PowerFunctionalSharpThreshold.lean#L333`](PowerFunctionalSharpThreshold.lean#L333) | CHF rounding excess $\ge u(1/2 - 71/Z)$ | Conditional (`NaturalOrbitalData`, `RoundedEnergyData`, `NaturalCHFExchangeData`) |
| `PowerFunctionalSharpThreshold.pair_coupling_radial_formula` | [`PowerFunctionalSharpThreshold.lean#L362`](PowerFunctionalSharpThreshold.lean#L362) | Exact arithmetic identity for $d = 112/6561$ | Standalone |
| `PowerFunctionalSharpThreshold.pair_drop_exact` | [`PowerFunctionalSharpThreshold.lean#L366`](PowerFunctionalSharpThreshold.lean#L366) | Exact pair-correlation drop $g = d^2/24 = 1568/129140163$ | Standalone |
| `PowerFunctionalSharpThreshold.rayleigh_quotient_drop` | [`PowerFunctionalSharpThreshold.lean#L368`](PowerFunctionalSharpThreshold.lean#L368) | Two-configuration Rayleigh drop $\le -(td)^2/24$ at $s = td/6$ | Standalone |
| `PowerFunctionalSharpThreshold.hf_square_completion` | [`PowerFunctionalSharpThreshold.lean#L380`](PowerFunctionalSharpThreshold.lean#L380) | Square completion $e/8 - 50\sqrt{2}\,t^2\sqrt{e} \ge -10000 t^4$ | Standalone |
| `PowerFunctionalSharpThreshold.radial_response_slope_upper` | [`PowerFunctionalSharpThreshold.lean#L389`](PowerFunctionalSharpThreshold.lean#L389) | Upper derivative bound $\le 5/8$ for radial $1s$ singles response | Standalone |
| `PowerFunctionalSharpThreshold.hf_reference_lower_scaled` | [`PowerFunctionalSharpThreshold.lean#L440`](PowerFunctionalSharpThreshold.lean#L440) | Scaled HF lower bound $\mathrm{ref} - 10000 t^4 \le \mathrm{candidate}$ | Conditional (`FockReferenceData`) |
| `PowerFunctionalSharpThreshold.centered_rayleigh_quotient` | [`PowerFunctionalSharpThreshold.lean#L503`](PowerFunctionalSharpThreshold.lean#L503) | Algebraic centering of $2 \times 2$ Rayleigh quotient | Standalone |
| `PowerFunctionalSharpThreshold.two_determinant_reference_upper` | [`PowerFunctionalSharpThreshold.lean#L510`](PowerFunctionalSharpThreshold.lean#L510) | Two-determinant upper bound $E_0 \le E_{\mathrm{ref}} - g$ ($Z \ge 16/d$) | Conditional (`TwoDeterminantData`) |
| `PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf` | [`PowerFunctionalSharpThreshold.lean#L628`](PowerFunctionalSharpThreshold.lean#L628) | Infimum inequality $E_{\mathrm{P}}(\alpha) \le E_{\mathrm{HF}}$ on $[1/2, 1]$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono` | [`PowerFunctionalSharpThreshold.lean#L635`](PowerFunctionalSharpThreshold.lean#L635) | Monotonicity $E_{\mathrm{P}}(\alpha_1) \le E_{\mathrm{P}}(\alpha_2)$ on $[1/2, 1]$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf` | [`PowerFunctionalSharpThreshold.lean#L643`](PowerFunctionalSharpThreshold.lean#L643) | Combined ordering $E_{\mathrm{P}}(1/2) \le E_{\mathrm{P}}(\alpha) \le E_{\mathrm{HF}}$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower` | [`PowerFunctionalSharpThreshold.lean#L647`](PowerFunctionalSharpThreshold.lean#L647) | Unscaled HF reference lower bound $E_{\mathrm{ref}} - 10000/Z^2 \le E_{\mathrm{HF}}$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper` | [`PowerFunctionalSharpThreshold.lean#L652`](PowerFunctionalSharpThreshold.lean#L652) | Unscaled exact upper bound $E_0 \le E_{\mathrm{ref}} - g$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf` | [`PowerFunctionalSharpThreshold.lean#L667`](PowerFunctionalSharpThreshold.lean#L667) | Exact equality $E_{\mathrm{CHF}} = E_{\mathrm{HF}}$ for $Z \ge 256$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding` | [`PowerFunctionalSharpThreshold.lean#L679`](PowerFunctionalSharpThreshold.lean#L679) | Power-law lower bound $E_{\mathrm{HF}} - C(\alpha)Z^{-p(\alpha)} \le E_{\mathrm{P}}(\alpha)$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf` | [`PowerFunctionalSharpThreshold.lean#L701`](PowerFunctionalSharpThreshold.lean#L701) | Exact equality $E_{\mathrm{P}}(1) = E_{\mathrm{HF}}$ for $Z \ge 256$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty` | [`PowerFunctionalSharpThreshold.lean#L727`](PowerFunctionalSharpThreshold.lean#L727) | Non-vacuity witness inhabiting `HeLikeContinuumModel` ($Z \ge 256$) | Standalone |
| `PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof` | [`PowerFunctionalSharpThreshold.lean#L861`](PowerFunctionalSharpThreshold.lean#L861) | He-like CHF disproof $E_{\mathrm{CHF}} - E_0 \ge 392/43046721$ ($Z \ge 57{,}397$) | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.power_functional_alpha_one` | [`PowerFunctionalSharpThreshold.lean#L871`](PowerFunctionalSharpThreshold.lean#L871) | Power-functional $\alpha = 1$ disproof ($Z \ge 57{,}397$) | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.chf_he_like_gap_positive` | [`PowerFunctionalSharpThreshold.lean#L877`](PowerFunctionalSharpThreshold.lean#L877) | Positivity $0 < 392/43046721$ | Standalone |
| `PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general` | [`PowerFunctionalSharpThreshold.lean#L894`](PowerFunctionalSharpThreshold.lean#L894) | General threshold theorem for all $\alpha \in (1/2, 1)$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters` | [`PowerFunctionalSharpThreshold.lean#L946`](PowerFunctionalSharpThreshold.lean#L946) | Explicit cutoff $Z \ge 298{,}243$ at $\alpha = 3/4$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds` | [`PowerFunctionalSharpThreshold.lean#L957`](PowerFunctionalSharpThreshold.lean#L957) | Explicit cutoff $Z \ge 1{,}561{,}785{,}796$ at $\alpha = 2/3$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths` | [`PowerFunctionalSharpThreshold.lean#L968`](PowerFunctionalSharpThreshold.lean#L968) | Explicit cutoff $Z \ge 48{,}010{,}279{,}012{,}118{,}003$ at $\alpha = 3/5$ | Conditional (`HeLikeContinuumModel`) |
| `PowerFunctionalSharpThreshold.power_gap_positive` | [`PowerFunctionalSharpThreshold.lean#L979`](PowerFunctionalSharpThreshold.lean#L979) | Positivity $0 < 784/129140163$ | Standalone |

### 5.4 `Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum` (43 Theorems)

| Lean FQN | Source | Mathematical Role | Dependency Class |
|---|---|---|---|
| `MullerQ2NeonContinuum.loss_constants` | [`MullerQ2NeonContinuum.lean#L75`](MullerQ2NeonContinuum.lean#L75) | Exact rational verification of $1044, 192, 1100^2, 2266, 2344, 5000, c_{\mathrm{M}}$ | Standalone |
| `MullerQ2NeonContinuum.offset_constants` | [`MullerQ2NeonContinuum.lean#L86`](MullerQ2NeonContinuum.lean#L86) | Exact arithmetic reconciling $\ell_0, u_0, \ell_0 - u_0, \mathrm{gap}_{\mathrm{cert}} > 6484/10^6$ | Standalone |
| `MullerQ2NeonContinuum.spectral_gap` | [`MullerQ2NeonContinuum.lean#L115`](MullerQ2NeonContinuum.lean#L115) | Step 1: $\delta \ge 0$ and $e \le 15\delta$ from gap $5/72$ | Standalone |
| `MullerQ2NeonContinuum.shifted_kinetic_form` | [`MullerQ2NeonContinuum.lean#L120`](MullerQ2NeonContinuum.lean#L120) | Step 1: shifted Hardy kinetic form $T/4 - 7/8 \le D$ | Standalone |
| `MullerQ2NeonContinuum.localization_norms` | [`MullerQ2NeonContinuum.lean#L127`](MullerQ2NeonContinuum.lean#L127) | Step 2: trace, HS, and gradient norm bounds in terms of $\sqrt{\delta}$ | Standalone |
| `MullerQ2NeonContinuum.trace_sqrt_bound` | [`MullerQ2NeonContinuum.lean#L145`](MullerQ2NeonContinuum.lean#L145) | Auxiliary bound $4\sqrt{5e} \le 36\sqrt{\delta}$ | Standalone |
| `MullerQ2NeonContinuum.core_coulomb` | [`MullerQ2NeonContinuum.lean#L151`](MullerQ2NeonContinuum.lean#L151) | Step 3: core bounds $\lVert V_P \rVert_\infty \le 7$, $\lVert K_P \rVert_{\mathrm{op}} \le \lVert K_P \rVert_{\mathrm{HS}} \le 3$ | Standalone |
| `MullerQ2NeonContinuum.prelocalization` | [`MullerQ2NeonContinuum.lean#L167`](MullerQ2NeonContinuum.lean#L167) | Step 4: $2\delta \le t(1044\sqrt{\delta} + 192\delta)$ | Standalone |
| `MullerQ2NeonContinuum.prelocalization_quadratic` | [`MullerQ2NeonContinuum.lean#L187`](MullerQ2NeonContinuum.lean#L187) | Step 5a: $\sqrt{\delta} \le 1100t$ and $\delta \le 1100^2 t^2$ ($t \le 10^{-6}$) | Standalone |
| `MullerQ2NeonContinuum.localized_quadratic_loss` | [`MullerQ2NeonContinuum.lean#L209`](MullerQ2NeonContinuum.lean#L209) | Step 5b: $\delta \le 2t$ and $\delta^2 \le 2t\delta$ | Standalone |
| `MullerQ2NeonContinuum.localized_spectral_cut` | [`MullerQ2NeonContinuum.lean#L217`](MullerQ2NeonContinuum.lean#L217) | Step 5c: $e < 1/8$ and $\lVert \gamma - P \rVert_{\mathrm{op}} < 1/2$ | Standalone |
| `MullerQ2NeonContinuum.rounding` | [`MullerQ2NeonContinuum.lean#L231`](MullerQ2NeonContinuum.lean#L231) | Step 6: $\eta \le 15\delta$, $w \le 2\delta$, $e_R \le 30\delta$, $\mathrm{kinetic}_Q \le 113\delta$ | Standalone |
| `MullerQ2NeonContinuum.rounding_angular_multiplicities` | [`MullerQ2NeonContinuum.lean#L246`](MullerQ2NeonContinuum.lean#L246) | Step 6: exact equality of rounded angular ranks with `coreAngularRank` | Standalone |
| `MullerQ2NeonContinuum.rounding_norms` | [`MullerQ2NeonContinuum.lean#L255`](MullerQ2NeonContinuum.lean#L255) | Step 7: bounds $8\sqrt{\delta}, 3, 19\sqrt{\delta}, 4\sqrt{\delta}, 8\sqrt{\delta}$ | Standalone |
| `MullerQ2NeonContinuum.exchange_monotonicity` | [`MullerQ2NeonContinuum.lean#L277`](MullerQ2NeonContinuum.lean#L277) | Step 8: upward monotonicity of pair-Coulomb exchange under core rounding | Standalone |
| `MullerQ2NeonContinuum.virtual_projection_identity` | [`MullerQ2NeonContinuum.lean#L292`](MullerQ2NeonContinuum.lean#L292) | Step 9: ring identity $Qb^2Q - (QbQ)^2 = (QbP)(PbQ)$ (`propext` only) | Standalone |
| `MullerQ2NeonContinuum.virtual_projection` | [`MullerQ2NeonContinuum.lean#L303`](MullerQ2NeonContinuum.lean#L303) | Step 9: compression cost $\ge 2\operatorname{Tr}(DU^2) - 400\delta^2$ and $\lVert b - QbQ \rVert_{\mathrm{HS}} \le 43\delta$ | Standalone |
| `MullerQ2NeonContinuum.virtual_remainder` | [`MullerQ2NeonContinuum.lean#L322`](MullerQ2NeonContinuum.lean#L322) | Step 10: virtual direct/cross/self losses summing to $\le 2266\,t\delta$ | Standalone |
| `MullerQ2NeonContinuum.virtual_square_completion` | [`MullerQ2NeonContinuum.lean#L368`](MullerQ2NeonContinuum.lean#L368) | Step 11: Lyapunov square completion $-t^2 m \le 2\operatorname{Tr}(DU^2) - 2t k_U$ | Standalone |
| `MullerQ2NeonContinuum.singles_projection_identity` | [`MullerQ2NeonContinuum.lean#L377`](MullerQ2NeonContinuum.lean#L377) | Step 12: projection ring identities for $QRQ$ and $P(1-R)P$ (`propext` only) | Standalone |
| `MullerQ2NeonContinuum.singles_projection` | [`MullerQ2NeonContinuum.lean#L409`](MullerQ2NeonContinuum.lean#L409) | Step 12: singles one-body cost lower bound $y_{\mathrm{cost}} \le r_{\mathrm{cost}}$ | Standalone |
| `MullerQ2NeonContinuum.singles_remainder` | [`MullerQ2NeonContinuum.lean#L416`](MullerQ2NeonContinuum.lean#L416) | Step 13: singles diagonal Fock & exchange losses summing to $\le 2344\,t\delta$ | Standalone |
| `MullerQ2NeonContinuum.singles_square_completion` | [`MullerQ2NeonContinuum.lean#L440`](MullerQ2NeonContinuum.lean#L440) | Step 14: shifted Fock square completion $t^2 s \le 2 y_{\mathrm{cost}} + 4t\,\mathrm{force}$ | Standalone |
| `MullerQ2NeonContinuum.angular_tail_constant` | [`MullerQ2NeonContinuum.lean#L450`](MullerQ2NeonContinuum.lean#L450) | Exact identity `infiniteAngularUpper` $= 10201 / 224450000$ | Standalone |
| `MullerQ2NeonContinuum.angular_tail_sum` | [`MullerQ2NeonContinuum.lean#L466`](MullerQ2NeonContinuum.lean#L466) | Convergent infinite series bound $\sum_{l>100} c_l \le 10201 / 224450000$ | Standalone |
| `MullerQ2NeonContinuum.muller_sturmian_offsets` | [`MullerQ2NeonContinuum.lean#L531`](MullerQ2NeonContinuum.lean#L531) | Combines Sturmian Regions I–III into $\ell_0 \le s - m$ | Conditional (`MullerSturmianData`) |
| `MullerQ2NeonContinuum.muller_angular_tail` | [`MullerQ2NeonContinuum.lean#L544`](MullerQ2NeonContinuum.lean#L544) | Combines Region II finite sum with Region III analytic tail | Conditional (`MullerSturmianData`) |
| `MullerQ2NeonContinuum.muller_lower_scaled` | [`MullerQ2NeonContinuum.lean#L553`](MullerQ2NeonContinuum.lean#L553) | Step 15: scaled Müller lower bound with $-c_{\mathrm{M}} t^3$ remainder | Standalone |
| `MullerQ2NeonContinuum.shifted_ten_electron_form` | [`MullerQ2NeonContinuum.lean#L573`](MullerQ2NeonContinuum.lean#L573) | Step 16a: shifted ten-electron kinetic bound $T/4 - 8n \le d$ | Standalone |
| `MullerQ2NeonContinuum.exact_trial_interaction_bound` | [`MullerQ2NeonContinuum.lean#L579`](MullerQ2NeonContinuum.lean#L579) | Step 16a: interaction bound $W \le 189n + 18d$ | Standalone |
| `MullerQ2NeonContinuum.ten_electron_pair_bound` | [`MullerQ2NeonContinuum.lean#L586`](MullerQ2NeonContinuum.lean#L586) | Step 16b: ordered 10-electron pair sum $\le 45n + \frac{9}{2}\sum T_i$ | Standalone |
| `MullerQ2NeonContinuum.trial_receipt_constants` | [`MullerQ2NeonContinuum.lean#L648`](MullerQ2NeonContinuum.lean#L648) | Exact rational verification of trial norm, cost, and $c_{\mathrm{exact}} = 37{,}002$ | Standalone |
| `MullerQ2NeonContinuum.exact_trial_certificate` | [`MullerQ2NeonContinuum.lean#L659`](MullerQ2NeonContinuum.lean#L659) | Applies receipt bounds to `ExactSturmianData` ($A \le u_0$, $c_{\mathrm{exact}}$) | Conditional (`ExactSturmianData`) |
| `MullerQ2NeonContinuum.trial_rayleigh_identity` | [`MullerQ2NeonContinuum.lean#L690`](MullerQ2NeonContinuum.lean#L690) | Step 17a: exact Rayleigh quotient expansion of Hylleraas trial | Conditional (`ExactSturmianData`) |
| `MullerQ2NeonContinuum.normalized_offset_upper` | [`MullerQ2NeonContinuum.lean#L711`](MullerQ2NeonContinuum.lean#L711) | Algebraic upper bound for denominator normalization $(1 + t^2 n)^{-1}$ | Standalone |
| `MullerQ2NeonContinuum.exact_trial_rayleigh_upper` | [`MullerQ2NeonContinuum.lean#L736`](MullerQ2NeonContinuum.lean#L736) | Step 17b: Rayleigh upper bound $\mathsf{common}(Z) + u_0 + 37002/Z$ | Conditional (`ExactSturmianData`) |
| `MullerQ2NeonContinuum.NeonContinuumModel.muller_lower` | [`MullerQ2NeonContinuum.lean#L1042`](MullerQ2NeonContinuum.lean#L1042) | Global Müller infimum lower bound for $Z \ge 10^6$ | Conditional (`NeonContinuumModel`) |
| `MullerQ2NeonContinuum.NeonContinuumModel.exact_upper` | [`MullerQ2NeonContinuum.lean#L1062`](MullerQ2NeonContinuum.lean#L1062) | Global exact ground-state upper bound for $Z \ge 10^6$ | Conditional (`NeonContinuumModel`) |
| `MullerQ2NeonContinuum.finite_charge_cutoff` | [`MullerQ2NeonContinuum.lean#L1081`](MullerQ2NeonContinuum.lean#L1081) | Step 18: exact ceiling certification of $Z_0 = 933{,}035{,}176{,}847$ | Standalone |
| `MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof` | [`MullerQ2NeonContinuum.lean#L1086`](MullerQ2NeonContinuum.lean#L1086) | Main theorem (real $Z \ge Z_0$): $E_{\mathrm{M}} - E_0 \ge \mathrm{gap}_{\mathrm{cert}} > 0$ | Conditional (`NeonContinuumModel`) |
| `MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat` | [`MullerQ2NeonContinuum.lean#L1105`](MullerQ2NeonContinuum.lean#L1105) | Main theorem (integer $Z \ge Z_0$) | Conditional (`NeonContinuumModel`) |
| `MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic` | [`MullerQ2NeonContinuum.lean#L1110`](MullerQ2NeonContinuum.lean#L1110) | Asymptotic form $\exists Z_0, \forall Z \ge Z_0, E_0(Z) < E_{\mathrm{M}}(Z)$ | Conditional (`NeonContinuumModel`) |
| `MullerQ2NeonContinuum.neon_continuum_model_nonvacuous` | [`MullerQ2NeonContinuum.lean#L1383`](MullerQ2NeonContinuum.lean#L1383) | Non-vacuity witness inhabiting `NeonContinuumModel` ($Z \ge 10^6$) | Standalone |

---

## 6. Reproducibility

All Lean 4 proofs are checked from source against `leanprover/lean4:v4.36.0` and `Mathlib v4.36.0` (with `-DautoImplicit=false -DrelaxedAutoImplicit=false`, configured in [`lakefile.toml`](../../lakefile.toml)).

### 6.1 Building the Formalization Suite

From the root of the `FormalChem` repository (after fetching precompiled Mathlib oleans once via `lake exe cache get`):

```bash
# Build the aggregation module and all four theorem modules
lake build Conjectures.MullerQ2Atomic.Main
```

### 6.2 Kernel Axiom Audit and Repository Checks

Verify the `standard_only` axiom profile on key declarations (or any subset of the 149 declarations):

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower \
  MullerQ2NeonContinuum.NeonContinuumModel.exact_upper \
  MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

Run the full repository verification suite (metadata, statement hashes, public hygiene, Lean source policy, and kernel axiom audit of all registered declarations including all 149 theorems here):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py
```

For fast static checks without re-invoking the Lean kernel axiom auditor:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

### 6.3 Companion Manuscript and External Certificate Note

To compile the companion LaTeX manuscript from [`paper/`](paper/):

```bash
cd Conjectures/MullerQ2Atomic/paper
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

As documented in [`paper/sections/11_data_availability.tex`](paper/sections/11_data_availability.tex) and [`README.md`](README.md), the external 105-digit directed-interval Sturmian certificate generator and exploratory Tier D scripts are not part of this source distribution; every certified rational endpoint entering the proof is explicitly recorded and verified in [`MullerQ2NeonContinuum.lean`](MullerQ2NeonContinuum.lean#L29-L73).

---

## References

1. A. M. K. Müller, *Explicit approximate relation between reduced two- and one-particle density matrices*, Phys. Lett. A **105**, 446–452 (1984).
2. M. A. Buijse and E. J. Baerends, *Fermion correlation via natural orbitals and occupation numbers*, Mol. Phys. **100**, 401–421 (2002).
3. R. L. Frank, E. H. Lieb, R. Seiringer, and H. Siedentop, *Müller's exchange-correlation energy in density-matrix-functional theory*, Phys. Rev. A **76**, 052517 (2007), arXiv:0705.1587.
4. R. Seiringer, *On the failure of subadditivity of the Wigner–Yanase entropy*, Lett. Math. Phys. **80**, 285–288 (2007), arXiv:0704.1435.
5. G. Csányi and T. A. Arias, *Tensor product expansions for correlation in quantum many-body systems*, Phys. Rev. B **61**, 7348–7352 (2000).
6. S. Sharma, J. K. Dewhurst, N. N. Lathiotakis, and E. K. U. Gross, *Reduced density matrix functional for many-electron systems*, Phys. Rev. B **78**, 201103(R) (2008).
7. H. Siedentop, *Two correlation scales in homogeneous density-matrix functionals: the Müller logarithm and the sharp Csányi–Arias asymptotics*, arXiv:2611.18018 (2026).
8. X. Yang, *A Unit-Nuclear-Charge Counterexample to the Müller Energy Lower-Bound Conjecture*, Zenodo, DOI: 10.5281/zenodo.24884935 (2026).
9. H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators with Application to Quantum Mechanics and Global Geometry*, Springer (1987).
10. E. P. Wigner and M. M. Yanase, *Information contents of distributions*, Proc. Natl. Acad. Sci. USA **49**, 910–918 (1963).
11. E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46**, 457–459 (1981).
12. T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer (1995).
13. M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press (1975).
