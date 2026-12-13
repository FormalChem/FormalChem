# Strict Global Kinetic–Thermodynamic Limits in Nonequilibrium Multi-Step Electrocatalysis: Complete Mathematical Derivation

This document provides a complete, self-contained mathematical derivation accompanying [paper/main.tex](paper/main.tex) and the six Lean 4 modules in `Conjectures/ElectrocatalysisGlobalLimits/`: [Core.lean](Core.lean), [CompatOER.lean](CompatOER.lean), [SabatierLSR.lean](SabatierLSR.lean), [TafelNoGo.lean](TafelNoGo.lean), [NonlinearCO2RR.lean](NonlinearCO2RR.lean), and the top-level audit index [Statement.lean](Statement.lean). Every analytical step is explicitly anchored to its machine-checked Lean 4 declaration registered in [formalization.yaml](../../formalization.yaml#L2179-L2240) (51 verified theorems, compiled on Lean `v4.36.0` with standard axioms only and zero `sorry`).

## Executive Summary

Electrocatalytic kinetics is governed simultaneously by equilibrium intermediate energetics (thermodynamic scaling relations) and nonequilibrium turnover denominators (microkinetic flux expressions). By recognizing that the Christiansen denominator of any $m$-step unicyclic Butler–Volmer mechanism is a finite-support Gibbs exponential family in the dimensionless overpotential $u = f\eta$, while a bimolecular $\mathrm{C}$–$\mathrm{C}$ coupling network reduces to a closed-form quadratic site balance, this formalization establishes three tightly linked theorem clusters on top of a common core and an exact baseline compatibility bridge:

1. **Core Foundations & Exact Four-Step OER Compatibility Bridge (Theorems C0–C3; 8 declarations).** We prove existence and uniqueness of the positive steady state of any $m$-step unicyclic network, cast its Christiansen denominator into an exponential family $\mathcal{Z}(\eta) = \sum_{i,j} \exp(L_0(i,j) - X(i,j)f\eta)$ with exact Nernst numerator $1 - e^{-n_e f\eta}$, establish the weighted Jensen inequality with exact equality characterization, and prove exact algebraic equivalence to the sixteen-term spanning-tree OER baseline in [Papers/ElectrocatalysisHER_OER/Defs.lean](../../Papers/ElectrocatalysisHER_OER/Defs.lean).
2. **Suite 1 — Global $m$-Step Sabatier Limits, Heterogeneous Harmonic Bounds & Four-Step OER Linear-Scaling Penalty (Theorems 1A, 1A-het, 1B; 18 declarations).** For homogeneous transfer coefficients $\alpha_i \equiv \alpha$ and unit step electron counts $n_i \equiv 1$, we derive a configuration-free global kinetic ceiling valid for arbitrary $m$, attempt frequencies $\nu_i$, and intrinsic barriers $E_{a,i}$, together with an exact necessary and sufficient equality condition ($m \ge 2$). For heterogeneous $\alpha_i \in (0,1)$, a dual-diagonal harmonic-mean bound replaces it. Imposing the oxide linear-scaling constraint $G_3^0 - G_1^0 = \delta$ on the four-step OER produces two strict regime ceilings whose crossover $u_\times = \beta\delta/2 - \ln(2\alpha^\alpha(1-\alpha)^{1-\alpha})/\alpha$ coincides with the thermodynamic threshold $\beta\delta/2$ if and only if $\alpha = 1/2$. At $\alpha = 1/2$, a unified ceiling shows an irreducible kinetic deficit relative to the unconstrained optimum that saturates at $2 e^{-\beta\delta/4}$ as $u \to \infty$ ($1/670.07$ at $\delta = 0.74\text{ eV}$, $T = 298.15\text{ K}$). Furthermore, in the centered linear-scaling family, single-term truncation of the Christiansen denominator overestimates the exact current by strictly more than a factor of $2$ for every $\eta > 0$ and $\delta \ge 0$.
3. **Suite 2 — Global Tafel Envelope, Negative-Variance Curvature No-Go & Parallel-Pathway Escape (Theorems 2A, 2B, 2C; 16 declarations).** For arbitrary real step electron counts $n_i$ with total charge $n_e = \sum_i n_i > 0$, the mechanistic apparent transfer coefficient $\widetilde{\alpha}_{\mathrm{app}}(\eta)$ equals the Gibbs mean of the electrochemical lengths $X(i,j)$ and obeys the exact negative-variance curvature identity $(1/f)\,\mathrm{d}\widetilde{\alpha}_{\mathrm{app}}/\mathrm{d}\eta = -V(\eta)$, bounded below by the Popoviciu floor $-\tfrac{1}{4}(b-a)^2$. A purely combinatorial proof establishes the branch-free dichotomy $V(\eta) = 0 \iff m = 1$. Including the Nernst back-reaction pole yields strict log-concavity $\mathrm{d}^2 \ln J / \mathrm{d}\eta^2 < 0$ for all $\eta > 0$ and $m \ge 1$. Consequently, in any positive-$\alpha_{\mathrm{app}}$ regime (and globally on $(0,\infty)$ whenever $n_i, \alpha_i \ge 0$), no ideal unicyclic Langmuir mechanism can exhibit a decreasing Tafel slope. Independent parallel pathways escape this no-go via a positive variance-competition term $p_1 p_2 (a_1 - a_2)^2$, demonstrated by an explicit analytic two-cycle witness attaining $\mathrm{d}^2 \ln I / \mathrm{d}\eta^2 = \tfrac{1}{16} - \tfrac{64}{63^2} > 0$ at $\eta_0 = \ln 64$.
4. **Suite 3 — Nonlinear Bimolecular $\mathrm{CO_2RR}(\mathrm{C_1}/\mathrm{C_2})/\mathrm{HER}$ Steady State, Competition-Number Ceiling & Elastic Compression (Theorems 3A, 3B, 3C; 9 declarations).** For an explicit 5-species, 7-step shared-site mass-action network with bimolecular proton-coupled $\mathrm{C}$–$\mathrm{C}$ dimerization, we prove site conservation and existence/uniqueness of a closed-form positive steady state. The $\mathrm{C_2}/\mathrm{C_1}$ branching ratio $R = J_{\mathrm{C_2}}/J_{\mathrm{C_1}}$ obeys the tight competition-number ceiling $R + 2R^2 < \chi$, i.e. $R < 2\chi/(1 + \sqrt{1 + 8\chi})$ and carbon selectivity $S_{\mathrm{C_2}} < 1 - 2/(1 + \sqrt{1 + 8\chi})$, which is $\varepsilon$-attainable with strictly positive rate constants for every $\chi > 0$ and $\varepsilon \in (0,1)$. Under Butler–Volmer potential dependence, the nonlinear dimerization weight $\gamma_{\mathrm{nl}}(\eta) = Q_2(\eta) c^\star(\eta)^2 \in (0,1)$ compresses the common potential sensitivity of $\theta_{*\mathrm{CO}}$ by $(1 + \gamma_{\mathrm{nl}})^{-1} \in (1/2, 1)$ and confines $(1/f)\,\mathrm{d}\ln R/\mathrm{d}\eta$ to a sharp convex-hull envelope.

---

## 1. Multistep Electrocatalytic Microkinetics Model & Problem Statements

### 1.1 General $m$-Step Unicyclic Electrocatalytic Network

Consider a single type of catalytic site $*$ hosting $m \ge 1$ monodentate surface states indexed cyclically by $\mathbb{Z}/m\mathbb{Z}$ (represented in Lean as `Fin m` with `[NeZero m]`). Elementary step $i \in \mathbb{Z}/m\mathbb{Z}$ converts intermediate $i$ to intermediate $i+1$ with strictly positive forward and reverse rate constants $k_i^+ > 0$ and $k_i^- > 0$. Let $\theta_j$ denote the fractional coverage of state $j$. At steady state with common net turnover flux $J$, mass-action kinetics and site conservation read:

$$
k_i^+ \theta_i - k_i^- \theta_{i+1} = J \qquad (i \in \mathbb{Z}/m\mathbb{Z}), \qquad \sum_{j=0}^{m-1} \theta_j = 1.
$$

Electrochemical driving is introduced through the shared Butler–Volmer primitives in [ChemPaperLib/Electrochemistry/ButlerVolmer.lean](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Electrochemistry/ButlerVolmer.lean#L11-L13):

$$
\mathrm{bvF}(k_0, \alpha, g, \eta) = k_0 \exp(\alpha g \eta), \qquad \mathrm{bvR}(k_0, \alpha, g, \eta) = k_0 \exp\bigl(-(1-\alpha) g \eta\bigr).
$$

In `UnicyclicECatParams m` ([Core.lean](Core.lean#L214-L243)), each step $i$ carries an equilibrium excess free energy $G_i^0 \in \mathbb{R}$ (measured at the reversible potential $\eta = 0$, after subtracting the reversible electrochemical work), an intrinsic activation barrier $E_{a,i} \in \mathbb{R}$, a Brønsted–Evans–Polanyi / Butler–Volmer transfer coefficient $\alpha_i \in \mathbb{R}$, an attempt frequency $\nu_i > 0$, and an electron count $n_i \in \mathbb{R}$, together with inverse thermal energy $\beta = (k_B T)^{-1} > 0$ and potential scale $f = F/(RT) > 0$, subject to positive total cycle charge $n_e := \sum_{i=0}^{m-1} n_i > 0$. Setting $\Delta G_i^0 := G_{i+1}^0 - G_i^0$, the zero-overpotential and potential-dependent rate constants are:

$$
k_{i,0}^+ = \nu_i \exp\bigl(-\beta (E_{a,i} + \alpha_i \Delta G_i^0)\bigr), \qquad k_{i,0}^- = \nu_i \exp\bigl(-\beta (E_{a,i} - (1 - \alpha_i)\Delta G_i^0)\bigr),
$$

$$
k_i^+(\eta) = \mathrm{bvF}(k_{i,0}^+, \alpha_i, n_i f, \eta), \qquad k_i^-(\eta) = \mathrm{bvR}(k_{i,0}^-, \alpha_i, n_i f, \eta).
$$

Two exact identities follow immediately from these definitions ([Core.lean](Core.lean#L275-L294)):

1. **Cycle closure / gauge invariance:** $\sum_{i=0}^{m-1} \Delta G_i^0 = 0$, and shifting all $G_j^0 \mapsto G_j^0 + C$ leaves every rate constant unchanged.
2. **Microscopic detailed-balance ratio:**

$$
\frac{k_i^-(\eta)}{k_i^+(\eta)} = \exp\bigl(\beta \Delta G_i^0 - n_i f \eta\bigr), \qquad \prod_{r=0}^{m-1} \frac{k_r^-(\eta)}{k_r^+(\eta)} = \exp(-n_e f \eta).
$$

For the four-step oxide OER ($m = 4$, $n_i = 1$), the states $0, 1, 2, 3$ correspond to $*$, $*\mathrm{OH}$, $*\mathrm{O}$, and $*\mathrm{OOH}$, and the canonical oxide linear-scaling relation constrains the separation between $*\mathrm{OH}$ and $*\mathrm{OOH}$ at $\eta = 0$:

$$
G_3^0 - G_1^0 = \delta.
$$

At the oxide benchmark $\Delta G_{*\mathrm{OOH}} - \Delta G_{*\mathrm{OH}} = 3.20\text{ eV}$ and reversible potential $U_{\mathrm{eq}} = 1.23\text{ V}$ vs. RHE, the irreducible excess span is $\delta = 3.20 - 2 \times 1.23 = 0.74\text{ eV}$, corresponding to the thermodynamic overpotential threshold $\eta_{\mathrm{TD}} = \delta / 2 = 0.37\text{ V}$.

### 1.2 Seven-Step Bimolecular $\mathrm{CO_2RR}(\mathrm{C_1}/\mathrm{C_2})/\mathrm{HER}$ Network

To address nonlinear bimolecular coupling beyond linear Markovian generators, [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L34-L74) formalizes a 5-species, 7-step shared-site network with monodentate surface coverages $(s, h, c, y, z) = (\theta_*, \theta_{*\mathrm{H}}, \theta_{*\mathrm{CO}}, \theta_{*\mathrm{CHO}}, \theta_{*\mathrm{OCCOH}})$ obeying $s + h + c + y + z = 1$:

| Step | Label | Stoichiometry | Reversibility | Rate Constant(s) |
| :--- | :--- | :--- | :--- | :--- |
| Volmer | (V) | $* + \mathrm{H^+} + e^- \rightleftharpoons *\mathrm{H}$ | Reversible | $k_V^+, k_V^-$ |
| Heyrovsky | (H) | $*\mathrm{H} + \mathrm{H^+} + e^- \rightleftharpoons * + \mathrm{H_2}$ | Reversible | $k_H^+, k_H^-$ |
| $\mathrm{CO_2}$ activation | (A) | $* + \mathrm{CO_2} + 2\mathrm{H^+} + 2e^- \rightleftharpoons *\mathrm{CO} + \mathrm{H_2O}$ | Reversible | $k_A^+, k_A^-$ |
| $\mathrm{C_1}$ hydrogenation | (1) | $*\mathrm{CO} + \mathrm{H^+} + e^- \to *\mathrm{CHO}$ | Irreversible | $k_1$ |
| $\mathrm{C_1}$ desorption | (1d) | $*\mathrm{CHO} + 5\mathrm{H^+} + 5e^- \to * + \mathrm{CH_4} + \mathrm{H_2O}$ | Irreversible | $k_{1d}$ |
| $\mathrm{C}$–$\mathrm{C}$ dimerization | (2) | $2\,*\mathrm{CO} + \mathrm{H^+} + e^- \to *\mathrm{OCCOH} + *$ | Irreversible | $k_2$ |
| $\mathrm{C_2}$ desorption | (2d) | $*\mathrm{OCCOH} + 7\mathrm{H^+} + 7e^- \to * + \mathrm{C_2H_4} + 2\mathrm{H_2O}$ | Irreversible | $k_{2d}$ |

All ten rate constants are strictly positive (`CO2RRHERRates`), with bulk reactant activities absorbed into the effective constants. The five-dimensional mass-action vector field `co2rrVF` is:

$$
\begin{aligned}
F_s &= -(k_V^+ + k_H^- + k_A^+) s + (k_V^- + k_H^+) h + k_A^- c + k_{1d} y + k_2 c^2 + k_{2d} z, \\
F_h &= (k_V^+ + k_H^-) s - (k_V^- + k_H^+) h, \\
F_c &= k_A^+ s - (k_A^- + k_1) c - 2 k_2 c^2, \\
F_y &= k_1 c - k_{1d} y, \\
F_z &= k_2 c^2 - k_{2d} z.
\end{aligned}
$$

Under potential-dependent Butler–Volmer kinetics (`CO2RRBVParams`, [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L729-L821)), the seven transfer coefficients $(\alpha_V, \alpha_H, \alpha_A, \alpha_1, \alpha_{1d}, \alpha_2, \alpha_{2d}) \in [0,1]^7$ govern the rates via $\mathrm{bvF}(k_{j,0}, \alpha_j, f, \eta)$ and $\mathrm{bvR}(k_{j,0}, \alpha_j, f, \eta)$ for one-electron steps, while the two-electron $\mathrm{CO_2}$ activation step uses single-step symmetry factor $\alpha_A/2$ with charge coupling $2f$:

$$
k_A^+(\eta) = \mathrm{bvF}\bigl(k_{A,0}^+, \tfrac{\alpha_A}{2}, 2f, \eta\bigr) = k_{A,0}^+ e^{\alpha_A f \eta}, \qquad k_A^-(\eta) = \mathrm{bvR}\bigl(k_{A,0}^-, \tfrac{\alpha_A}{2}, 2f, \eta\bigr) = k_{A,0}^- e^{-(2-\alpha_A) f \eta}.
$$

### 1.3 Core Problem Statements

The development resolves three exact global questions:

- **Problem 1 (Activity ceilings, scaling penalties & truncation error):** Over the entire $m$-dimensional intermediate free-energy landscape $\{G_j^0\}$, what is the exact global upper bound on $J(\eta)$ for homogeneous and heterogeneous $\alpha_i$? Under $G_3^0 - G_1^0 = \delta$ in four-step OER, what irreducible kinetic deficit persists at all $\eta > 0$, when do the two regime bounds cross, and by how much does single-term truncation of $\mathcal{Z}$ misstate the exact flux?
- **Problem 2 (Tafel curvature no-go & parallel escape):** Over all ideal $m$-step unicyclic Langmuir mechanisms, what global bounds govern $\widetilde{\alpha}_{\mathrm{app}}(\eta)$ and $\mathrm{d}^2 \ln J / \mathrm{d}\eta^2$? Can any single unicyclic mechanism produce a decreasing Tafel slope, and how do parallel pathways circumvent this restriction?
- **Problem 3 (Bimolecular selectivity ceiling & nonlinear elasticity):** For the 5-species nonlinear $\mathrm{CO_2RR}/\mathrm{HER}$ network, is the positive steady state unique, what tight dimensionless ceiling bounds the $\mathrm{C_2}/\mathrm{C_1}$ branching ratio $R$ and carbon selectivity $S_{\mathrm{C_2}}$, and how does second-order dimerization modify the potential sensitivity $\mathrm{d}\ln R / \mathrm{d}\eta$?

---

## 2. Explicit Model Assumptions & Validity Boundaries

Because every statement is universally quantified in Lean 4, each hypothesis is explicitly typed in the formal signatures. To prevent misapplication beyond the proven scope, the assumptions are separated into three distinct layers:

### 2.1 Thermodynamic & Linear-Scaling Assumptions

| Assumption | Formal Encoding | Scope & Exact Validity Boundary |
| :--- | :--- | :--- |
| Equilibrium excess free energies | `G0 : Fin m → ℝ`, `dG0 i := G0 (i + 1) - G0 i` | Automatically satisfies cycle closure $\sum_i \Delta G_i^0 = 0$ and gauge invariance under $G_j^0 \mapsto G_j^0 + C$. |
| Positive thermal & potential scales | `β_pos : 0 < β`, `f_pos : 0 < f` | $\beta$ and $f$ are independent positive reals in the Lean proofs; numerical evaluations in the paper set $\beta = 1/(k_B T)$ and $f = F/(RT)$ in matching eV/V units. |
| Oxide linear-scaling equality | `hLSR : p4.G0 3 - p4.G0 1 = δ` | Imposed as an exact equality for $m = 4$. Theorems 1B(A)–(E) and three-term doubling hold for **all** $\delta \in \mathbb{R}$; only `thm1b_oer_lsr_centered_single_term_gt_two` requires $\delta \ge 0$. Departures from exact equality (scaling-breaking space) lie outside the LSR theorems and are bounded instead by the unconstrained Theorem 1A. |

### 2.2 Butler–Volmer Kinetic Assumptions

| Assumption | Formal Encoding | Scope & Exact Validity Boundary |
| :--- | :--- | :--- |
| Strictly positive prefactors & rates | `ν_pos`, `kVp_pos` ... `k2d_pos` | Required throughout so all logarithms, ratios, and Christiansen weights remain strictly positive. |
| Constant transfer coefficients | `α : Fin m → ℝ`, `αV_mem` ... `α2d_mem` | Transfer coefficients are $\eta$-independent (no Marcus quadratic potential dependence). In Suite 2, the curvature identities `thm2a_hasDerivAt_*`, `thm2b_hasDerivAt_alphaTilde`, `thm2b_slopeVar_*`, `thm2b_log_flux_second_deriv_*`, and `thm2b_tafelSlope_lt_of_alphaApp_pos` hold for **arbitrary real** $n_i, \alpha_i$ with $n_e > 0$; only anodic monotonicity (`thm2a_log_flux_deriv_pos_of_nonneg`, `thm2b_tafelSlope_strictMonoOn`) requires $n_i \ge 0$ and $\alpha_i \ge 0$. |
| Unit electron steps in Suite 1 | `hn : ∀ i, p.n i = 1` | Required for the diagonal geometric-series factorization in Theorems 1A, 1A-het, 1B, and the exact OER BV bridge (C3). Purely chemical steps ($n_i = 0$) are permitted in Core (C1–C2) and Suite 2 (2A, 2B(i)–(iii)). |
| Two-electron activation in Suite 3 | `bvForward kA0p (αA/2) (2*f) η`, `αA ∈ [0,1]` | Effective forward exponent is $\alpha_A \in [0,1]$, so reverse exponent is $-(2 - \alpha_A) \in [-2, -1]$. All seven transfer coefficients lie in $[0,1]$ in Theorem 3C. |
| Irreversible downstream $\mathrm{CO_2RR}$ steps | Steps (1), (1d), (2), (2d) are unidirectional | Appropriate far from $\mathrm{CO_2RR}$ equilibrium at cathodic overpotentials; excludes near-equilibrium $\mathrm{C_1}/\mathrm{C_2}$ back-reactions. |

### 2.3 Ideal Langmuir & Non-Ideal Interaction Boundaries

All three theorem suites operate within the **ideal Langmuir mean-field regime** and explicitly exclude the following non-ideal physical effects:

- **Single site type & monodentate intermediates:** All coverages satisfy a single linear conservation law $\sum_j \theta_j = 1$ (except in Theorem 2C, where two independent unicyclic site populations carry additive currents $I = J_1 + J_2$ with fixed site partition; shared-site branching requires a coupled multi-pathway network).
- **No lateral interactions or coverage-dependent energies:** $G_j^0$ and $E_{a,i}$ are independent of $\theta$. Frumkin/Temkin lateral interactions, which make $G_j^0(\theta)$ coverage-dependent, lie outside the unicyclic exponential family and provide an alternative physical route to non-concave Tafel behavior.
- **No potential-dependent site reconstruction, double-layer, pH, or mass-transport coupling:** Bulk activities (such as local $[\mathrm{CO_2}]$ and $[\mathrm{H^+}]$) and active site counts are treated as constant parameters; concentration polarization and explicit Frumkin double-layer corrections are outside the formal model.
- **Carbon selectivity vs. Faradaic efficiency:** Theorem 3B bounds the carbon branching ratio $R = J_{\mathrm{C_2}}/J_{\mathrm{C_1}}$ and the carbon fraction $S_{\mathrm{C_2}} = 2J_{\mathrm{C_2}}/(J_{\mathrm{C_1}} + 2J_{\mathrm{C_2}})$. It does **not** directly bound the electron-weighted Faradaic efficiency $\mathrm{FE}_{\mathrm{C_2}} = 12 J_{\mathrm{C_2}} / (8 J_{\mathrm{C_1}} + 12 J_{\mathrm{C_2}} + 2 J_{\mathrm{HER}})$, which depends on $J_{\mathrm{HER}}$ and satisfies $\mathrm{FE}_{\mathrm{C_2}} < S_{\mathrm{C_2}}$ even as $J_{\mathrm{HER}} \to 0$ because $\mathrm{C_2H_4}$ consumes $6\,e^-$ per carbon versus $8\,e^-$ per carbon for $\mathrm{CH_4}$.
- **One-sided diagnostic logic of Tafel curvature:** Theorem 2B proves that a decreasing Tafel slope (in any positive-$\alpha_{\mathrm{app}}$ regime) **excludes** every ideal unicyclic Langmuir mechanism; it does **not** positively identify any specific alternative mechanism (such as lattice-oxygen participation) without independent experimental evidence.

---

## 3. Proof Architecture & Dependency Map

The formalization is organized as a directed acyclic graph rooted in `ChemPaperLib.Electrochemistry.ButlerVolmer` and `Papers.ElectrocatalysisHER_OER.Defs`, feeding five specialized modules and converging on a single audit target `Statement.lean`:

```mermaid
flowchart TD
    BV["ChemPaperLib.Electrochemistry.ButlerVolmer (bvForward, bvReverse)"]
    OERBase["Papers.ElectrocatalysisHER_OER.Defs (oerDenom, oerNetFlux, oerNetFluxBV)"]

    Core["Core.lean (C0 Jensen, C1 Steady State, C2 Exponential Family)"]
    Compat["CompatOER.lean (C3 Exact 4-Step OER Bridge)"]
    Sabatier["SabatierLSR.lean (Suite 1: Thm 1A, 1A-het, 1B)"]
    Tafel["TafelNoGo.lean (Suite 2: Thm 2A, 2B, 2C)"]
    CO2["NonlinearCO2RR.lean (Suite 3: Thm 3A, 3B, 3C)"]
    Stmt["Statement.lean (51 Verified Top-Level Declarations)"]

    BV --> Core
    BV --> CO2
    OERBase --> Compat
    Core --> Compat
    Core --> Sabatier
    Core --> Tafel
    Core --> Stmt
    Compat --> Stmt
    Sabatier --> Stmt
    Tafel --> Stmt
    CO2 --> Stmt
```

Inside the three theorem suites, the internal analytical dependencies follow three parallel pipelines:

```mermaid
flowchart TD
    C0["C0: Weighted Jensen + Equality"]
    C1["C1: Unique Unicyclic Steady State"]
    C2["C2: Christiansen Exponential Family"]

    C1 --> C2
    C2 --> S1A["1A: Global m-Step Sabatier Ceiling + Iff"]
    C0 --> S1A
    C2 --> S1Ahet["1A-het: Dual-Diagonal Harmonic Ceiling"]
    C0 --> S1Ahet
    C2 --> S1B["1B: 4-Step OER LSR Ceilings, Crossover & Truncation"]
    C0 --> S1B
    S1A --> S1B

    C2 --> S2A["2A: Gibbs Mean & Global Tafel Envelope"]
    S2A --> S2B["2B: Negative-Variance Identity, Dichotomy, Log-Concavity & Popoviciu"]
    S2B --> S2C["2C: Parallel Variance Competition & Analytic Witness"]

    S3A["3A: 5-Species Mass-Action Quadratic Steady State"]
    S3A --> S3B["3B: Competition-Number Ceiling & Positive-Rate Tightness"]
    S3A --> S3C["3C: HER Bounds, Dimerization Elasticity & Sensitivity Envelope"]
```

| Module | File Link | Role in Proof Architecture | Registered Declarations |
| :--- | :--- | :--- | ---: |
| Core | [Core.lean](Core.lean) | Weighted/equal-weight Jensen, unicyclic steady state, Christiansen exponential family | 5 |
| CompatOER | [CompatOER.lean](CompatOER.lean) | Exact spanning-tree bridge to the 4-step OER baseline | 3 |
| SabatierLSR | [SabatierLSR.lean](SabatierLSR.lean) | Suite 1: $m$-step Sabatier ceilings, harmonic heterogeneous bounds, 4-step OER LSR limits & truncation | 18 |
| TafelNoGo | [TafelNoGo.lean](TafelNoGo.lean) | Suite 2: Tafel envelope, negative-variance curvature no-go, Popoviciu floor, parallel witness | 16 |
| NonlinearCO2RR | [NonlinearCO2RR.lean](NonlinearCO2RR.lean) | Suite 3: 5-species $\mathrm{CO_2RR}/\mathrm{HER}$ steady state, $\chi$-ceiling, elasticity & envelope | 9 |
| Statement | [Statement.lean](Statement.lean) | Top-level re-export index for `scripts/verify_axioms.sh` | **51** |

---

## 4. Step-by-Step Mathematical Derivation

In all anchors below, **FQN** refers to the exact registered theorem name in `Conjectures.ElectrocatalysisGlobalLimits.Statement`.

### 4.0 Core Foundations & Exact Four-Step OER Compatibility Bridge (Theorems C0–C3)

#### Lemma C0: Exponentially Weighted Jensen Inequality and Strict Equality

Let $\iota$ be a finite nonempty index set, $p : \iota \to (0,\infty)$ with $\sum_{x \in \iota} p_x = 1$, and $a : \iota \to \mathbb{R}$. Because $\exp$ is strictly convex on $\mathbb{R}$ (`strictConvexOn_exp`),

$$
\exp\!\left(\sum_{x \in \iota} p_x a_x\right) \le \sum_{x \in \iota} p_x \exp(a_x),
$$

with equality if and only if $a_x = a_y$ for all $x, y \in \iota$. Taking uniform weights $p_i = 1/m$ on `Fin m` gives the equal-weight corollary $m \exp\!\left(\frac{1}{m}\sum_{i} a_i\right) \le \sum_{i} \exp(a_i)$, with equality iff all $a_i$ coincide (`exp_equal_weight_jensen`, `exp_equal_weight_jensen_eq_iff`, [Core.lean](Core.lean#L35-L53)).

- **Lean anchors:** `c0_exp_weighted_jensen` ([Statement.lean](Statement.lean#L26-L29), [Core.lean](Core.lean#L15-L19)); `c0_exp_weighted_jensen_eq_iff` ([Statement.lean](Statement.lean#L31-L34), [Core.lean](Core.lean#L21-L26)).

#### Theorem C1: Existence and Uniqueness of the Unicyclic Steady State

For $j, i \in \mathbb{Z}/m\mathbb{Z}$, let $d(j,i) := (i - j) \bmod m \in \{0, \dots, m-1\}$ be the cyclic forward distance (`cyclicDist`, [Core.lean](Core.lean#L55)). Define the Christiansen path term, state weight, and denominator:

$$
\mathcal{T}(i,j) := \frac{1}{k_i^+} \prod_{r=0}^{d(j,i)-1} \frac{k_{j+r}^-}{k_{j+r}^+}, \qquad \mathcal{W}_j := \sum_{i=0}^{m-1} \mathcal{T}(i,j), \qquad \mathcal{Z} := \sum_{j=0}^{m-1} \mathcal{W}_j,
$$

and set $\theta_j^\star := \mathcal{W}_j / \mathcal{Z}$ and $J^\star := \bigl(1 - \prod_{r=0}^{m-1} k_r^-/k_r^+\bigr) / \mathcal{Z}$.

**Derivation of existence:** Re-indexing $i = j + d$ with $d \in \{0,\dots,m-1\}$ expresses $\mathcal{W}_j = \sum_{d=0}^{m-1} \tau_j(d)$, where $\tau_j(d) := (k_{j+d}^+)^{-1} \prod_{r=0}^{d-1} k_{j+r}^-/k_{j+r}^+$ (`termAtDistance`, [Core.lean](Core.lean#L110-L135)). Two identities hold directly:

$$
\tau_j(d+1) = \frac{k_j^-}{k_j^+} \tau_{j+1}(d), \qquad \tau_j(m) = \frac{1}{k_j^+} \prod_{r=0}^{m-1} \frac{k_r^-}{k_r^+}.
$$

Summing the recursion over $d = 0, \dots, m-1$ shifts the index by $1$ and cancels all interior terms except $d=0$ on the right and $d=m$ on the left:

$$
\mathcal{W}_j + \tau_j(m) = \frac{1}{k_j^+} + \frac{k_j^-}{k_j^+} \mathcal{W}_{j+1}.
$$

Multiplying through by $k_j^+ > 0$ gives $k_j^+ \mathcal{W}_j - k_j^- \mathcal{W}_{j+1} = 1 - \prod_r k_r^-/k_r^+$. Dividing by $\mathcal{Z} > 0$ verifies $k_j^+ \theta_j^\star - k_j^- \theta_{j+1}^\star = J^\star$, while positivity of every $\mathcal{T}(i,j)$ yields $\theta_j^\star > 0$ and $\sum_j \theta_j^\star = 1$.

**Derivation of uniqueness (sign-propagation argument):** Suppose $(\theta, J)$ also satisfies $\sum_j \theta_j = 1$ and $k_i^+ \theta_i - k_i^- \theta_{i+1} = J$. Set $\delta_i := \theta_i - \theta_i^\star$ and $\Delta := J - J^\star$, so $\sum_i \delta_i = 0$ and $k_i^+ \delta_i - k_i^- \delta_{i+1} = \Delta$. Replacing $\delta$ by $-\delta$ if necessary, assume $\Delta \ge 0$, which gives $k_i^- \delta_{i+1} \le k_i^+ \delta_i$ for all $i$. Since $\sum_i \delta_i = 0$, some index $j$ satisfies $\delta_j \le 0$. Because $k_i^+, k_i^- > 0$, induction on $d$ gives $\delta_{j+d} \le 0$ for all $d$, hence $\delta_i \le 0$ everywhere. Combined with $\sum_i \delta_i = 0$, this forces $\delta \equiv 0$, whence $\theta = \theta^\star$ and $J = J^\star$ (uniformly in equilibrium and nonequilibrium regimes).

- **Lean anchor:** `c1_unicyclic_steady_exists_unique` ([Statement.lean](Statement.lean#L36-L45), [Core.lean](Core.lean#L176-L212)).

#### Theorem C2: Christiansen Exponential-Family Representation

Substituting the Butler–Volmer rate laws of Section 1.1 into $\mathcal{T}(i,j;\eta)$ gives:

$$
\frac{1}{k_i^+(\eta)} = \exp\!\bigl(-\ln \nu_i + \beta(E_{a,i} + \alpha_i \Delta G_i^0) - \alpha_i n_i f \eta\bigr), \qquad \frac{k_{j+r}^-(\eta)}{k_{j+r}^+(\eta)} = \exp\!\bigl(\beta \Delta G_{j+r}^0 - n_{j+r} f \eta\bigr).
$$

Because $\sum_{r=0}^{d(j,i)-1} \Delta G_{j+r}^0 = G_i^0 - G_j^0$ telescopes (`sum_dG0_along`, [Core.lean](Core.lean#L279-L286)) and $G_i^0 + \alpha_i (G_{i+1}^0 - G_i^0) = (1 - \alpha_i) G_i^0 + \alpha_i G_{i+1}^0$, multiplying over $r = 0, \dots, d(j,i)-1$ collapses every Christiansen term into a single exponential linear in $\eta$:

$$
\mathcal{T}(i,j;\eta) = \exp\bigl(L_0(i,j) - X(i,j) f \eta\bigr),
$$

with **cumulative path charge**, **electrochemical length** (`slopeX`), and **zero-drive log-weight** (`logTerm0`):

$$
N(j \to i) := \sum_{r=0}^{d(j,i)-1} n_{j+r}, \qquad X(i,j) := N(j \to i) + \alpha_i n_i,
$$

$$
L_0(i,j) := -\ln \nu_i + \beta\bigl(E_{a,i} + (1 - \alpha_i) G_i^0 + \alpha_i G_{i+1}^0 - G_j^0\bigr).
$$

Using $\prod_r k_r^-(\eta)/k_r^+(\eta) = \exp(-n_e f \eta)$ yields the master flux formula:

$$
J(\eta) = \frac{1 - e^{-n_e f \eta}}{\displaystyle\sum_{i=0}^{m-1} \sum_{j=0}^{m-1} \exp\bigl(L_0(i,j) - X(i,j) f \eta\bigr)}.
$$

- **Lean anchors:** `c2_christiansenTerm_eq_exp` ([Statement.lean](Statement.lean#L47-L51), [Core.lean](Core.lean#L305-L314)); `c2_flux_eq_exp_ratio` ([Statement.lean](Statement.lean#L53-L56), [Core.lean](Core.lean#L316-L326)).

#### Theorem C3: Exact Bridge to the Four-Step OER Spanning-Tree Baseline

For $m = 4$ and positive rates $k^+, k^- : \mathrm{Fin}\ 4 \to (0,\infty)$, multiplying $\mathcal{T}(j+d, j)$ by $\prod_{k=0}^{3} k_k^+$ cancels the $d$ forward constants $k_{j}^+, \dots, k_{j+d-1}^+$ in the path product and the factor $k_{j+d}^+$ in the prefactor, leaving the product of $d$ reverse constants along the path from $j$ to $j+d$ and $3-d$ forward constants on the remaining edges:

$$
\mathcal{W}_j \prod_{i=0}^{3} k_i^+ = k_{j+1}^+ k_{j+2}^+ k_{j+3}^+ + k_j^- k_{j+2}^+ k_{j+3}^+ + k_j^- k_{j+1}^- k_{j+3}^+ + k_j^- k_{j+1}^- k_{j+2}^- = \mathrm{oerTreeWeight}(k^+, k^-, j).
$$

Summing over $j \in \mathrm{Fin}\ 4$ establishes $\mathcal{Z}(k^+, k^-) \prod_{i=0}^{3} k_i^+ = \mathrm{oerDenom}(k^+, k^-)$. Writing $1 - \prod_i (k_i^-/k_i^+) = (\prod_i k_i^+ - \prod_i k_i^-)/\prod_i k_i^+$ yields exact equality of net fluxes $J^\star(k^+, k^-) = \mathrm{oerNetFlux}(k^+, k^-)$, and instantiating $n_i = 1$ with `toOERBVParams` yields $J_p(\eta) = \mathrm{oerNetFluxBV}(p_{\mathrm{OER}}, \eta)$ for all $\eta \in \mathbb{R}$.

- **Lean anchors:** `c3_compat_oer_denom` ([Statement.lean](Statement.lean#L58-L61), [CompatOER.lean](CompatOER.lean#L30-L35)); `c3_compat_oer_netFlux` ([Statement.lean](Statement.lean#L63-L66), [CompatOER.lean](CompatOER.lean#L37-L45)); `c3_compat_oer_flux` ([Statement.lean](Statement.lean#L68-L70), [CompatOER.lean](CompatOER.lean#L58-L66)).

---

### 4.1 Suite 1: Global $m$-Step Sabatier Limits, Heterogeneous Harmonic Bounds & Four-Step OER Linear-Scaling Penalty

#### Theorem 1A: Global $m$-Step Sabatier Ceiling and Exact Equality Characterization

Assume $n_i = 1$, $\alpha_i = \alpha \in \mathbb{R}$ for all $i \in \mathrm{Fin}\ m$, and $\eta > 0$ (write $u = f\eta > 0$). Define the arithmetic mean intrinsic barrier and geometric mean attempt frequency:

$$
\bar{E}_a := \frac{1}{m} \sum_{i=0}^{m-1} E_{a,i}, \qquad \bar{\nu}_G := \exp\!\left(\frac{1}{m}\sum_{i=0}^{m-1} \ln \nu_i\right) = \left(\prod_{i=0}^{m-1} \nu_i\right)^{1/m}.
$$

**Step 1 (Diagonal re-indexing).** Re-index the double sum by cyclic distance $d = i - j$ (`sum_diagonal`, [Core.lean](Core.lean#L73-L81)). Since $X(i, i-d) = d + \alpha$, the factor $e^{-du}$ factors out of each $d$-diagonal (`denom_eq_diagonals`, [SabatierLSR.lean](SabatierLSR.lean#L58-L70)):

$$
\mathcal{Z}(\eta) = \sum_{d=0}^{m-1} e^{-d u} \sum_{i=0}^{m-1} \exp\bigl(\xi_d(i)\bigr), \qquad \xi_d(i) := -\ln \nu_i + \beta\bigl(E_{a,i} + G_i^0 - G_{i-d}^0 + \alpha \Delta G_i^0\bigr) - \alpha u.
$$

**Step 2 (Exact $d$-independence of the diagonal mean).** Summing $\xi_d(i)$ over $i \in \mathbb{Z}/m\mathbb{Z}$, cyclic shift invariance gives $\sum_i (G_i^0 - G_{i-d}^0) = 0$ and cycle closure gives $\sum_i \Delta G_i^0 = 0$. Therefore every diagonal shares the exact same mean exponent (`diagonalExponent_mean`, [SabatierLSR.lean](SabatierLSR.lean#L48-L56)):

$$
\bar{\xi} := \frac{1}{m} \sum_{i=0}^{m-1} \xi_d(i) = -\ln \bar{\nu}_G + \beta \bar{E}_a - \alpha u.
$$

**Step 3 (Equal-weight Jensen bound & geometric series).** Applying Lemma C0 with uniform weights $1/m$ on each diagonal gives $\sum_i e^{\xi_d(i)} \ge m e^{\bar{\xi}}$. Summing the geometric series $\sum_{d=0}^{m-1} e^{-du} = (1 - e^{-mu})/(1 - e^{-u})$ for $u > 0$ yields:

$$
\mathcal{Z}(\eta) \ge \frac{1 - e^{-mu}}{1 - e^{-u}} \cdot m \bar{\nu}_G^{-1} e^{\beta \bar{E}_a - \alpha u}.
$$

Inverting into $J(\eta) = (1 - e^{-mu}) / \mathcal{Z}(\eta)$ cancels $1 - e^{-mu} > 0$ and yields the global $m$-step Sabatier ceiling:

$$
J(\eta) \le J_{\mathrm{Sab}}(\alpha, \eta) := \frac{\bar{\nu}_G}{m} e^{-\beta \bar{E}_a} e^{\alpha u} \bigl(1 - e^{-u}\bigr).
$$

**Step 4 (Exact attainment conditions).** If $m = 1$, there is only one term and equality holds identically. For $m \ge 2$ and $u > 0$, equality in $\mathcal{Z}(\eta)$ requires equality in Jensen on every diagonal $d \in \mathrm{Fin}\ m$, i.e., $\xi_d(i) = \bar{\xi}$ for all $d, i$. Comparing $d = 0$ and $d = 1$ at fixed $i$ yields $\beta(G_i^0 - G_{i-1}^0) = 0$, so $G_i^0 = G_j^0$ for all $i, j$ (since $\beta > 0$). Substituting $G_i^0 \equiv \text{const}$ into $\xi_0(i) = \xi_0(j)$ gives $-\ln \nu_i + \beta E_{a,i} = -\ln \nu_j + \beta E_{a,j}$, equivalently $\nu_i e^{-\beta E_{a,i}} = \nu_j e^{-\beta E_{a,j}}$ for all $i, j$. Conversely, these two degeneracy conditions make $\xi_d(i) = \bar{\xi}$ identically.

**Step 5 (Single-term truncation ratio at the optimum).** Define $M(\eta) := \max_{i,j} \mathcal{T}(i,j;\eta)$ and $J_{\mathrm{single}}(\eta) := (1 - e^{-n_e u})/M(\eta)$, so $J_{\mathrm{single}}/J = \mathcal{Z}/M$. At any Sabatier-optimal configuration, $\mathcal{T}(i,j;\eta) = e^{-d(j,i) u} e^{\bar{\xi}}$, whose maximum for $u > 0$ is $e^{\bar{\xi}}$ (attained at $d = 0$). Hence:

$$
\frac{J_{\mathrm{single}}(\eta)}{J(\eta)} = m \sum_{d=0}^{m-1} e^{-d u} = m \frac{1 - e^{-m u}}{1 - e^{-u}} \in (m, m^2) \qquad (m \ge 2,\ u > 0),
$$

because $1 < \sum_{d=0}^{m-1} e^{-du} < m$ when $0 < e^{-u} < 1$.

- **Lean anchors:** `thm1a_sabatier_global_ceiling` ([Statement.lean](Statement.lean#L74-L77), [SabatierLSR.lean](SabatierLSR.lean#L120-L125)); `thm1a_sabatier_ceiling_eq_m1` ([Statement.lean](Statement.lean#L79-L83), [SabatierLSR.lean](SabatierLSR.lean#L172-L177)); `thm1a_sabatier_ceiling_eq_iff` ([Statement.lean](Statement.lean#L85-L90), [SabatierLSR.lean](SabatierLSR.lean#L179-L202)); `thm1a_sabatier_single_term_ratio` ([Statement.lean](Statement.lean#L92-L99), [SabatierLSR.lean](SabatierLSR.lean#L231-L261)); `thm1a_sabatier_single_term_ratio_bounds` ([Statement.lean](Statement.lean#L101-L108), [SabatierLSR.lean](SabatierLSR.lean#L263-L288)).

#### Theorem 1A-het: Dual-Diagonal Harmonic Ceiling for Heterogeneous Transfer Coefficients

Now let $m \ge 2$, $n_i = 1$, and allow step-dependent transfer coefficients $\alpha_i \in (0,1)$. On a general diagonal $d$, the factor $\alpha_i \Delta G_i^0$ no longer sums to zero under equal weights. However, on the two extreme diagonals $d = 0$ (i.e., $j = i$) and $d = m - 1$ (i.e., $j = i + 1$), the free-energy differences reduce purely to $\alpha_i \Delta G_i^0$ and $-(1-\alpha_i)\Delta G_i^0$:

$$
L_0(i,i) - X(i,i) u = -\ln \nu_i + \beta E_{a,i} + \alpha_i (\beta \Delta G_i^0) - \alpha_i u,
$$

$$
L_0(i, i+1) - X(i, i+1) u = -\ln \nu_i + \beta E_{a,i} + (1 - \alpha_i)(-\beta \Delta G_i^0) - (m - (1 - \alpha_i)) u.
$$

Define the harmonic means $\bar{\alpha}_H := \bigl(\frac{1}{m}\sum_i \alpha_i^{-1}\bigr)^{-1}$ and $\overline{1-\alpha}_H := \bigl(\frac{1}{m}\sum_i (1-\alpha_i)^{-1}\bigr)^{-1}$, together with the probability weights and prefactors:

$$
w_i^{(0)} := \frac{\bar{\alpha}_H}{m \alpha_i}, \qquad w_i^{(m-1)} := \frac{\overline{1-\alpha}_H}{m (1 - \alpha_i)}, \qquad A_k := \exp\!\left(\sum_{i=0}^{m-1} w_i^{(k)} \bigl(-\ln(w_i^{(k)} \nu_i) + \beta E_{a,i}\bigr)\right) \quad (k \in \{0, m-1\}).
$$

**General harmonic-diagonal inequality (`harmonic_diagonal_le`, [SabatierLSR.lean](SabatierLSR.lean#L316-L368)):** For any positive $a_i > 0$ and zero-sum $b_i$ ($\sum_i b_i = 0$), the weights $w_i = \bar{a}_H / (m a_i)$ satisfy $w_i > 0$, $\sum_i w_i = 1$, and $w_i a_i = \bar{a}_H / m$ (independent of $i$!). Consequently $\sum_i w_i a_i b_i = \frac{\bar{a}_H}{m} \sum_i b_i = 0$ and $\sum_i w_i (s + k a_i) = s + k \bar{a}_H$. Applying Lemma C0 to the shifted exponents $y_i = -\ln(w_i \nu_i) + \beta E_{a,i} + a_i b_i - (s + k a_i) u$ cancels the $w_i$ on the right-hand side via $w_i e^{-\ln w_i} = 1$:

$$
\sum_{i=0}^{m-1} \exp\bigl(-\ln \nu_i + \beta E_{a,i} + a_i b_i - (s + k a_i) u\bigr) = \sum_{i=0}^{m-1} w_i e^{y_i} \ge \exp\!\left(\sum_{i=0}^{m-1} w_i y_i\right) = A_w \exp\bigl(-(s + k \bar{a}_H) u\bigr).
$$

Instantiating $(a_i, b_i, s, k) = (\alpha_i, \beta\Delta G_i^0, 0, 1)$ bounds the $d=0$ diagonal by $A_0 e^{-\bar{\alpha}_H u}$, and $(1-\alpha_i, -\beta\Delta G_i^0, m, -1)$ bounds the $d = m-1$ diagonal by $A_{m-1} e^{-(m - \overline{1-\alpha}_H) u}$. Since $m \ge 2$, the diagonals $d=0$ and $d = -1 \pmod m$ are disjoint subsets of the positive denominator sum, yielding:

$$
\mathcal{Z}(\eta) \ge A_0 e^{-\bar{\alpha}_H u} + A_{m-1} e^{-(m - \overline{1-\alpha}_H) u},
$$

$$
J(\eta) \le \frac{1 - e^{-m u}}{A_0 e^{-\bar{\alpha}_H u} + A_{m-1} e^{-(m - \overline{1-\alpha}_H) u}} < \frac{1 - e^{-m u}}{A_0} e^{\bar{\alpha}_H u} \qquad (\eta > 0).
$$

- **Lean anchors:** `thm1a_het_denom_lower` ([Statement.lean](Statement.lean#L110-L115), [SabatierLSR.lean](SabatierLSR.lean#L402-L422)); `thm1a_het_global_ceiling` ([Statement.lean](Statement.lean#L117-L123), [SabatierLSR.lean](SabatierLSR.lean#L424-L433)); `thm1a_het_fwd_ceiling_strict` ([Statement.lean](Statement.lean#L125-L130), [SabatierLSR.lean](SabatierLSR.lean#L435-L448)).

#### Theorem 1B: Four-Step OER Linear-Scaling Kinetic Ceilings, Crossover & Truncation Error

Specialize to $m = 4$, $n_i = 1$, uniform $\nu_i = \nu_0 > 0$, $E_{a,i} = E_{a,0}$, $\alpha_i = \alpha$, and the linear-scaling constraint $G_3^0 - G_1^0 = \delta$. Set $u := f\eta > 0$, $D := \beta\delta$, $x := \beta(G_2^0 - G_1^0)$ (so $\beta(G_3^0 - G_2^0) = D - x$), and $r := (\nu_0 e^{-\beta E_{a,0}})^{-1}$. Evaluating Theorem C2 on $(i,j) \in \{(1,1), (2,2), (2,1)\}$ (`oer_three_terms`, [SabatierLSR.lean](SabatierLSR.lean#L492-L512)) gives three terms that depend on the free-energy landscape **only** through $x$ and $D$:

$$
\mathcal{T}_{1,1} = r e^{\alpha x - \alpha u}, \qquad \mathcal{T}_{2,2} = r e^{\alpha(D - x) - \alpha u}, \qquad \mathcal{T}_{2,1} = r e^{(1-\alpha) x + \alpha D - (1+\alpha) u}.
$$

**(A) High-overpotential ceiling (`thm1b_oer_lsr_high_ceiling`).** Since $\{(1,1), (2,2)\}$ is a proper subset of $\mathrm{Fin}\ 4 \times \mathrm{Fin}\ 4$ and all 16 terms are positive, AM–GM (`half_exp_pair`) eliminates $x$ identically:

$$
\mathcal{Z}(\eta) > \mathcal{T}_{1,1} + \mathcal{T}_{2,2} \ge 2 r \exp\!\left(\frac{\alpha x - \alpha u + \alpha(D-x) - \alpha u}{2}\right) = 2 r \exp\!\left(\frac{\alpha D}{2} - \alpha u\right),
$$

which inverts strictly to:

$$
J(\eta) < \frac{\nu_0}{2} e^{-\beta E_{a,0}} \bigl(1 - e^{-4u}\bigr) \exp\!\left(-\frac{\alpha}{2}\beta\delta + \alpha u\right).
$$

**(B) Low-overpotential ceiling (`thm1b_oer_lsr_low_ceiling`).** For $\alpha \in (0,1)$, define $c(\alpha) := \alpha^\alpha (1-\alpha)^{1-\alpha}$ (`lsrWeightFactor`). Applying convexity of $\exp$ to $x_1 - \ln w$ and $x_2 - \ln(1-w)$ with weights $(w, 1-w)$ gives the weighted pair inequality (`weighted_exp_pair`, [SabatierLSR.lean](SabatierLSR.lean#L537-L551)):

$$
\exp\bigl(w \xi + (1-w)\zeta\bigr) \le c(w)\bigl(e^\xi + e^\zeta\bigr).
$$

Choosing $w = \alpha$, $\xi = (1-\alpha)x + \alpha D - (1+\alpha)u$, and $\zeta = \alpha(D-x) - \alpha u$ eliminates $x$ identically: $\alpha\xi + (1-\alpha)\zeta = \alpha D - 2\alpha u$. Thus $\mathcal{Z}(\eta) > \mathcal{T}_{2,1} + \mathcal{T}_{2,2} \ge r\,c(\alpha)^{-1} e^{\alpha D - 2\alpha u}$, yielding:

$$
J(\eta) < \nu_0\, c(\alpha)\, e^{-\beta E_{a,0}} \bigl(1 - e^{-4u}\bigr) \exp\bigl(-\alpha \beta\delta + 2\alpha u\bigr).
$$

**(C) Exact crossover characterization (`thm1b_oer_lsr_crossover_iff`, `thm1b_oer_lsr_crossover_half_iff`).** Equating the two exponential ceiling factors (stripped of their common $\nu_0 e^{-\beta E_{a,0}}(1 - e^{-4u})$ factor):

$$
\frac{1}{2} e^{-\frac{\alpha}{2}\beta\delta + \alpha u} = c(\alpha) e^{-\alpha\beta\delta + 2\alpha u} \iff \alpha u = \frac{\alpha}{2}\beta\delta - \ln\bigl(2 c(\alpha)\bigr) \iff u = u_\times(\beta,\delta,\alpha) := \frac{\beta\delta}{2} - \frac{\ln(2 c(\alpha))}{\alpha}.
$$

Moreover, $u_\times = \beta\delta/2 \iff 2 c(\alpha) = 1 \iff c(\alpha)^{-1} = 2$. Setting weights $(\alpha, 1-\alpha)$ and values $(-\ln\alpha, -\ln(1-\alpha))$ in Lemma C0 (`c0_exp_weighted_jensen_eq_iff`) gives:

$$
\exp\bigl(-\alpha\ln\alpha - (1-\alpha)\ln(1-\alpha)\bigr) = c(\alpha)^{-1} \le \alpha \cdot \frac{1}{\alpha} + (1-\alpha) \cdot \frac{1}{1-\alpha} = 2,
$$

with equality if and only if $-\ln\alpha = -\ln(1-\alpha)$, i.e., $\alpha = 1/2$. Thus the kinetic crossover matches the thermodynamic threshold $\beta\delta/2$ if and only if $\alpha = 1/2$.

**(D)–(E) Unified $\alpha = 1/2$ ceiling & irreducible high-overpotential deficit.** At $\alpha = 1/2$, let $\ell := \ln(1 + e^{D/2 - u}) > 0$. Combining $\mathcal{T}_{1,1}$ and $\mathcal{T}_{2,1}$ gives (`oer_half_three_terms`, [SabatierLSR.lean](SabatierLSR.lean#L749-L778)):

$$
\mathcal{T}_{1,1} + \mathcal{T}_{2,1} = r e^{\frac{x}{2} - \frac{u}{2}}\bigl(1 + e^{\frac{D}{2} - u}\bigr) = r e^{\frac{x}{2} - \frac{u}{2} + \ell}, \qquad \mathcal{T}_{2,2} = r e^{\frac{D-x}{2} - \frac{u}{2}}.
$$

Applying AM–GM to the pair $(\mathcal{T}_{1,1} + \mathcal{T}_{2,1})$ and $\mathcal{T}_{2,2}$ cancels $x$ and yields $\mathcal{Z}(\eta) > \mathcal{T}_{1,1} + \mathcal{T}_{2,1} + \mathcal{T}_{2,2} \ge 2 r e^{\frac{D}{4} - \frac{u}{2} + \frac{\ell}{2}} = 2 r e^{\frac{D}{4} - \frac{u}{2}} \sqrt{1 + e^{\frac{D}{2} - u}}$. Inverting produces the unified $\alpha = 1/2$ ceiling:

$$
J(\eta) < \frac{\nu_0}{2} e^{-\beta E_{a,0}} \bigl(1 - e^{-4u}\bigr) \frac{e^{\frac{u}{2} - \frac{\beta\delta}{4}}}{\sqrt{1 + e^{\frac{\beta\delta}{2} - u}}}.
$$

Dividing by the unconstrained Sabatier ceiling $J_{\mathrm{Sab}}(\tfrac{1}{2}, \eta) = \frac{\nu_0}{4} e^{-\beta E_{a,0}} e^{u/2} (1 - e^{-u})$ gives the strict ratio bound and its $u \to \infty$ limit:

$$
\frac{J(\eta)}{J_{\mathrm{Sab}}(\tfrac{1}{2}, \eta)} < \frac{1 - e^{-4u}}{1 - e^{-u}} \cdot \frac{2 e^{-\beta\delta/4}}{\sqrt{1 + e^{\beta\delta/2 - u}}} \xrightarrow[u \to \infty]{} 2 e^{-\beta\delta/4}.
$$

At the oxide benchmark $\delta = 0.74\text{ eV}$ and $T = 298.15\text{ K}$ ($\beta = 38.9217\text{ eV}^{-1}$), $2 e^{-\beta\delta/4} \approx 1.4924 \times 10^{-3} = 1/670.07$.

**(F) Three-term doubling & uniform $>2\times$ single-term truncation error.** In the three-term pair above, AM–GM equality occurs when $x/2 - u/2 + \ell = (D-x)/2 - u/2$, i.e., $G_2^0 - G_1^0 = \delta/2 - \ell/\beta$. At this point:

$$
\mathcal{T}_{1,1} + \mathcal{T}_{2,1} = \mathcal{T}_{2,2} =: B, \qquad \mathcal{T}_{1,1} + \mathcal{T}_{2,2} + \mathcal{T}_{2,1} = 2 B.
$$

In general, writing $S := \mathcal{Z} - 2B$ and $M := \max_{i,j} \mathcal{T}_{i,j}$, we have the exact equivalence:

$$
\frac{J_{\mathrm{single}}(\eta)}{J(\eta)} = \frac{\mathcal{Z}(\eta)}{M(\eta)} > 2 \iff 2B + S > 2M \iff S > 2(M - B).
$$

Now specialize to the **centered LSR family** with $\delta \ge 0$, $G_0^0 = 0$, $G_1^0 = -\delta/2$, $G_2^0 = -\ell/\beta$, $G_3^0 = \delta/2$, and write $t := \beta\delta/4 \ge 0$ (so $D = 4t$ and $\ell = \ln(1 + e^{2t - u}) > 0$, whence $\ell \ge 2t - u$). Direct evaluation of all sixteen exponents $A_{ij} := (\beta G_i^0 + \beta G_{i+1}^0)/2 - \beta G_j^0 - (d(j,i) + \tfrac{1}{2}) u$ gives:

$$
A_{22} = t + \frac{\ell}{2} - \frac{u}{2}, \qquad A_{32} = t + \ell - \frac{3u}{2}, \qquad A_{31} = 3t - \frac{5u}{2},
$$

and exhaustive comparison across all 16 pairs $(i,j) \in \mathrm{Fin}\ 4 \times \mathrm{Fin}\ 4$ shows $A_{ij} \le \max(A_{22}, A_{32})$ for every $(i,j)$ ([SabatierLSR.lean](SabatierLSR.lean#L969-L980)):

- **Case 1 ($\ell \le 2u$):** Then $A_{32} \le A_{22}$, so $M \le B$. Since $\mathcal{Z} > \mathcal{T}_{1,1} + \mathcal{T}_{2,2} + \mathcal{T}_{2,1} = 2B \ge 2M$, we obtain $\mathcal{Z}/M > 2$.
- **Case 2 ($\ell > 2u$):** Then $A_{22} < A_{32}$, so $M \le \mathcal{T}_{3,2}$. Using $e^\ell = 1 + e^{2t - u}$, we compute the exact difference:

$$
\mathcal{T}_{3,2} - \mathcal{T}_{3,1} = r e^{t - 3u/2}\bigl(e^\ell - e^{2t-u}\bigr) = r e^{t - 3u/2} < r e^{t + \ell/2 - u/2} = B
$$

because $u > 0$ and $\ell > 0$. Summing the proper 5-element subset $\{(1,1),(2,2),(2,1),(3,2),(3,1)\} \subset \mathrm{Fin}\ 4 \times \mathrm{Fin}\ 4$ yields:

$$
\mathcal{Z} > 2B + \mathcal{T}_{3,2} + \mathcal{T}_{3,1} = 2\mathcal{T}_{3,2} + 2B - (\mathcal{T}_{3,2} - \mathcal{T}_{3,1}) > 2\mathcal{T}_{3,2} + B > 2\mathcal{T}_{3,2} \ge 2M.
$$

Hence $J_{\mathrm{single}}(\eta)/J(\eta) > 2$ holds strictly for all $\delta \ge 0$ and all $\eta > 0$.

- **Lean anchors:**
  - `thm1b_oer_lsr_high_ceiling` ([Statement.lean](Statement.lean#L132-L139), [SabatierLSR.lean](SabatierLSR.lean#L564-L594))
  - `thm1b_oer_lsr_low_ceiling` ([Statement.lean](Statement.lean#L141-L148), [SabatierLSR.lean](SabatierLSR.lean#L596-L631))
  - `thm1b_oer_lsr_crossover_iff` ([Statement.lean](Statement.lean#L150-L154), [SabatierLSR.lean](SabatierLSR.lean#L649-L666))
  - `thm1b_oer_lsr_crossover_half_iff` ([Statement.lean](Statement.lean#L156-L158), [SabatierLSR.lean](SabatierLSR.lean#L671-L710))
  - `thm1b_oer_lsr_half_ceiling` ([Statement.lean](Statement.lean#L160-L167), [SabatierLSR.lean](SabatierLSR.lean#L786-L824))
  - `thm1b_oer_lsr_half_ceiling_ratio` ([Statement.lean](Statement.lean#L169-L177), [SabatierLSR.lean](SabatierLSR.lean#L826-L868))
  - `thm1b_oer_lsr_half_ceiling_ratio_tendsto` ([Statement.lean](Statement.lean#L179-L184), [SabatierLSR.lean](SabatierLSR.lean#L712-L746))
  - `thm1b_oer_lsr_three_term_doubling` ([Statement.lean](Statement.lean#L186-L199), [SabatierLSR.lean](SabatierLSR.lean#L871-L889))
  - `thm1b_oer_lsr_single_term_gt_two_iff` ([Statement.lean](Statement.lean#L201-L207), [SabatierLSR.lean](SabatierLSR.lean#L891-L898))
  - `thm1b_oer_lsr_centered_single_term_gt_two` ([Statement.lean](Statement.lean#L209-L216), [SabatierLSR.lean](SabatierLSR.lean#L900-L1008))

---

### 4.2 Suite 2: Global Tafel Envelope, Negative-Variance Curvature No-Go & Parallel-Pathway Escape

#### Theorem 2A: Exact Gibbs Derivatives and Global Tafel Envelope

Using Theorem C2, define the normalized Gibbs weights (`gibbsWeight`), the mechanistic Gibbs-mean transfer coefficient (`alphaTilde`), its variance (`slopeVar`), the full apparent transfer coefficient (`alphaApp`), and the instantaneous Tafel slope (`tafelSlope`) ([TafelNoGo.lean](TafelNoGo.lean#L31-L46)):

$$
w_{ij}(\eta) := \frac{\mathcal{T}(i,j;\eta)}{\mathcal{Z}(\eta)} > 0, \qquad \sum_{i,j} w_{ij}(\eta) = 1,
$$

$$
\widetilde{\alpha}_{\mathrm{app}}(\eta) := \sum_{i,j} w_{ij}(\eta) X(i,j), \qquad V(\eta) := \sum_{i,j} w_{ij}(\eta) \bigl(X(i,j) - \widetilde{\alpha}_{\mathrm{app}}(\eta)\bigr)^2,
$$

$$
\alpha_{\mathrm{app}}(\eta) := \widetilde{\alpha}_{\mathrm{app}}(\eta) + \frac{n_e}{e^{n_e f \eta} - 1}, \qquad b(\eta) := \frac{\ln 10}{f\,\alpha_{\mathrm{app}}(\eta)}.
$$

**First derivatives:** Since $\frac{\mathrm{d}}{\mathrm{d}\eta}\mathcal{T}(i,j;\eta) = -f X(i,j) \mathcal{T}(i,j;\eta)$, summing over $(i,j)$ gives $\mathcal{Z}'(\eta) = -f \sum_{i,j} \mathcal{T}(i,j;\eta) X(i,j)$, and dividing by $-\mathcal{Z}(\eta)$ yields:

$$
\frac{\mathrm{d}}{\mathrm{d}\eta}\bigl(-\ln \mathcal{Z}(\eta)\bigr) = f\,\widetilde{\alpha}_{\mathrm{app}}(\eta) \qquad (\forall \eta \in \mathbb{R}).
$$

For $\eta > 0$, $1 - e^{-n_e f\eta} > 0$ (since $n_e, f > 0$), so $\ln J(\eta) = \ln(1 - e^{-n_e f\eta}) - \ln \mathcal{Z}(\eta)$. Differentiating the Nernst factor gives:

$$
\frac{\mathrm{d}}{\mathrm{d}\eta} \ln\bigl(1 - e^{-n_e f\eta}\bigr) = \frac{n_e f e^{-n_e f\eta}}{1 - e^{-n_e f\eta}} = \frac{f n_e}{e^{n_e f\eta} - 1},
$$

and therefore $\frac{\mathrm{d}}{\mathrm{d}\eta} \ln J(\eta) = f\,\alpha_{\mathrm{app}}(\eta)$.

**Global envelope & anodic monotonicity:** Because $\{w_{ij}(\eta)\}$ is a probability distribution, $a \le X(i,j) \le b$ for all $(i,j)$ immediately implies $a \le \widetilde{\alpha}_{\mathrm{app}}(\eta) \le b$. When $n_i = 1$ and $\alpha_{\min} \le \alpha_i \le \alpha_{\max}$, we have $X(i,j) = d(j,i) + \alpha_i \in [\alpha_{\min}, (m-1) + \alpha_{\max}]$, establishing the parameter-free global envelope:

$$
\alpha_{\min} \le \widetilde{\alpha}_{\mathrm{app}}(\eta) \le (m - 1) + \alpha_{\max}.
$$

Finally, when $n_i \ge 0$ and $\alpha_i \ge 0$ for all $i$, every $X(i,j) \ge 0$, so $\widetilde{\alpha}_{\mathrm{app}}(\eta) \ge 0$. Adding the strictly positive Nernst pole $n_e/(e^{n_e f\eta} - 1) > 0$ gives $f\,\alpha_{\mathrm{app}}(\eta) > 0$ for all $\eta > 0$, proving strict monotonicity of $J(\eta)$ on $(0,\infty)$.

- **Lean anchors:**
  - `thm2a_hasDerivAt_neg_log_denom` ([Statement.lean](Statement.lean#L220-L223), [TafelNoGo.lean](TafelNoGo.lean#L173-L185))
  - `thm2a_hasDerivAt_log_flux` ([Statement.lean](Statement.lean#L225-L228), [TafelNoGo.lean](TafelNoGo.lean#L339-L363))
  - `thm2a_alphaTilde_mem_Icc_of_bounds` ([Statement.lean](Statement.lean#L230-L233), [TafelNoGo.lean](TafelNoGo.lean#L215-L229))
  - `thm2a_alphaTilde_envelope_unit_n` ([Statement.lean](Statement.lean#L235-L239), [TafelNoGo.lean](TafelNoGo.lean#L239-L257))
  - `thm2a_log_flux_deriv_pos_of_nonneg` ([Statement.lean](Statement.lean#L241-L244), [TafelNoGo.lean](TafelNoGo.lean#L292-L294))

#### Theorem 2B: Negative-Variance Curvature No-Go, Branch-Free Dichotomy & Popoviciu Floor

**(i) Negative-variance identity.** Writing $\widetilde{\alpha}_{\mathrm{app}} = S_1 / \mathcal{Z}$ with $S_1 := \sum_{i,j} \mathcal{T}_{ij} X_{ij}$ and $S_2 := \sum_{i,j} \mathcal{T}_{ij} X_{ij}^2$, we have $S_1' = -f S_2$ and $\mathcal{Z}' = -f S_1$. By the quotient rule:

$$
\frac{\mathrm{d}\widetilde{\alpha}_{\mathrm{app}}}{\mathrm{d}\eta} = \frac{(-f S_2)\mathcal{Z} - S_1(-f S_1)}{\mathcal{Z}^2} = -f \left(\frac{S_2}{\mathcal{Z}} - \left(\frac{S_1}{\mathcal{Z}}\right)^2\right) = -f\,V(\eta) \le 0.
$$

**(ii) Branch-free zero-variance dichotomy ($V(\eta) = 0 \iff m = 1$).** If $m = 1$, there is a single state pair $(0,0)$, so $X(0,0) = \widetilde{\alpha}_{\mathrm{app}}$ and $V(\eta) = 0$. Conversely, suppose $m \ge 2$. Since $\sum_i n_i = n_e > 0$, there exists an index $k \in \mathrm{Fin}\ m$ with $n_k \ne 0$. Because $1 < m$, the cyclic distance $d(k, k+1) = 1$ while $d(k+1, k+1) = 0$, giving:

$$
X(k+1, k) - X(k+1, k+1) = N(k \to k+1) - 0 = n_k \ne 0.
$$

Thus $X(k+1, k)$ and $X(k+1, k+1)$ cannot both equal $\widetilde{\alpha}_{\mathrm{app}}(\eta)$. Since both Gibbs weights $w_{k+1,k}(\eta)$ and $w_{k+1,k+1}(\eta)$ are strictly positive, the variance sum contains a strictly positive term, so $V(\eta) > 0$. This combinatorial proof requires no sign assumption on individual $n_i$ or $\alpha_i$.

**(iii) Strict log-concavity & Tafel slope monotonicity.** Differentiating $\frac{\mathrm{d}}{\mathrm{d}\eta}\ln J = f\,\alpha_{\mathrm{app}}(\eta)$ on $(0,\infty)$ yields:

$$
\frac{\mathrm{d}^2 \ln J}{\mathrm{d}\eta^2}(\eta) = f^2 \left(-V(\eta) - \frac{n_e^2 e^{n_e f\eta}}{(e^{n_e f\eta} - 1)^2}\right) < 0 \qquad (\forall \eta > 0,\ m \ge 1),
$$

because $V(\eta) \ge 0$ and the differentiated Nernst pole is strictly positive. Hence $\alpha_{\mathrm{app}}$ is strictly decreasing on $(0,\infty)$ (`strictAntiOn_alphaApp`). For any $0 < \eta_1 < \eta_2$ with $\alpha_{\mathrm{app}}(\eta_2) > 0$, we have $0 < \alpha_{\mathrm{app}}(\eta_2) < \alpha_{\mathrm{app}}(\eta_1)$ and therefore $b(\eta_1) < b(\eta_2)$ (`thm2b_tafelSlope_lt_of_alphaApp_pos`, without sign assumptions on $n_i$ or $\alpha_i$). Under $n_i \ge 0$ and $\alpha_i \ge 0$, $\alpha_{\mathrm{app}} > 0$ holds everywhere on $(0,\infty)$, so $b(\eta)$ is strictly increasing on the entire anodic domain (`thm2b_tafelSlope_strictMonoOn`).

**(iv) Popoviciu curvature floor.** For any finite probability distribution $\{w_x\}$ on $[a,b]$ with mean $\mu$, shifting the variance center to the midpoint $c = (a+b)/2$ yields the algebraic identity (`finite_popoviciu`, [TafelNoGo.lean](TafelNoGo.lean#L600-L622)):

$$
\sum_x w_x (X_x - \mu)^2 = \sum_x w_x (X_x - c)^2 - (\mu - c)^2 \le \sum_x w_x \left(\frac{b-a}{2}\right)^2 = \frac{(b-a)^2}{4},
$$

since $|X_x - c| \le (b-a)/2$. Substituting into $(1/f)\,\mathrm{d}\widetilde{\alpha}_{\mathrm{app}}/\mathrm{d}\eta = -V(\eta)$ gives:

$$
-\frac{(b-a)^2}{4} \le \frac{1}{f}\frac{\mathrm{d}\widetilde{\alpha}_{\mathrm{app}}}{\mathrm{d}\eta}(\eta) \le 0,
$$

and for $n_i = 1$, $\alpha_i \in [\alpha_{\min}, \alpha_{\max}]$, the lower floor becomes $-\tfrac{1}{4}\bigl((m-1) + \alpha_{\max} - \alpha_{\min}\bigr)^2$.

- **Lean anchors:**
  - `thm2b_hasDerivAt_alphaTilde` ([Statement.lean](Statement.lean#L246-L248), [TafelNoGo.lean](TafelNoGo.lean#L188-L197))
  - `thm2b_slopeVar_eq_zero_iff` ([Statement.lean](Statement.lean#L250-L252), [TafelNoGo.lean](TafelNoGo.lean#L451-L460))
  - `thm2b_slopeVar_pos_iff` ([Statement.lean](Statement.lean#L254-L256), [TafelNoGo.lean](TafelNoGo.lean#L463-L473))
  - `thm2b_log_flux_second_deriv_eq` ([Statement.lean](Statement.lean#L258-L263), [TafelNoGo.lean](TafelNoGo.lean#L525-L534))
  - `thm2b_log_flux_second_deriv_neg` ([Statement.lean](Statement.lean#L265-L268), [TafelNoGo.lean](TafelNoGo.lean#L537-L542))
  - `thm2b_tafelSlope_lt_of_alphaApp_pos` ([Statement.lean](Statement.lean#L270-L273), [TafelNoGo.lean](TafelNoGo.lean#L556-L563))
  - `thm2b_tafelSlope_strictMonoOn` ([Statement.lean](Statement.lean#L275-L278), [TafelNoGo.lean](TafelNoGo.lean#L583-L597))
  - `thm2b_alphaTilde_deriv_popoviciu_bounds` ([Statement.lean](Statement.lean#L280-L284), [TafelNoGo.lean](TafelNoGo.lean#L625-L649))
  - `thm2b_alphaTilde_deriv_popoviciu_unit_n` ([Statement.lean](Statement.lean#L286-L290), [TafelNoGo.lean](TafelNoGo.lean#L652-L669))

#### Theorem 2C: Parallel-Pathway Variance Competition and Analytic Positive-Curvature Witness

**(i) Parallel second log-derivative identity.** Let $J_1, J_2 > 0$ be twice differentiable near $\eta$ with $(\ln J_k)'(\eta) = f a_k$ and $(\ln J_k)''(\eta) = f^2 c_k$, and let $I := J_1 + J_2$ and $p_k := J_k / I$. Near $\eta$,

$$
\frac{\mathrm{d}}{\mathrm{d}\eta} \ln(J_1 + J_2) = \frac{J_1' + J_2'}{J_1 + J_2} = \frac{J_1 (\ln J_1)' + J_2 (\ln J_2)'}{J_1 + J_2}.
$$

Differentiating this quotient once more at $\eta$ using $J_k' = J_k f a_k$ and simplifying yields:

$$
\frac{\mathrm{d}^2 \ln(J_1 + J_2)}{\mathrm{d}\eta^2}(\eta) = f^2 \Bigl(p_1 c_1 + p_2 c_2 + p_1 p_2 (a_1 - a_2)^2\Bigr).
$$

The competition term $p_1 p_2 (a_1 - a_2)^2$ is strictly positive whenever $a_1 \ne a_2$, enabling strictly positive total log-curvature even when $c_1, c_2 < 0$.

**(ii) Explicit analytic two-cycle witness.** Consider a thermoneutral four-step cycle with $G_i^0 = E_{a,i} = 0$, $n_i = 1$, $\beta = f = 1$, uniform $\alpha_i = \alpha_0$, and uniform $\nu_i = \nu_0$. By `denom_eq_geom` and `flux_eq_geom` ([TafelNoGo.lean](TafelNoGo.lean#L755-L836)), its Christiansen denominator is a truncated geometric series that cancels against $1 - e^{-4\eta}$:

$$
\mathcal{Z}(\eta) = \frac{4}{\nu_0} e^{-\alpha_0 \eta} \bigl(1 + e^{-\eta} + e^{-2\eta} + e^{-3\eta}\bigr), \qquad J(\eta) = \frac{\nu_0}{4} e^{\alpha_0 \eta} \bigl(1 - e^{-\eta}\bigr).
$$

Define two cycles `parallelCycleA` ($P_1$: $\alpha_1 = 1/4, \nu_1 = 1$) and `parallelCycleB` ($P_2$: $\alpha_2 = 3/4, \nu_2 = 1/8$), so:

$$
J_{P_1}(\eta) = \frac{1}{4} e^{\eta/4}(1 - e^{-\eta}), \qquad J_{P_2}(\eta) = \frac{1}{32} e^{3\eta/4}(1 - e^{-\eta}),
$$

$$
I(\eta) = J_{P_1}(\eta) + J_{P_2}(\eta) = \frac{1}{4}(1 - e^{-\eta}) e^{\eta/4} \left(1 + \frac{e^{\eta/2}}{8}\right).
$$

Taking logarithms for $\eta > 0$ gives $\ln I(\eta) = \ln(1/4) + \ln(1 - e^{-\eta}) + \eta/4 + \ln(1 + e^{\eta/2}/8)$, whose first and second derivatives are:

$$
\frac{\mathrm{d}\ln I}{\mathrm{d}\eta} = \frac{1}{e^\eta - 1} + \frac{1}{4} + \frac{e^{\eta/2}/16}{1 + e^{\eta/2}/8}, \qquad \frac{\mathrm{d}^2 \ln I}{\mathrm{d}\eta^2} = -\frac{e^\eta}{(e^\eta - 1)^2} + \frac{e^{\eta/2}/32}{(1 + e^{\eta/2}/8)^2}.
$$

At the crossing potential $\eta_0 = \ln 64$ (where $e^{\eta_0} = 64$, $e^{\eta_0/2} = 8$, and $J_{P_1}(\eta_0) = J_{P_2}(\eta_0)$ so $p_1 = p_2 = 1/2$), each individual cycle is strictly log-concave by Theorem 2B (with second log-derivative $-64/63^2 < 0$), whereas the parallel sum satisfies:

$$
\frac{\mathrm{d}^2 \ln I}{\mathrm{d}\eta^2}(\ln 64) = \frac{1}{16} - \frac{64}{63^2} = \frac{2945}{63504} \approx +0.046375 > 0.
$$

- **Lean anchors:** `thm2c_parallel_log_sum_second_deriv_identity` ([Statement.lean](Statement.lean#L292-L307), [TafelNoGo.lean](TafelNoGo.lean#L692-L751)); `thm2c_parallel_two_cycle_positive_curvature_witness` ([Statement.lean](Statement.lean#L309-L315), [TafelNoGo.lean](TafelNoGo.lean#L1060-L1072)).

---

### 4.3 Suite 3: Nonlinear Bimolecular $\mathrm{CO_2RR}(\mathrm{C_1}/\mathrm{C_2})/\mathrm{HER}$ Steady State, Competition-Number Ceiling & Elastic Compression

#### Theorem 3A: Site Conservation and Unique Positive Steady State

Summing the five components of `co2rrVF` cancels every rate term pairwise: $F_s + F_h + F_c + F_y + F_z \equiv 0$, proving exact site conservation (`thm3a_co2rrVF_sum_eq_zero`).

To solve `co2rrVF r s h c y z = (0, 0, 0, 0, 0)` on the simplex $s + h + c + y + z = 1$ with nonnegative coverages, introduce the lumped positive quantities:

$$
r_H := \frac{k_V^+ + k_H^-}{k_V^- + k_H^+}, \qquad Q_1 := (1 + r_H)\frac{k_A^- + k_1}{k_A^+} + 1 + \frac{k_1}{k_{1d}} > 1, \qquad Q_2 := (1 + r_H)\frac{2k_2}{k_A^+} + \frac{k_2}{k_{2d}} > 0.
$$

Eliminating in fixed order:
1. $F_h = 0 \implies h = r_H s$;
2. $F_y = 0 \implies y = (k_1 / k_{1d}) c$;
3. $F_z = 0 \implies z = (k_2 / k_{2d}) c^2$;
4. $F_c = 0 \implies s = \bigl((k_A^- + k_1) c + 2 k_2 c^2\bigr) / k_A^+$;
5. $F_s = 0$ then holds automatically by $F_s = -(F_h + F_c + F_y + F_z)$.

Substituting $s, h, y, z$ into $s + h + c + y + z = 1$ yields the exact reduced quadratic:

$$
Q_2 c^2 + Q_1 c = 1.
$$

Because $Q_1, Q_2 > 0$, this equation has the unique positive (and unique nonnegative) closed-form root:

$$
c^\star = \frac{2}{Q_1 + \sqrt{Q_1^2 + 4 Q_2}} \in (0, 1),
$$

since for any two nonnegative roots $c, d$, $(c - d)\bigl(Q_2(c+d) + Q_1\bigr) = 0$ with $Q_2(c+d) + Q_1 > 0$ forces $c = d$ (`eq_of_quadratic_eq_one`, [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L282-L288)). Back-substitution gives strictly positive $(s^\star, h^\star, c^\star, y^\star, z^\star)$ summing to $1$.

- **Lean anchors:** `thm3a_co2rrVF_sum_eq_zero` ([Statement.lean](Statement.lean#L319-L323), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L77-L82)); `thm3a_co2rr_unique_positive_steady_state` ([Statement.lean](Statement.lean#L325-L335), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L352-L364)).

#### Theorem 3B: Tight $\chi$-Controlled Selectivity Ceiling & Positive-Rate $\varepsilon$-Tightness

Define the carbon fluxes $J_{\mathrm{C_1}} := k_1 c^\star$, $J_{\mathrm{C_2}} := k_2 (c^\star)^2$, the branching ratio $R := J_{\mathrm{C_2}} / J_{\mathrm{C_1}} = k_2 c^\star / k_1 > 0$, the $\mathrm{C_2}$ carbon selectivity $S_{\mathrm{C_2}} := 2 J_{\mathrm{C_2}} / (J_{\mathrm{C_1}} + 2 J_{\mathrm{C_2}}) = 2R/(1 + 2R)$, and the dimensionless **competition number**:

$$
\chi := \frac{k_2}{k_1^2} \cdot \frac{k_A^+}{1 + r_H} > 0.
$$

**Step 1 (Captured-carbon / slack decomposition).** Split the site-balance identity $Q_1 c^\star + Q_2 (c^\star)^2 = 1$ into the fraction $C_{\mathrm{cap}}$ captured by the $\mathrm{C_1}/\mathrm{C_2}$ channels and the strictly positive remainder `slack` ([NonlinearCO2RR.lean](NonlinearCO2RR.lean#L409-L458)):

$$
1 = \underbrace{\frac{(1 + r_H) c^\star (k_1 + 2 k_2 c^\star)}{k_A^+}}_{C_{\mathrm{cap}}} + \underbrace{\frac{(1 + r_H) k_A^-}{k_A^+} c^\star + c^\star + \frac{k_1}{k_{1d}} c^\star + \frac{k_2}{k_{2d}} (c^\star)^2}_{\mathrm{slack}\ >\ 0}.
$$

Direct algebra gives $\chi \cdot C_{\mathrm{cap}} = R + 2R^2$, so $\chi - (R + 2R^2) = \chi \cdot \mathrm{slack} > 0$, proving:

$$
R + 2R^2 < \chi.
$$

**Step 2 (Closed-form branching and carbon selectivity ceilings).** Let $d := \sqrt{1 + 8\chi} > 1$ and $R_\chi := (d - 1)/4 = 2\chi/(1 + d)$, which satisfies $2 R_\chi^2 + R_\chi = \chi$. Factoring:

$$
(R - R_\chi)\bigl(2(R + R_\chi) + 1\bigr) = (2R^2 + R) - (2 R_\chi^2 + R_\chi) = (R + 2R^2) - \chi < 0.
$$

Since $2(R + R_\chi) + 1 > 0$, this forces $R < R_\chi$. In addition, $c^\star < 1$ immediately yields $R = (k_2/k_1) c^\star < k_2/k_1$. Because $R \mapsto 2R/(1+2R)$ is strictly increasing on $(0,\infty)$, substituting $R < (d-1)/4$ gives:

$$
S_{\mathrm{C_2}} = \frac{2R}{1 + 2R} < \frac{(d-1)/2}{(d+1)/2} = \frac{d-1}{d+1} = 1 - \frac{2}{1 + \sqrt{1 + 8\chi}}.
$$

**Step 3 (Constructive $\varepsilon$-tightness with strictly positive rates).** Given any $\chi_0 > 0$ and $\varepsilon \in (0,1)$, define the admissible positive-rate family `co2rrEpsRates` indexed by $M > 0$ ([NonlinearCO2RR.lean](NonlinearCO2RR.lean#L537-L598)):

$$
k_V^+ = k_H^+ = 2, \quad k_V^- = k_H^- = 1 \;\; (r_H = 1), \qquad k_A^+ = 2, \quad k_A^- = 1, \qquad k_1 = k_{1d} = M, \quad k_2 = k_{2d} = \chi_0 M^2.
$$

For every $M > 0$, this satisfies $\chi = \chi_0$ identically, $Q_1 = M + 3$, $Q_2 = 2\chi_0 M^2 + 1$, and:

$$
R(M) = \frac{2 \chi_0 M}{M + 3 + \sqrt{(M + 3)^2 + 8\chi_0 M^2 + 4}}.
$$

Let $d := \sqrt{1 + 8\chi_0}$. For $M \ge 1$, we have $(M+3)^2 + 8\chi_0 M^2 + 4 = d^2 M^2 + (6M + 13) \le d^2 M^2 + 19M$. Using $\sqrt{1 + x} \le 1 + x/2$ (`sqrt_one_add_le`) gives $\sqrt{d^2 M^2 + 6M + 13} \le d M + 19/(2d)$, so the denominator is bounded above by $(1 + d) M + K$ with $K := 3 + 19/(2d)$. Choosing $M := \max\!\bigl(1, \frac{(1-\varepsilon) K}{\varepsilon(1+d)} + 1\bigr)$ ensures $(1 - \varepsilon) K < \varepsilon (1 + d) M$, whence:

$$
R(M) \ge \frac{2\chi_0 M}{(1 + d) M + K} > (1 - \varepsilon)\frac{2\chi_0}{1 + \sqrt{1 + 8\chi_0}}.
$$

- **Lean anchors:** `thm3b_co2rr_selectivity_upper_bound` ([Statement.lean](Statement.lean#L337-L342), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L602-L616)); `thm3b_co2rr_carbon_selectivity_bound` ([Statement.lean](Statement.lean#L344-L346), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L620-L634)); `thm3b_co2rr_selectivity_eps_tight` ([Statement.lean](Statement.lean#L348-L352), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L639-L717)).

#### Theorem 3C: HER Sensitivity Bounds, Nonlinear Dimerization Elasticity & Convex-Hull Envelope

Under `CO2RRBVParams`, write $N(\eta) := k_V^+(\eta) + k_H^-(\eta)$, $D(\eta) := k_V^-(\eta) + k_H^+(\eta)$, and $S(\eta) := N(\eta) + D(\eta)$, so $r_H = N / D$ and $1 + r_H = S / D$.

**(i) HER log-derivative bounds (`thm3c_co2rr_her_log_deriv_bounds`).** Using $\frac{1}{f}(\ln k_V^+)' = \alpha_V$, $\frac{1}{f}(\ln k_H^-)' = \alpha_H - 1$, $\frac{1}{f}(\ln k_V^-)' = \alpha_V - 1$, and $\frac{1}{f}(\ln k_H^+)' = \alpha_H$, the dimensionless log-derivatives $s_N := \frac{1}{f}(\ln N)'$ and $s_D := \frac{1}{f}(\ln D)'$ are convex combinations:

$$
s_N = \frac{k_V^+ \alpha_V + k_H^-(\alpha_H - 1)}{k_V^+ + k_H^-} \in [\alpha_H - 1, \alpha_V], \qquad s_D = \frac{k_V^-(\alpha_V - 1) + k_H^+ \alpha_H}{k_V^- + k_H^+} \in [\alpha_V - 1, \alpha_H].
$$

Subtracting cancels both transfer coefficients at the extremes:

$$
\frac{1}{f}\frac{\mathrm{d}\ln r_H}{\mathrm{d}\eta} = s_N - s_D \in [\alpha_H - 1 - \alpha_H,\; \alpha_V - (\alpha_V - 1)] = [-1, 1].
$$

For $1 + r_H$, $\frac{1}{f}\frac{\mathrm{d}\ln(1 + r_H)}{\mathrm{d}\eta} = (s_N - s_D)\frac{N}{S}$, and since $0 < N/S < 1$, this also lies in $[-1, 1]$.

**(ii) Dimerization weight & exact elasticity identity (`thm3c_co2rr_gammaNL_mem`, `thm3c_co2rr_elasticity_identity`).** Define the nonlinear dimerization weight $\gamma_{\mathrm{nl}}(\eta) := Q_2(\eta) c^\star(\eta)^2$. Because $Q_1 c^\star > 0$, $Q_2 (c^\star)^2 > 0$, and $Q_1 c^\star + Q_2 (c^\star)^2 = 1$, we have $\gamma_{\mathrm{nl}}(\eta) \in (0, 1)$ and $Q_1 c^\star = 1 - \gamma_{\mathrm{nl}}(\eta)$. Differentiating $Q_2 c^{\star 2} + Q_1 c^\star = 1$ along the smooth closed-form steady branch (`steadyCO_quadratic_deriv`, [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L1781-L1803)) gives:

$$
\bigl(Q_1 + 2 Q_2 c^\star\bigr) \frac{\mathrm{d} c^\star}{\mathrm{d}\eta} = -\left(\frac{\mathrm{d}Q_1}{\mathrm{d}\eta} c^\star + \frac{\mathrm{d}Q_2}{\mathrm{d}\eta} (c^\star)^2\right).
$$

Let $q_k'(\eta) := \frac{1}{f}\frac{\mathrm{d}\ln Q_k}{\mathrm{d}\eta}$ ($k = 1, 2$), so $\frac{\mathrm{d}Q_k}{\mathrm{d}\eta} = f q_k' Q_k$. Multiplying numerator and denominator of $\frac{1}{c^\star}\frac{\mathrm{d}c^\star}{\mathrm{d}\eta}$ by $c^\star$ transforms $c^\star(Q_1 + 2 Q_2 c^\star) = Q_1 c^\star + 2 Q_2 (c^\star)^2 = (1 - \gamma_{\mathrm{nl}}) + 2\gamma_{\mathrm{nl}} = 1 + \gamma_{\mathrm{nl}}$, yielding the exact elasticity identities:

$$
\frac{1}{f}\frac{\mathrm{d}\ln c^\star}{\mathrm{d}\eta} = -\frac{(1 - \gamma_{\mathrm{nl}}) q_1' + \gamma_{\mathrm{nl}} q_2'}{1 + \gamma_{\mathrm{nl}}},
$$

$$
\frac{1}{f}\frac{\mathrm{d}\ln R}{\mathrm{d}\eta} = (\alpha_2 - \alpha_1) - \frac{(1 - \gamma_{\mathrm{nl}}) q_1' + \gamma_{\mathrm{nl}} q_2'}{1 + \gamma_{\mathrm{nl}}},
$$

where the second identity follows from $\ln R = \ln k_2 - \ln k_1 + \ln c^\star$ and $\frac{1}{f}(\ln k_j)' = \alpha_j$. When $q_1' = q_2' = q'$, $\frac{1}{f}\frac{\mathrm{d}\ln c^\star}{\mathrm{d}\eta} = -q'/(1 + \gamma_{\mathrm{nl}})$, exhibiting the nonlinear compression factor $(1 + \gamma_{\mathrm{nl}})^{-1} \in (1/2, 1)$.

**(iii) Global convex-hull potential sensitivity envelope (`thm3c_co2rr_selectivity_sensitivity_envelope`).** Write $Q_1 = T_1 + 1 + T_3$ and $Q_2 = U_1 + U_2$ with $T_1 = (1+r_H)(k_A^- + k_1)/k_A^+$, $T_3 = k_1/k_{1d}$, $U_1 = (1+r_H)(2k_2)/k_A^+$, $U_2 = k_2/k_{2d}$. Their dimensionless log-derivatives obey:

- $\frac{1}{f}(\ln(k_A^- + k_1))' \in [\alpha_A - 2, \alpha_1]$ and $\frac{1}{f}(\ln(1+r_H))' \in [-1, 1]$, hence $\frac{1}{f}(\ln T_1)' \in [-1 + (\alpha_A - 2) - \alpha_A,\; 1 + \alpha_1 - \alpha_A] = [-3,\; 1 + \alpha_1 - \alpha_A]$;
- $\frac{1}{f}(\ln 1)' = 0$ and $\frac{1}{f}(\ln T_3)' = \alpha_1 - \alpha_{1d}$;
- $\frac{1}{f}(\ln U_1)' \in [-1 + \alpha_2 - \alpha_A,\; 1 + \alpha_2 - \alpha_A]$ and $\frac{1}{f}(\ln U_2)' = \alpha_2 - \alpha_{2d}$.

Since $q_1'$ is a 3-term convex combination of the log-derivatives of $(T_1, 1, T_3)$ and $q_2'$ is a 2-term convex combination of those of $(U_1, U_2)$, they lie in $[q_{1,\min}, q_{1,\max}]$ and $[q_{2,\min}, q_{2,\max}]$ respectively, where:

$$
q_{1,\min} := \min(-3, 0, \alpha_1 - \alpha_{1d}), \qquad q_{1,\max} := \max(1 + \alpha_1 - \alpha_A, 0, \alpha_1 - \alpha_{1d}),
$$

$$
q_{2,\min} := \min(-1 + \alpha_2 - \alpha_A, \alpha_2 - \alpha_{2d}), \qquad q_{2,\max} := \max(1 + \alpha_2 - \alpha_A, \alpha_2 - \alpha_{2d}).
$$

Finally, rewrite the elastic response term using the nonnegative convex weights $w_1 := \frac{1 - \gamma_{\mathrm{nl}}}{1 + \gamma_{\mathrm{nl}}}$ and $w_2 := \frac{2\gamma_{\mathrm{nl}}}{1 + \gamma_{\mathrm{nl}}}$, which satisfy $w_1 + w_2 = 1$:

$$
\frac{(1 - \gamma_{\mathrm{nl}}) q_1' + \gamma_{\mathrm{nl}} q_2'}{1 + \gamma_{\mathrm{nl}}} = w_1 q_1' + w_2 \left(\frac{q_2'}{2}\right) \in \left[\min\!\left(q_{1,\min}, \frac{q_{2,\min}}{2}\right),\; \max\!\left(q_{1,\max}, \frac{q_{2,\max}}{2}\right)\right].
$$

Substituting into the elasticity identity for $\ln R$ yields the global sensitivity envelope:

$$
(\alpha_2 - \alpha_1) - \max\!\left(q_{1,\max}, \frac{q_{2,\max}}{2}\right) \le \frac{1}{f}\frac{\mathrm{d}\ln R}{\mathrm{d}\eta} \le (\alpha_2 - \alpha_1) - \min\!\left(q_{1,\min}, \frac{q_{2,\min}}{2}\right).
$$

- **Lean anchors:**
  - `thm3c_co2rr_gammaNL_mem` ([Statement.lean](Statement.lean#L354-L356), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L827-L838))
  - `thm3c_co2rr_her_log_deriv_bounds` ([Statement.lean](Statement.lean#L358-L363), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L1120-L1155))
  - `thm3c_co2rr_elasticity_identity` ([Statement.lean](Statement.lean#L365-L372), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L1857-L1891))
  - `thm3c_co2rr_selectivity_sensitivity_envelope` ([Statement.lean](Statement.lean#L374-L379), [NonlinearCO2RR.lean](NonlinearCO2RR.lean#L1896-L1942))

---

## 5. Complete Verified Theorem Index

All 51 declarations below are registered under `Conjecture-ElectrocatalysisGlobalLimits` in [formalization.yaml](../../formalization.yaml#L2179-L2240) within the namespace `Conjectures.ElectrocatalysisGlobalLimits.Statement`.

### 5.1 Core Foundations & Four-Step OER Compatibility Bridge (8 Declarations)

| # | Paper Label | Exact Lean FQN (`Conjectures.ElectrocatalysisGlobalLimits.Statement.*`) | Statement Anchor | Proof Anchor | Summary |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 1 | C0 | `Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen` | [Statement.lean:26](Statement.lean#L26-L29) | [Core.lean:15](Core.lean#L15-L19) | Exponentially weighted Jensen inequality |
| 2 | C0 | `Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff` | [Statement.lean:31](Statement.lean#L31-L34) | [Core.lean:21](Core.lean#L21-L26) | Equality iff all exponents are identical |
| 3 | C1 | `Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique` | [Statement.lean:36](Statement.lean#L36-L45) | [Core.lean:176](Core.lean#L176-L212) | Unique positive unicyclic steady state & net flux |
| 4 | C2 | `Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp` | [Statement.lean:47](Statement.lean#L47-L51) | [Core.lean:305](Core.lean#L305-L314) | Exponential form of each Christiansen term |
| 5 | C2 | `Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio` | [Statement.lean:53](Statement.lean#L53-L56) | [Core.lean:316](Core.lean#L316-L326) | Master flux as Nernst drive over Gibbs sum |
| 6 | C3 | `Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom` | [Statement.lean:58](Statement.lean#L58-L61) | [CompatOER.lean:30](CompatOER.lean#L30-L35) | $\mathcal{Z}\prod_i k_i^+ = \mathrm{oerDenom}$ |
| 7 | C3 | `Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux` | [Statement.lean:63](Statement.lean#L63-L66) | [CompatOER.lean:37](CompatOER.lean#L37-L45) | $J^\star = \mathrm{oerNetFlux}$ |
| 8 | C3 | `Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux` | [Statement.lean:68](Statement.lean#L68-L70) | [CompatOER.lean:58](CompatOER.lean#L58-L66) | Butler–Volmer flux equals `oerNetFluxBV` |

### 5.2 Suite 1: Sabatier Ceilings, Harmonic Bounds & OER Linear-Scaling Penalty (18 Declarations)

| # | Paper Label | Exact Lean FQN (`Conjectures.ElectrocatalysisGlobalLimits.Statement.*`) | Statement Anchor | Proof Anchor | Summary |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 9 | 1A | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling` | [Statement.lean:74](Statement.lean#L74-L77) | [SabatierLSR.lean:120](SabatierLSR.lean#L120-L125) | Global $m$-step Sabatier ceiling (homogeneous $\alpha$) |
| 10 | 1A(i) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1` | [Statement.lean:79](Statement.lean#L79-L83) | [SabatierLSR.lean:172](SabatierLSR.lean#L172-L177) | Exact identity for $m = 1$ |
| 11 | 1A(ii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff` | [Statement.lean:85](Statement.lean#L85-L90) | [SabatierLSR.lean:179](SabatierLSR.lean#L179-L202) | Exact attainment iff for $m \ge 2$ |
| 12 | 1A | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio` | [Statement.lean:92](Statement.lean#L92-L99) | [SabatierLSR.lean:231](SabatierLSR.lean#L231-L261) | Closed-form $J_{\mathrm{single}}/J$ at Sabatier optimum |
| 13 | 1A | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds` | [Statement.lean:101](Statement.lean#L101-L108) | [SabatierLSR.lean:263](SabatierLSR.lean#L263-L288) | Optimal single-term ratio lies strictly in $(m, m^2)$ |
| 14 | 1A-het | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower` | [Statement.lean:110](Statement.lean#L110-L115) | [SabatierLSR.lean:402](SabatierLSR.lean#L402-L422) | Dual-diagonal harmonic lower bound on $\mathcal{Z}$ |
| 15 | 1A-het | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling` | [Statement.lean:117](Statement.lean#L117-L123) | [SabatierLSR.lean:424](SabatierLSR.lean#L424-L433) | Global dual-diagonal flux ceiling for heterogeneous $\alpha_i$ |
| 16 | 1A-het | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict` | [Statement.lean:125](Statement.lean#L125-L130) | [SabatierLSR.lean:435](SabatierLSR.lean#L435-L448) | Strict forward harmonic ceiling |
| 17 | 1B(A) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling` | [Statement.lean:132](Statement.lean#L132-L139) | [SabatierLSR.lean:564](SabatierLSR.lean#L564-L594) | High-$\eta$ 4-step OER LSR ceiling |
| 18 | 1B(B) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling` | [Statement.lean:141](Statement.lean#L141-L148) | [SabatierLSR.lean:596](SabatierLSR.lean#L596-L631) | Low-$\eta$ 4-step OER LSR ceiling with $c(\alpha)$ |
| 19 | 1B(C) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff` | [Statement.lean:150](Statement.lean#L150-L154) | [SabatierLSR.lean:649](SabatierLSR.lean#L649-L666) | Exact crossover potential $u_\times(\beta,\delta,\alpha)$ |
| 20 | 1B(C) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff` | [Statement.lean:156](Statement.lean#L156-L158) | [SabatierLSR.lean:671](SabatierLSR.lean#L671-L710) | $u_\times = \beta\delta/2 \iff \alpha = 1/2$ |
| 21 | 1B(D) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling` | [Statement.lean:160](Statement.lean#L160-L167) | [SabatierLSR.lean:786](SabatierLSR.lean#L786-L824) | Unified $\alpha = 1/2$ OER LSR ceiling |
| 22 | 1B(E) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio` | [Statement.lean:169](Statement.lean#L169-L177) | [SabatierLSR.lean:826](SabatierLSR.lean#L826-L868) | Strict ratio to unconstrained Sabatier ceiling |
| 23 | 1B(E) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto` | [Statement.lean:179](Statement.lean#L179-L184) | [SabatierLSR.lean:712](SabatierLSR.lean#L712-L746) | High-$\eta$ limit $2 e^{-\beta\delta/4}$ of ceiling ratio |
| 24 | 1B(F) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling` | [Statement.lean:186](Statement.lean#L186-L199) | [SabatierLSR.lean:871](SabatierLSR.lean#L871-L889) | Three-term doubling $\mathcal{T}_{1,1}+\mathcal{T}_{2,1}=\mathcal{T}_{2,2}$ |
| 25 | 1B(F) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff` | [Statement.lean:201](Statement.lean#L201-L207) | [SabatierLSR.lean:891](SabatierLSR.lean#L891-L898) | Exact criterion $J_{\mathrm{single}}/J > 2 \iff S > 2(M - B)$ |
| 26 | 1B(F) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two` | [Statement.lean:209](Statement.lean#L209-L216) | [SabatierLSR.lean:900](SabatierLSR.lean#L900-L1008) | $J_{\mathrm{single}}/J > 2$ uniformly for centered LSR ($\delta \ge 0, \eta > 0$) |

### 5.3 Suite 2: Global Tafel Envelope, Curvature No-Go & Parallel Witness (16 Declarations)

| # | Paper Label | Exact Lean FQN (`Conjectures.ElectrocatalysisGlobalLimits.Statement.*`) | Statement Anchor | Proof Anchor | Summary |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 27 | 2A(i) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom` | [Statement.lean:220](Statement.lean#L220-L223) | [TafelNoGo.lean:173](TafelNoGo.lean#L173-L185) | $\frac{\mathrm{d}}{\mathrm{d}\eta}(-\ln \mathcal{Z}) = f\widetilde{\alpha}_{\mathrm{app}}$ |
| 28 | 2A(i) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux` | [Statement.lean:225](Statement.lean#L225-L228) | [TafelNoGo.lean:339](TafelNoGo.lean#L339-L363) | $\frac{\mathrm{d}}{\mathrm{d}\eta}\ln J = f\alpha_{\mathrm{app}}$ for $\eta > 0$ |
| 29 | 2A(ii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds` | [Statement.lean:230](Statement.lean#L230-L233) | [TafelNoGo.lean:215](TafelNoGo.lean#L215-L229) | $\widetilde{\alpha}_{\mathrm{app}} \in [a, b]$ from $X(i,j) \in [a,b]$ |
| 30 | 2A(ii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n` | [Statement.lean:235](Statement.lean#L235-L239) | [TafelNoGo.lean:239](TafelNoGo.lean#L239-L257) | Unit-$n$ envelope $[\alpha_{\min}, m - 1 + \alpha_{\max}]$ |
| 31 | 2A(iii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg` | [Statement.lean:241](Statement.lean#L241-L244) | [TafelNoGo.lean:292](TafelNoGo.lean#L292-L294) | $f\alpha_{\mathrm{app}} > 0$ on $(0,\infty)$ for $n_i,\alpha_i \ge 0$ |
| 32 | 2B(i) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde` | [Statement.lean:246](Statement.lean#L246-L248) | [TafelNoGo.lean:188](TafelNoGo.lean#L188-L197) | Exact negative-variance identity $\widetilde{\alpha}_{\mathrm{app}}' = -f V$ |
| 33 | 2B(ii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff` | [Statement.lean:250](Statement.lean#L250-L252) | [TafelNoGo.lean:451](TafelNoGo.lean#L451-L460) | Branch-free dichotomy $V(\eta) = 0 \iff m = 1$ |
| 34 | 2B(ii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff` | [Statement.lean:254](Statement.lean#L254-L256) | [TafelNoGo.lean:463](TafelNoGo.lean#L463-L473) | Branch-free dichotomy $V(\eta) > 0 \iff m \ge 2$ |
| 35 | 2B(iii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq` | [Statement.lean:258](Statement.lean#L258-L263) | [TafelNoGo.lean:525](TafelNoGo.lean#L525-L534) | Exact second log-derivative of $J(\eta)$ |
| 36 | 2B(iii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg` | [Statement.lean:265](Statement.lean#L265-L268) | [TafelNoGo.lean:537](TafelNoGo.lean#L537-L542) | Strict log-concavity $(\ln J)''(\eta) < 0$ on $(0,\infty)$ |
| 37 | 2B(iii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos` | [Statement.lean:270](Statement.lean#L270-L273) | [TafelNoGo.lean:556](TafelNoGo.lean#L556-L563) | $b(\eta_1) < b(\eta_2)$ whenever $0 < \eta_1 < \eta_2$ and $\alpha_{\mathrm{app}}(\eta_2) > 0$ |
| 38 | 2B(iii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn` | [Statement.lean:275](Statement.lean#L275-L278) | [TafelNoGo.lean:583](TafelNoGo.lean#L583-L597) | Global strict monotonicity of $b(\eta)$ on $(0,\infty)$ |
| 39 | 2B(iv) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds` | [Statement.lean:280](Statement.lean#L280-L284) | [TafelNoGo.lean:625](TafelNoGo.lean#L625-L649) | Popoviciu floor $-\frac{1}{4}(b-a)^2 \le \frac{1}{f}\widetilde{\alpha}_{\mathrm{app}}' \le 0$ |
| 40 | 2B(iv) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n` | [Statement.lean:286](Statement.lean#L286-L290) | [TafelNoGo.lean:652](TafelNoGo.lean#L652-L669) | Unit-$n$ Popoviciu curvature floor |
| 41 | 2C(i) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity` | [Statement.lean:292](Statement.lean#L292-L307) | [TafelNoGo.lean:692](TafelNoGo.lean#L692-L751) | Parallel-pathway variance-competition curvature identity |
| 42 | 2C(ii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness` | [Statement.lean:309](Statement.lean#L309-L315) | [TafelNoGo.lean:1060](TafelNoGo.lean#L1060-L1072) | Two-cycle witness attaining $\frac{1}{16} - \frac{64}{63^2} > 0$ at $\ln 64$ |

### 5.4 Suite 3: Nonlinear Bimolecular $\mathrm{CO_2RR}(\mathrm{C_1}/\mathrm{C_2})/\mathrm{HER}$ Network (9 Declarations)

| # | Paper Label | Exact Lean FQN (`Conjectures.ElectrocatalysisGlobalLimits.Statement.*`) | Statement Anchor | Proof Anchor | Summary |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 43 | 3A | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero` | [Statement.lean:319](Statement.lean#L319-L323) | [NonlinearCO2RR.lean:77](NonlinearCO2RR.lean#L77-L82) | Site conservation $\sum F = 0$ for 5-species field |
| 44 | 3A | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state` | [Statement.lean:325](Statement.lean#L325-L335) | [NonlinearCO2RR.lean:352](NonlinearCO2RR.lean#L352-L364) | Existence & uniqueness of closed-form positive steady state |
| 45 | 3B(i) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound` | [Statement.lean:337](Statement.lean#L337-L342) | [NonlinearCO2RR.lean:602](NonlinearCO2RR.lean#L602-L616) | Tight $\chi$-ceiling on $R = J_{\mathrm{C_2}}/J_{\mathrm{C_1}}$ |
| 46 | 3B(ii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound` | [Statement.lean:344](Statement.lean#L344-L346) | [NonlinearCO2RR.lean:620](NonlinearCO2RR.lean#L620-L634) | Tight $\chi$-ceiling on carbon selectivity $S_{\mathrm{C_2}}$ |
| 47 | 3B(iii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight` | [Statement.lean:348](Statement.lean#L348-L352) | [NonlinearCO2RR.lean:639](NonlinearCO2RR.lean#L639-L717) | Constructive $\varepsilon$-tightness with strictly positive rates |
| 48 | 3C(i) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem` | [Statement.lean:354](Statement.lean#L354-L356) | [NonlinearCO2RR.lean:827](NonlinearCO2RR.lean#L827-L838) | Dimerization weight $\gamma_{\mathrm{nl}}(\eta) \in (0, 1)$ |
| 49 | 3C(ii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds` | [Statement.lean:358](Statement.lean#L358-L363) | [NonlinearCO2RR.lean:1120](NonlinearCO2RR.lean#L1120-L1155) | HER log-derivative bounds $\pm 1$ on $r_H$ and $1 + r_H$ |
| 50 | 3C(i) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity` | [Statement.lean:365](Statement.lean#L365-L372) | [NonlinearCO2RR.lean:1857](NonlinearCO2RR.lean#L1857-L1891) | Exact elasticity identities for $\ln c^\star$ and $\ln R$ |
| 51 | 3C(iii) | `Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope` | [Statement.lean:374](Statement.lean#L374-L379) | [NonlinearCO2RR.lean:1896](NonlinearCO2RR.lean#L1896-L1942) | Global convex-hull potential sensitivity envelope |

---

## 6. Reproducibility

### 6.1 Formal Verification Environment

- **Lean toolchain:** `leanprover/lean4:v4.36.0` (pinned in [lean-toolchain](../../lean-toolchain)).
- **Allowed axiom profile:** `standard_only` (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`, zero `admitAx`, zero user-defined axioms, compiled with `-DwarningAsError=true`.
- **Entry point:** `Conjectures.ElectrocatalysisGlobalLimits.Statement` ([Statement.lean](Statement.lean)).

### 6.2 Build, Axiom Audit & Repository Integrity Commands

Run the following commands from the repository root:

```bash
# 1. Build the top-level theorem index (compiles all 6 modules in the suite)
lake build Conjectures.ElectrocatalysisGlobalLimits.Statement

# 2. Verify repository metadata, statement hashes, and index consistency (fast check)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms

# 3. Full repository check including native Lean axiom verification across all registered entries
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py

# 4. Audit a specific declaration directly via verify_axioms.sh
./scripts/verify_axioms.sh --profile standard_only \
  Conjectures.ElectrocatalysisGlobalLimits.Statement \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

### 6.3 Benchmark Constants & Companion Manuscript Compilation

The formal theorems are purely symbolic and universally quantified over real parameters; numerical benchmark evaluations reported in [paper/main.tex](paper/main.tex) and [paper/appendix.tex](paper/appendix.tex) use standard physical constants ($k_B = 8.617333262 \times 10^{-5}\text{ eV K}^{-1}$, $T = 298.15\text{ K}$, $\beta = 38.9217\text{ eV}^{-1}$, $f = 38.9217\text{ V}^{-1}$, oxide scaling excess $\delta = 0.74\text{ eV}$, $\eta_{\mathrm{TD}} = 0.37\text{ V}$, asymptotic ratio $2 e^{-\beta\delta/4} = 1.4924 \times 10^{-3} = 1/670.07$, and parallel witness value $1/16 - 64/63^2 = 0.046375031\ldots$ at $\eta_0 = \ln 64 \approx 4.158883$). The companion PDF manuscript can be compiled from `Conjectures/ElectrocatalysisGlobalLimits/paper/` with Tectonic (`tectonic -X compile main.tex` after building `figs/fig1.tex`–`fig3.tex`).
