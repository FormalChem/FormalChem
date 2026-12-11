# Universal Non-Asymptotic Atomic Ionization Bounds via Elementary Cosine Sum-of-Squares Certificates: Complete Mathematical Derivation

This document provides a self-contained, GitHub-renderable mathematical derivation accompanying the companion manuscript [`paper/main.tex`](paper/main.tex) and the nine Lean 4 modules in `Conjectures/UniversalIonization/` (`Conjecture-UniversalIonization`, domain `QuantumChemistry`, registered in [`formalization.yaml`](../../formalization.yaml#L2090-L2177)). Every algebraic step, rational enclosure, and kernel-checked certificate is anchored to its exact Lean 4 fully qualified name (FQN) and source location.

---

## Executive Summary

We derive improved explicit, non-asymptotic upper bounds on the maximal number of bound particles $N_c(Z)$ of a non-relativistic Coulomb atom of nuclear charge $Z$, across spin-$\frac{1}{2}$ fermions ($s=3$ and $s=2$ radial weights), the one-particle Hartree model, and statistics-independent (bosonic) systems. The core innovation is a finite-rank **cosine sum-of-squares (Cosine-SOS) certificate**: a finite list of rational coefficient–frequency pairs $(c_m, w_m)_{m=1}^{M}$ that bounds the two-body radial excess-charge kernel

$$
K_s(r, t) = \frac{r^s + t^s}{2\max(r, t)}
$$

from below by $\frac{\kappa}{2}(r^{s-1} + t^{s-1})$ plus a rank-$2M$ positive-semidefinite oscillatory kernel in $\ln r$. Global non-negativity of the resulting one-variable witness function $H(u)$ on $[0,\infty)$ is certified by combining an analytic tail estimate on $[3,\infty)$, a uniform second-derivative curvature bound on $[0,3]$, and an adaptive dyadic secant-concavity check on $[0,3]$ evaluated in pure integer fixed-point interval arithmetic at scale $S = 2^{40}$ inside the Lean 4 kernel (`decide +kernel`).

### Verification Scope: Unconditional Core vs. Conditional Main Theorems

All **62 registered public declarations** across the 9 Lean 4 modules compile under `leanprover/lean4:v4.36.0` (`Mathlib v4.36.0`) with the `standard_only` axiom profile (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero `admit`, zero declared `axiom`, and zero `native_decide`. The logical boundary between unconditionally proved mathematics and conditional physical implications is explicit:

| Layer | Declarations | Logical Status | Mathematical Content |
|---|---:|---|---|
| **Radial-certificate core** (`IntervalArith`, `SecantConcavity`, `CosineSOSCore`, `CertC1`, `CertC2`, `CertC3`) | **27** | **Unconditional** | Pure-`Int` outward-rounded $\exp$/$\cos$ evaluators; secant concavity & leaf-checker soundness; pointwise, discrete $N$-particle, and measure-theoretic Cosine-SOS theorems; kernel-verified bounds $\beta_3^{\mathrm{rad}} \ge \frac{91}{100}$, $\beta_3^{\mathrm{rad}} \ge \frac{2297}{2500}$, $\beta_2^{\mathrm{rad}} \ge \frac{4327}{5000}$, and $\beta_s^{\mathrm{rad}} \le 1$. |
| **Algebraic constants, elementary lemmas & non-vacuity witnesses** (`HPSAlgebraS3`, `HPSAlgebraOther`, `MainTheorems`) | **10** | **Unconditional** | Rational bounds on $c_{\mathrm{kin}}(3)$ and $c_{\mathrm{kin}}(2)$; cube-root endpoint convexity lemma; $s=2$ radius-optimization lemma; six explicit non-vacuity witnesses (including three at the actual variational infimum $\beta_{\mathrm{rad}} = \beta_s^{\mathrm{rad}}$). |
| **Fermionic & Hartree ionization bounds** (`HPSAlgebraS3`, `HPSAlgebraOther`, `MainTheorems`) | **18** | **Conditional on published analytic interfaces** | Implies non-asymptotic bounds on $N$ from explicit `Prop` input packages (`HPSAtomInputS3`, `HPSAtomInputS2`, `HartreeInputS2`) encoding the mean-field inequality, kinetic bound, and Lieb bound of Hundertmark–Pattakos–Schulz (2025), Lieb (1984), and Benguria–Tubino (2022). |
| **Bosonic / statistics-independent ionization bounds** (`HPSAlgebraOther`, `MainTheorems`) | **7** | **Conditional on analytic interface + external numerical constants** | One general theorem over `BGBBosonInputS2` and arbitrary upper bounds $(\overline{C}, \overline{D})$, plus six numerical instantiations conditioned additionally on $C_{\mathrm{IE}} \le \frac{1242}{10000}$ and $D \le \frac{4433118}{10000000}$ from Benguria–González-Brantes (2025) / González-Brantes (2025). |
| **Total registered declarations** | **62** | `standard_only` | Zero custom axioms; all physical-analytic hypotheses are explicit parameters. |

### Headline Certified Constants and Ionization Bounds

- **Unconditional radial constants**:
  $$\beta_3^{\mathrm{rad}} \ge \frac{91}{100} = 0.91 \quad (\text{C1, } M=1), \qquad \beta_3^{\mathrm{rad}} \ge \frac{2297}{2500} = 0.9188 \quad (\text{C2, } M=6), \qquad \beta_2^{\mathrm{rad}} \ge \frac{4327}{5000} = 0.8654 \quad (\text{C3, } M=4).$$
- **Fermions ($s=3$, C2, modulo `HPSAtomInputS3`)**:
  $$N < \frac{2500}{2297}Z + \frac{391}{100}Z^{1/3} \ (Z \ge 4), \qquad N < \frac{2500}{2297}Z + \frac{396}{100}Z^{1/3} \ (Z \ge 2), \qquad N < \frac{2500}{2297}Z + \frac{411}{100}Z^{1/3} \ (Z \ge 1).$$
- **Fermions ($s=3$, C1, single cosine term, modulo `HPSAtomInputS3`)**:
  $$N < \frac{100}{91}Z + \frac{393}{100}Z^{1/3} \quad (Z \ge 4).$$
- **Fermions ($s=2$, C3, modulo `HPSAtomInputS2`)**:
  $$N < \frac{5000}{4327}Z + \frac{287}{100}Z^{1/3} < 1.1556\,Z + 2.87\,Z^{1/3} \quad (Z \ge 2).$$
- **One-particle Hartree model ($s=2$, C3, modulo `HartreeInputS2`)**:
  $$N_h \le \frac{6250}{4327}Z < 1.4445\,Z \quad (Z > 0).$$
- **Statistics-independent / bosonic systems ($s=2$, C3, modulo `BGBBosonInputS2` and $C_{\mathrm{IE}} \le \frac{1242}{10000}$, $D \le \frac{4433118}{10000000}$)**:
  $$N < \frac{14126}{10000}Z + \frac{3044}{1000}Z^{1/3} \ (Z \ge 10), \qquad N < \frac{14126}{10000}Z + \frac{3033}{1000}Z^{1/3} \ (Z \ge 12).$$

---

## 1. Universal Atomic Ionization Bound Problem Statement

### 1.1 The Non-Relativistic Coulomb Atom and Maximal Excess Charge

For $N \in \mathbb{N}$ particles of identical charge in the Coulomb field of a fixed nucleus of charge $Z > 0$ (in units $\hbar = 1$, $2m = 1$), the non-relativistic Hamiltonian acting on $\mathbb{R}^{3N}$ is

$$
H_{N,Z} = \sum_{i=1}^{N} \left(-\Delta_{x_i} - \frac{Z}{\lvert x_i \rvert}\right) + \sum_{1 \le i < j \le N} \frac{1}{\lvert x_i - x_j \rvert}, \qquad x_i \in \mathbb{R}^3.
$$

Particle statistics restrict $H_{N,Z}$ to either the spin-$\frac{1}{2}$ fermionic sector ($u = 2$ internal spin states) or the bosonic sector:

$$
\mathcal{H}_N^{f} = \bigwedge^{N} L^2(\mathbb{R}^3; \mathbb{C}^2), \qquad \mathcal{H}_N^{b} = \bigvee^{N} L^2(\mathbb{R}^3).
$$

Let $E_{N,Z} := \inf \sigma(H_{N,Z}\!\restriction\!\mathcal{H}_N)$ with $E_{0,Z} := 0$. By the HVZ theorem, the essential spectrum begins at $E_{N-1,Z}$. A system of $N$ particles is **bound** if $E_{N,Z} < E_{N-1,Z}$, and the **maximal bound particle number** is

$$
N_c(Z) := \max\bigl\{N \in \mathbb{N} : E_{N,Z} < E_{N-1,Z}\bigr\}.
$$

Lieb's ionization conjecture asserts that $N_c(Z) \le Z + C$ uniformly in $Z$ for a universal constant $C$, while asymptotic neutrality $N_c(Z)/Z \to 1$ as $Z \to \infty$ was proved by Lieb–Sigal–Simon–Thirring (1984) for fermions; for bosons, Benguria–Lieb (1983) and Solovej (1990) proved $N_c^{\mathrm{bos}}(Z)/Z \to t_c$ with $t_c \approx 1.21$ (Baumgartner, 1984).

### 1.2 The Radial Excess-Charge Functional $\beta_s^{\mathrm{rad}}$

Quantitative non-asymptotic bounds on $N_c(Z)$ multiply the Schrödinger equation by a radial weight $\lvert x_k \rvert^s$ and compare an upper bound on a weighted single-particle energy $A_{N,s} := (N-1)\alpha_{N,s}$ against a lower bound controlled by the $N \to \infty$ limit $\beta_s = \lim_{N \to \infty} \alpha_{N,s}$ (Hundertmark–Pattakos–Schulz, 2025).

For an exponent $s \in \mathbb{N}$ and radii $r, t \ge 0$, define the homogeneous degree-$(s-1)$ radial kernel

$$
K_s(r, t) = \frac{r^s + t^s}{2\max(r, t)} \quad \text{for } (r, t) \ne (0, 0), \qquad K_s(0, 0) = 0,
$$

implemented directly in Lean as `radialKernel` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L19)), noting that Lean's convention `x / 0 = 0` automatically gives `radialKernel s 0 0 = 0`. For a Borel probability measure $\mu$ on $\mathbb{R}^3$, define the admissible domain $\mathrm{RadialDomain}(s)$, the radial quotient $Q_s(\mu)$, and the variational infimum $\beta_s^{\mathrm{rad}}$ ([`CosineSOSCore.lean`](CosineSOSCore.lean#L238-L247)):

$$
\mathrm{RadialDomain}(s) = \left\{ \mu \in \mathcal{P}(\mathbb{R}^3) : \int_{\mathbb{R}^3} \lVert x \rVert^{s-1}\,\mathrm{d}\mu(x) < \infty \;\text{ and }\; \int_{\mathbb{R}^3} \lVert x \rVert^{s-1}\,\mathrm{d}\mu(x) > 0 \right\},
$$

$$
Q_s(\mu) = \frac{\displaystyle\iint_{\mathbb{R}^3 \times \mathbb{R}^3} K_s(\lVert x \rVert, \lVert y \rVert)\,\mathrm{d}\mu(x)\,\mathrm{d}\mu(y)}{\displaystyle\int_{\mathbb{R}^3} \lVert x \rVert^{s-1}\,\mathrm{d}\mu(x)}, \qquad \beta_s^{\mathrm{rad}} = \inf_{\mu \in \mathrm{RadialDomain}(s)} Q_s(\mu).
$$

For $s \in \{2, 3\}$, Newton's shell theorem and Theorem 4.2 of Hundertmark–Pattakos–Schulz (2025) imply that every radial probability measure admissible in their $H^{-1}(\mathbb{R}^3)$ class cannot be the point mass $\delta_0$ (whose Fourier transform is constant $1 \notin L^2(\lvert k \rvert^{-2}\mathrm{d}k)$), so $\int \lVert x \rVert^{s-1}\,\mathrm{d}\mu > 0$ holds automatically. Hence $\mathrm{D}_{s,\mathrm{rad}}(\mathbb{R}^3) \subseteq \mathrm{RadialDomain}(s)$, which gives the one-way chain

$$
\kappa \le \beta_s^{\mathrm{rad}} \le \beta_s \qquad (s \in \{2, 3\}).
$$

*Remark on why $s = 1$ is excluded:* For $s = 1$, $\lVert x \rVert^0 = 1$ implies $\delta_0 \in \mathrm{RadialDomain}(1)$, and since $K_1(0, 0) = 0$ one obtains $Q_1(\delta_0) = 0$ and $\beta_1^{\mathrm{rad}} = 0$, whereas the physical $H^{-1}(\mathbb{R}^3)$ class excludes $\delta_0$. All radial lower bounds in this formalization are therefore formulated exclusively for $s = 3$ and $s = 2$.

Prior pointwise bounds relied on the rank-zero elementary inequality

$$
\frac{r^s + t^s}{\max(r, t)} \ge m_s\bigl(r^{s-1} + t^{s-1}\bigr), \qquad m_s = \min_{0 \le \tau \le 1} \frac{1 + \tau^s}{1 + \tau^{s-1}},
$$

which gives $m_3 = \frac{3}{2}\bigl((1+\sqrt{2})^{2/3} - 1\bigr)(1+\sqrt{2})^{-1/3} \approx 0.894107$ ($1/m_3 \approx 1.11843$) and $m_2 = 2(\sqrt{2} - 1) \approx 0.828427$ ($1/m_2 \approx 1.20711$). By incorporating oscillatory positive-semidefinite terms, Cosine-SOS certificates exploit global distribution information across all radii simultaneously, tightening the constants to within $0.2\%$ of the numerical upper reference for $s=3$ and within $0.6\%$ of the literature upper bound for $s=2$:

$$
0.9188 \le \beta_3^{\mathrm{rad}} \le 0.9207 \text{ (numerical trial } \rho(r) \propto r^{-2}\mathbf{1}_{[1, 7/2]}\text{)}, \qquad 0.8654 \le \beta_2^{\mathrm{rad}} \le \beta_2 < 0.8705 \text{ (Nam, 2012)}.
$$

### 1.3 Comparison with Prior Benchmarks

| System | Bound | Charge Range | Provenance |
|---|---|---|---|
| Any statistics | $N < 2Z + 1$ | $Z \ge 1$ | Lieb (1984) |
| Fermions ($s = 2$) | $N_c < 1.22\,Z + 3\,Z^{1/3}$ | $Z \ge 1$ | Nam (2012) |
| Fermions ($s = 3$) | $N_c < 1.1185\,Z + 4\,Z^{1/3}$ | $Z \ge 4$ | Hundertmark–Pattakos–Schulz (2025) |
| Fermions ($s = 2$) | $N_c < 1.2072\,Z + 2.96\,Z^{1/3}$ | $Z \ge 2$ | Hundertmark–Pattakos–Schulz (2025) |
| 1-particle Hartree | $N \le 1.5211\,Z$ | $Z > 0$ | Benguria–Tubino (2022) |
| Bosons (conditional on $C_{\mathrm{IE}}, C_{\mathrm{GNS}}$) | $N_c < 1.4811\,Z + 3.1516\,Z^{1/3}$ | $Z \ge 12$ | Benguria–González-Brantes (2025) |
| **Fermions ($s = 3$, C1, $M=1$)** | $N < \frac{100}{91}Z + \frac{393}{100}Z^{1/3}$ | $Z \ge 4$ | **This suite** (`fermion_ionization_s3_m1_Z4`) |
| **Fermions ($s = 3$, C2, $M=6$)** | $N < \frac{2500}{2297}Z + \frac{391}{100}Z^{1/3}$ | $Z \ge 4$ | **This suite** (`fermion_ionization_s3_m6_Z4`) |
| **Fermions ($s = 3$, C2, $M=6$)** | $N < \frac{2500}{2297}Z + \frac{396}{100}Z^{1/3}$ | $Z \ge 2$ | **This suite** (`fermion_ionization_s3_m6_Z2`) |
| **Fermions ($s = 3$, C2, $M=6$)** | $N < \frac{2500}{2297}Z + \frac{411}{100}Z^{1/3}$ | $Z \ge 1$ | **This suite** (`fermion_ionization_s3_m6_Z1`) |
| **Fermions ($s = 2$, C3, $M=4$)** | $N < \frac{5000}{4327}Z + \frac{287}{100}Z^{1/3}$ | $Z \ge 2$ | **This suite** (`fermion_ionization_s2_m4_Z2`) |
| **1-particle Hartree ($s = 2$, C3)** | $N_h \le \frac{6250}{4327}Z$ | $Z > 0$ | **This suite** (`hartree_ionization_s2_m4`) |
| **Bosons ($s = 2$, C3, conditional)** | $N < \frac{14126}{10000}Z + \frac{3044}{1000}Z^{1/3}$ | $Z \ge 10$ | **This suite** (`boson_ionization_s2_m4_conditional_Z10`) |
| **Bosons ($s = 2$, C3, conditional)** | $N < \frac{14126}{10000}Z + \frac{3033}{1000}Z^{1/3}$ | $Z \ge 12$ | **This suite** (`boson_ionization_s2_m4_conditional_Z12`) |

---

## 2. Explicit Model Assumptions & Conditional Input Packages

The Lean 4 formalization does **not** construct the unbounded many-body Coulomb operator $H_{N,Z}$ on $\bigwedge^N L^2(\mathbb{R}^3; \mathbb{C}^2)$ or $\bigvee^N L^2(\mathbb{R}^3)$, nor does it formalize the HVZ theorem, Newton's shell theorem, Lieb–Thirring kinetic inequalities, or the radial reduction theorem of Hundertmark–Pattakos–Schulz (2025). Instead, **zero custom Lean axioms are declared**: all external analytic results are packaged as explicit `Prop`-valued structures passed as hypotheses to the algebraic and headline theorems.

### 2.1 Fermionic $s = 3$ Input Package: `HPSAtomInputS3`

Defined in [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L44-L53) with parameters $(Z : \mathbb{R}, N : \mathbb{N}, \alpha, \beta, \beta_{\mathrm{rad}} : \mathbb{R})$ (where $\alpha$ represents $\alpha_{N,3}$, so $A_{N,3} = \alpha(N-1)$):

| Field | Formal Statement | Analytic Source |
|---|---|---|
| `hN` | $2 \le N$ | Non-trivial multi-electron regime (lifted to all $N \in \mathbb{N}$ in `MainTheorems.lean`) |
| `hα_nonneg` | $0 \le \alpha$ | Non-negativity of the weighted single-particle energy parameter $\alpha_{N,3}$ |
| `hβ_radial` | $\beta_{\mathrm{rad}} \le \beta$ | Radial reduction $\beta_3^{\mathrm{rad}} \le \beta_3$ ([HPS 2025, Thm. 4.2]) |
| `hmeanfield` | $\forall r \in (0, 1]$, $(1+r^2)N\beta \le \bigl(1+2r^2+\frac{r^4}{5}\bigr)\bigl(\alpha(N-1)+\frac{1}{r}\bigr) + r^2\bigl(\frac{1}{5}+\frac{r}{35}+\frac{168}{625}r^2\bigr)\alpha(N-1)$ | Mean-field inequality (A1) for $s=3$ ([HPS 2025, Lem. 5.9, Eq. (5.50)]) |
| `hkinetic` | $\alpha(N-1) < Z + c_{\mathrm{kin}}(3)\,Z\,N^{-2/3}$ | Spin-$\frac{1}{2}$ fermionic ($u=2$) kinetic bound (A2) ([HPS 2025, Eq. (3.10), Lem. 6.4, Eq. (6.9)]; [FNVdB 2018]) |
| `hlieb` | $N < 2Z + 1$ | Lieb's universal excess-charge bound (A3) ([Lieb 1984]) |

Here `c_kin_s3` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L30-L31)) is defined verbatim as

$$
c_{\mathrm{kin}}(3) = \frac{4}{\sqrt{3}}\left(\frac{2 \cdot \frac{1456}{1000}}{9}\right)^{1/3}.
$$

### 2.2 Fermionic $s = 2$ Input Package: `HPSAtomInputS2`

Defined in [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L28-L35) with parameters $(Z : \mathbb{R}, N : \mathbb{N}, \alpha, \beta, \beta_{\mathrm{rad}} : \mathbb{R})$:

| Field | Formal Statement | Analytic Source |
|---|---|---|
| `hN` | $2 \le N$ | Multi-electron regime (lifted to all $N \in \mathbb{N}$ in `MainTheorems.lean`) |
| `hα_nonneg` | $0 \le \alpha$ | Non-negativity of $\alpha_{N,2}$ |
| `hβ_radial` | $\beta_{\mathrm{rad}} \le \beta$ | Radial reduction $\beta_2^{\mathrm{rad}} \le \beta_2$ ([HPS 2025, Thm. 4.2]) |
| `hmeanfield` | $\forall r \in (0, 1]$, $\frac{r^2/3 + 1}{r^2 + 1} N\beta - \frac{1}{r} \le \alpha(N-1)$ | Mean-field inequality (A1) for $s=2$ with $f(r,2) \equiv 0$ ([HPS 2025, Lem. 5.9]) |
| `hkinetic` | $\alpha(N-1) < Z + c_{\mathrm{kin}}(2)\,Z\,N^{-2/3}$ | Fermionic kinetic bound (A2) for $s=2$ ([HPS 2025, Prop. 2.4]) |
| `hlieb` | $N < 2Z + 1$ | Lieb's bound (A3) ([Lieb 1984]) |

Here `c_kin_s2` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L7-L11)) is defined verbatim as

$$
c_{\mathrm{kin}}(2) = \frac{3}{8} \cdot \frac{22\sqrt{11}}{3^{5/3}\,5^{5/6}\,(7/\pi)^{1/3}} \cdot \sqrt{5}\left(\frac{2}{9\pi^2} \cdot \frac{1456}{1000}\right)^{1/3}.
$$

### 2.3 One-Particle Hartree Input Package: `HartreeInputS2`

Defined in [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L88-L91) with parameters $(Z, N_h, \beta, \beta_{\mathrm{rad}} : \mathbb{R})$:

| Field | Formal Statement | Analytic Source |
|---|---|---|
| `hZ_pos` | $0 < Z$ | Positive nuclear charge |
| `hβ_radial` | $\beta_{\mathrm{rad}} \le \beta$ | Identification $\beta_2^{\mathrm{rad}} \le \beta_2 = \beta_{\mathrm{Nam}}$ ([Nam 2012, Prop. 1]; [HPS 2025, Rem. 5.4]) |
| `hbt` | $N_h \le \frac{5}{4\beta}Z$ | Hartree critical-mass bound ([Benguria–Tubino 2022, Thm. 3.1]) |

### 2.4 Statistics-Independent / Bosonic Input Package: `BGBBosonInputS2`

Defined in [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L37-L48) with parameters $(Z : \mathbb{R}, N : \mathbb{N}, \alpha, \beta, \beta_{\mathrm{rad}}, C_{\mathrm{IE}}, D : \mathbb{R})$:

| Field | Formal Statement | Analytic Source |
|---|---|---|
| `hN`, `hα_nonneg`, `hβ_radial` | $2 \le N$, $0 \le \alpha$, $\beta_{\mathrm{rad}} \le \beta$ | Same structural preconditions as `HPSAtomInputS2` |
| `hCIE_pos`, `hD_nonneg` | $0 < C_{\mathrm{IE}}$, $0 \le D$ | Positivity of the Hartree energy lower-bound constant $\mathcal{E}[\psi] \ge -C_{\mathrm{IE}} Z^3$ and non-negativity of $D = C_{\mathrm{LO}} C_{\mathrm{GNS}}$ |
| `hmeanfield` | $\forall r \in (0, 1]$, $\frac{r^2/3 + 1}{r^2 + 1} N\beta - \frac{1}{r} \le \alpha(N-1)$ | $s=2$ mean-field inequality ([HPS 2025, Lem. 5.9]) |
| `hbgb_energy` | $\alpha(N-1) \le Z + \frac{3}{4} N^{-1/2}\sqrt{C_{\mathrm{IE}} Z^3 + \frac{D}{\sqrt{2}} N^{4/3} Z}$ | Statistics-independent energy estimate ([BGB 2025, Eq. (40)]) |
| `hlieb` | $N < 2Z + 1$ | Lieb's statistics-independent bound ([Lieb 1984]) |

**Explicit note on the external bosonic numerical constants:** The general theorem `bgb_s2_boson_general_bound` imposes no numerical restriction on $(C_{\mathrm{IE}}, D)$ beyond $0 < C_{\mathrm{IE}} \le \overline{C}$ and $0 \le D \le \overline{D}$. The concrete numerical theorems (`boson_ionization_s2_m4_conditional_Z10`, `boson_ionization_s2_m4_conditional_Z12`, and their `_allN` lifts) additionally assume

$$
C_{\mathrm{IE}} \le \frac{1242}{10000}, \qquad D \le \frac{4433118}{10000000}.
$$

In [BGB 2025], the product $D = C_{\mathrm{LO}} C_{\mathrm{GNS}}$ is quoted as $D \le 0.4433$ from $C_{\mathrm{LO}} \le 1.5765$ ([Lewin–Lieb–Seiringer 2022, Eq. (79)]) and the numerical value $C_{\mathrm{GNS}} \approx 0.2812$ ([González-Brantes 2025]). Because the exact product of the quoted rounded numbers is $1.5765 \times 0.2812 = 0.4433118 > 0.4433$, the formalization enforces the strictly safer hypothesis $D \le \frac{4433118}{10000000}$.

### 2.5 Non-Vacuity of All Input Interfaces

To certify that none of the conditional theorems holds vacuously from contradictory hypotheses, six explicit witness theorems construct rational tuples satisfying the input packages—first with rational $\beta_{\mathrm{rad}}$ inside the algebraic modules, and then at the genuine real variational infimum $\beta_{\mathrm{rad}} = \beta_s^{\mathrm{rad}}$ inside [`MainTheorems.lean`](MainTheorems.lean#L53-L93) using the proved upper bound `betaRad_le_one`:

| Interface Witness Theorem | Explicit Tuple | Uses $\beta_{\mathrm{rad}} = \beta_s^{\mathrm{rad}}$? |
|---|---|---|
| `HPSAtomInputS3.nonempty_witness` | $(Z, N, \alpha, \beta, \beta_{\mathrm{rad}}) = (10, 10, \frac{9}{10}, \frac{92}{100}, \frac{92}{100})$ | No (rational $\beta_{\mathrm{rad}} \in [\frac{2297}{2500}, 1]$) |
| `HPSAtomInputS2.nonempty_witness` | $(Z, N, \alpha, \beta, \beta_{\mathrm{rad}}) = (12, 2, 2, 1, 1)$ | No (rational $\beta_{\mathrm{rad}} \in [\frac{4327}{5000}, 1]$) |
| `BGBBosonInputS2.nonempty_witness` | $(Z, N, \alpha, \beta, \beta_{\mathrm{rad}}, C_{\mathrm{IE}}, D) = (12, 2, 2, 1, 1, \frac{1}{10}, 0)$ | No (rational $\beta_{\mathrm{rad}} \in [\frac{4327}{5000}, 1]$) |
| `fermion_s3_interface_nonempty` | $(Z, N, \alpha, \beta) = (10, 10, \frac{9}{10}, 1)$ | **Yes** (`betaRad 3 ≤ 1`) |
| `fermion_s2_interface_nonempty` | $(Z, N, \alpha, \beta) = (12, 2, 2, 1)$ | **Yes** (`betaRad 2 ≤ 1`) |
| `boson_s2_interface_nonempty` | $(Z, N, \alpha, \beta, C_{\mathrm{IE}}, D) = (12, 2, 2, 1, \frac{1}{10}, 0)$ | **Yes** (`betaRad 2 ≤ 1`) |

---

## 3. Proof Architecture & Dependency Map

The formalization separates cleanly into three independent pillars that meet only in [`MainTheorems.lean`](MainTheorems.lean): (1) the exact-integer interval and secant-concavity verifier (`IntervalArith` $\to$ `SecantConcavity`), (2) the abstract Cosine-SOS measure-theoretic core (`CosineSOSCore`) instantiated by the three kernel-evaluated certificates (`CertC1`, `CertC2`, `CertC3`), and (3) the purely algebraic ionization-bound modules (`HPSAlgebraS3`, `HPSAlgebraOther`), which depend neither on the interval arithmetic engine nor on the certificates.

```mermaid
flowchart TD
    IA["IntervalArith.lean (6 thms: S=2^40 Int exp/cos, e^3 bounds)"]
    SC["SecantConcavity.lean (3 thms: secant bound, checkLeaves, tail)"]
    CS["CosineSOSCore.lean (9 thms: pointwise, discrete, betaRad)"]
    C1["CertC1.lean (3 thms: s=3, M=1, betaRad_3 >= 91/100)"]
    C2["CertC2.lean (3 thms: s=3, M=6, betaRad_3 >= 2297/2500)"]
    C3["CertC3.lean (3 thms: s=2, M=4, betaRad_2 >= 4327/5000)"]
    S3["HPSAlgebraS3.lean (8 thms: s=3 inversion-free & endpoint opt.)"]
    SO["HPSAlgebraOther.lean (9 thms: s=2 fermion, Hartree, BGB boson)"]
    MT["MainTheorems.lean (18 thms: assembly, all-N lifts, non-vacuity)"]

    IA --> SC
    SC --> C1
    SC --> C2
    SC --> C3
    CS --> C1
    CS --> C2
    CS --> C3
    C1 --> MT
    C2 --> MT
    C3 --> MT
    S3 --> MT
    SO --> MT
```

### Module Inventory

| Module | File | Lines | Registered Theorems | Role |
|---|---|---:|---:|---|
| `IntervalArith` | [`IntervalArith.lean`](IntervalArith.lean) | 395 | 6 | Pure-`Int` outward-rounded evaluators `expFixed`, `cosFixed`, and bounds $20 < e^3 < 21$ |
| `SecantConcavity` | [`SecantConcavity.lean`](SecantConcavity.lean) | 412 | 3 | `CosCert` representation, secant concavity lemma, leaf checker `checkLeaves`, and analytic tail reduction |
| `CosineSOSCore` | [`CosineSOSCore.lean`](CosineSOSCore.lean) | 390 | 9 | Pointwise Cosine-SOS, full/off-diagonal discrete sums, `RadialDomain`, `radialQuotient`, and `betaRad` bounds |
| `CertC1` | [`CertC1.lean`](CertC1.lean) | 37 | 3 | Kernel-checked $s=3, M=1$ certificate ($\kappa = 91/100$, 28 leaves) |
| `CertC2` | [`CertC2.lean`](CertC2.lean) | 49 | 3 | Kernel-checked $s=3, M=6$ certificate ($\kappa = 2297/2500$, 79 leaves) |
| `CertC3` | [`CertC3.lean`](CertC3.lean) | 49 | 3 | Kernel-checked $s=2, M=4$ certificate ($\kappa = 4327/5000$, 95 leaves) |
| `HPSAlgebraS3` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean) | 386 | 8 | Denominator-clearing $s=3$ algebra, cube-root endpoint convexity, and compact constants |
| `HPSAlgebraOther` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean) | 358 | 9 | $s=2$ discrete lower bound, fermionic $s=2$, Hartree, and BGB bosonic bounds |
| `MainTheorems` | [`MainTheorems.lean`](MainTheorems.lean) | 163 | 18 | Final assembly of all bounds, all-$N$ lifts, and real-infimum interface witnesses |
| **Total** | **9 modules** | **2,239** | **62** | **All verified under `standard_only` axioms** |

---

## 4. Step-by-Step Mathematical Derivation

### 4.1 Exact Pure-Integer Fixed-Point Interval Arithmetic (`IntervalArith.lean`)

To eliminate floating-point arithmetic and rational GCD blow-up during kernel reflection, all evaluations of $\exp(p/q)$ and $\cos(p/q)$ are performed in arbitrary-precision integer arithmetic scaled by

$$
S := 2^{40} = 1099511627776 \qquad (\text{\texttt{scaleS}}, \text{ [`IntervalArith.lean`](IntervalArith.lean#L5)}).
$$

An integer pair $(i_{\mathrm{lo}}, i_{\mathrm{hi}}) \in \mathbb{Z}^2$ **encloses** a real number $x \in \mathbb{R}$ if $i_{\mathrm{lo}} \le x \le i_{\mathrm{hi}}$ (predicate `Bounds`, [`IntervalArith.lean`](IntervalArith.lean#L24)); unscaled soundness divides by $S > 0$.

#### Step 4.1.1 — Outward-Rounded Euclidean Division and Rational Scaling

For integers $a, b \in \mathbb{Z}$ with $b > 0$, define floor division $\mathrm{fdiv}(a, b) = \lfloor a / b \rfloor$ via Lean's Euclidean division `a.ediv b`, and ceiling division $\mathrm{cdiv}(a, b) = \lceil a / b \rceil = -\lfloor (-a)/b \rfloor$:

$$
\mathrm{fdiv}(a, b) \le \frac{a}{b} \le \mathrm{cdiv}(a, b).
$$

- **Lean anchors:** `Conjectures.UniversalIonization.IntervalArith.fdiv_sound` ([`IntervalArith.lean`](IntervalArith.lean#L11-L14)), `Conjectures.UniversalIonization.IntervalArith.cdiv_sound` ([`IntervalArith.lean`](IntervalArith.lean#L16-L18)).

Using sign-aware outward rounding (`mulRatInt`, [`IntervalArith.lean`](IntervalArith.lean#L20-L22)), if $i_{\mathrm{lo}} \le x \le i_{\mathrm{hi}}$ and $q > 0$, then

$$
\mathrm{mulRatInt}(i_{\mathrm{lo}}, i_{\mathrm{hi}}, p, q) =
\begin{cases}
\bigl(\mathrm{fdiv}(i_{\mathrm{lo}} p, q),\; \mathrm{cdiv}(i_{\mathrm{hi}} p, q)\bigr) & \text{if } p \ge 0, \\
\bigl(\mathrm{fdiv}(i_{\mathrm{hi}} p, q),\; \mathrm{cdiv}(i_{\mathrm{lo}} p, q)\bigr) & \text{if } p < 0
\end{cases}
$$

encloses $xp/q$ (`mul_bounds`, [`IntervalArith.lean`](IntervalArith.lean#L26-L49)).

#### Step 4.1.2 — Argument Reduction and Exponential Evaluator `expFixed`

Given $p, q \in \mathbb{Z}$ with $q > 0$ satisfying the fuel condition $4\lvert p \rvert \le 2^{20} q$, the recursive helper `halveSteps p q 20 0` ([`IntervalArith.lean`](IntervalArith.lean#L51-L54)) doubles $q$ a total of $k \le 20$ times to produce $q_s = 2^k q > 0$ such that $4\lvert p \rvert \le q_s$, ensuring $\lvert y \rvert \le \frac{1}{4} \le 1$ for the reduced argument $y := p / q_s$ (`reduced_angle`, [`IntervalArith.lean`](IntervalArith.lean#L168-L188)).

1. **Degree-10 Taylor loop (`expTaylor`):** Starting from $((S, S), (S, S))$, iterate $n = 0, \dots, 9$ with $t_{n+1} = \mathrm{mulRatInt}(t_n, p, (n+1)q_s)$ and accumulate partial sums $s_{n+1} = s_n + t_{n+1}$. By induction (`expTaylor_spec`, [`IntervalArith.lean`](IntervalArith.lean#L97-L125)), $t_{10}$ encloses $S y^{10} / 10!$ and $s_{10}$ encloses $S \sum_{j=0}^{10} y^j / j!$.
2. **Conservative Taylor remainder (`expBase`):** Let $m := \max(\lvert t_{10,\mathrm{lo}} \rvert, \lvert t_{10,\mathrm{hi}} \rvert)$. By Mathlib's `Real.exp_bound` for $\lvert y \rvert \le 1$ and $n = 11$,
   $$
   \left\lvert S\left(e^y - \sum_{j=0}^{10} \frac{y^j}{j!}\right) \right\rvert \le S \frac{\lvert y \rvert^{11}}{11!} \cdot \frac{12}{11} \le \left\lvert \frac{S y^{10}}{10!} \right\rvert \cdot \frac{2\lvert y \rvert}{11} \le \frac{2 m \lvert p \rvert}{11 q_s} \le \mathrm{cdiv}(2 m \lvert p \rvert, 11 q_s) =: \mathrm{rem}.
   $$
   Clamping the lower endpoint at $0$ gives $(\max(0, s_{10,\mathrm{lo}} - \mathrm{rem}),\, s_{10,\mathrm{hi}} + \mathrm{rem})$, which encloses $S e^y$ (`expBase_spec`, [`IntervalArith.lean`](IntervalArith.lean#L127-L165)).
3. **Repeated squaring (`expSquare`):** Because $0 \le i_{\mathrm{lo}} \le Sx \le i_{\mathrm{hi}}$ implies $\mathrm{fdiv}(i_{\mathrm{lo}}^2, S) \le Sx^2 \le \mathrm{cdiv}(i_{\mathrm{hi}}^2, S)$ (`expSquare_spec`), iterating $k$ times recovers $S e^{2^k y} = S e^{p/q}$. Unscaling by $S$ yields:
   $$
   \frac{\mathrm{lo}}{S} \le \exp\!\left(\frac{p}{q}\right) \le \frac{\mathrm{hi}}{S}.
   $$

- **Lean anchor:** `Conjectures.UniversalIonization.IntervalArith.expFixed_sound` ([`IntervalArith.lean`](IntervalArith.lean#L220-L227)).

#### Step 4.1.3 — Argument Reduction and Cosine Evaluator `cosFixed`

Using evenness $\cos(p/q) = \cos(\lvert p \rvert/q)$, set $p_a = \lvert p \rvert \ge 0$ and halve via `halveSteps pa q 20 0` to obtain $y = p_a / q_s \in [0, \frac{1}{4}] \subseteq [0, 1]$.

1. **Alternating series enclosures (`cosBase`):** Define integer intervals $a_n$ enclosing $S y^{2n} / (2n)!$ for $n = 1, \dots, 6$ via successive multiplications by $p_a^2 / \bigl(q_s^2 (2n-1)(2n)\bigr)$ (factors $2, 12, 30, 56, 90, 132$). Since $n \mapsto y^{2n}/(2n)!$ is antitone on $[0, 1]$, the alternating series theorem (`cosSeries_bounds`, [`IntervalArith.lean`](IntervalArith.lean#L273-L286)) brackets $\cos y$ between its degree-10 partial sum (6 terms) and degree-12 partial sum (7 terms):
   $$
   \max\bigl(-S,\; S - a_{1,\mathrm{hi}} + a_{2,\mathrm{lo}} - a_{3,\mathrm{hi}} + a_{4,\mathrm{lo}} - a_{5,\mathrm{hi}}\bigr) \le S\cos y \le \min\bigl(S,\; S - a_{1,\mathrm{lo}} + a_{2,\mathrm{hi}} - a_{3,\mathrm{lo}} + a_{4,\mathrm{hi}} - a_{5,\mathrm{lo}} + a_{6,\mathrm{hi}}\bigr).
   $$
2. **Repeated double-angle iteration (`cosDouble`):** For any interval $[i_{\mathrm{lo}}, i_{\mathrm{hi}}]$ enclosing $x = S\cos y$, compute tight non-negative magnitude bounds $0 \le l \le \lvert x \rvert \le h$ by case-splitting on the sign of $[i_{\mathrm{lo}}, i_{\mathrm{hi}}]$. Since $S\cos(2y) = 2x^2/S - S$, outward rounding and clamping to $[-S, S]$ yields
   $$
   \max\bigl(-S,\; \mathrm{fdiv}(2l^2, S) - S\bigr) \le S\cos(2y) \le \min\bigl(S,\; \mathrm{cdiv}(2h^2, S) - S\bigr).
   $$
   Iterating $k$ times gives $S\cos(2^k y) = S\cos(p/q)$, and dividing by $S$ yields:
   $$
   \frac{\mathrm{lo}}{S} \le \cos\!\left(\frac{p}{q}\right) \le \frac{\mathrm{hi}}{S}.
   $$

- **Lean anchor:** `Conjectures.UniversalIonization.IntervalArith.cosFixed_sound` ([`IntervalArith.lean`](IntervalArith.lean#L372-L383)).

#### Step 4.1.4 — Exact Bounds on $e^3$

Cubing Mathlib's 9-digit bounds on $e = \exp(1)$ (`Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`) establishes

$$
20 < e^3 < 21.
$$

- **Lean anchors:** `Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty` ([`IntervalArith.lean`](IntervalArith.lean#L385-L388)), `Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone` ([`IntervalArith.lean`](IntervalArith.lean#L390-L393)).

---

### 4.2 Secant Concavity, Curvature/Tail Reduction, and Checker Soundness (`SecantConcavity.lean`)

A certificate is encoded as `CosCert` ([`SecantConcavity.lean`](SecantConcavity.lean#L13-L18)), storing integers $b \in \mathbb{N}$ (`bExp`), $\kappa = k_n / k_d$, an integer curvature upper bound $M_2 > 0$ (`m2`), and a finite list of rational cosine terms $(c_m, w_m) = (c_{m,n}/c_{m,d},\, w_{m,n}/w_{m,d})$ (`CosTerm`). The associated real witness function `certH` ([`SecantConcavity.lean`](SecantConcavity.lean#L23-L25))—definitionally identical to `CosineSOSCore.witnessH`—is

$$
H(u) = \frac{1-\kappa}{2} e^u - \frac{\kappa}{2} e^{-u} + \frac{1}{2} e^{-b u} - \sum_{m=1}^{M} c_m \cos(w_m u).
$$

#### Step 4.2.1 — Secant Concavity Lower Bound

Let $f : [a, b] \to \mathbb{R}$ be twice differentiable on $[a, b]$ with $f''(x) \le M_2$ for some $M_2 \ge 0$. Define

$$
g(x) := f(x) - \frac{M_2}{2}(x - a)(x - b).
$$

Then $g''(x) = f''(x) - M_2 \le 0$ on $[a, b]$, so $g$ is concave on $[a, b]$ (`concaveOn_of_hasDerivWithinAt2_nonpos`) and agrees with $f$ at both endpoints $g(a) = f(a)$, $g(b) = f(b)$. Hence for every $t \in [a, b]$,

$$
g(t) \ge \min\{f(a), f(b)\},
$$

and because $\frac{M_2}{2}(t-a)(b-t) = \frac{M_2}{8}\bigl((b-a)^2 - (2t-a-b)^2\bigr) \le \frac{M_2}{8}(b-a)^2$, it follows that

$$
f(t) \ge \min\{f(a), f(b)\} - \frac{M_2}{8}(b - a)^2 \qquad \forall t \in [a, b].
$$

- **Lean anchor:** `Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound` ([`SecantConcavity.lean`](SecantConcavity.lean#L27-L55)).

#### Step 4.2.2 — Uniform Curvature Bound on $[0, 3]$ and Soundness of `checkLeaves`

Differentiating $H(u)$ twice gives

$$
H''(u) = \frac{1-\kappa}{2} e^u - \frac{\kappa}{2} e^{-u} + \frac{b^2}{2} e^{-bu} + \sum_{m=1}^{M} c_m w_m^2 \cos(w_m u).
$$

For $u \in [0, 3]$, $\kappa \in [0, 1]$, and $c_m \ge 0$, we have $e^u \le e^3 < 21$, $-\frac{\kappa}{2} e^{-u} \le 0$, $e^{-bu} \le 1$, and $\cos(w_m u) \le 1$, so

$$
H''(u) \le \frac{21(1-\kappa)}{2} + \frac{b^2}{2} + \sum_{m=1}^{M} c_m w_m^2 \le M_2 \qquad \forall u \in [0, 3]
$$

(`cert_secant`, [`SecantConcavity.lean`](SecantConcavity.lean#L270-L305)).

At each rational node $u = u_n / u_d \in [0, 3]$, `hLowerFixed` ([`SecantConcavity.lean`](SecantConcavity.lean#L86-L90)) computes a guaranteed integer lower bound for $S \cdot H(u)$ by rounding every positive term downward (`fdiv` on `.1`) and every subtracted term upward (`cdiv` on `.2`):

$$
v(u) := \mathrm{fdiv}\bigl((k_d - k_n)\,\mathrm{expFixed}(u_n, u_d)_1,\; 2 k_d\bigr) - \mathrm{cdiv}\bigl(k_n\,\mathrm{expFixed}(-u_n, u_d)_2,\; 2 k_d\bigr) + \mathrm{fdiv}\bigl(\mathrm{expFixed}(-b u_n, u_d)_1,\; 2\bigr) - \sum_{m=1}^{M} \mathrm{cdiv}\bigl(c_{m,n}\,\mathrm{cosFixed}(w_{m,n} u_n, w_{m,d} u_d)_2,\; c_{m,d}\bigr).
$$

Validity checks (`checkCertValid`, requiring $0 < k_n < k_d$, $M_2 > 0$, $b \le 10$, $0 \le c_{m,n}$, $c_{m,d} > 0$, $w_{m,d} > 0$, $\lvert w_{m,n} \rvert \le 100 w_{m,d}$, plus rational cross-multiplied budget checks) guarantee that every argument passed to `expFixed` and `cosFixed` satisfies $\lvert p \rvert \le 300 q$, discharging the fuel bound $4\lvert p \rvert \le 2^{20} q$ (`cos_fuel`, `hLowerFixed_sound`). On each adjacent pair of nodes $a = a_n/a_d < b = b_n/b_d$, the integer penalty

$$
\mathrm{penalty}(c, a, b) := \mathrm{cdiv}\!\left(S \cdot M_2 \cdot (b_n a_d - a_n b_d)^2,\; 8 a_d^2 b_d^2\right)
$$

satisfies $\frac{M_2}{8}(b - a)^2 \le \mathrm{penalty}(c, a, b) / S$ (`penalty_sound`). The Boolean checker `checkLeaves c nodes` verifies that `nodes` starts at $(0, 1)$, increases strictly through valid nodes in $[0, 3]$, terminates at $(3, 1)$, and satisfies $\mathrm{penalty}(c, u_\ell, u_{\ell+1}) \le \min(v(u_\ell), v(u_{\ell+1}))$ on every leaf. Induction along the partition yields $H(u) \ge 0$ for all $u \in [0, 3]$.

- **Lean anchor:** `Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound` ([`SecantConcavity.lean`](SecantConcavity.lean#L356-L377)).

#### Step 4.2.3 — Analytic Tail Estimate on $[3, \infty)$

For $u \ge 3$, `exp_three_gt_twenty` gives $e^u \ge e^3 > 20$ and $e^{-u} \le \frac{1}{20}$, while $\frac{1}{2}e^{-bu} > 0$ and $\sum_{m=1}^{M} c_m \cos(w_m u) \le \sum_{m=1}^{M} c_m$. Therefore,

$$
H(u) \ge \frac{1-\kappa}{2}\cdot 20 - \frac{\kappa}{40} - \sum_{m=1}^{M} c_m = 10(1-\kappa) - \frac{\kappa}{40} - \sum_{m=1}^{M} c_m.
$$

Whenever the right-hand side is non-negative, combining $[0, 3]$ with $[3, \infty)$ yields $H(u) \ge 0$ for all $u \ge 0$.

- **Lean anchor:** `Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves` ([`SecantConcavity.lean`](SecantConcavity.lean#L387-L410)).

---

### 4.3 Cosine Sum-of-Squares Kernel Decomposition (`CosineSOSCore.lean`)

Define the oscillatory radial feature maps ([`CosineSOSCore.lean`](CosineSOSCore.lean#L12-L17)):

$$
\phi_3(w, r) = \begin{cases} r\cos(w\ln r) & r > 0, \\ 0 & r \le 0, \end{cases}
\qquad
\psi_3(w, r) = \begin{cases} r\sin(w\ln r) & r > 0, \\ 0 & r \le 0, \end{cases}
$$

$$
\phi_2(w, r) = \begin{cases} \sqrt{r}\cos\!\left(\frac{w}{2}\ln r\right) & r > 0, \\ 0 & r \le 0, \end{cases}
\qquad
\psi_2(w, r) = \begin{cases} \sqrt{r}\sin\!\left(\frac{w}{2}\ln r\right) & r > 0, \\ 0 & r \le 0. \end{cases}
$$

#### Step 4.3.1 — Pointwise Cosine-SOS Reduction

By symmetry in $(r, t)$, assume $0 \le t \le r$. When $t = 0$, the feature sum vanishes identically and $K_s(r, 0) - \frac{\kappa}{2}r^{s-1} = \frac{1-\kappa}{2}r^{s-1} \ge 0$ because $\kappa \le 1$. When $0 < t \le r$:

- **Case $s = 3$ ($b = 2$):** Set $u := \ln r - \ln t \ge 0$ so $r/t = e^u$. By the cosine subtraction identity $\cos(w\ln r)\cos(w\ln t) + \sin(w\ln r)\sin(w\ln t) = \cos(w u)$,
  $$
  \sum_{m=1}^{M} c_m \bigl(\phi_3(w_m, r)\phi_3(w_m, t) + \psi_3(w_m, r)\psi_3(w_m, t)\bigr) = rt \sum_{m=1}^{M} c_m \cos(w_m u).
  $$
  Multiplying $H(u) \ge 0$ (with $b = 2$) by $rt > 0$ gives
  $$
  rt \sum_{m=1}^{M} c_m \cos(w_m u) \le rt\left(\frac{1-\kappa}{2}\frac{r}{t} - \frac{\kappa}{2}\frac{t}{r} + \frac{1}{2}\frac{t^2}{r^2}\right) = \frac{r^3 + t^3}{2r} - \frac{\kappa}{2}(r^2 + t^2) = K_3(r, t) - \frac{\kappa}{2}(r^2 + t^2).
  $$
- **Case $s = 2$ ($b = 3$):** Set $p = \sqrt{r}$, $q = \sqrt{t}$ ($0 < q \le p$) and $u := \ln p - \ln q = \frac{1}{2}\ln(r/t) \ge 0$. Multiplying $H(u) \ge 0$ (with $b = 3$) by $pq = \sqrt{rt} > 0$ gives
  $$
  \sqrt{rt}\sum_{m=1}^{M} c_m \cos(w_m u) \le pq\left(\frac{1-\kappa}{2}\frac{p}{q} - \frac{\kappa}{2}\frac{q}{p} + \frac{1}{2}\frac{q^3}{p^3}\right) = \frac{p^4 + q^4}{2p^2} - \frac{\kappa}{2}(p^2 + q^2) = K_2(r, t) - \frac{\kappa}{2}(r + t).
  $$

- **Lean anchors:** `Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L108-L117)), `Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L119-L128)).

#### Step 4.3.2 — Discrete $N$-Particle Full and Off-Diagonal Sums

Let $r_1, \dots, r_N \ge 0$ and write $m_i = r_i^{s-1}$ (so $m_i = r_i^2$ for $s=3$ and $m_i = r_i$ for $s=2$). The key identities are:

1. **Positive-semidefinite factorization:** Since $c_m \ge 0$,
   $$
   \sum_{i=1}^{N}\sum_{j=1}^{N} \sum_{m=1}^{M} c_m\bigl(\phi(w_m, r_i)\phi(w_m, r_j) + \psi(w_m, r_i)\psi(w_m, r_j)\bigr) = \sum_{m=1}^{M} c_m\left[\left(\sum_{i=1}^{N}\phi(w_m, r_i)\right)^2 + \left(\sum_{i=1}^{N}\psi(w_m, r_i)\right)^2\right] \ge 0.
   $$
2. **Exact diagonal identity:** For every $w \in \mathbb{R}$ and $r \ge 0$, $\phi(w, r)^2 + \psi(w, r)^2 = r^{s-1}$ (`diag3`, `diag2`), so the diagonal contribution of the minorant is $\bigl(\kappa + \sum_{m=1}^{M} c_m\bigr)\sum_{i=1}^{N} r_i^{s-1}$.

Summing the pointwise inequality over all pairs $(i, j) \in \{1, \dots, N\}^2$ and then subtracting the diagonal $i = j$ produces both the full-sum and off-diagonal inequalities:

$$
\kappa N \sum_{i=1}^{N} r_i^{s-1} \le \sum_{i=1}^{N}\sum_{j=1}^{N} K_s(r_i, r_j), \qquad \left(\kappa(N - 1) - \sum_{m=1}^{M} c_m\right)\sum_{i=1}^{N} r_i^{s-1} \le \sum_{i=1}^{N}\sum_{j \ne i} K_s(r_i, r_j).
$$

- **Lean anchors:**
  - `Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L204-L210))
  - `Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L212-L218))
  - `Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L220-L226))
  - `Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L228-L234))

#### Step 4.3.3 — Measure-Theoretic Variational Bounds on $\beta_s^{\mathrm{rad}}$

1. **Upper bound $\beta_s^{\mathrm{rad}} \le 1$:** Evaluating $Q_s$ at the Dirac mass $\mu = \delta_{e_1}$ supported on the unit basis vector $e_1 \in \mathbb{R}^3$ gives $\int \lVert x \rVert^{s-1}\,\mathrm{d}\delta_{e_1} = 1 > 0$ and $Q_s(\delta_{e_1}) = K_s(1, 1) / 1 = 1$, while $K_s \ge 0$ bounds the quotient set below by $0$. Hence $\beta_s^{\mathrm{rad}} \le 1$.
   - **Lean anchor:** `Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L260-L267)).
2. **Lower bound $\kappa \le \beta_s^{\mathrm{rad}}$:** Fix $\mu \in \mathrm{RadialDomain}(s)$ with $n := s - 1 \in \{1, 2\}$.
   - The pointwise domination $0 \le K_{n+1}(r, t) \le \frac{1}{2}(r^n + t^n)$ (`kernel_le_moment`) proves $(x, y) \mapsto K_{n+1}(\lVert x \rVert, \lVert y \rVert)$ is $(\mu \otimes \mu)$-integrable.
   - Because $\phi(w, r)^2 \le r^n$ and $\psi(w, r)^2 \le r^n$, the elementary inequality $\lvert f \rvert \le 1 + f^2 \le 1 + \lVert x \rVert^n$ shows that $x \mapsto \phi(w, \lVert x \rVert)$ and $x \mapsto \psi(w, \lVert x \rVert)$ belong to $L^1(\mu)$ (`feature_integrable`).
   - By Fubini–Tonelli (`integral_prod_mul`), the $(\mu \otimes \mu)$-integral of the oscillatory minorant is
     $$
     \sum_{m=1}^{M} c_m \left[\left(\int_{\mathbb{R}^3} \phi(w_m, \lVert x \rVert)\,\mathrm{d}\mu(x)\right)^2 + \left(\int_{\mathbb{R}^3} \psi(w_m, \lVert x \rVert)\,\mathrm{d}\mu(x)\right)^2\right] \ge 0.
     $$
   - Integrating the pointwise Cosine-SOS bound over $\mu \otimes \mu$ therefore yields
     $$
     \kappa \int_{\mathbb{R}^3} \lVert x \rVert^{s-1}\,\mathrm{d}\mu(x) \le \iint_{\mathbb{R}^3 \times \mathbb{R}^3} K_s(\lVert x \rVert, \lVert y \rVert)\,\mathrm{d}\mu(x)\,\mathrm{d}\mu(y),
     $$
     i.e., $Q_s(\mu) \ge \kappa$ for every $\mu \in \mathrm{RadialDomain}(s)$, hence $\kappa \le \beta_s^{\mathrm{rad}}$.

- **Lean anchors:** `Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L367-L376)), `Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2` ([`CosineSOSCore.lean`](CosineSOSCore.lean#L378-L388)).

---

### 4.4 The Three Kernel-Evaluated Dyadic Certificates (`CertC1.lean`, `CertC2.lean`, `CertC3.lean`)

Three explicit rational certificates are instantiated and verified inside Lean's kernel via `decide +kernel` on `checkLeaves`, followed by `norm_num` verification of the exact rational curvature and tail inequalities in `certH_nonneg_of_checkLeaves` and invocation of `betaRad_ge_of_cert_s3` / `betaRad_ge_of_cert_s2`:

| Cert | $s$ | $b$ | $M$ | $\kappa$ | $1/\kappa$ | $\sum_{m=1}^M c_m$ | Curvature LHS $\le M_2$ | Tail Margin ($> 0$) | Nodes / Leaves | Max Denom | Min Post-Penalty Leaf Margin |
|---|---:|---:|---:|---|---|---|---|---|---:|---:|---|
| **C1** | 3 | 2 | 1 | $\frac{91}{100}$ | $\frac{100}{91} \approx 1.098901$ | $\frac{27}{1000}$ | $\frac{1510667}{400000} \approx 3.7767 \le 4$ | $\frac{3401}{4000} = 0.85025$ | 29 / 28 | 32 | $178102226 / 2^{40} \approx 1.62 \times 10^{-4}$ |
| **C2** | 3 | 2 | 6 | $\frac{2297}{2500}$ | $\frac{2500}{2297} \approx 1.088376$ | $\frac{57}{1000}$ | $\frac{369507833}{50000000} \approx 7.3902 \le 8$ | $\frac{73203}{100000} = 0.73203$ | 80 / 79 | 128 | $9086263 / 2^{40} \approx 8.26 \times 10^{-6}$ |
| **C3** | 2 | 3 | 4 | $\frac{4327}{5000}$ | $\frac{5000}{4327} \approx 1.155535$ | $\frac{367}{5000}$ | $\frac{37043309}{3125000} \approx 11.8539 \le 12$ | $\frac{250193}{200000} = 1.250965$ | 96 / 95 | 128 | $2708590 / 2^{40} \approx 2.46 \times 10^{-6}$ |

Exact rational coefficient–frequency tables $(c_m, w_m)$:

- **C1 (`certC1`, [`CertC1.lean`](CertC1.lean#L8-L14)):**
  $$\left(\frac{27}{1000},\; \frac{111}{20}\right).$$
- **C2 (`certC2`, [`CertC2.lean`](CertC2.lean#L8-L19)):**
  $$\left(\frac{367}{10000},\; \frac{131}{25}\right),\quad \left(\frac{3}{250},\; \frac{193}{20}\right),\quad \left(\frac{1}{625},\; \frac{269}{20}\right),\quad \left(\frac{9}{2500},\; \frac{731}{50}\right),\quad \left(\frac{21}{10000},\; \frac{97}{5}\right),\quad \left(\frac{1}{1000},\; \frac{2373}{100}\right).$$
- **C3 (`certC3`, [`CertC3.lean`](CertC3.lean#L8-L17)):**
  $$\left(\frac{127}{2500},\; \frac{153}{25}\right),\quad \left(\frac{81}{5000},\; \frac{278}{25}\right),\quad \left(\frac{51}{10000},\; \frac{414}{25}\right),\quad \left(\frac{13}{10000},\; \frac{553}{25}\right).$$

- **Lean anchors:**
  - **C1:** `Conjectures.UniversalIonization.CertC1.check_C1_s3_m1` ([`CertC1.lean`](CertC1.lean#L25-L26)), `Conjectures.UniversalIonization.CertC1.cert_c1_nonneg` ([`CertC1.lean`](CertC1.lean#L28-L31)), `Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1` ([`CertC1.lean`](CertC1.lean#L33-L35)).
  - **C2:** `Conjectures.UniversalIonization.CertC2.check_C2_s3_m6` ([`CertC2.lean`](CertC2.lean#L37-L38)), `Conjectures.UniversalIonization.CertC2.cert_c2_nonneg` ([`CertC2.lean`](CertC2.lean#L40-L43)), `Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2` ([`CertC2.lean`](CertC2.lean#L45-L47)).
  - **C3:** `Conjectures.UniversalIonization.CertC3.check_C3_s2_m4` ([`CertC3.lean`](CertC3.lean#L37-L38)), `Conjectures.UniversalIonization.CertC3.cert_c3_nonneg` ([`CertC3.lean`](CertC3.lean#L40-L43)), `Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3` ([`CertC3.lean`](CertC3.lean#L45-L47)).

---

### 4.5 Inversion-Free $s = 3$ Fermionic Algebra (`HPSAlgebraS3.lean`)

#### Step 4.5.1 — Rational Enclosure of $c_{\mathrm{kin}}(3)$

Raising `c_kin_s3` to the sixth power eliminates both the square root and the cube root:

$$
c_{\mathrm{kin}}(3)^6 = \frac{4^6}{3^3}\left(\frac{2 \cdot 1456}{9000}\right)^2 < \left(\frac{15855}{10000}\right)^6 \implies c_{\mathrm{kin}}(3) < \frac{15855}{10000}.
$$

- **Lean anchor:** `Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L35-L42)).

#### Step 4.5.2 — Denominator Clearing Valid on the Full Interval $r \in (0, 1]$

Write $D(r) := 1 + 2r^2 + \frac{r^4}{5} > 0$ and $A_{N,3} := \alpha(N-1) \ge 0$. Rather than expanding $1/D(r)$ as a truncated series (which restricted [HPS 2025] to $r < 0.53$ and hence $Z \ge 4$), multiply by $D(r)$ using two exact polynomial identities valid for **all** $r \ge 0$ (`denominator_bound` and `remainder_bound`, [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L55-L61)):

$$
(1 - r^2) D(r) = (1 + r^2) - \left(\frac{9}{5}r^4 + \frac{1}{5}r^6\right) \le 1 + r^2,
$$

$$
r^2\left(\frac{1}{5} + \frac{r}{35} + \frac{168}{625}r^2\right) = \left(\frac{r^2}{5} + \frac{r^3}{35}\right)D(r) - \left(\frac{82}{625}r^4 + \frac{2}{35}r^5 + \frac{1}{25}r^6 + \frac{1}{175}r^7\right) \le \left(\frac{r^2}{5} + \frac{r^3}{35}\right)D(r).
$$

Combining these with $\kappa \le \beta_{\mathrm{rad}} \le \beta$, the mean-field inequality `inp.hmeanfield`, and $D(r) > 0$, then substituting `inp.hkinetic`, produces (`meanfield_bound`, [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L63-L78)):

$$
(1 - r^2) N\kappa - \frac{1}{r} < \left(1 + \frac{r^2}{5} + \frac{r^3}{35}\right)\left(Z + c_{\mathrm{kin}}(3)\,Z\,N^{-2/3}\right) \qquad \forall r \in (0, 1].
$$

#### Step 4.5.3 — Optimal Test Radius and General Four-Term Expansion

If $N\kappa \le Z$, then $N \le Z/\kappa$ already implies the desired strict bound because all remaining terms are strictly positive. Assume therefore $Z < N\kappa$, and set

$$
t := (N\kappa)^{1/3}, \qquad u := Z^{1/3} \ge 1, \qquad k := \kappa^{1/3}, \qquad \lambda := \left(\frac{5}{12}\right)^{1/3} < 1, \qquad r := \frac{\lambda}{t}.
$$

Since $1 \le u \le t$, we have $r \in (0, \lambda] \subset (0, 1]$ with no extra condition on $Z$ or $\kappa$. Substituting $N\kappa = t^3$, $N^{-2/3} = k^2 / t^2$, and $r = \lambda/t$ into the cleared mean-field bound, using $Z \le t^3$ on the mixed remainder terms and $t \ge u$ on the negative powers of $t$, yields (`optimize_radius`, [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L120-L152)):

$$
t^3 < Z + \left(\frac{1}{\lambda} + \frac{6}{5}\lambda^2\right)t + c_{\mathrm{kin}}(3)\,Z\,\frac{k^2}{t^2} + \frac{\lambda^3}{35} + \frac{c_{\mathrm{kin}}(3)}{5}\lambda^2\frac{k^2}{u} + \frac{c_{\mathrm{kin}}(3)\lambda^3}{35}\frac{k^2}{u^2}.
$$

With $\lambda^3 = \frac{5}{12}$, we have $\lambda^3 / 35 = \frac{1}{84}$ and the exact cube-root identity (`optimal_coefficient`, [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L103-L117))

$$
\frac{1}{\lambda} + \frac{6}{5}\lambda^2 = \frac{1}{\lambda} + \frac{6}{5}\cdot\frac{5}{12\lambda} = \frac{3}{2\lambda} = 3\left(\frac{3}{10}\right)^{1/3},
$$

since $\bigl((3/10)^{1/3}(5/12)^{1/3}\bigr)^3 = \frac{15}{120} = \frac{1}{8} = \left(\frac{1}{2}\right)^3$. Dividing by $\kappa$ and expressing $t = \kappa^{1/3}(N/Z)^{1/3} Z^{1/3}$ establishes the general four-term expansion:

$$
N < \frac{Z}{\kappa} + \left(3\left(\frac{3}{10}\right)^{1/3} \kappa^{-2/3}\left(\frac{N}{Z}\right)^{1/3} + \frac{c_{\mathrm{kin}}(3)}{\kappa}\left(\frac{N}{Z}\right)^{-2/3}\right) Z^{1/3} + \frac{1}{84\kappa} + \frac{c_{\mathrm{kin}}(3)}{5}\left(\frac{5}{12}\right)^{2/3} \kappa^{-1/3} Z^{-1/3} + \frac{c_{\mathrm{kin}}(3)}{84}\kappa^{-1/3} Z^{-2/3}.
$$

- **Lean anchor:** `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L154-L220)).

#### Step 4.5.4 — Cube-Root Endpoint Convexity and Compact Rational Budgets

For $A, B > 0$, the leading coefficient function $g(x) = A x^{1/3} + B x^{-2/3}$ is **not** convex in $x$, but under the strictly increasing bijection $y = x^{1/3} \in (0, \infty)$ it becomes $h(y) = A y + B y^{-2}$, which is convex on $(0, \infty)$ as the sum of a linear function and a positive multiple of $y^{-2}$ (`convexOn_zpow (-2 : ℤ)`). Consequently, for all $0 < a \le x \le b$,

$$
A x^{1/3} + B x^{-2/3} \le \max\!\left(A a^{1/3} + B a^{-2/3},\; A b^{1/3} + B b^{-2/3}\right).
$$

- **Lean anchor:** `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L230-L242)).

For $Z \ge z \ge 1$ and $N\kappa > Z$, Lieb's bound $N < 2Z + 1$ forces $x := N/Z \in \bigl[\frac{1}{\kappa},\, 2 + \frac{1}{z}\bigr]$. Factoring $Z^{1/3}$ out of the three lower-order correction terms and bounding $Z^{-1/3} \le z^{-1/3}$ gives $N < \frac{1}{\kappa} Z + C_z Z^{1/3}$ (`compact_of_endpoints`, [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L244-L298)), where every cube root is replaced by a rational bracket checked by cubing (`certified_endpoint`, [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L301-L328)): $(3/10)^{1/3} \le 0.66944$, $(5/12)^{1/3} \le 0.74691$, $c_{\mathrm{kin}}(3) \le 1.5855$, together with endpoint brackets for $\kappa^{1/3}$, $z^{1/3}$, $(1/\kappa)^{1/3}$, and $(2 + 1/z)^{1/3}$. Discharging both endpoint budgets by `norm_num` yields the four compact $s=3$ bounds:

- `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L330-L342)): $Z \ge 4$, $\beta_{\mathrm{rad}} \ge \frac{2297}{2500} \implies N < \frac{2500}{2297}Z + \frac{391}{100}Z^{1/3}$.
- `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L344-L356)): $Z \ge 2$, $\beta_{\mathrm{rad}} \ge \frac{2297}{2500} \implies N < \frac{2500}{2297}Z + \frac{396}{100}Z^{1/3}$.
- `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L358-L370)): $Z \ge 1$, $\beta_{\mathrm{rad}} \ge \frac{2297}{2500} \implies N < \frac{2500}{2297}Z + \frac{411}{100}Z^{1/3}$.
- `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L372-L384)): $Z \ge 4$, $\beta_{\mathrm{rad}} \ge \frac{91}{100} \implies N < \frac{100}{91}Z + \frac{393}{100}Z^{1/3}$.
- Non-vacuity witness: `Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness` ([`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L80-L98)).

---

### 4.6 Quadratic Weight $s = 2$, Hartree Model, and Statistics-Independent Bosons (`HPSAlgebraOther.lean`)

#### Step 4.6.1 — Rational Enclosure of $c_{\mathrm{kin}}(2)$

Raising `c_kin_s2` to the sixth power and substituting Mathlib's lower bound $\pi > 3.1415$ (`Real.pi_gt_d4`) gives

$$
c_{\mathrm{kin}}(2)^6 < \left(\frac{6284}{10000}\right)^6 \implies c_{\mathrm{kin}}(2) < \frac{6284}{10000}.
$$

- **Lean anchor:** `Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L17-L26)).

#### Step 4.6.2 — Discrete $s = 2$ Lower Bound

From the elementary inequality $1 - \frac{2}{3}r^2 \le \frac{r^2/3 + 1}{r^2 + 1}$ (equivalent to $0 \le \frac{2}{3}r^4$), $\kappa \le \beta$, and the $s = 2$ mean-field inequality,

$$
\left(1 - \frac{2}{3}r^2\right)N\kappa - \frac{1}{r} \le \alpha(N - 1) \qquad \forall r \in (0, 1].
$$

Setting $q := \left(\frac{4N\kappa}{3}\right)^{1/3}$ and $r := 1/q$, the assumption $N\kappa \ge \frac{3}{4}$ guarantees $q \ge 1$ and hence $r \in (0, 1]$. Evaluating the left-hand side at $r = 1/q$ yields $\frac{2}{3}r^2 N\kappa + \frac{1}{r} = \frac{1}{2}q + q = \frac{3}{2}q = \left(\frac{9}{2}\right)^{1/3}(N\kappa)^{1/3}$, giving

$$
N\kappa - \left(\frac{9}{2}\right)^{1/3}(N\kappa)^{1/3} \le \alpha(N - 1).
$$

- **Lean anchor:** `Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L51-L86)).

#### Step 4.6.3 — Fermionic $s = 2$ Bound

Let $Z \ge 2$, $\kappa = \frac{4327}{5000}$, $t := (N/Z)^{1/3}$, and $z := Z^{1/3}$. If $N \le Z$, the inequality holds immediately; otherwise $t \ge 1$ and $N\kappa \ge 2 \cdot \frac{4327}{5000} > \frac{3}{4}$. By Lieb's bound $N < 2Z + 1$, $t^3 = N/Z < 2 + \frac{1}{2} = \frac{5}{2} < 1.358^3$, so $t \in [1, 1.358]$. Combining `s2_discrete_lower_bound` with `inp.hkinetic`, cubing to verify $\left(\frac{9}{2}\kappa\right)^{1/3} \le 1.574$, and using $c_{\mathrm{kin}}(2) < 0.6284$ gives

$$
N\kappa < Z + \left(1.574\,t + \frac{0.6284}{t^2}\right) z.
$$

Because $1.574 \cdot 1.358^2 t^2 - 0.6284(1.358 + t) \ge 0$ on $[1, 1.358]$, the correction is maximized at $t = 1.358$, where $1.574 \cdot 1.358 + 0.6284 / 1.358^2 \le 2.87 \cdot \frac{4327}{5000}$ (`fermion_correction`, [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L101-L110)). Dividing by $\kappa$ yields

$$
N < \frac{5000}{4327}Z + \frac{287}{100}Z^{1/3}.
$$

- **Lean anchor:** `Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L112-L159)).

#### Step 4.6.4 — One-Particle Hartree Bound

From `HartreeInputS2`, we have $Z > 0$, $\frac{4327}{5000} \le \beta_{\mathrm{rad}} \le \beta$, and $N_h \le \frac{5}{4\beta}Z$, whence directly

$$
N_h \le \frac{5}{4 \cdot (4327/5000)} Z = \frac{6250}{4327} Z < 1.4445\,Z.
$$

- **Lean anchor:** `Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L93-L99)).

#### Step 4.6.5 — Statistics-Independent / Bosonic Bounds

Given `BGBBosonInputS2` with $0 < C_{\mathrm{IE}} \le \overline{C}$ and $0 \le D \le \overline{D}$, apply monotonicity inside the square root followed by the elementary tangent inequality $\sqrt{a^2 + b} \le a + \frac{b}{2a}$ (`sqrt_tangent`, [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L189-L196)) with $a = \sqrt{\overline{C}}\,Z^{3/2}$ and $b = \frac{\overline{D}}{\sqrt{2}} N^{4/3} Z$. Writing $u = (N/Z)^{1/6}$ and $v = Z^{1/6}$ puts all exponents over a common sixth-root denominator (`bgb_energy_normalized`, [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L199-L234)), yielding

$$
\alpha(N - 1) \le Z + \frac{3}{4}\frac{\sqrt{\overline{C}}}{\sqrt{N/Z}} Z + \frac{3\overline{D}}{8\sqrt{2\overline{C}}}\left(\frac{N}{Z}\right)^{5/6} Z^{1/3}.
$$

Combining with `s2_discrete_lower_bound`, dividing by $\kappa$, and setting $x := N/Z < 2 + 1/Z =: L$ (by `inp.hlieb`) gives

$$
N \le \left(\frac{1}{\kappa} + \frac{3\sqrt{\overline{C}}}{4\kappa\sqrt{x}}\right)Z + \left(\frac{3\overline{D}}{8\kappa\sqrt{2\overline{C}}} x^{5/6} + \left(\frac{9}{2}\right)^{1/3} \kappa^{-2/3} x^{1/3}\right) Z^{1/3}.
$$

If $x \le x_0$, then $N \le x_0 Z$ gives the strict bound immediately. If $x > x_0$ and $x_0 > 0$ satisfies the slope fixed-point inequality

$$
\frac{1}{\kappa} + \frac{3\sqrt{\overline{C}}}{4\kappa\sqrt{x_0}} \le x_0,
$$

then $x^{-1/2} \le x_0^{-1/2}$ bounds the linear coefficient by $x_0$, while strict monotonicity of $x^{1/3}$ and monotonicity of $x^{5/6}$ replace $x$ by $L = 2 + 1/Z$:

$$
N < x_0 Z + \left(\frac{3\overline{D}}{8\kappa\sqrt{2\overline{C}}}\left(2 + \frac{1}{Z}\right)^{5/6} + \left(\frac{9}{2}\right)^{1/3}\kappa^{-2/3}\left(2 + \frac{1}{Z}\right)^{1/3}\right) Z^{1/3}.
$$

- **Lean anchor:** `Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L236-L294)).

Instantiating $\kappa = \frac{4327}{5000}$, $\overline{C} = \frac{1242}{10000}$, $\overline{D} = \frac{4433118}{10000000}$, and $x_0 = \frac{14126}{10000}$:
- The slope inequality holds via $\sqrt{0.1242} \le 0.35243$ and $\sqrt{1.4126} \ge 1.18852$ (`bgb_certified_slope`, [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L296-L303)).
- The two prefactors satisfy $\frac{3\overline{D}}{8\kappa\sqrt{2\overline{C}}} \le 0.38544$ (via $\sqrt{2 \cdot 0.1242} \ge 0.49839$) and $(9/2)^{1/3}\kappa^{-2/3} \le 1.818$ (via cubing).
- For $Z \ge 10$: $(2 + 1/10)^{5/6} \le 1.85574$ and $(2 + 1/10)^{1/3} \le 1.28058$, giving $0.38544 \cdot 1.85574 + 1.818 \cdot 1.28058 \le \frac{3044}{1000}$.
- For $Z \ge 12$: $(2 + 1/12)^{5/6} \le 1.84346$ and $(2 + 1/12)^{1/3} \le 1.27719$, giving $0.38544 \cdot 1.84346 + 1.818 \cdot 1.27719 \le \frac{3033}{1000}$.

- **Lean anchors:**
  - `Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L344-L349))
  - `Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L351-L356))
  - Non-vacuity witnesses: `Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L167-L177)), `Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness` ([`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L179-L187)).

---

### 4.7 Final Assembly, All-$N$ Lifting, and Real-Infimum Non-Vacuity (`MainTheorems.lean`)

The top-level module [`MainTheorems.lean`](MainTheorems.lean) performs three exact compositions:

1. **Certificate-to-ionization assembly (8 theorems):** Specializes $\beta_{\mathrm{rad}} := \beta_3^{\mathrm{rad}}$ (resp. $\beta_2^{\mathrm{rad}}$) and feeds the kernel-verified lower bounds `betaRad_s3_ge_c1`, `betaRad_s3_ge_c2`, and `betaRad_s2_ge_c3` directly into `HPSAlgebraS3` and `HPSAlgebraOther`:
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4` ([`MainTheorems.lean`](MainTheorems.lean#L11-L14))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4` ([`MainTheorems.lean`](MainTheorems.lean#L16-L19))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2` ([`MainTheorems.lean`](MainTheorems.lean#L21-L24))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1` ([`MainTheorems.lean`](MainTheorems.lean#L26-L29))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2` ([`MainTheorems.lean`](MainTheorems.lean#L31-L34))
   - `Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10` ([`MainTheorems.lean`](MainTheorems.lean#L36-L40))
   - `Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12` ([`MainTheorems.lean`](MainTheorems.lean#L42-L46))
   - `Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4` ([`MainTheorems.lean`](MainTheorems.lean#L48-L51))
2. **Real-infimum interface non-vacuity (3 theorems):** Exhibits concrete rational tuples $(Z, N, \alpha, \beta)$ (and $(C_{\mathrm{IE}}, D)$ in the bosonic case) satisfying the input packages at the **actual** real variational infimum $\beta_{\mathrm{rad}} = \beta_s^{\mathrm{rad}}$ by setting $\beta = 1$ and discharging `hβ_radial` with `betaRad_le_one 3` or `betaRad_le_one 2`:
   - `Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty` ([`MainTheorems.lean`](MainTheorems.lean#L53-L66))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty` ([`MainTheorems.lean`](MainTheorems.lean#L75-L83))
   - `Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty` ([`MainTheorems.lean`](MainTheorems.lean#L85-L93))
3. **All-$N \in \mathbb{N}$ lifting (7 theorems):** For any $Z \ge 1$, $c_1 \ge 1$, and $c_2 > 0$, if $N \le 1$ then unconditionally $N \le 1 \le c_1 Z < c_1 Z + c_2 Z^{1/3}$ (`bound_of_N_le_one`, [`MainTheorems.lean`](MainTheorems.lean#L95-L103)); for $N \ge 2$, the corresponding $N \ge 2$ theorem is invoked on the provided input witness:
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN` ([`MainTheorems.lean`](MainTheorems.lean#L105-L111))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN` ([`MainTheorems.lean`](MainTheorems.lean#L113-L119))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN` ([`MainTheorems.lean`](MainTheorems.lean#L121-L127))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN` ([`MainTheorems.lean`](MainTheorems.lean#L129-L135))
   - `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN` ([`MainTheorems.lean`](MainTheorems.lean#L137-L143))
   - `Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN` ([`MainTheorems.lean`](MainTheorems.lean#L145-L152))
   - `Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN` ([`MainTheorems.lean`](MainTheorems.lean#L154-L161))

---

## 5. Complete Verified Theorem Index

The tables below index all **62 registered declarations** from [`formalization.yaml`](../../formalization.yaml#L2090-L2177), grouped by defining module. Every declaration has been audited under the `standard_only` axiom profile.

### 5.1 `Conjectures.UniversalIonization.IntervalArith` (6 declarations — Unconditional)

| # | Fully Qualified Name | Source | Statement Summary |
|---:|---|---|---|
| 1 | `Conjectures.UniversalIonization.IntervalArith.fdiv_sound` | [`IntervalArith.lean`](IntervalArith.lean#L11) | $\mathrm{fdiv}(a, b) \le a / b$ for $b > 0$ |
| 2 | `Conjectures.UniversalIonization.IntervalArith.cdiv_sound` | [`IntervalArith.lean`](IntervalArith.lean#L16) | $a / b \le \mathrm{cdiv}(a, b)$ for $b > 0$ |
| 3 | `Conjectures.UniversalIonization.IntervalArith.expFixed_sound` | [`IntervalArith.lean`](IntervalArith.lean#L220) | Sound $S = 2^{40}$ enclosure of $\exp(p/q)$ under $4\lvert p \rvert \le 2^{20} q$ |
| 4 | `Conjectures.UniversalIonization.IntervalArith.cosFixed_sound` | [`IntervalArith.lean`](IntervalArith.lean#L372) | Sound $S = 2^{40}$ enclosure of $\cos(p/q)$ under $4\lvert p \rvert \le 2^{20} q$ |
| 5 | `Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty` | [`IntervalArith.lean`](IntervalArith.lean#L385) | $20 < e^3$ |
| 6 | `Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone` | [`IntervalArith.lean`](IntervalArith.lean#L390) | $e^3 < 21$ |

### 5.2 `Conjectures.UniversalIonization.SecantConcavity` (3 declarations — Unconditional)

| # | Fully Qualified Name | Source | Statement Summary |
|---:|---|---|---|
| 7 | `Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound` | [`SecantConcavity.lean`](SecantConcavity.lean#L27) | $f'' \le M_2$ on $[a,b] \implies f(t) \ge \min\{f(a), f(b)\} - \frac{M_2}{8}(b-a)^2$ |
| 8 | `Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound` | [`SecantConcavity.lean`](SecantConcavity.lean#L356) | `checkLeaves c nodes = true` + curvature budget $\implies H(u) \ge 0$ on $[0, 3]$ |
| 9 | `Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves` | [`SecantConcavity.lean`](SecantConcavity.lean#L387) | `checkLeaves` + curvature + tail budget $\implies H(u) \ge 0$ for all $u \ge 0$ |

### 5.3 `Conjectures.UniversalIonization.CosineSOSCore` (9 declarations — Unconditional)

| # | Fully Qualified Name | Source | Statement Summary |
|---:|---|---|---|
| 10 | `Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L108) | $H_{b=2} \ge 0 \implies \sum_m c_m(\phi_{3,m}(r)\phi_{3,m}(t)+\psi_{3,m}(r)\psi_{3,m}(t)) \le K_3(r,t)-\frac{\kappa}{2}(r^2+t^2)$ |
| 11 | `Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L119) | $H_{b=3} \ge 0 \implies \sum_m c_m(\phi_{2,m}(r)\phi_{2,m}(t)+\psi_{2,m}(r)\psi_{2,m}(t)) \le K_2(r,t)-\frac{\kappa}{2}(r+t)$ |
| 12 | `Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L204) | $\kappa N \sum_i r_i^2 \le \sum_{i,j} K_3(r_i, r_j)$ |
| 13 | `Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L212) | $\bigl(\kappa(N-1) - \sum_m c_m\bigr)\sum_i r_i^2 \le \sum_{i \ne j} K_3(r_i, r_j)$ |
| 14 | `Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L220) | $\kappa N \sum_i r_i \le \sum_{i,j} K_2(r_i, r_j)$ |
| 15 | `Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L228) | $\bigl(\kappa(N-1) - \sum_m c_m\bigr)\sum_i r_i \le \sum_{i \ne j} K_2(r_i, r_j)$ |
| 16 | `Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L260) | $\beta_s^{\mathrm{rad}} \le 1$ for all $s \in \mathbb{N}$ (via Dirac mass $\delta_{e_1}$) |
| 17 | `Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L367) | Admissible $s=3$ certificate $\implies \kappa \le \beta_3^{\mathrm{rad}}$ |
| 18 | `Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2` | [`CosineSOSCore.lean`](CosineSOSCore.lean#L378) | Admissible $s=2$ certificate $\implies \kappa \le \beta_2^{\mathrm{rad}}$ |

### 5.4 `CertC1`, `CertC2`, and `CertC3` (9 declarations — Unconditional)

| # | Fully Qualified Name | Source | Statement Summary |
|---:|---|---|---|
| 19 | `Conjectures.UniversalIonization.CertC1.check_C1_s3_m1` | [`CertC1.lean`](CertC1.lean#L25) | Kernel check `checkLeaves certC1 nodesC1 = true` (28 leaves) |
| 20 | `Conjectures.UniversalIonization.CertC1.cert_c1_nonneg` | [`CertC1.lean`](CertC1.lean#L28) | $\forall u \ge 0$, $H_{\mathrm{C1}}(u) \ge 0$ |
| 21 | `Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1` | [`CertC1.lean`](CertC1.lean#L33) | $\frac{91}{100} \le \beta_3^{\mathrm{rad}}$ |
| 22 | `Conjectures.UniversalIonization.CertC2.check_C2_s3_m6` | [`CertC2.lean`](CertC2.lean#L37) | Kernel check `checkLeaves certC2 nodesC2 = true` (79 leaves) |
| 23 | `Conjectures.UniversalIonization.CertC2.cert_c2_nonneg` | [`CertC2.lean`](CertC2.lean#L40) | $\forall u \ge 0$, $H_{\mathrm{C2}}(u) \ge 0$ |
| 24 | `Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2` | [`CertC2.lean`](CertC2.lean#L45) | $\frac{2297}{2500} \le \beta_3^{\mathrm{rad}}$ |
| 25 | `Conjectures.UniversalIonization.CertC3.check_C3_s2_m4` | [`CertC3.lean`](CertC3.lean#L37) | Kernel check `checkLeaves certC3 nodesC3 = true` (95 leaves) |
| 26 | `Conjectures.UniversalIonization.CertC3.cert_c3_nonneg` | [`CertC3.lean`](CertC3.lean#L40) | $\forall u \ge 0$, $H_{\mathrm{C3}}(u) \ge 0$ |
| 27 | `Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3` | [`CertC3.lean`](CertC3.lean#L45) | $\frac{4327}{5000} \le \beta_2^{\mathrm{rad}}$ |

### 5.5 `Conjectures.UniversalIonization.HPSAlgebraS3` (8 declarations — 3 Unconditional, 5 Conditional)

| # | Fully Qualified Name | Source | Status | Statement Summary |
|---:|---|---|---|---|
| 28 | `Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L35) | Unconditional | $c_{\mathrm{kin}}(3) < \frac{15855}{10000}$ |
| 29 | `Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L80) | Unconditional | Explicit rational tuple satisfying `HPSAtomInputS3` |
| 30 | `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L154) | Conditional (`HPSAtomInputS3`) | General 4-term $s=3$ expansion for any $\kappa \in (0, 1]$ with $\kappa \le \beta_{\mathrm{rad}}$ |
| 31 | `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L230) | Unconditional | $A x^{1/3} + B x^{-2/3}$ attains its maximum over $[a, b]$ at an endpoint |
| 32 | `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L330) | Conditional (`HPSAtomInputS3`) | $Z \ge 4$, $\beta_{\mathrm{rad}} \ge \frac{2297}{2500} \implies N < \frac{2500}{2297}Z + \frac{391}{100}Z^{1/3}$ |
| 33 | `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L344) | Conditional (`HPSAtomInputS3`) | $Z \ge 2$, $\beta_{\mathrm{rad}} \ge \frac{2297}{2500} \implies N < \frac{2500}{2297}Z + \frac{396}{100}Z^{1/3}$ |
| 34 | `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L358) | Conditional (`HPSAtomInputS3`) | $Z \ge 1$, $\beta_{\mathrm{rad}} \ge \frac{2297}{2500} \implies N < \frac{2500}{2297}Z + \frac{411}{100}Z^{1/3}$ |
| 35 | `Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4` | [`HPSAlgebraS3.lean`](HPSAlgebraS3.lean#L372) | Conditional (`HPSAtomInputS3`) | $Z \ge 4$, $\beta_{\mathrm{rad}} \ge \frac{91}{100} \implies N < \frac{100}{91}Z + \frac{393}{100}Z^{1/3}$ |

### 5.6 `Conjectures.UniversalIonization.HPSAlgebraOther` (9 declarations — 4 Unconditional, 5 Conditional)

| # | Fully Qualified Name | Source | Status | Statement Summary |
|---:|---|---|---|---|
| 36 | `Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L17) | Unconditional | $c_{\mathrm{kin}}(2) < \frac{6284}{10000}$ |
| 37 | `Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L51) | Unconditional (elementary implication) | $s=2$ mean-field inequality + $N\kappa \ge \frac{3}{4} \implies N\kappa - (\frac{9}{2})^{1/3}(N\kappa)^{1/3} \le \alpha(N-1)$ |
| 38 | `Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L93) | Conditional (`HartreeInputS2`) | $\beta_{\mathrm{rad}} \ge \frac{4327}{5000} \implies N_h \le \frac{6250}{4327}Z$ |
| 39 | `Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L112) | Conditional (`HPSAtomInputS2`) | $Z \ge 2$, $\beta_{\mathrm{rad}} \ge \frac{4327}{5000} \implies N < \frac{5000}{4327}Z + \frac{287}{100}Z^{1/3}$ |
| 40 | `Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L167) | Unconditional | Explicit rational tuple satisfying `HPSAtomInputS2` |
| 41 | `Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L179) | Unconditional | Explicit rational tuple satisfying `BGBBosonInputS2` |
| 42 | `Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L236) | Conditional (`BGBBosonInputS2`) | General bosonic bound for arbitrary $(\kappa, \overline{C}, \overline{D}, x_0)$ |
| 43 | `Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L344) | Conditional (`BGBBosonInputS2` + $C_{\mathrm{IE}}, D$) | $Z \ge 10 \implies N < \frac{14126}{10000}Z + \frac{3044}{1000}Z^{1/3}$ |
| 44 | `Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12` | [`HPSAlgebraOther.lean`](HPSAlgebraOther.lean#L351) | Conditional (`BGBBosonInputS2` + $C_{\mathrm{IE}}, D$) | $Z \ge 12 \implies N < \frac{14126}{10000}Z + \frac{3033}{1000}Z^{1/3}$ |

### 5.7 `Conjectures.UniversalIonization.MainTheorems` (18 declarations — 3 Unconditional, 15 Conditional)

| # | Fully Qualified Name | Source | Status | Statement Summary |
|---:|---|---|---|---|
| 45 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4` | [`MainTheorems.lean`](MainTheorems.lean#L11) | Conditional (`HPSAtomInputS3`) | $Z \ge 4 \implies N < \frac{100}{91}Z + \frac{393}{100}Z^{1/3}$ (via C1) |
| 46 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4` | [`MainTheorems.lean`](MainTheorems.lean#L16) | Conditional (`HPSAtomInputS3`) | $Z \ge 4 \implies N < \frac{2500}{2297}Z + \frac{391}{100}Z^{1/3}$ (via C2) |
| 47 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2` | [`MainTheorems.lean`](MainTheorems.lean#L21) | Conditional (`HPSAtomInputS3`) | $Z \ge 2 \implies N < \frac{2500}{2297}Z + \frac{396}{100}Z^{1/3}$ (via C2) |
| 48 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1` | [`MainTheorems.lean`](MainTheorems.lean#L26) | Conditional (`HPSAtomInputS3`) | $Z \ge 1 \implies N < \frac{2500}{2297}Z + \frac{411}{100}Z^{1/3}$ (via C2) |
| 49 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2` | [`MainTheorems.lean`](MainTheorems.lean#L31) | Conditional (`HPSAtomInputS2`) | $Z \ge 2 \implies N < \frac{5000}{4327}Z + \frac{287}{100}Z^{1/3}$ (via C3) |
| 50 | `Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10` | [`MainTheorems.lean`](MainTheorems.lean#L36) | Conditional (`BGBBosonInputS2` + $C_{\mathrm{IE}}, D$) | $Z \ge 10 \implies N < \frac{14126}{10000}Z + \frac{3044}{1000}Z^{1/3}$ (via C3) |
| 51 | `Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12` | [`MainTheorems.lean`](MainTheorems.lean#L42) | Conditional (`BGBBosonInputS2` + $C_{\mathrm{IE}}, D$) | $Z \ge 12 \implies N < \frac{14126}{10000}Z + \frac{3033}{1000}Z^{1/3}$ (via C3) |
| 52 | `Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4` | [`MainTheorems.lean`](MainTheorems.lean#L48) | Conditional (`HartreeInputS2`) | $N_h \le \frac{6250}{4327}Z$ (via C3) |
| 53 | `Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty` | [`MainTheorems.lean`](MainTheorems.lean#L53) | Unconditional | Non-vacuity witness for `HPSAtomInputS3` at $\beta_{\mathrm{rad}} = \beta_3^{\mathrm{rad}}$ |
| 54 | `Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty` | [`MainTheorems.lean`](MainTheorems.lean#L75) | Unconditional | Non-vacuity witness for `HPSAtomInputS2` at $\beta_{\mathrm{rad}} = \beta_2^{\mathrm{rad}}$ |
| 55 | `Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty` | [`MainTheorems.lean`](MainTheorems.lean#L85) | Unconditional | Non-vacuity witness for `BGBBosonInputS2` at $\beta_{\mathrm{rad}} = \beta_2^{\mathrm{rad}}$ |
| 56 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN` | [`MainTheorems.lean`](MainTheorems.lean#L105) | Conditional (`HPSAtomInputS3` for $N \ge 2$) | All-$N \in \mathbb{N}$ lift of #45 |
| 57 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN` | [`MainTheorems.lean`](MainTheorems.lean#L113) | Conditional (`HPSAtomInputS3` for $N \ge 2$) | All-$N \in \mathbb{N}$ lift of #46 |
| 58 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN` | [`MainTheorems.lean`](MainTheorems.lean#L121) | Conditional (`HPSAtomInputS3` for $N \ge 2$) | All-$N \in \mathbb{N}$ lift of #47 |
| 59 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN` | [`MainTheorems.lean`](MainTheorems.lean#L129) | Conditional (`HPSAtomInputS3` for $N \ge 2$) | All-$N \in \mathbb{N}$ lift of #48 |
| 60 | `Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN` | [`MainTheorems.lean`](MainTheorems.lean#L137) | Conditional (`HPSAtomInputS2` for $N \ge 2$) | All-$N \in \mathbb{N}$ lift of #49 |
| 61 | `Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN` | [`MainTheorems.lean`](MainTheorems.lean#L145) | Conditional (`BGBBosonInputS2` for $N \ge 2$ + $C_{\mathrm{IE}}, D$) | All-$N \in \mathbb{N}$ lift of #50 |
| 62 | `Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN` | [`MainTheorems.lean`](MainTheorems.lean#L154) | Conditional (`BGBBosonInputS2` for $N \ge 2$ + $C_{\mathrm{IE}}, D$) | All-$N \in \mathbb{N}$ lift of #51 |

---

## 6. Reproducibility

All commands below are executed from the repository root with Lean toolchain `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](../../lean-toolchain)).

### 6.1 Build All Nine Lean 4 Modules

```bash
lake build Conjectures.UniversalIonization.MainTheorems
```

Building `MainTheorems` transitively compiles all nine modules in dependency order, including the three kernel-evaluated `decide +kernel` certificates in `CertC1`, `CertC2`, and `CertC3`.

### 6.2 Independent Pure-Integer Certificate Re-Verification

The standalone Python script [`scripts/verify_exact_dyadic_certs.py`](scripts/verify_exact_dyadic_certs.py) implements the exact same pure-integer $S = 2^{40}$ fixed-point interval arithmetic as [`IntervalArith.lean`](IntervalArith.lean) and [`SecantConcavity.lean`](SecantConcavity.lean) (zero floating-point operations), independently verifying the curvature budgets, tail bounds, adaptive dyadic leaf partitions, and post-penalty integer margins for C1, C2, and C3:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B Conjectures/UniversalIonization/scripts/verify_exact_dyadic_certs.py
```

*(Note: running this script writes a generated JSON file `certs_fixed40.json` inside `Conjectures/UniversalIonization/scripts/`; remove it afterwards to keep the working tree clean.)*

### 6.3 Metadata, Source Policy, and Axiom Audit

Run the repository metadata and source-policy check:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

To run the full axiom audit (verifying ownership and `standard_only` axioms for all registered declarations, including all 62 declarations of `Conjecture-UniversalIonization`), omit `--skip-axioms` or invoke [`scripts/verify_axioms.sh`](../../scripts/verify_axioms.sh) directly on any module and declaration list:

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.UniversalIonization.MainTheorems \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4 \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2 \
  Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4 \
  Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10
```

---

## References

- **Baumgartner (1984):** B. Baumgartner, *On Thomas–Fermi–von Weizsäcker and Hartree energies as functions of the degree of ionisation*, J. Phys. A: Math. Gen. **17** (1984), 1593–1602.
- **Benguria & González-Brantes (2025) [BGB 2025]:** R. D. Benguria and J. M. González-Brantes, *Bound on the excess charge for bosonic systems interacting through Coulomb potentials*, arXiv:2511.07582 (2025).
- **Benguria & Lieb (1983):** R. Benguria and E. H. Lieb, *Proof of the stability of highly negative ions in the absence of the Pauli principle*, Phys. Rev. Lett. **50** (1983), 1771–1774.
- **Benguria & Tubino (2022):** R. D. Benguria and T. Tubino, *Analytic bound on the excess charge for the Hartree model*, in: *The Elliott Lieb Anniversary Volume*, EMS Press, Berlin, 2022.
- **Frank, Nam & Van Den Bosch (2018) [FNVdB 2018]:** R. L. Frank, P. T. Nam, and H. Van Den Bosch, *The ionization conjecture in Thomas–Fermi–Dirac–von Weizsäcker theory*, Comm. Pure Appl. Math. **71** (2018), no. 3, 577–614.
- **González-Brantes (2025):** J. M. González-Brantes, *New bounds on the excess charge for bosonic systems interacting through Coulomb potentials*, PhD thesis, Pontificia Universidad Católica de Chile, 2025.
- **Hundertmark, Pattakos & Schulz (2025) [HPS 2025]:** D. Hundertmark, N. Pattakos, and M. R. Schulz, *On the excess charge problem of atoms*, arXiv:2504.18487 (2025).
- **Lewin, Lieb & Seiringer (2022):** M. Lewin, E. H. Lieb, and R. Seiringer, *Improved Lieb–Oxford bound on the indirect and exchange energies*, Lett. Math. Phys. **112** (2022), 92.
- **Lieb (1984):** E. H. Lieb, *Bound on the maximum negative ionization of atoms and molecules*, Phys. Rev. A **29** (1984), 3018–3028.
- **Lieb, Sigal, Simon & Thirring (1984):** E. H. Lieb, I. M. Sigal, B. Simon, and W. Thirring, *Asymptotic neutrality of large-$Z$ ions*, Phys. Rev. Lett. **52** (1984), 994–996.
- **Nam (2012):** P. T. Nam, *New bounds on the maximum ionization of atoms*, Comm. Math. Phys. **312** (2012), 427–445.
- **Solovej (1990):** J. P. Solovej, *Asymptotics for bosonic atoms*, Lett. Math. Phys. **20** (1990), 165–172.
