# Mathematical Derivation and Formalization Guide: The Perdew–Sun Exact-Exchange Bound and Exact Two-Electron Radial Transfer Theorem

> **Companion Documents:** [`paper/main.tex`](paper/main.tex) (self-contained LaTeX manuscript) · [`README.md`](README.md) (suite overview and trust boundary) · [`Main.lean`](Main.lean) (top-level Lean 4 entry point) · [`formalization.yaml`](../../formalization.yaml) (registry entry `Conjecture-PerdewSun-ExactExchangeBound`)
>
> **Verification Footing (`Lean 4.36.0` / `Mathlib v4.36.0`):** **290 Lean 4 modules** (`1` root + `22` `Core/` + `234` `Sub120/` + `15` `N2/` + `18` `N2Bridge/`), with **61 kernel-verified theorems** registered across **19 entry modules** in [`formalization.yaml`](../../formalization.yaml), compiling with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **`standard_only` axioms** (`{propext, Classical.choice, Quot.sound}`).

---

## Executive Summary

This document provides a self-contained, GitHub-readable mathematical derivation accompanying [`paper/main.tex`](paper/main.tex) and the 290-module Lean 4 suite under `Conjectures/PerdewSunFx/`. It serves two purposes: (i) to compress the 290 Lean modules into a transparent layered proof architecture so readers never get lost in the 178 chunked verification files, and (ii) to reconstruct every analytical step from first principles with one-to-one anchors to exact Lean fully qualified names (FQNs) and source files.

Two machine-checked theorems are established on strictly separate verification footings from non-kernel numerical records:

1. **Universal Slater Exact-Exchange Bound Below the Classical Negative-Correlation Barrier** ([`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean), 7 registered theorems): For every finite integer $N \in \mathbb{N}$ and every orthonormal orbital family $\varphi = \{\varphi_i\}_{i=1}^N \subset L^2(\mathbb{R}^3; \mathbb{C})$ (without assuming radial symmetry, ground-state optimality, or spin structure),
   $$-E_X[\Phi] \le \frac{2789639}{2500000}\int_{\mathbb{R}^3}\rho(x)^{4/3}\,\mathrm{d}x = 1.1158556 \int_{\mathbb{R}^3}\rho(x)^{4/3}\,\mathrm{d}x,$$
   equivalently an exchange enhancement factor
   $$F_x = \frac{C_{\mathrm{pol}}}{C_x^{\mathrm{LDA,pol}}} \le \frac{2997917}{2500000} = 1.1991668 < \frac{6}{5} = 1.20,$$
   and a closed-shell doubly occupied unpolarized bound
   $$2\bigl(-E_X[\Phi]\bigr) \le \frac{1107069}{1250000}\int_{\mathbb{R}^3}\bigl(2\rho(x)\bigr)^{4/3}\,\mathrm{d}x = 0.8856552 \int_{\mathbb{R}^3}\bigl(2\rho(x)\bigr)^{4/3}\,\mathrm{d}x.$$
   The polarized constant $1.1158556$ lies strictly below the classical negative-correlation barrier $\frac{3}{2}(\pi/6)^{1/3} = 1.2089939655\ldots$ (closing $84.71\%$ of the gap from Lewin–Lieb–Seiringer $1.2489926$ to the conjectured Lane–Emden optimum $C_1 = 1.0918171857861821\ldots$). The proof breaks additivity by introducing a **scale-localized Schur–Bochner positive-definite kernel** built from five **sign-changing** step-window profiles.
2. **Exact Two-Electron Bloch-Sphere Reduction and Conditional Radial Transfer Theorem** ([`N2Bridge/RadialSlaterN2.lean`](N2Bridge/RadialSlaterN2.lean), 54 registered theorems across 18 `N2Bridge/` modules): For any three-dimensional two-orbital Slater family $\varphi \in \mathrm{SlaterOrbitals}\ 2$ with radially symmetric density $\rho(x) = \rho_{\mathrm{rad}}(\|x\|)$, finite Coulomb self-energy, and $\rho^{4/3} \in L^1(\mathbb{R}^3)$, an exact three-dimensional identity splits $-E_X[\Phi]$ into the one-dimensional radial Newton monopole self-energy $\frac{1}{2}N[\rho_{\mathrm{rad}}]$ plus three spin Coulomb self-energies $\frac{1}{2}\sum_{\alpha=1}^3 D(\rho n_\alpha, \rho n_\alpha)$. Combining a harmonic-free sharp spherical dipole bound with half-mass median splitting, strict $4/3$-convex slack, and a one-dimensional Robin–Sobolev inequality in log-radius coordinates proves that whenever $C \ge 27/25 = 1.08$ satisfies the one-electron radial Coulomb bound,
   $$-E_X[\Phi] \le C\int_{\mathbb{R}^3}\rho(x)^{4/3}\,\mathrm{d}x - \frac{1}{1000}\,J_{\mathrm{nonrad}}[\varphi] \le C\int_{\mathbb{R}^3}\rho(x)^{4/3}\,\mathrm{d}x,$$
   where $J_{\mathrm{nonrad}} = \int \rho^{4/3}\bigl(1 - \|\langle n\rangle_{\mathbb{S}^2}\|^2\bigr) \ge 0$ quantifies the departure of the Bloch field from radial symmetry.

> **Scope Distinction:** The tighter 14-channel, depth-21 exact-rational certificate in [`certificates/record_cert.json`](certificates/record_cert.json) ($C_{\mathrm{pol}} \le 2218943/2000000 = 1.1094715$, $F_x \le 11923061/10000000 = 1.1923061$) shares the same Lean-proved continuous reduction ([`PerdewSunFx.scaleLocalized_exchange_bound_of_profiles`](Core/ScaleLocalizedBochner.lean)) but is **not** kernel-checked in Lean; it is strictly separated from the kernel-verified Tier 1 theorems throughout.

---

## 1. DFT Exchange Enhancement Factor Problem Statement

### 1.1 Physical Context: Lieb–Oxford Bounds and the Perdew–Sun Tight Exchange Conjecture

In Kohn–Sham density functional theory (DFT), non-empirical exchange-correlation approximations (such as PBE, SCAN, and $\mathrm{r}^2\mathrm{SCAN}$) encode exact mathematical constraints on the exchange functional. A semi-local meta-GGA exchange functional is written in terms of an **exchange enhancement factor** $F_x(s, \alpha)$ modulating the uniform-electron-gas (Dirac LDA) exchange energy density:

$$E_x^{\mathrm{meta\text{-}GGA}}[\rho_\uparrow, \rho_\downarrow] = \frac{1}{2}\Bigl(E_x^{\mathrm{pol}}[2\rho_\uparrow] + E_x^{\mathrm{pol}}[2\rho_\downarrow]\Bigr), \qquad E_x^{\mathrm{pol}}[\rho] = -C_x^{\mathrm{LDA,pol}} \int_{\mathbb{R}^3} \rho(x)^{4/3} F_x\bigl(s(x), \alpha(x)\bigr)\,\mathrm{d}x,$$

where $s = |\nabla\rho| / (2(3\pi^2)^{1/3}\rho^{4/3})$ is the reduced density gradient, $\alpha = (\tau - \tau^W)/\tau^{\mathrm{unif}}$ is the iso-orbital indicator, and the spin-polarized Dirac LDA constant is

$$C_x^{\mathrm{LDA,pol}} = \frac{3}{4}\left(\frac{6}{\pi}\right)^{1/3} = 0.9305257363\ldots$$

A central exact constraint governing the ceiling of $F_x(s,\alpha)$ in modern meta-GGA design (e.g., enforcing $F_x(s,\alpha) \le 1.174$ in SCAN) is the global **exact-exchange Lieb–Oxford inequality** for a single Slater determinant. Two distinct universal constants must be strictly separated:

- The **many-body Lieb–Oxford constant** $C_{\mathrm{LO}}$ bounds the indirect Coulomb energy (exchange plus correlation) of arbitrary $N$-electron wavefunctions.
- The **single-determinant exact-exchange constant** $C_{\mathrm{pol}}$ bounds the Slater (Fock) exchange energy $-E_X[\Phi]$ of a single spin-polarized Slater determinant $\Phi$ built from an orthonormal orbital family $\{\varphi_i\}_{i=1}^N \subset L^2(\mathbb{R}^3; \mathbb{C})$.

Let $\rho(x) = \sum_{i=1}^N |\varphi_i(x)|^2$ be the single-channel electron density and $\gamma(x,y) = \sum_{i=1}^N \varphi_i(x)\overline{\varphi_i(y)}$ be the one-body reduced density matrix (1-RDM). The Slater exchange energy and the $L^{4/3}$-norm functional are

$$-E_X[\Phi] = \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{|\gamma(x,y)|^2}{|x - y|}\,\mathrm{d}x\,\mathrm{d}y, \qquad I[\rho] = \int_{\mathbb{R}^3} \rho(x)^{4/3}\,\mathrm{d}x.$$

The fundamental mathematical problem is to determine the sharp universal constant

$$C_{\mathrm{pol}} = \sup_{N \ge 1}\;\sup_{\{\varphi_i\}_{i=1}^N \text{ orthonormal}} \frac{-E_X[\Phi]}{I[\rho]}.$$

Perdew and Sun (2014, 2022) conjectured that for spin-unpolarized electronic ground states the tight bound is attained by the one-orbital ($N=1$ per spin channel) Lane–Emden $n=3$ polytrope, whose exact constant is

$$C_1 = \frac{3}{4}(4\pi)^{1/3} M_{\mathrm{LE}}^{-2/3} = 1.0918171857861821\ldots, \qquad M_{\mathrm{LE}} = 2.018235950966\ldots,$$

corresponding to the global exchange enhancement factor

$$F_x(C_1) = \frac{C_1}{C_x^{\mathrm{LDA,pol}}} = 1.1733336792\ldots < 1.174.$$

> **Exact Formalization Scope:** The Lean 4 suite formalizes **global integral upper bounds** on $-E_X[\Phi] / I[\rho]$ and the global enhancement ratio $F_x = C_{\mathrm{pol}} / C_x^{\mathrm{LDA,pol}}$ over **all** finite orthonormal orbital families `SlaterOrbitals N` (which includes spin-unpolarized ground states as a special case). It does **not** formalize a specific pointwise meta-GGA formula $F_x(s,\alpha)$ and does **not** decide whether the true supremum equals $C_1$.

### 1.2 Three Mutually Exact Normalization Conventions

Every bound in the suite and manuscript is expressed across three exact conversions:

1. **Spin-polarized constant $C_{\mathrm{pol}}$:**
   $$-E_X[\Phi_\uparrow] \le C_{\mathrm{pol}} \int_{\mathbb{R}^3} \rho_\uparrow(x)^{4/3}\,\mathrm{d}x.$$
2. **Closed-shell unpolarized constant $C_{\mathrm{unpol}}$:** When every spatial orbital $\varphi_i$ is doubly occupied (so total density is $\rho_{\mathrm{tot}} = 2\rho_\uparrow$ and total exchange is $-E_X^{\mathrm{unpol}} = 2(-E_X[\Phi_\uparrow])$), scaling $\int (2\rho_\uparrow)^{4/3} = 2^{4/3}\int \rho_\uparrow^{4/3}$ gives the exact equivalence ([`PerdewSunFx.unpolarized_polarized_equiv`](Core/SlaterExchange.lean)):
   $$C_{\mathrm{unpol}} = 2^{-1/3}\,C_{\mathrm{pol}}.$$
3. **Global exchange enhancement factor $F_x$:** Relative to $C_x^{\mathrm{LDA,pol}} = \frac{3}{4}(6/\pi)^{1/3}$ ([`PerdewSunFx.ldaPolarizedConst`](Sub120/Sub120MainBound.lean)),
   $$F_x = \frac{C_{\mathrm{pol}}}{C_x^{\mathrm{LDA,pol}}} = \left(\frac{32\pi}{81}\right)^{1/3} C_{\mathrm{pol}} = \frac{C_{\mathrm{unpol}}}{\frac{3}{4}(3/\pi)^{1/3}}.$$

### 1.3 The Classical Negative-Correlation Barrier and Comparison Table

Every previously published general-density proof of a Slater exchange upper bound bounds $|x - y|^{-1}$ using a purely **additive** one-point majorant $\mu(x) + \mu(y)$. As shown by Lewin, Lieb, and Seiringer (2022, Eq. 31), every purely additive envelope saturates on a uniform density at the homogeneous limit

$$C_{\mathrm{barrier}} = \frac{3}{2}\left(\frac{\pi}{6}\right)^{1/3} = 1.2089939655\ldots \quad \Longleftrightarrow \quad F_x^{\mathrm{barrier}} = 2\left(\frac{\pi}{6}\right)^{2/3} = 1.2992590\ldots$$

Both Lewin–Lieb–Seiringer (2022, $C_{\mathrm{pol}} \le 1.2490$) and Ye Li (2026, $C_{\mathrm{pol}} \le 1.2097$) lie strictly above $C_{\mathrm{barrier}}$. Crossing $C_{\mathrm{barrier}}$ requires replacing additive majorants with a genuinely non-additive positive-definite kernel.

| Construction / Source | $C_{\mathrm{pol}}$ | $C_{\mathrm{unpol}}$ | $F_x$ | Verification Tier / Status |
|---|---:|---:|---:|---|
| Perdew–Sun conjecture $C_1$ (Lane–Emden $n=3$) | $1.0918172$ | $0.8665759$ | $1.1733337$ | Conjectured optimum (open) |
| Exact-rational record ([`certificates/record_cert.json`](certificates/record_cert.json), 14 channels, $A=4$) | $1.1094715$ | $0.8805881$ | $1.1923061$ | Tier 2: `fractions.Fraction`; not in Lean kernel |
| **Flagship Lean 4 bound (`Sub120/`, 5 signed channels, $A=2$)** | **$1.1158556$** | **$0.8856552$** | **$1.1991668$** | **Tier 1: kernel-checked Lean 4** |
| Prior Lean 4 signed milestone (7 channels, $A=2$) | $1.1396978$ | $0.9045788$ | $1.2247892$ | Historical Lean milestone (compared in `sub120_bound_lt_prev_signed_bound`) |
| Classical negative-correlation barrier $\frac{3}{2}(\pi/6)^{1/3}$ | $1.2089940$ | — | $1.2992590$ | Additive-envelope homogeneous floor (literature) |
| Ye Li (2026) | $1.2097$ | — | $\approx 1.3000$ | Published general-density bound |
| Lewin–Lieb–Seiringer (2022) | $1.2490$ | — | $1.3423$ | Published general-density bound |

---

## 2. Model Assumptions & Explicit Hypotheses

All objects are formalized over three-dimensional Euclidean space `Point3 := EuclideanSpace ℝ (Fin 3)` equipped with Lebesgue measure `volume` and product measure `pairVolume := volume.prod volume` ([`Core/SlaterExchange.lean`](Core/SlaterExchange.lean)).

### 2.1 Hypotheses for Part A (Universal Slater Exchange Bound)

A single-spin orbital configuration is packaged as the structure `PerdewSunFx.SlaterOrbitals N` ([`Core/SlaterExchange.lean`](Core/SlaterExchange.lean)):

- `orbital : Fin N → Point3 → ℂ`
- `measurable : ∀ i, AEStronglyMeasurable (orbital i) volume`
- `square_integrable : ∀ i, Integrable (fun x => ‖orbital i x‖ ^ 2) volume`
- `orthonormal : ∀ i j, (∫ x, conj (orbital i x) * orbital j x) = if i = j then 1 else 0`

From `φ : SlaterOrbitals N`, the suite defines:
- `density φ x := ∑ i, ‖φ.orbital i x‖ ^ 2`
- `rdm1 φ x y := ∑ i, φ.orbital i x * conj (φ.orbital i y)`
- `exchangeKernel φ x y := ‖rdm1 φ x y‖ ^ 2`
- `negExchangeEnergy φ : ℝ≥0∞ := (1/2) * ∫⁻ p, ENNReal.ofReal (exchangeKernel φ p.1 p.2) * (edist p.1 p.2)⁻¹ ∂pairVolume`
- `densityFourThirds ρ : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal ((ρ x) ^ (4/3 : ℝ))`
- `unpolarizedDensity φ x := 2 * density φ x` and `unpolarizedNegExchangeEnergy φ := 2 * negExchangeEnergy φ`

Because both `negExchangeEnergy` and `densityFourThirds` take values in extended non-negative reals $\mathbb{R}_{\ge 0}^\infty$, the flagship theorems in [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) require **no extra integrability hypothesis** ($\rho^{4/3} \in L^1$ is discharged internally in [`PerdewSunFx.scaleLocalized_exchange_bound_of_profiles`](Core/ScaleLocalizedBochner.lean) by observing that if `densityFourThirds (density φ) = ⊤`, the inequality holds trivially since the right-hand side is $\top$).

### 2.2 Hypotheses and Trust Boundaries for Part B ($N=2$ Radial Transfer Theorem)

For `φ : SlaterOrbitals 2`, the normalized Bloch vector `PerdewSunFx.N2.blochVector φ x i` ([`N2/RadialN2Bound.lean`](N2/RadialN2Bound.lean)) is defined by real division $\mathrm{spinDensity}(\varphi, x)_i / \rho(x)$, where

$$\mathrm{spinDensity}(\varphi, x) = \Bigl(2\,\mathrm{Re}\bigl(\varphi_0(x)\overline{\varphi_1(x)}\bigr),\; 2\,\mathrm{Im}\bigl(\varphi_0(x)\overline{\varphi_1(x)}\bigr),\; |\varphi_0(x)|^2 - |\varphi_1(x)|^2\Bigr).$$

Under Lean's real division convention ($0 / 0 = 0$), $\|n(x)\| = 1$ holds wherever $\rho(x) > 0$ ([`PerdewSunFx.N2.blochVector_norm_sq`](N2/RadialN2Bound.lean)), while $n(x) = 0$ on the vacuum set $\{\rho = 0\}$, so the globally valid pointwise bound is $\|n(x)\| \le 1$ ([`PerdewSunFx.N2.norm_blochPoint_le_one`](N2Bridge/SlaterShellData.lean)).

The main $N=2$ theorems [`PerdewSunFx.N2.radialSlaterN2_deficit`](N2Bridge/RadialSlaterN2.lean) and [`PerdewSunFx.N2.radialSlaterN2_bound`](N2Bridge/RadialSlaterN2.lean) require **all five explicit hypotheses**:

1. **Radial symmetry of the density:** $\exists\,\rho_{\mathrm{rad}} : \mathbb{R} \to \mathbb{R}$ such that $\forall x \in \mathbb{R}^3$, `density φ x = ρRad ‖x‖`.
2. **Finite Coulomb self-energy:** `FiniteCoulomb (density φ)`, i.e. $\rho(x)\rho(y)|x - y|^{-1} \in L^1(\mathbb{R}^3 \times \mathbb{R}^3)$ ([`N2/RadialN2Bound.lean`](N2/RadialN2Bound.lean)).
3. **Finite $L^{4/3}$ integral:** `Integrable (fun x => density φ x ^ (4/3 : ℝ))`.
4. **Constant threshold:** $C \ge \frac{27}{25} = 1.08$ (which includes the Lane–Emden value $C_1 \approx 1.091817$).
5. **Conditional one-electron radial bound:** `OneElectronRadialCoulombBound C`, i.e. every non-negative integrable radially symmetric unit-charge density $q$ with $q^{4/3} \in L^1$ satisfies `coulombSelf q ≤ C * ∫ x, q x ^ (4/3 : ℝ)` ([`N2Bridge/RadialSlaterN2.lean`](N2Bridge/RadialSlaterN2.lean)).

**Explicit Non-Claims:**
- `sub120_bound_lt_classical_neg_corr_barrier` proves the strict numerical inequality $2789639/2500000 < \frac{3}{2}(\pi/6)^{1/3}$; the impossibility of additive envelopes reaching below $\frac{3}{2}(\pi/6)^{1/3}$ is an analytical literature fact (Lewin–Lieb–Seiringer 2022) and is not formalized in Lean.
- In Part B, the formalized spin deficit constant is the conservative rational $\kappa_{\mathrm{Lean}} = 1/1000$ (strictly smaller than the sharp-Young paper value $\kappa = 0.01260856\ldots$). Moreover, the strict improvement over $C\int \rho^{4/3}$ holds only when $J_{\mathrm{nonrad}} > 0$; on disjoint radial shells with shellwise-constant Bloch direction, $J_{\mathrm{nonrad}} = 0$ and the deficit vanishes.
- The 31 public theorems in `N2/` are compiled dependencies of `N2Bridge/` but are not separately registered in [`formalization.yaml`](../../formalization.yaml).

---

## 3. Proof Architecture & 290-Module Structure Map

Although the suite contains **290 `.lean` files**, **178 of them** (`160` cover-check chunks + `18` sample-check chunks) plus **32 data/join shards** (`16` `CoverData` + `16` `CoverJoin`) are purely parallelized sharding of finite reflective kernel checks so that Lean compiles cleanly within memory and heartbeat budgets. The underlying mathematics lives in **80 conceptual modules** organized into two independent proof chains that meet at [`Main.lean`](Main.lean).

```mermaid
flowchart TD
    M["Main.lean (1 module): Top-level suite export"]

    subgraph PartA["Part A: Universal Slater Bound Sub-1.20 (256 modules)"]
        C_AN["Layer A1: Core Analytic Engine (8) - SlaterExchange, SlaterSpectral, BallFourier, SincSlater, StepWindows, ExchangeEnvelope, ScaleLocalizedBochner, SincTaylor"]
        C_CERT["Layer A2: Core Reflective & Ray Soundness (14) - SinePolynomial, SineSoundness, BoxWindows, RadialKnots, Cover, CoverRadial, RaySoundness, CertReflect, CertData/Checks"]
        S_ENG["Layer A3: Sub120 Certificate Engine (10) - Profiles, Radial, Curvature, Sectors, Collect, Tail, Axis, Cover, Taylor, Packing"]
        S_POLY["Layer A4: Packed Si Tables & Sample Tree (24) - Poly94/190/300 (3), Samples/Data/Proof (3), SampleChunk0..17 (18)"]
        S_IN["Layer A5: Embedded Certificate & Model (4) - Literals, Inputs, Model, Joins"]
        S_COV["Layer A6: 167-Sector Dyadic Cover Shards (193) - CoverData0..15 (16), CoverChunk0..159 (160), CoverJoin0..15 (16), CoverChecks (1)"]
        S_TOP["Layer A7: Envelope Dispatch & Flagship Bounds (3) - Sub120Envelope, Sub120Exchange, Sub120MainBound (7 registered theorems)"]

        C_AN --> C_CERT
        C_AN --> S_ENG
        C_CERT --> S_ENG
        C_CERT --> S_POLY
        S_ENG --> S_POLY
        S_ENG --> S_IN
        S_POLY --> S_IN
        S_IN --> S_COV
        S_POLY --> S_TOP
        S_IN --> S_TOP
        S_COV --> S_TOP
    end

    subgraph PartB["Part B: Exact N=2 Radial Transfer (33 modules)"]
        N2_MONO["Layer B1: N2 Monopole Convex Slack & Median Split (5) - SlackCurvature, ConvexSlack, Median, Newton, MonopoleTransfer"]
        N2_DIP["Layer B2: N2 Log-Radius Robin-Sobolev & Multipoles (6) - DipoleEstimate, LogKernel, LogKernelLp, LogMoments, AngularConstants, Multipoles"]
        N2_BLOCH["Layer B3: N2 3D Bloch Identity & Benchmarks (4) - ShellKernels, BinaryShell, BallRadialPartition, RadialN2Bound"]
        B_MEAS["Layer B4: N2Bridge Polar Measure & Shell Geometry (7) - SphereMeasure, RadialVolume, PolarTransport, PairCoordinates, SphereProjection, NewtonShell, RadialCoulomb"]
        B_OP["Layer B5: N2Bridge Sharp Dipole Operator (6) - AffineResidual, AngularMoments, DipoleProjection, ShellForm, DipoleOperator, ShellL2"]
        B_TOP["Layer B6: N2Bridge Bloch Data & Transfer Theorem (5) - VectorShell, LogRadius, SlaterShellData, SlaterShellEnergy, RadialSlaterN2 (54 registered in N2Bridge)"]

        N2_MONO --> N2_DIP
        N2_MONO --> N2_BLOCH
        N2_DIP --> N2_BLOCH
        C_AN --> N2_BLOCH
        N2_BLOCH --> B_MEAS
        B_MEAS --> B_OP
        B_OP --> B_TOP
        B_MEAS --> B_TOP
        N2_DIP --> B_TOP
    end

    S_TOP --> M
    B_TOP --> M
```

### Module Accounting Summary

| Layer | Directory | Modules | Key Files | Mathematical Role |
|---|---|---:|---|---|
| **A1** | [`Core/`](Core/) | 8 | `SlaterExchange`, `SlaterSpectral`, `BallFourier`, `SincSlater`, `StepWindows`, `ExchangeEnvelope`, `ScaleLocalizedBochner`, `SincTaylor` | Slater Gram positivity, spherical Fourier derivative, Schur–Bochner kernel, compensated dual bound, dimensionless cubic reduction, alternating Taylor bounds for $\operatorname{Si}(x)$ |
| **A2** | [`Core/`](Core/) | 14 | `SinePolynomial`, `SineSoundness`, `BoxWindows`, `RadialKnots`, `Cover`, `CoverRadial`, `RaySoundness`, `CertReflect`, `Certificate`, `CertData`, `CertChecks0..3` | Shared integer ray-inequality soundness, packed degree-44/45 $\operatorname{Si}(x)$ kernel evaluator, and reflective certificate primitives |
| **A3** | [`Sub120/`](Sub120/) | 10 | `Sub120Profiles`, `Sub120Radial`, `Sub120Curvature`, `Sub120Sectors`, `Sub120Collect`, `Sub120Tail`, `Sub120Axis`, `Sub120Cover`, `Sub120Taylor`, `Sub120Packing` | 5-channel signed step-window expansion, 4-min sector decoupling, bucket consolidation, curvature chords, tail bound, Kronecker polynomial packing |
| **A4** | [`Sub120/`](Sub120/) | 24 | `Sub120Poly94`, `Sub120Poly190`, `Sub120Poly300`, `Sub120Samples`, `Sub120SampleData`, `Sub120SampleProof`, `Sub120SampleChunk0..17` | Verified binary-search table of $\operatorname{Si}(k/2^{17})$ intervals across $[0, 192]$ using degrees 44/45, 94, 190, 300 |
| **A5** | [`Sub120/`](Sub120/) | 4 | `Sub120Literals`, `Sub120Inputs`, `Sub120Model`, `Sub120Joins` | Embedded JSON-elaborated channel/knot/sector data and sector-cover soundness glue |
| **A6** | [`Sub120/`](Sub120/) | 193 | `Sub120CoverData0..15`, `Sub120CoverChunk0..159`, `Sub120CoverJoin0..15`, `Sub120CoverChecks` | Sharded `decide +kernel` discharge of all 167 sectors and 21,793 dyadic leaves |
| **A7** | [`Sub120/`](Sub120/) | 3 | `Sub120Envelope`, `Sub120Exchange`, `Sub120MainBound` | 167-sector binary dispatch + $a \ge 2$ tail, radial moment evaluation, **7 registered flagship theorems** |
| **B1** | [`N2/`](N2/) | 5 | `SlackCurvature`, `ConvexSlack`, `Median`, `Newton`, `MonopoleTransfer` | Strict convexity of $((1+\sqrt{x})/2)^{4/3}+((1-\sqrt{x})/2)^{4/3}$, half-mass median split, Newton layer-cake identity, monopole transfer |
| **B2** | [`N2/`](N2/) | 6 | `DipoleEstimate`, `LogKernel`, `LogKernelLp`, `LogMoments`, `AngularConstants`, `Multipoles` | 1D Robin–Sobolev inequality ($400/1089$), log-radius $L^{6/5}$ operator bound, mass-two angular margin |
| **B3** | [`N2/`](N2/) | 4 | `ShellKernels`, `BinaryShell`, `BallRadialPartition`, `RadialN2Bound` | Exact 3D Bloch-sphere splitting identity, uniform-ball hedgehog exact energy ($3/2$) and radial-partition upper bound ($7/5$) |
| **B4–B6** | [`N2Bridge/`](N2Bridge/) | 18 | All 18 modules (`SphereMeasure` through `RadialSlaterN2`) | Polar transport, Newton/dipole shell theorems, harmonic-free affine-residual dipole operator bound, Bloch shell bounds, **54 registered theorems** |
| **Root** | [`Main.lean`](Main.lean) | 1 | `Main.lean` | Imports `Sub120.Sub120MainBound` and `N2Bridge.RadialSlaterN2` |
| **Total** | | **290** | | **19 registered entry modules / 61 verified declarations** |

---

## 4. Step-by-Step Mathematical Derivation

### Part A: Universal Slater Exchange Bound ($C_{\mathrm{pol}} \le 1.1158556$, $F_x < 6/5$)

#### Step A.1: Gram Representation, Sum Rule, and Weighted Fourier Positivity

Let $\varphi \in \mathrm{SlaterOrbitals}\ N$ with orbitals $\varphi_1,\dots,\varphi_N \in L^2(\mathbb{R}^3; \mathbb{C})$, density $\rho(x) = \sum_{i=1}^N |\varphi_i(x)|^2$, and exchange kernel $G(x,y) = |\gamma(x,y)|^2$. Defining the $N^2$ transition products $T_{ij}(x) = \overline{\varphi_i(x)}\varphi_j(x)$ (`PerdewSunFx.transition`), expanding $|\sum_i \varphi_i(x)\overline{\varphi_i(y)}|^2$ yields the finite-rank Gram identity ([`PerdewSunFx.exchangeKernel_gram`](Core/SlaterExchange.lean)):

$$G(x,y) = \sum_{i,j=1}^N \overline{T_{ij}(x)}\,T_{ij}(y).$$

Four immediate structural properties follow in [`Core/SlaterExchange.lean`](Core/SlaterExchange.lean) and [`Core/SlaterSpectral.lean`](Core/SlaterSpectral.lean):

1. **Pointwise domination** ([`PerdewSunFx.exchangeKernel_le_mul_density`](Core/SlaterExchange.lean)): By Cauchy–Schwarz, $0 \le G(x,y) \le \rho(x)\rho(y)$.
2. **Marginal sum rule** ([`PerdewSunFx.exchangeKernel_sum_rule`](Core/SlaterExchange.lean)): Integrating $T_{ij}(y)$ against orthonormality $\int \overline{\varphi_i}\varphi_j = \delta_{ij}$ gives $\int_{\mathbb{R}^3} G(x,y)\,\mathrm{d}y = \rho(x)$ for every $x \in \mathbb{R}^3$, and $G \in L^1(\mathbb{R}^3 \times \mathbb{R}^3)$ ([`PerdewSunFx.exchangeKernel_integrable`](Core/SlaterExchange.lean)).
3. **Weighted Gram positivity** ([`PerdewSunFx.exchangeKernel_weighted_gram`](Core/SlaterSpectral.lean)): For any bounded measurable $v : \mathbb{R}^3 \to \mathbb{C}$,
   $$\iint_{\mathbb{R}^3 \times \mathbb{R}^3} G(x,y)\,v(x)\overline{v(y)}\,\mathrm{d}x\,\mathrm{d}y = \sum_{i,j=1}^N \left|\int_{\mathbb{R}^3} \overline{T_{ij}(x)}\,v(x)\,\mathrm{d}x\right|^2 \ge 0.$$
4. **Weighted plane-wave cosine positivity** ([`PerdewSunFx.exchangeKernel_weighted_cos_nonneg`](Core/SlaterSpectral.lean)): Taking $v(x) = w(x)\,e^{i\langle \xi, x\rangle}$ for any **real-valued** bounded measurable function $w : \mathbb{R}^3 \to \mathbb{R}$ (not required to be non-negative!) and any wavevector $\xi \in \mathbb{R}^3$, taking real parts gives
   $$\iint_{\mathbb{R}^3 \times \mathbb{R}^3} G(x,y)\,w(x)\,w(y)\,\cos\langle \xi, x - y\rangle\,\mathrm{d}x\,\mathrm{d}y = \sum_{i,j=1}^N \left|\int_{\mathbb{R}^3} \overline{T_{ij}(x)}\,w(x)\,e^{i\langle \xi, x\rangle}\,\mathrm{d}x\right|^2 \ge 0.$$

This step is the formal realization of the Schur product theorem for the rank-one kernel $w(x)w(y)$ multiplied by the positive-definite kernel $\cos\langle \xi, x - y\rangle$. Crucially, $w$ may change sign freely because $(x,y) \mapsto w(x)w(y)$ is positive semidefinite for every real $w$.

#### Step A.2: Spherical-Shell Fourier Derivative and the Scale-Localized Schur–Bochner Kernel

To pass from $\cos\langle \xi, x - y\rangle$ to the radial kernel $\operatorname{sinc}(k|x - y|)$ without constructing spherical surface measures inside `Core/`, the formalization integrates over the three-dimensional frequency ball $B(0, R) \subset \mathbb{R}^3$ and differentiates with respect to the radius $R > 0$:

1. **Frequency-ball slice formula** ([`PerdewSunFx.ballFourier_slice`](Core/BallFourier.lean)): By orthogonal reflection invariance of $B(0,R)$ and Fubini slicing perpendicular to $v \in \mathbb{R}^3$,
   $$\mathrm{ballFourier}(R, v) := \int_{B(0,R)} \cos\langle \xi, v\rangle\,\mathrm{d}\xi = \pi \int_{-R}^R \cos\bigl(\|v\|z\bigr)\,(R^2 - z^2)\,\mathrm{d}z.$$
2. **Radius derivative equals spherical shell $\operatorname{sinc}$** ([`PerdewSunFx.ballFourier_hasDerivAt`](Core/BallFourier.lean)): Differentiating under the integral sign yields
   $$\frac{\mathrm{d}}{\mathrm{d}R}\,\mathrm{ballFourier}(R, v) = 4\pi R^2\,\operatorname{sinc}\bigl(R\|v\|\bigr), \qquad \operatorname{sinc}(u) := \frac{\sin u}{u}\;\;(\operatorname{sinc}(0) = 1).$$
3. **Weighted $\operatorname{sinc}$ positivity** ([`PerdewSunFx.sinc_bochner_psd_form`](Core/SincSlater.lean)): For fixed bounded measurable $w : \mathbb{R}^3 \to \mathbb{R}$, the ball-integrated quadratic form $R \mapsto \iint G(x,y)\,w(x)w(y)\,\mathrm{ballFourier}(R, x-y)\,\mathrm{d}x\,\mathrm{d}y = \int_{B(0,R)} P(\xi)\,\mathrm{d}\xi$ is monotone non-decreasing in $R$ because $P(\xi) \ge 0$ by `exchangeKernel_weighted_cos_nonneg`. Differentiating at $R = k > 0$ via dominated convergence yields
   $$4\pi k^2 \iint_{\mathbb{R}^3 \times \mathbb{R}^3} G(x,y)\,w(x)\,w(y)\,\operatorname{sinc}\bigl(k|x - y|\bigr)\,\mathrm{d}x\,\mathrm{d}y \ge 0 \quad \Longrightarrow \quad \iint G(x,y)\,w(x)\,w(y)\,\operatorname{sinc}\bigl(k|x - y|\bigr)\,\mathrm{d}x\,\mathrm{d}y \ge 0.$$
4. **Scale-localized Schur–Bochner channel kernel** ([`PerdewSunFx.channelKernel`](Core/ScaleLocalizedBochner.lean)): Fix a scaling parameter $\lambda \ge 0$, define the local inverse length scale $s(x) = \lambda\rho(x)^{1/3}$ ([`PerdewSunFx.localScale`](Core/ExchangeEnvelope.lean)), and let $w : \mathbb{R} \to \mathbb{R}$ be any bounded measurable profile supported in $[c, 1]$ ($0 < c < 1$, $|w| \le B$) with frequency $k > 0$. Define
   $$K_{w,k}(x,y) := \int_0^\infty w\!\left(\frac{\lambda\rho(x)^{1/3}}{t}\right) w\!\left(\frac{\lambda\rho(y)^{1/3}}{t}\right) \operatorname{sinc}\bigl(k t |x - y|\bigr)\,\mathrm{d}t.$$
   Because $w(s(x)/t) = 0$ unless $t \le s(x)/c$, the triple integrand is dominated by $G(x,y)\,B^2\,\mathbf{1}_{(0, s(x)/c]}(t)$, whose integral over $t$ is $(B^2\lambda/c)\,\rho(x)^{1/3} G(x,y)$ and whose spatial integral equals $(B^2\lambda/c)\int \rho^{4/3}$ by the sum rule ([`PerdewSunFx.channel_integrable_bound`](Core/ScaleLocalizedBochner.lean)). Applying Fubini's theorem and `sinc_bochner_psd_form` at each scale $t > 0$ yields the unconditional positivity theorem ([`PerdewSunFx.scaleLocalized_bochner_nonneg`](Core/ScaleLocalizedBochner.lean)):
   $$\rho^{4/3} \in L^1(\mathbb{R}^3) \quad \Longrightarrow \quad G\cdot K_{w,k} \in L^1(\mathbb{R}^3 \times \mathbb{R}^3) \quad \text{and} \quad \iint_{\mathbb{R}^3 \times \mathbb{R}^3} |\gamma(x,y)|^2\,K_{w,k}(x,y)\,\mathrm{d}x\,\mathrm{d}y \ge 0.$$

#### Step A.3: Compensated Dual Master Bound and Scale-Invariant Dimensionless Reduction

For any measurable $\mu : \mathbb{R}^3 \to [0,\infty)$ and any signed kernel $K : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$ satisfying $G\cdot K \in L^1$ and $\iint G(x,y)K(x,y)\,\mathrm{d}x\,\mathrm{d}y \ge 0$, write $s = G\cdot K = s_+ - s_-$ so that $\int s_- \le \int s_+ < \infty$. Pointwise, using $0 \le G(x,y) \le \rho(x)\rho(y)$ and the definition of the positive part $\bigl[|x-y|^{-1} + K(x,y) - \mu(x) - \mu(y)\bigr]_+$ (`PerdewSunFx.dualResidual`),

$$\frac{G(x,y)}{|x-y|} + s_+(x,y) \le G(x,y)\bigl(\mu(x) + \mu(y)\bigr) + \rho(x)\rho(y)\Bigl[\frac{1}{|x-y|} + K(x,y) - \mu(x) - \mu(y)\Bigr]_+ + s_-(x,y).$$

Integrating over $\mathbb{R}^3 \times \mathbb{R}^3$, cancelling $\int s_- \le \int s_+$, and applying the marginal sum rule $\int G(x,y)\,\mathrm{d}y = \rho(x)$ yields the **compensated dual master bound** ([`PerdewSunFx.compensated_exchange_master_bound`](Core/SlaterExchange.lean)):

$$-E_X[\Phi] \le \int_{\mathbb{R}^3} \rho(x)\mu(x)\,\mathrm{d}x + \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \rho(x)\rho(y)\Bigl[\frac{1}{|x-y|} + K(x,y) - \mu(x) - \mu(y)\Bigr]_+ \mathrm{d}x\,\mathrm{d}y.$$

Now set $\mu(x) = s(x) = \lambda\rho(x)^{1/3}$ and take a finite non-negative linear combination $K(x,y) = \sum_{\mathrm{ch}} \alpha_{\mathrm{ch}} K_{w_{\mathrm{ch}}, k_{\mathrm{ch}}}(x,y)$. For $x \ne y$ with $r = |x - y|$, the substitution $u = tr$ removes the physical length scale ([`PerdewSunFx.channelKernel_dimensionless`](Core/ScaleLocalizedBochner.lean)):

$$r\,K_{w,k}(x,y) = \int_0^\infty w\!\left(\frac{a}{u}\right) w\!\left(\frac{b}{u}\right) \operatorname{sinc}(ku)\,\mathrm{d}u =: \Delta_{w,k}(a,b), \qquad a = \lambda\rho(x)^{1/3}r,\quad b = \lambda\rho(y)^{1/3}r.$$

Suppose $f : \mathbb{R} \to [0,\infty)$ is measurable with $J := \int_{\mathbb{R}^3} f(\|z\|)/\|z\|^7\,\mathrm{d}z < \infty$ and satisfies the **cubic dimensionless majorant inequality** for all $0 < b \le a$:

$$a^3 b^3\Bigl(1 - a - b + \sum_{\mathrm{ch}} \alpha_{\mathrm{ch}}\,\Delta_{w_{\mathrm{ch}}, k_{\mathrm{ch}}}(a,b)\Bigr) \le f(a) + f(b).$$

Writing $f(a) = a^6 p(a)$, this is equivalent to $1 - a - b + r K(x,y) \le p(a)(a/b)^3 + p(b)(b/a)^3$. Dividing by $\lambda^6 r^7$ and using $s(x)^3 = \lambda^3 \rho(x)$ yields, for $x \ne y$,

$$\rho(x)\rho(y)\Bigl[\frac{1}{r} + K(x,y) - s(x) - s(y)\Bigr]_+ \le \frac{1}{\lambda^6}\left(\frac{f(s(x)r)}{r^7} + \frac{f(s(y)r)}{r^7}\right).$$

Integrating the first term in $y$ via the translation and dilation $z = s(x)(y - x)$ (Jacobian $s(x)^{-3}$) gives

$$\int_{\mathbb{R}^3} \frac{f(s(x)|y-x|)}{|y-x|^7}\,\mathrm{d}y = s(x)^4 \int_{\mathbb{R}^3} \frac{f(\|z\|)}{\|z\|^7}\,\mathrm{d}z = \lambda^4 J\,\rho(x)^{4/3},$$

and symmetrically for the second term. Substituting into the compensated dual master bound gives ([`PerdewSunFx.exchange_bound_of_dimensionless_kernel`](Core/ExchangeEnvelope.lean) and [`PerdewSunFx.scaleLocalized_exchange_bound_of_profiles`](Core/ScaleLocalizedBochner.lean)):

$$-E_X[\Phi] \le \left(\lambda + \frac{J}{\lambda^2}\right) \int_{\mathbb{R}^3} \rho(x)^{4/3}\,\mathrm{d}x.$$

For a radial profile $f(r) = r^6 p(r)$ supported on $[0, A]$, spherical integration in $\mathbb{R}^3$ gives $J = 4\pi M$ where $M = \int_0^A r\,p(r)\,\mathrm{d}r$ ([`PerdewSunFx.radial_integral_piecewise_affine`](Core/ScaleLocalizedBochner.lean)). Minimizing $\lambda + 4\pi M/\lambda^2$ at $\lambda = (8\pi M)^{1/3}$ gives the cube bound

$$C^3 \le 27\pi M.$$

#### Step A.4: Signed Step-Window Expansion, Four-Min Identity, and 167-Sector Decoupling

In the flagship `Sub120/` certificate, all five channels use frequency $k = 1$ and signed step profiles supported in $[1/100, 1]$ ([`Sub120/Sub120Profiles.lean`](Sub120/Sub120Profiles.lean), [`Sub120/Sub120Inputs.lean`](Sub120/Sub120Inputs.lean)):

$$w_{\mathrm{ch}}(u) = \sum_{i} v_{\mathrm{ch},i}\,\mathbf{1}_{[1/h_{\mathrm{ch},i},\; 1/l_{\mathrm{ch},i}]}(u), \qquad l_{\mathrm{ch},i}, h_{\mathrm{ch},i} \in \mathbb{N},\;\; 3 \le l_{\mathrm{ch},i} \le h_{\mathrm{ch},i} \le 100.$$

The five channels carry $26, 23, 23, 25, 26$ signed bands respectively, with exact integer amplitudes `amp` divided by $D = 2^{33} = 8589934592$ (`Sub120.D`). Expanding the product $w_{\mathrm{ch}}(a/u)w_{\mathrm{ch}}(b/u)$ over pairs of bands $(i,j)$ reduces the integral over $u \in (0,\infty)$ to a finite double sum of sine-integral band overlaps ([`PerdewSunFx.band_overlap_integral`](Core/StepWindows.lean), [`PerdewSunFx.stepProfile_integral`](Core/StepWindows.lean), [`PerdewSunFx.channelKernel_step_dimensionless`](Core/ScaleLocalizedBochner.lean), [`PerdewSunFx.Sub120.profile_sum`](Sub120/Sub120Profiles.lean)):

$$\sum_{\mathrm{ch}=1}^5 \alpha_{\mathrm{ch}}\,\Delta_{w_{\mathrm{ch}}, 1}(a,b) = \frac{1}{D}\sum_{(l,h,m,n,W) \in \mathrm{pairs}} W\,\mathrm{bandOverlap}\bigl(1, \max(la, mb), \min(ha, nb)\bigr),$$

where $\mathrm{bandOverlap}(1, L, U) = \operatorname{Si}(U) - \operatorname{Si}(L)$ for $L < U$ and $0$ otherwise, with $\operatorname{Si}(x) = \int_0^x \operatorname{sinc}(u)\,\mathrm{d}u$ (`Certificate.si`).

The crucial algebraic decoupling occurs in [`Sub120/Sub120Sectors.lean`](Sub120/Sub120Sectors.lean): for every $l \le h$ and $m \le n$, case analysis on the order of $l, h, m, n$ proves the **four-min inclusion-exclusion identity** (`four_min`, [`PerdewSunFx.Sub120.ends_eq`](Sub120/Sub120Sectors.lean)):

$$\mathrm{bandOverlap}\bigl(1, \max(la, mb), \min(ha, nb)\bigr) = \operatorname{Si}(\min(ha, nb)) - \operatorname{Si}(\min(la, nb)) - \operatorname{Si}(\min(ha, mb)) + \operatorname{Si}(\min(la, mb)).$$

Collecting identical index pairs $(i,j)$ across all five channels via a certified binary partition tree (`buckets`, [`PerdewSunFx.Sub120.Buckets.sound`](Sub120/Sub120Collect.lean), `bucketSums`, `bucketEntries` in [`Sub120/Sub120Model.lean`](Sub120/Sub120Model.lean)) collapses the raw double sum into a canonical list `ends` of weighted terms $W_{ij}\operatorname{Si}(\min(ia, jb))$.

Now partition the ratio $r = b/a \in (0, 1]$ into **167 rational sectors** $s_l / s_m \le b/a \le s_u / s_v$ (`sector0` through `sector166` in [`Sub120/Sub120Inputs.lean`](Sub120/Sub120Inputs.lean)) such that no critical ratio $i/j$ appearing in `ends` crosses the interior of any sector (`Sector.crossOK`). Inside any single sector, every $\min(ia, jb)$ resolves uniformly either to $ia$ (when $i s_m \le j s_l$) or to $jb$ (when $j s_u \le i s_v$). Consequently, the two-dimensional correction decouples **exact-algebraically** into a sum of two one-dimensional sine-integral waves ([`PerdewSunFx.Sub120.Sector.eval`](Sub120/Sub120Sectors.lean)):

$$\sum_{\mathrm{ch}=1}^5 \alpha_{\mathrm{ch}}\,\Delta_{w_{\mathrm{ch}}, 1}(a,b) = \frac{\mathrm{wave}(s.\mathrm{left}, a) + \mathrm{wave}(s.\mathrm{right}, b)}{D}, \qquad \mathrm{wave}(T, x) := \sum_{(k, c) \in T} c\,\operatorname{Si}(kx).$$

#### Step A.5: Certified Sine-Integral Enclosures, Curvature Chords, and Kronecker-Packed Taylor Verification

To evaluate $\mathrm{wave}(T, x)$ on a dyadic grid with spacing $G^{-1} = 2^{-17}$ ($G = 131072$, coordinates $\mathrm{coord}(i) = i / 2^{17}$ covering $[0, 2]$ for $i \in [0, 262144]$), the suite combines three exact ingredients:

1. **Alternating Taylor Brackets for $\operatorname{Si}(x)$** ([`PerdewSunFx.sinc_integral_taylor_bounds`](Core/SincTaylor.lean)): Iterating $\cos x = 1 - \int_0^x \int_0^u \cos t\,\mathrm{d}t\,\mathrm{d}u$ proves that the even and odd partial sums of $\cos$ bracket $\cos x$ on $[0,\infty)$. Averaging $\operatorname{sinc}(ku) = \int_0^1 \cos(kut)\,\mathrm{d}t$ and integrating in $u \in [0, x]$ gives, for every $n \in \mathbb{N}$ and $k, x \ge 0$,
   $$P_{2n+1}(k, x) \le \int_0^x \operatorname{sinc}(ku)\,\mathrm{d}u \le P_{2n}(k, x), \qquad P_m(k, x) = \sum_{j=0}^m \frac{(-1)^j k^{2j}}{(2j)!\,(2j+1)^2}\,x^{2j+1}.$$
2. **Kronecker-Packed Integer Polynomial Evaluation** ([`Core/SineSoundness.lean`](Core/SineSoundness.lean), [`Sub120/Sub120Taylor.lean`](Sub120/Sub120Taylor.lean), [`Sub120/Sub120Packing.lean`](Sub120/Sub120Packing.lean)): For grid points $x = k / 2^{17}$ with $k$ up to $25165824$ ($x \le 192$, needed because $a < 2$ and $h \le 100$), direct Horner evaluation inside the Lean kernel at thousands of sample keys would be too slow. Splitting the alternating polynomial $P_{2n}$ into non-negative even-index and odd-index polynomials in $s = k^2$,
   $$\mathrm{horner}(s, c) = \mathrm{natHorner}(s^2, c_{\mathrm{even}}) - s\,\mathrm{natHorner}(s^2, c_{\mathrm{odd}}),$$
   and choosing a power-of-two packing base $B$ with $\mathrm{natHorner}(k_{\max}^4, c_{\mathrm{even/odd}}) < B - k_{\max}^4$, elementary modular arithmetic (`horner_mod`) yields
   $$\mathrm{natHorner}(B, c_{\mathrm{even}}) \bmod (B - k^4) = \mathrm{natHorner}(k^4, c_{\mathrm{even}}).$$
   Thus each $\operatorname{Si}(k/2^{17})$ enclosure $[v_1 / 10^9, v_2 / 10^9]$ (`U = 1000000000`) is certified in $O(1)$ big-integer remainders across four degree tiers ([`PerdewSunFx.Sub120.siCheck_sound`](Sub120/Sub120Samples.lean)):
   - $k \le 3145728$ ($x \le 24$): degree $44/45$ (`Certificate.fastOK`, [`Core/SineSoundness.lean`](Core/SineSoundness.lean))
   - $3145728 < k \le 7864320$ ($24 < x \le 60$): degree $94$ (`poly94` / `pack94`, [`Sub120/Sub120Poly94.lean`](Sub120/Sub120Poly94.lean))
   - $7864320 < k \le 16252928$ ($60 < x \le 124$): degree $190$ (`poly190` / `pack190`, [`Sub120/Sub120Poly190.lean`](Sub120/Sub120Poly190.lean))
   - $16252928 < k \le 25165824$ ($124 < x \le 192$): degree $300$ (`poly300` / `pack300`, [`Sub120/Sub120Poly300.lean`](Sub120/Sub120Poly300.lean))
   All sample intervals are stored in a balanced binary search tree `samples` verified across 18 chunks (`Sub120SampleChunk0..17.lean`) and joined in [`Sub120/Sub120SampleProof.lean`](Sub120/Sub120SampleProof.lean) to yield [`PerdewSunFx.Sub120.sampleBounds`](Sub120/Sub120Envelope.lean).
3. **Adaptive Curvature Chord Bound** ([`Core/ScaleLocalizedBochner.lean`](Core/ScaleLocalizedBochner.lean), [`Sub120/Sub120Curvature.lean`](Sub120/Sub120Curvature.lean), [`Sub120/Sub120Axis.lean`](Sub120/Sub120Axis.lean)): The second derivative of $z \mapsto \operatorname{Si}(kz)$ obeys the hybrid bound ([`PerdewSunFx.sincPrim_rescaled_curvature`](Core/ScaleLocalizedBochner.lean))
   $$\left|\frac{\mathrm{d}^2}{\mathrm{d}z^2}\operatorname{Si}(kz)\right| \le \min\!\left(\frac{k^2}{2},\; \frac{k}{z} + \frac{1}{z^2}\right) \qquad (k, z > 0).$$
   By quadratic convexity (`chord_of_curvature`), linear interpolation of $\operatorname{Si}(k\cdot)$ on a grid cell $[\mathrm{coord}(i), \mathrm{coord}(i+h)]$ incurs error at most $\frac{1}{8}\sup |f''|\,(\Delta x)^2$, giving ([`PerdewSunFx.Sub120.si_grid_chord`](Sub120/Sub120Curvature.lean))
   $$\Bigl|\operatorname{Si}\bigl(k\,\mathrm{mix}(t, a_0, a_1)\bigr) - \mathrm{mix}\bigl(t, \operatorname{Si}(ka_0), \operatorname{Si}(ka_1)\bigr)\Bigr| \le \frac{\mathrm{curvatureNum}(i, k)}{\mathrm{curvatureDen}(i)}\cdot \frac{(a_1 - a_0)^2}{16},$$
   where $\mathrm{curvatureNum}(i,k) / \mathrm{curvatureDen}(i) = k^2$ if $i = 0$ and $\min\bigl(k^2,\, 2(kiG + G^2)/i^2\bigr)$ if $i > 0$. Summing over the terms of `wave` (`wave_chord`) and absorbing the chord error into integer endpoint upper bounds `Row.l, Row.r`, every verified `Axis` node satisfies two affine bounds ([`PerdewSunFx.Sub120.Row.sound`](Sub120/Sub120Axis.lean)):
   $$U\left(\frac{\mathrm{wave}(T, x)}{D} - x\right) \le \mathrm{mix}\bigl(\mathrm{frac}(i,h,x), w.l, w.r\bigr), \qquad x^6\,\frac{\mathrm{mix}(\mathrm{frac}(i,h,x), w.p, w.q)}{U} \le \mathrm{radial}(\mathrm{sub120Knots}, x),$$
   where the second inequality minorizes the 721-knot piecewise-affine radial envelope `sub120Knots` ([`PerdewSunFx.Sub120.Knots.minor_sound`](Sub120/Sub120Radial.lean)).

#### Step A.6: Dyadic Sector Cover, Ray-Method Corner Certificates, and Asymptotic Tail

On each dyadic cell $(a, b) \in [\mathrm{coord}(i), \mathrm{coord}(i+h)) \times [\mathrm{coord}(j), \mathrm{coord}(j+h))$ inside sector $s$, the ratio $r = b/a$ obeys both the sector bounds $s_l/s_m \le r \le s_u/s_v$ and the cell geometry bounds $j/(i+h) < r < (j+h)/i$. Using bilinear interpolation in $t = \mathrm{frac}(i,h,a) \in [0,1]$ and $u = \mathrm{frac}(j,h,b) \in [0,1]$, the majorant inequality $(ab)^3(1 - a - b + (\mathrm{wave}_L(a) + \mathrm{wave}_R(b))/D) \le \mathrm{radial}(a) + \mathrm{radial}(b)$ reduces to checking four corner inequalities (or one dominant-corner `single` inequality) of the form

$$T \le \frac{p}{r^3} + q r^3 \qquad (T \in \mathbb{Z},\; p, q \in \mathbb{N}).$$

In [`Core/RaySoundness.lean`](Core/RaySoundness.lean) (`Certificate.ray_bound`) and [`Sub120/Sub120Cover.lean`](Sub120/Sub120Cover.lean) (`RayMethod.sound`, `sector_ray`, `Tile.sound`), each leaf tile is discharged by one of **six integer `RayMethod` witnesses** (plus `skip` for cells outside the sector and `tail` for cells closed by the asymptotic tail):

1. `nonpos`: $T \le 0$.
2. `am`: $T^2 \le 4pq$ (AM–GM bound $p/r^3 + q r^3 \ge 2\sqrt{pq} \ge T$, independent of $r$).
3. `sectorHi` / `cellHi`: $r \le u/v$ on the decreasing branch of $r \mapsto p/r^3 + q r^3$ (certified by $q u^6 \le p v^6$ and $T u^3 v^3 \le p v^6 + q u^6$).
4. `sectorLo` / `cellLo`: $l/m \le r$ on the increasing branch of $r \mapsto p/r^3 + q r^3$ (certified by $p m^6 \le q l^6$ and $T l^3 m^3 \le p m^6 + q l^6$).

**Asymptotic Tail for $a \ge 2$ and Tail Cells:** Integration by parts on $\int_L^U \operatorname{sinc}(ku)\,\mathrm{d}u$ yields the uniform decay bound $|\int_L^U \operatorname{sinc}(ku)\,\mathrm{d}u| \le 2/(k^2 L)$ ([`PerdewSunFx.sincPrim_tail_bound`](Core/ScaleLocalizedBochner.lean)). For $k = 1$ and $L = \max(la, mb) \ge la$, multiplying by $a$ gives $a\,|\mathrm{overlap}(l,h,m,n,a,b)| \le 2/l$. Using the common multiple $635040$ of all active $l \in [3, 100]$, [`PerdewSunFx.Sub120.tail_sound`](Sub120/Sub120Tail.lean) and [`PerdewSunFx.Sub120.correction_tail`](Sub120/Sub120Model.lean) prove, for all $a > 0$ and all $b$,

$$a \cdot \mathrm{correction}(\mathrm{pairs}, a, b) \le \frac{10845164032298016}{635040 \cdot 2^{33}} = \frac{112970458669771}{56822417326080} =: \tau \approx 1.9881319 < 2.$$

Hence:
- For any interior `tail` cell with $a \ge i/G$, $b \ge j/G$, and $1 - (i+j)/G + \tau/(i/G) \le 0$, [`PerdewSunFx.Sub120.tail_cell`](Sub120/Sub120Tail.lean) proves $1 - a - b + C \le 0$.
- For all $a \ge 2$ and $0 < b \le a$, $\mathrm{correction} \le \tau / a < 1$, so $1 - a - b + \mathrm{correction} < 1 - 2 - 0 + 1 = 0 \le \mathrm{radial}(a) + \mathrm{radial}(b)$.

Dispatching all 167 sectors via a balanced binary decision tree on $b/a$ for $a < 2$ and the tail estimate for $a \ge 2$, [`PerdewSunFx.Sub120.envelope`](Sub120/Sub120Envelope.lean) establishes the global dimensionless majorant for **all** $0 < b \le a$.

#### Step A.7: Radial Moment Evaluation and Flagship Theorem Assembly

The piecewise-affine 721-knot envelope `sub120Knots` (720 radial bins on $[0, 2]$) has exact integer moment sum `sub120Knots.moment 0 657925 262144 0 = 1688423545942612` ([`Sub120/Sub120Model.lean`](Sub120/Sub120Model.lean)). By [`PerdewSunFx.Sub120.Knots.rad_moment`](Sub120/Sub120Radial.lean),

$$J = \int_{\mathbb{R}^3} \frac{\mathrm{radial}(\mathrm{sub120Knots}, \|z\|)}{\|z\|^7}\,\mathrm{d}z = 4\pi M, \qquad M = \frac{1688423545942612}{6 \cdot 131072^2 \cdot 10^6} = \frac{422105886485653}{25769803776000000} \approx 0.0163798642.$$

Evaluating $\lambda + 4\pi M/\lambda^2$ at the certified rational scale $\lambda = 743903701 / 10^9$ with $\pi < 3.141592654$ (`Real.pi_lt_d20`), [`PerdewSunFx.Sub120.exchange_of_envelope`](Sub120/Sub120Exchange.lean) proves

$$-E_X[\Phi] \le \frac{55792777517}{50000000000}\,I[\rho] = 1.11585555034\,I[\rho].$$

Finally, [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) derives all **7 registered flagship theorems** by elementary rational and cube arithmetic:

- [`PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159`](Sub120/Sub120MainBound.lean): rounds $55792777517/50000000000 \le 2789639/2500000 = 1.1158556$.
- [`PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857`](Sub120/Sub120MainBound.lean): applies `unpolarized_polarized_equiv` and verifies $(55792777517/50000000000)^3 \le 2\,(1107069/1250000)^3$.
- [`PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992`](Sub120/Sub120MainBound.lean): cubes both sides and uses `Real.pi_lt_d20` to verify $(55792777517/50000000000)^3 \le (2997917/2500000)^3 \cdot \frac{27}{64} \cdot \frac{6}{\pi}$.
- [`PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths`](Sub120/Sub120MainBound.lean) & [`PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120`](Sub120/Sub120MainBound.lean): $2997917/2500000 < 6/5$ (margin $2083/2500000 = 8.332 \times 10^{-4}$), yielding $-E_X[\Phi] \le \frac{6}{5}\,C_x^{\mathrm{LDA,pol}}\,I[\rho]$.
- [`PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound`](Sub120/Sub120MainBound.lean): $2789639/2500000 < 5698489/5000000 = 1.1396978$.
- [`PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier`](Sub120/Sub120MainBound.lean): cubes both sides and uses `Real.pi_gt_d2` to verify $(2789639/2500000)^3 < \frac{27}{8}\cdot\frac{\pi}{6}$.

---

### Part B: Exact Two-Electron Bloch-Sphere Reduction and Conditional Radial Transfer ($N=2$)

#### Step B.1: Exact Three-Dimensional Bloch-Sphere Exchange Identity

For $\varphi \in \mathrm{SlaterOrbitals}\ 2$ with orbitals $\varphi_0, \varphi_1$, set $\rho(x) = |\varphi_0(x)|^2 + |\varphi_1(x)|^2$ and define the three real spin-density components $s_\alpha(x) = \rho(x)n_\alpha(x)$ (`spinDensity`, `blochVector` in [`N2/RadialN2Bound.lean`](N2/RadialN2Bound.lean)):

$$s_1(x) = 2\,\mathrm{Re}\bigl(\varphi_0(x)\overline{\varphi_1(x)}\bigr), \qquad s_2(x) = 2\,\mathrm{Im}\bigl(\varphi_0(x)\overline{\varphi_1(x)}\bigr), \qquad s_3(x) = |\varphi_0(x)|^2 - |\varphi_1(x)|^2.$$

Direct polynomial identities (`components_sq`, `kernel_polynomial`) combined with orbital orthonormality yield:
1. **Unit Bloch sphere on $\{\rho > 0\}$** ([`PerdewSunFx.N2.blochVector_norm_sq`](N2/RadialN2Bound.lean)): $\sum_{\alpha=1}^3 n_\alpha(x)^2 = 1$ whenever $\rho(x) > 0$.
2. **Total charge and zero spin balance** ([`PerdewSunFx.N2.density_integral_two`](N2/RadialN2Bound.lean), [`PerdewSunFx.N2.blochVector_balance`](N2/RadialN2Bound.lean)): $\int_{\mathbb{R}^3}\rho = 2$ and $\int_{\mathbb{R}^3}\rho n_\alpha = 0$ for $\alpha = 1,2,3$.
3. **Pointwise Bloch kernel identity** ([`PerdewSunFx.N2.exchangeKernel_eq_bloch`](N2/RadialN2Bound.lean)):
   $$|\gamma(x,y)|^2 = \frac{1}{2}\rho(x)\rho(y)\bigl(1 + n(x) \cdot n(y)\bigr).$$
4. **Exact three-dimensional exchange splitting** ([`PerdewSunFx.N2.n2_negExchangeEnergy_bloch_split`](N2/RadialN2Bound.lean)): Under `FiniteCoulomb (density φ)`, defining the Coulomb self-energy $D(f) := \frac{1}{2}\iint f(x)f(y)|x-y|^{-1}\,\mathrm{d}x\,\mathrm{d}y$ (`coulombSelf`),
   $$-E_X[\Phi] = \frac{1}{2}\,D(\rho) + \frac{1}{2}\sum_{\alpha=1}^3 D(\rho n_\alpha).$$

#### Step B.2: Polar Transport, Newton Shell Theorem, and Radial Monopole Reduction

To pass rigorously from $\mathbb{R}^3$ to spherical shells $\mathbb{S}^2 \times (0,\infty)$, the `N2Bridge/` layer constructs:

- **Surface measure and polar transport** ([`N2Bridge/SphereMeasure.lean`](N2Bridge/SphereMeasure.lean), [`N2Bridge/RadialVolume.lean`](N2Bridge/RadialVolume.lean), [`N2Bridge/PolarTransport.lean`](N2Bridge/PolarTransport.lean)): Defines `sphereArea` ($\sigma(\mathbb{S}^2) = 4\pi$, `sphereArea_real_univ`), normalized `sphereProbability` $= (4\pi)^{-1}\sigma$, and physical `radialVolume` $\mathrm{d}\mu_{\mathrm{rad}}(r) = 4\pi r^2\mathbf{1}_{(0,\infty)}(r)\,\mathrm{d}r$. The map $(\omega, r) \mapsto r\omega$ is measure-preserving from `sphereProbability.prod radialVolume` to `volume` (`measurePreserving_sphereRadius`), and $x \mapsto \|x\|$ pushes `volume` forward to `radialVolume` (`measurePreserving_radius`).
- **Zonal projection law** ([`N2Bridge/SphereProjection.lean`](N2Bridge/SphereProjection.lean)): Differentiating ball integrals $\int_{B(0,R)} f(\langle x, w\rangle)\,\mathrm{d}x$ at $R = 1$ via `integral_ball_hasDerivAt_sphere` proves Archimedes' hat-box theorem (`sphereArea_map_inner`): the pushforward of `sphereArea` under $\eta \mapsto \langle\eta, w\rangle$ is $2\pi\,\mathrm{d}z|_{[-1,1]}$.
- **Newton and dipole shell theorems** ([`N2Bridge/NewtonShell.lean`](N2Bridge/NewtonShell.lean)): Integrating $(r^2 + s^2 - 2rsz)^{-1/2}$ and $z(r^2 + s^2 - 2rsz)^{-1/2}$ over $z \in [-1,1]$ (`shellAverage_monopole_dipole` in [`N2/ShellKernels.lean`](N2/ShellKernels.lean)) yields
  $$\int_{\mathbb{S}^2} \frac{\mathrm{d}\sigma(\eta)}{|r\omega - s\eta|} = \frac{4\pi}{\max(r,s)}, \qquad \int_{\mathbb{S}^2} \frac{\langle\eta, \omega\rangle\,\mathrm{d}\sigma(\eta)}{|r\omega - s\eta|} = \frac{4\pi s}{3r^2}\quad (0 < s < r)$$
  (`sphereArea_newton_shell`, `sphereArea_dipole_shell`).
- **Exact radial monopole reduction** ([`N2Bridge/RadialCoulomb.lean`](N2Bridge/RadialCoulomb.lean), [`N2Bridge/RadialSlaterN2.lean`](N2Bridge/RadialSlaterN2.lean)): Integrating out the angular variables gives `coulombSelf_radial_eq_newtonSelf`: $D(\rho_{\mathrm{rad}}(\|\cdot\|)) = N[\rho_{\mathrm{rad}}]$, where the radial Newton self-energy is $N[f] := \frac{1}{2}\iint \langle f(r), f(s)\rangle / \max(r,s)\,\mathrm{d}\mu_{\mathrm{rad}}(r)\,\mathrm{d}\mu_{\mathrm{rad}}(s)$ (`newtonSelf` in [`N2/Newton.lean`](N2/Newton.lean)). This yields the exact equivalence `oneElectronRadialCoulombBound_iff_newton` and the **exact radial exchange split identity** ([`PerdewSunFx.N2.n2_radial_exchange_monopole_split`](N2Bridge/RadialSlaterN2.lean)):
  $$-E_X[\Phi] = \frac{1}{2}\,N[\rho_{\mathrm{rad}}] + \frac{1}{2}\sum_{\alpha=1}^3 D(\rho n_\alpha).$$

#### Step B.3: Harmonic-Free Sharp Spherical Dipole Operator Bound

To control the three spin self-energies $D(\rho n_\alpha)$ without formalizing the full spherical-harmonic $L^2(\mathbb{S}^2)$ spectral decomposition, `N2Bridge/` proves the sharp $\ell \ge 1$ operator norm $\frac{t}{3}$ for the unit-shell Coulomb kernel $K_t(\omega, \eta) = (1 + t^2 - 2t\langle\omega,\eta\rangle)^{-1/2}$ ($0 < t < 1$) by a **four-step elementary argument**:

1. **Affine-interpolant residual bound** ([`PerdewSunFx.N2.shell_affine_residual_bound`](N2Bridge/AffineResidual.lean)): Interpolate $z \mapsto (1 + t^2 - 2tz)^{-1/2}$ linearly by $L(z) = a + bz$ at the two symmetric nodes $z = \pm \frac{1}{2}$. Setting $A = \sqrt{1 + t^2 - t}$ and $B = \sqrt{1 + t^2 + t}$, the difference $F(z) = (1 + t^2 - 2tz)^{-1/2} - (a + bz)$ factors with exact sign changes at $z = \pm \frac{1}{2}$ ($F \le 0$ on $[-\frac{1}{2}, \frac{1}{2}]$, $F \ge 0$ outside). Evaluating $\int_{-1}^1 |F(z)|\,\mathrm{d}z = \int_{-1}^1 F - 2\int_{-1/2}^{1/2} F$ in closed form yields
   $$\frac{1}{2}\int_{-1}^1 \left|\frac{1}{\sqrt{1 + t^2 - 2tz}} - (a + bz)\right|\,\mathrm{d}z = 1 - \frac{2}{A + B} \le \frac{t}{3},$$
   because $A + B \le 2 + t^2$ and $(1 - t/3)(2 + t^2) = 2 - \frac{t}{3}(2 - t)(1 - t) \le 2$.
2. **Orthogonal dipole projection** ([`N2Bridge/AngularMoments.lean`](N2Bridge/AngularMoments.lean), [`N2Bridge/DipoleProjection.lean`](N2Bridge/DipoleProjection.lean)): Using axial reflection symmetry (`sphere_zonal_linear_moment`), the linear functions $P_{\mathrm{dip}} f(\omega) = 3\langle \omega, \int f(\eta)\eta\,\mathrm{d}\mathbb{P}(\eta)\rangle$ are eigenfunctions of $K_t$ with exact eigenvalue $t/3$ (`kernel_linear`), orthogonal to constants (`sphereLinear_mean`) and to the residual $F = f - P_{\mathrm{dip}} f$ (`dipoleProjection_orthogonal`).
3. **Schur test on the $\ell \ge 2$ remainder** ([`N2Bridge/ShellForm.lean`](N2Bridge/ShellForm.lean), [`N2Bridge/DipoleOperator.lean`](N2Bridge/DipoleOperator.lean)): For mean-zero bounded $f, g$, decomposing $f = F + P_{\mathrm{dip}} f$ and $g = G + P_{\mathrm{dip}} g$, the affine kernel $A(\omega, \eta) = a + b\langle\omega,\eta\rangle$ annihilates $G$ (since $G$ is orthogonal to both constants and linear functions), so $\langle K_t F, G\rangle = \langle (K_t - A) F, G\rangle$. Applying the Schur estimate [`PerdewSunFx.N2.shellForm_schur_add`](N2Bridge/ShellForm.lean) with row $L^1$-norm $\le t/3$ from `shell_affine_residual_bound` and recombining with the exact eigenvalue $t/3$ on the $\ell = 1$ block gives `shellForm_mean_zero_dipole_add`, `shellForm_mean_zero_dipole`, and the **covariance dipole bound** ([`PerdewSunFx.N2.shellForm_covariance_dipole`](N2Bridge/DipoleOperator.lean)):
   $$\Bigl|\langle K_t f, g\rangle - \bar{f}\bar{g}\Bigr| \le \frac{t}{3}\,\|f - \bar{f}\|_{L^2(\mathbb{P})}\,\|g - \bar{g}\|_{L^2(\mathbb{P})}.$$
   Truncation and dominated convergence extend this sharp bound to $L^2(\mathbb{S}^2)$ including coincident radii $t = 1$ ([`PerdewSunFx.N2.unitShellKernel_L2_bound`](N2Bridge/ShellL2.lean), [`PerdewSunFx.N2.sphereArea_coulomb_L2_dipole`](N2Bridge/ShellL2.lean)).
4. **Vector shell spin bound** ([`N2Bridge/VectorShell.lean`](N2Bridge/VectorShell.lean), [`N2Bridge/SlaterShellData.lean`](N2Bridge/SlaterShellData.lean), [`N2Bridge/SlaterShellEnergy.lean`](N2Bridge/SlaterShellEnergy.lean)): Applying `shellForm_covariance_dipole` to each component $n_\alpha(r\omega)$, summing over $\alpha \in \{1,2,3\}$ with Cauchy–Schwarz and the variance inequality $\sum_{\alpha=1}^3 \mathrm{Var}_{\mathbb{S}^2}(n_\alpha(r\cdot)) \le 1 - \|\bar{n}(r)\|^2$ (`variance_sum_le`, where $\bar{n}(r) = \mathrm{shellMeanBloch}(\varphi, r)$ and $a(r) = \|\bar{n}(r)\| \in [0,1]$), yields [`PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole`](N2Bridge/VectorShell.lean) and, upon integrating over pairs of radii (`integral_shellPairPoint` in [`N2Bridge/PairCoordinates.lean`](N2Bridge/PairCoordinates.lean)), the **spin radial upper bound** ([`PerdewSunFx.N2.spin_radial_bound`](N2Bridge/SlaterShellEnergy.lean)):
   $$\frac{1}{2}\sum_{\alpha=1}^3 D(\rho n_\alpha) \le \frac{1}{2}\,N[\rho_{\mathrm{rad}}\bar{n}] + \iint_{\mathbb{R}_+^2} \frac{1}{12}\,\rho_{\mathrm{rad}}(r)\sqrt{1-a(r)^2}\,\rho_{\mathrm{rad}}(s)\sqrt{1-a(s)^2}\,\frac{\min(r,s)}{\max(r,s)^2}\,\mathrm{d}\mu_{\mathrm{rad}}(r)\,\mathrm{d}\mu_{\mathrm{rad}}(s).$$
   Notice the prefactor $\frac{1}{12} = \frac{1}{2}\cdot\frac{1}{2}\cdot\frac{1}{3}$ (one $\frac{1}{2}$ from the exchange formula, one $\frac{1}{2}$ from $D$, and $\frac{1}{3}$ from the dipole eigenvalue).

#### Step B.4: Monopole Transfer via Half-Mass Median Splitting and Strict Convex Slack

Let $v(r) = \rho_{\mathrm{rad}}(r)\bar{n}(r) \in \mathbb{R}^3$. By [`PerdewSunFx.N2.radial_spin_balance`](N2Bridge/SlaterShellData.lean), $\int v\,\mathrm{d}\mu_{\mathrm{rad}} = 0$ and $\|v(r)\| \le w(r) := \rho_{\mathrm{rad}}(r)a(r)$.

1. **Newton layer-cake identity** ([`PerdewSunFx.N2.newtonSelf_enclosedCharge`](N2/Newton.lean)): Writing $\max(r,s)^{-1} = \int_{\max(r,s)}^\infty t^{-2}\,\mathrm{d}t$ and applying Fubini yields
   $$N[v] = \frac{1}{2}\int_0^\infty \frac{\|Q_v(t)\|^2}{t^2}\,\mathrm{d}t, \qquad Q_v(t) := \int_{(-\infty, t]} v\,\mathrm{d}\mu_{\mathrm{rad}}.$$
2. **Half-mass median splitting** ([`PerdewSunFx.N2.monopole_le_median_split`](N2/Median.lean), [`PerdewSunFx.N2.newtonSelf_le_median_split`](N2/Newton.lean)): Choose the median radius $R \ge 0$ where $\int_{(-\infty, R]} w\,\mathrm{d}\mu_{\mathrm{rad}} = \frac{1}{2}\int w\,\mathrm{d}\mu_{\mathrm{rad}}$, and define the sign-switched scalar charge $m_R = w\,\mathbf{1}_{(-\infty, R]} - w\,\mathbf{1}_{(R, \infty)}$. Then $\int m_R\,\mathrm{d}\mu_{\mathrm{rad}} = 0$, and for every $t$, $\|Q_v(t)\| \le Q_{m_R}(t)$ (using the inner integral for $t \le R$ and the outer integral with $\int v = 0$ for $t > R$). Hence $N[v] \le N[m_R]$.
3. **Decomposition into two unit-mass radial densities** ([`PerdewSunFx.N2.monopole_one_electron_transfer`](N2/MonopoleTransfer.lean)): Write $m_R(r) = \rho_{\mathrm{rad}}(r) s(r)$ with $|s(r)| = a(r) \le 1$, and define the two non-negative radial densities
   $$q_+(r) = \rho_{\mathrm{rad}}(r)\,\frac{1 + s(r)}{2}, \qquad q_-(r) = \rho_{\mathrm{rad}}(r)\,\frac{1 - s(r)}{2}.$$
   Since $\int \rho_{\mathrm{rad}} = 2$ and $\int \rho_{\mathrm{rad}} s = 0$, both $q_+$ and $q_-$ have **exact unit charge** ($\int q_\pm\,\mathrm{d}\mu_{\mathrm{rad}} = 1$), and algebraically
   $$N[q_+] + N[q_-] = \frac{N[\rho_{\mathrm{rad}}] + N[\rho_{\mathrm{rad}} s]}{2} \ge \frac{N[\rho_{\mathrm{rad}}] + N[v]}{2}.$$
4. **Strict $4/3$-convex slack** ([`PerdewSunFx.N2.splitProfile_strictConvexOn`](N2/SlackCurvature.lean), [`PerdewSunFx.N2.rpow_four_thirds_chord_bound`](N2/ConvexSlack.lean), [`PerdewSunFx.N2.mass_split_slack`](N2/Median.lean)): The function $\psi(x) = ((1+\sqrt{x})/2)^{4/3} + ((1-\sqrt{x})/2)^{4/3}$ has $\psi'(x) = \frac{1}{3(p^2 + pq + q^2)}$ (where $p = ((1+\sqrt{x})/2)^{1/3}$, $q = ((1-\sqrt{x})/2)^{1/3}$) and $\psi''(x) > 0$ on $(0,1)$, so $\psi$ lies below its secant on $[0,1]$:
   $$\left(\frac{1 + s}{2}\right)^{4/3} + \left(\frac{1 - s}{2}\right)^{4/3} \le 1 - \bigl(1 - 2^{-1/3}\bigr)(1 - s^2) \qquad (s \in [-1,1]).$$
   Applying `OneElectronNewtonBound radialVolume C` to both unit-charge densities $q_+$ and $q_-$ and summing produces the monopole transfer bound with explicit convex slack ([`PerdewSunFx.N2.monopole_one_electron_transfer`](N2/MonopoleTransfer.lean)):
   $$\frac{N[\rho_{\mathrm{rad}}] + N[v]}{2} \le C\int \rho_{\mathrm{rad}}^{4/3}\,\mathrm{d}\mu_{\mathrm{rad}} - C\bigl(1 - 2^{-1/3}\bigr)\,J_{\mathrm{nonrad}}.$$

#### Step B.5: Log-Radius Robin–Sobolev Dipole Bound and Final Margin Assembly

It remains to dominate the dipole integral in Step B.3 by a multiple of $J_{\mathrm{nonrad}}$ strictly smaller than $C(1 - 2^{-1/3})$. Changing variables to log-radius $r = e^t$, $s = e^u$ ($\mathrm{d}\mu_{\mathrm{rad}} = 4\pi e^{3t}\,\mathrm{d}t$) transforms the dipole kernel into a translation-invariant exponential kernel ([`PerdewSunFx.N2.dipoleKernel_log_radius`](N2/LogKernel.lean)):

$$\frac{\min(e^t, e^u)}{\max(e^t, e^u)^2} = e^{-(t+u)/2}\,e^{-\frac{3}{2}|t-u|}.$$

Introducing the log-radius shell mass $m(t) = 4\pi e^{3t}\rho_{\mathrm{rad}}(e^t)$ ($\int m = 2$) and deficit density $j(t) = 4\pi e^{3t}\rho_{\mathrm{rad}}(e^t)^{4/3}(1 - a(e^t)^2)$ ($\int j = J_{\mathrm{nonrad}}$), the dipole forcing factors identically as ([`PerdewSunFx.N2.logForcing_shell_density`](N2/LogMoments.lean)):

$$g(t) := m(t)^{1/3}\,j(t)^{1/2} = (4\pi)^{5/6}\,e^{\frac{5}{2}t}\,\rho_{\mathrm{rad}}(e^t)\sqrt{1 - a(e^t)^2},$$

so the entire dipole double integral equals $\frac{(4\pi)^{1/3}}{12}\iint_{\mathbb{R}^2} g(t)g(u)\,e^{-\frac{3}{2}|t-u|}\,\mathrm{d}t\,\mathrm{d}u$ ([`N2Bridge/LogRadius.lean`](N2Bridge/LogRadius.lean)).

**Why ordinary Young's inequality fails, and how the 1D Robin–Sobolev bound succeeds:**
By Hölder's inequality with $\frac{1}{3} + \frac{1}{2} = \frac{5}{6}$, $\|g\|_{6/5} \le \|m\|_1^{1/3}\,\|j\|_1^{1/2} = 2^{1/3} J_{\mathrm{nonrad}}^{1/2}$. Ordinary Young's convolution inequality gives $\|e^{-\frac{3}{2}|\cdot|}\|_{3/2} = (4/9)^{1/3}$, which yields `angularCoefficient (4/9) > 0.234` ([`PerdewSunFx.N2.ordinary_young_angular_coefficient`](N2/AngularConstants.lean)) — **too large** to beat $C_1(1 - 2^{-1/3}) \approx 0.22524$!

To beat $0.22524$ without formalizing sharp Brascamp–Lieb/Young constants, [`N2/DipoleEstimate.lean`](N2/DipoleEstimate.lean) and [`N2/LogKernel.lean`](N2/LogKernel.lean) exploit the exact differential equation satisfied by $u(x) = \int_L^R e^{-\frac{3}{2}|x-y|} g(y)\,\mathrm{d}y$ on any compact interval $[L, R]$:

1. **Exact Robin energy identity** ([`N2/LogKernel.lean`](N2/LogKernel.lean)): $u$ satisfies $u'' - \frac{9}{4}u = -3g$ with Robin boundary conditions $u'(L) = \frac{3}{2}u(L)$ and $u'(R) = -\frac{3}{2}u(R)$. Integrating $(u u')' = (u'^2 + \frac{9}{4}u^2) - 3gu$ yields
   $$E[u] := \int_L^R \left(u'^2 + \frac{9}{4}u^2\right)\mathrm{d}x + \frac{3}{2}\bigl(u(L)^2 + u(R)^2\bigr) = 3\int_L^R g(x)u(x)\,\mathrm{d}x =: 3H.$$
2. **Elementary 1D Robin–Sobolev inequality** ([`PerdewSunFx.N2.dipole_robin_sobolev`](N2/DipoleEstimate.lean)): Normalizing $U = u / M$ where $M = \max_{[L,R]} u = u(m)$, the polynomial minorant $w(t) = t(1 - t^4)(1 + \frac{1}{2}t^4)$ satisfies $w(t)^2 \le t^2 - t^6$ on $[0,1]$ and has antiderivative $P(t) = \frac{1}{2}t^2 - \frac{1}{12}t^6 - \frac{1}{20}t^{10}$ with $P(1) = \frac{11}{30}$ and $P(t) \le \frac{1}{2}t^2$. Completing the square $U'^2 + \frac{9}{4}(U^2 - U^6) \ge \pm 3 w(U) U'$ on $[L,m]$ and $[m,R]$ gives $\frac{9}{4}\int_L^R U^6 + \frac{11}{5} \le E[U]$. Cubing via $(A+B)^3 \ge \frac{27}{4}AB^2$ eliminates $M$ and yields
   $$\frac{29403}{400}\int_L^R u(x)^6\,\mathrm{d}x \le E[u]^3 = 27 H^3.$$
3. **Sharp rational $L^{6/5}$ kernel constant** ([`PerdewSunFx.N2.dipole_log_interval_bound`](N2/LogKernel.lean), [`PerdewSunFx.N2.dipole_log_Lp_bound`](N2/LogKernelLp.lean)): By Hölder's inequality $H \le \|g\|_{6/5}\,\|u\|_6$, so $H^6 \le \|g\|_{6/5}^6 \int u^6 \le \frac{400 \cdot 27}{29403} H^3 \|g\|_{6/5}^6$, cancelling $H^3$ to give
   $$H^3 \le \frac{400}{1089}\,\|g\|_{6/5}^6, \qquad \text{i.e.} \quad \iint_{\mathbb{R}^2} |g(t)g(u)|\,e^{-\frac{3}{2}|t-u|}\,\mathrm{d}t\,\mathrm{d}u \le \left(\frac{400}{1089}\right)^{1/3}\|g\|_{6/5}^2.$$
4. **Final angular margin and transfer theorem** ([`PerdewSunFx.N2.dipole_log_mass_deficit_bound`](N2/LogMoments.lean), [`PerdewSunFx.N2.mass_two_dipole_bound`](N2/LogMoments.lean), [`PerdewSunFx.N2.radial_dipole_mass_two`](N2Bridge/LogRadius.lean), [`PerdewSunFx.N2.dipole_angular_margin`](N2/AngularConstants.lean)): Substituting $\|g\|_{6/5}^2 \le 2^{2/3} J_{\mathrm{nonrad}}$ bounds the dipole energy by $\mathrm{angularCoefficient}(400/1089)\,J_{\mathrm{nonrad}}$, where
   $$\mathrm{angularCoefficient}\!\left(\frac{400}{1089}\right) = \frac{1}{12}\left(4\pi\cdot\frac{400}{1089}\right)^{1/3} 2^{2/3} = \left(\frac{400\pi}{108 \cdot 1089}\right)^{1/3} < \frac{221}{1000}.$$
   Since $2^{-1/3} < 794/1000$, for every $C \ge \frac{27}{25} = 1.08$,
   $$C\bigl(1 - 2^{-1/3}\bigr) - \mathrm{angularCoefficient}\!\left(\frac{400}{1089}\right) > \frac{27}{25}\cdot\frac{206}{1000} - \frac{221}{1000} > \frac{1}{1000}.$$
   Combining `n2_radial_exchange_monopole_split`, `spin_radial_bound`, `monopole_one_electron_transfer`, `radial_dipole_mass_two`, and `dipole_angular_margin` completes the proof of [`PerdewSunFx.N2.radialSlaterN2_deficit`](N2Bridge/RadialSlaterN2.lean) and [`PerdewSunFx.N2.radialSlaterN2_bound`](N2Bridge/RadialSlaterN2.lean):
   $$-E_X[\Phi] \le C\int_{\mathbb{R}^3}\rho(x)^{4/3}\,\mathrm{d}x - \frac{1}{1000}\,J_{\mathrm{nonrad}} \le C\int_{\mathbb{R}^3}\rho(x)^{4/3}\,\mathrm{d}x.$$

**Uniform-Ball Hedgehog Benchmark:** As a companion diagnostic in `N2/`, [`PerdewSunFx.N2.uniformBall_hedgehog_exchange`](N2/ShellKernels.lean) verifies that on the unit ball of mass $2$ with monopole energy $12/5$ and hedgehog dipole energy $3/5$, the exact exchange energy is $-E_X = (12/5 + 3/5)/2 = 3/2$, whereas [`PerdewSunFx.N2.uniformBall_radial_partition_bound`](N2/BallRadialPartition.lean) proves that any balanced radial binary partition attains at most $7/5 < 3/2$ — demonstrating why the dipole term cannot be absorbed into a purely radial binary partition.

---

## 5. Verified Theorem Index

All **61 kernel-verified declarations** registered under `Conjecture-PerdewSun-ExactExchangeBound` in [`formalization.yaml`](../../formalization.yaml) are listed below, verified 1-to-1 against the repository registry (`status: proved`, `axioms: standard_only`).

### 5.1 Part A: Universal Slater Exchange Bound (`Sub120.Sub120MainBound` — 7 declarations)

| # | Lean FQN | Source File | Statement Summary |
|---:|---|---|---|
| 1 | `PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159` | [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) | $-E_X[\Phi] \le \frac{2789639}{2500000}\int \rho^{4/3}$ for all `SlaterOrbitals N` |
| 2 | `PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857` | [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) | $2(-E_X[\Phi]) \le \frac{1107069}{1250000}\int (2\rho)^{4/3}$ for closed-shell determinants |
| 3 | `PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992` | [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) | $-E_X[\Phi] \le \frac{2997917}{2500000}\,C_x^{\mathrm{LDA,pol}}\int \rho^{4/3}$ |
| 4 | `PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths` | [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) | Strict rational inequality $\frac{2997917}{2500000} < \frac{6}{5}$ |
| 5 | `PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120` | [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) | $-E_X[\Phi] \le \frac{6}{5}\,C_x^{\mathrm{LDA,pol}}\int \rho^{4/3}$ ($F_x < 1.20$) |
| 6 | `PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound` | [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) | Strict improvement $\frac{2789639}{2500000} < \frac{5698489}{5000000}$ |
| 7 | `PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier` | [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) | Strict barrier crossing $\frac{2789639}{2500000} < \frac{3}{2}(\pi/6)^{1/3}$ |

### 5.2 Part B: Exact Two-Electron Radial Transfer (`N2Bridge.*` — 18 modules, 54 declarations)

| # | Module | Lean FQN | Source File | Statement Summary |
|---:|---|---|---|---|
| 8 | `N2Bridge.SphereMeasure` | `PerdewSunFx.N2.sphereArea_real_univ` | [`N2Bridge/SphereMeasure.lean`](N2Bridge/SphereMeasure.lean) | $\sigma(\mathbb{S}^2) = 4\pi$ |
| 9 | `N2Bridge.SphereMeasure` | `PerdewSunFx.N2.polar_preserves` | [`N2Bridge/SphereMeasure.lean`](N2Bridge/SphereMeasure.lean) | Polar map $(\omega, r) \mapsto r\omega$ preserves `sphereArea × volumeIoiPow 2` to `volume` |
| 10 | `N2Bridge.SphereMeasure` | `PerdewSunFx.N2.integral_spherical_coordinates` | [`N2Bridge/SphereMeasure.lean`](N2Bridge/SphereMeasure.lean) | $\int_{\mathbb{R}^3} f = \int_0^\infty r^2 \int_{\mathbb{S}^2} f(r\omega)\,\mathrm{d}\sigma(\omega)\,\mathrm{d}r$ |
| 11 | `N2Bridge.SphereMeasure` | `PerdewSunFx.N2.integral_ball_hasDerivAt_sphere` | [`N2Bridge/SphereMeasure.lean`](N2Bridge/SphereMeasure.lean) | $\frac{\mathrm{d}}{\mathrm{d}R}\int_{B(0,R)} f = R^2\int_{\mathbb{S}^2} f(R\omega)\,\mathrm{d}\sigma(\omega)$ |
| 12 | `N2Bridge.PolarTransport` | `PerdewSunFx.N2.measurePreserving_sphereRadius` | [`N2Bridge/PolarTransport.lean`](N2Bridge/PolarTransport.lean) | $(\omega, r) \mapsto r\omega$ preserves `sphereProbability × radialVolume` to `volume` |
| 13 | `N2Bridge.PolarTransport` | `PerdewSunFx.N2.measurePreserving_radius` | [`N2Bridge/PolarTransport.lean`](N2Bridge/PolarTransport.lean) | $x \mapsto \lVert x \rVert$ pushes `volume` forward to `radialVolume` |
| 14 | `N2Bridge.RadialVolume` | `PerdewSunFx.N2.radialVolume_ae_pos` | [`N2Bridge/RadialVolume.lean`](N2Bridge/RadialVolume.lean) | $r > 0$ almost everywhere under `radialVolume` |
| 15 | `N2Bridge.RadialVolume` | `PerdewSunFx.N2.integral_radialVolume` | [`N2Bridge/RadialVolume.lean`](N2Bridge/RadialVolume.lean) | $\int f\,\mathrm{d}\mu_{\mathrm{rad}} = 4\pi\int_0^\infty r^2 f(r)\,\mathrm{d}r$ |
| 16 | `N2Bridge.RadialVolume` | `PerdewSunFx.N2.integral_norm_eq_radialVolume` | [`N2Bridge/RadialVolume.lean`](N2Bridge/RadialVolume.lean) | $\int_{\mathbb{R}^3} f(\lVert x \rVert)\,\mathrm{d}x = \int f\,\mathrm{d}\mu_{\mathrm{rad}}$ |
| 17 | `N2Bridge.RadialVolume` | `PerdewSunFx.N2.integrable_norm_iff_radialVolume` | [`N2Bridge/RadialVolume.lean`](N2Bridge/RadialVolume.lean) | $x \mapsto f(\lVert x \rVert) \in L^1(\mathbb{R}^3) \iff f \in L^1(\mu_{\mathrm{rad}})$ |
| 18 | `N2Bridge.RadialVolume` | `PerdewSunFx.N2.integral_sphereProbability` | [`N2Bridge/RadialVolume.lean`](N2Bridge/RadialVolume.lean) | $\int f\,\mathrm{d}\mathbb{P} = (4\pi)^{-1}\int f\,\mathrm{d}\sigma$ |
| 19 | `N2Bridge.RadialVolume` | `PerdewSunFx.N2.integral_radialVolume_sphereProbability` | [`N2Bridge/RadialVolume.lean`](N2Bridge/RadialVolume.lean) | $\int_{\mathbb{R}^3} f = \int \bigl(\int f(r\omega)\,\mathrm{d}\mathbb{P}(\omega)\bigr)\,\mathrm{d}\mu_{\mathrm{rad}}(r)$ |
| 20 | `N2Bridge.SphereProjection` | `PerdewSunFx.N2.sphereArea_integral_inner` | [`N2Bridge/SphereProjection.lean`](N2Bridge/SphereProjection.lean) | $\int_{\mathbb{S}^2} f(\langle\eta, w\rangle)\,\mathrm{d}\sigma(\eta) = 2\pi\int_{-1}^1 f(z)\,\mathrm{d}z$ for continuous $f$ |
| 21 | `N2Bridge.SphereProjection` | `PerdewSunFx.N2.sphereArea_map_inner` | [`N2Bridge/SphereProjection.lean`](N2Bridge/SphereProjection.lean) | Pushforward of `sphereArea` under $\eta \mapsto \langle\eta, w\rangle$ equals $2\pi\,\mathrm{d}z\vert_{(-1,1]}$ |
| 22 | `N2Bridge.DipoleProjection` | `PerdewSunFx.N2.sphereProbability_integral_zonal` | [`N2Bridge/DipoleProjection.lean`](N2Bridge/DipoleProjection.lean) | $\int_{\mathbb{S}^2} f(\langle\eta, w\rangle)\,\mathrm{d}\mathbb{P}(\eta) = \frac{1}{2}\int_{-1}^1 f(z)\,\mathrm{d}z$ for measurable $f$ |
| 23 | `N2Bridge.DipoleProjection` | `PerdewSunFx.N2.sphereLinear_mean` | [`N2Bridge/DipoleProjection.lean`](N2Bridge/DipoleProjection.lean) | $\int_{\mathbb{S}^2} \langle\eta, u\rangle\,\mathrm{d}\mathbb{P}(\eta) = 0$ |
| 24 | `N2Bridge.DipoleProjection` | `PerdewSunFx.N2.sphereLinear_second_moment` | [`N2Bridge/DipoleProjection.lean`](N2Bridge/DipoleProjection.lean) | $\int_{\mathbb{S}^2} \langle\eta, u\rangle\langle\eta, v\rangle\,\mathrm{d}\mathbb{P}(\eta) = \frac{1}{3}\langle u, v\rangle$ |
| 25 | `N2Bridge.DipoleProjection` | `PerdewSunFx.N2.shellLinear_memLp_top` | [`N2Bridge/DipoleProjection.lean`](N2Bridge/DipoleProjection.lean) | `shellLinear u` lies in $L^\infty(\mathbb{S}^2, \mathbb{P})$ |
| 26 | `N2Bridge.DipoleProjection` | `PerdewSunFx.N2.dipoleProjection_orthogonal` | [`N2Bridge/DipoleProjection.lean`](N2Bridge/DipoleProjection.lean) | $f - P_{\mathrm{dip}} f \perp \mathrm{shellLinear}\ u$ in $L^2(\mathbb{S}^2, \mathbb{P})$ |
| 27 | `N2Bridge.AngularMoments` | `PerdewSunFx.N2.sphere_zonal_linear_moment` | [`N2Bridge/AngularMoments.lean`](N2Bridge/AngularMoments.lean) | Zonal convolution sends $\langle\eta, u\rangle$ to its axial moment times $\langle w, u\rangle$ |
| 28 | `N2Bridge.PairCoordinates` | `PerdewSunFx.N2.measurePreserving_shellPairPoint` | [`N2Bridge/PairCoordinates.lean`](N2Bridge/PairCoordinates.lean) | Shell-pair coordinate map preserves $(\mathbb{P}\times\mathbb{P})\times(\mu_{\mathrm{rad}}\times\mu_{\mathrm{rad}})$ to `pairVolume` |
| 29 | `N2Bridge.PairCoordinates` | `PerdewSunFx.N2.integral_shellPairPoint` | [`N2Bridge/PairCoordinates.lean`](N2Bridge/PairCoordinates.lean) | Fubini disintegration of $\iint_{\mathbb{R}^6} f$ into radial and shell-pair integrals |
| 30 | `N2Bridge.NewtonShell` | `PerdewSunFx.N2.sphere_shell_distance` | [`N2Bridge/NewtonShell.lean`](N2Bridge/NewtonShell.lean) | $\lvert r\omega - s\eta \rvert = \sqrt{r^2 + s^2 - 2rs\langle\eta, \omega\rangle}$ |
| 31 | `N2Bridge.NewtonShell` | `PerdewSunFx.N2.sphereArea_newton_shell` | [`N2Bridge/NewtonShell.lean`](N2Bridge/NewtonShell.lean) | Newton shell theorem $\int_{\mathbb{S}^2} \lvert r\omega - s\eta \rvert^{-1}\,\mathrm{d}\sigma(\eta) = 4\pi / \max(r,s)$ |
| 32 | `N2Bridge.NewtonShell` | `PerdewSunFx.N2.sphereArea_dipole_shell` | [`N2Bridge/NewtonShell.lean`](N2Bridge/NewtonShell.lean) | Dipole shell theorem $\int_{\mathbb{S}^2} \langle\eta,\omega\rangle \lvert r\omega - s\eta \rvert^{-1}\,\mathrm{d}\sigma(\eta) = 4\pi s/(3r^2)$ ($s<r$) |
| 33 | `N2Bridge.RadialCoulomb` | `PerdewSunFx.N2.sphereProbability_newton_shell` | [`N2Bridge/RadialCoulomb.lean`](N2Bridge/RadialCoulomb.lean) | Normalized Newton shell average $\int_{\mathbb{S}^2} \lvert r\omega - s\eta \rvert^{-1}\,\mathrm{d}\mathbb{P}(\eta) = \max(r,s)^{-1}$ |
| 34 | `N2Bridge.RadialCoulomb` | `PerdewSunFx.N2.lintegral_radial_coulomb` | [`N2Bridge/RadialCoulomb.lean`](N2Bridge/RadialCoulomb.lean) | Extended-real radial marginal of the 3D Coulomb kernel |
| 35 | `N2Bridge.RadialCoulomb` | `PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf` | [`N2Bridge/RadialCoulomb.lean`](N2Bridge/RadialCoulomb.lean) | $D(q(\lVert \cdot \rVert)) = N[q]$ for non-negative radial $q \in L^1(\mu_{\mathrm{rad}})$ |
| 36 | `N2Bridge.RadialCoulomb` | `PerdewSunFx.N2.finiteCoulomb_radial_iff` | [`N2Bridge/RadialCoulomb.lean`](N2Bridge/RadialCoulomb.lean) | `FiniteCoulomb (q ∘ ‖·‖)` $\iff q(r)q(s)/\max(r,s) \in L^1(\mu_{\mathrm{rad}}\times\mu_{\mathrm{rad}})$ |
| 37 | `N2Bridge.ShellForm` | `PerdewSunFx.N2.shellForm_integrable` | [`N2Bridge/ShellForm.lean`](N2Bridge/ShellForm.lean) | Integrability of bilinear shell form $\langle K f, g\rangle$ for continuous $K$ and $f,g \in L^\infty(\mathbb{P})$ |
| 38 | `N2Bridge.ShellForm` | `PerdewSunFx.N2.shellForm_symmetric` | [`N2Bridge/ShellForm.lean`](N2Bridge/ShellForm.lean) | Symmetry $\langle K f, g\rangle = \langle K g, f\rangle$ for symmetric kernels |
| 39 | `N2Bridge.ShellForm` | `PerdewSunFx.N2.shellForm_schur_add` | [`N2Bridge/ShellForm.lean`](N2Bridge/ShellForm.lean) | Quadratic Schur bound $2\langle K f, g\rangle \le c(\lVert f \rVert_2^2 + \lVert g \rVert_2^2)$ |
| 40 | `N2Bridge.ShellL2` | `PerdewSunFx.N2.unitShellKernel_L2_bound` | [`N2Bridge/ShellL2.lean`](N2Bridge/ShellL2.lean) | Sharp $L^2(\mathbb{P})$ dipole bound $\lvert \langle K_t f, g\rangle \rvert \le \frac{t}{3}\lVert f \rVert_2\lVert g \rVert_2$ for $0 < t \le 1$ |
| 41 | `N2Bridge.ShellL2` | `PerdewSunFx.N2.sphereArea_coulomb_L2_dipole` | [`N2Bridge/ShellL2.lean`](N2Bridge/ShellL2.lean) | Surface-area operator bound $\frac{4\pi}{3}\frac{\min(r,s)}{\max(r,s)^2}\lVert f \rVert_{L^2(\sigma)}\lVert g \rVert_{L^2(\sigma)}$ for mean-zero $f,g$ |
| 42 | `N2Bridge.DipoleOperator` | `PerdewSunFx.N2.unitShellKernel_continuous` | [`N2Bridge/DipoleOperator.lean`](N2Bridge/DipoleOperator.lean) | Continuity of `unitShellKernel t` on $\mathbb{S}^2 \times \mathbb{S}^2$ for $0 < t < 1$ |
| 43 | `N2Bridge.DipoleOperator` | `PerdewSunFx.N2.shellForm_mean_zero_dipole_add` | [`N2Bridge/DipoleOperator.lean`](N2Bridge/DipoleOperator.lean) | Additive dipole bound $2\langle K_t f, g\rangle \le \frac{t}{3}(\lVert f \rVert_2^2 + \lVert g \rVert_2^2)$ for mean-zero $L^\infty$ functions |
| 44 | `N2Bridge.DipoleOperator` | `PerdewSunFx.N2.shellForm_mean_zero_dipole` | [`N2Bridge/DipoleOperator.lean`](N2Bridge/DipoleOperator.lean) | Multiplicative dipole bound $\lvert \langle K_t f, g\rangle \rvert \le \frac{t}{3}\lVert f \rVert_2\lVert g \rVert_2$ for mean-zero $L^\infty$ functions |
| 45 | `N2Bridge.DipoleOperator` | `PerdewSunFx.N2.shellForm_covariance_dipole` | [`N2Bridge/DipoleOperator.lean`](N2Bridge/DipoleOperator.lean) | Covariance dipole bound $\lvert \langle K_t f, g\rangle - \bar{f}\bar{g} \rvert \le \frac{t}{3}\sqrt{\mathrm{Var}(f)}\sqrt{\mathrm{Var}(g)}$ |
| 46 | `N2Bridge.AffineResidual` | `PerdewSunFx.N2.shell_affine_residual_bound` | [`N2Bridge/AffineResidual.lean`](N2Bridge/AffineResidual.lean) | Existence of affine $(a,b)$ with $\frac{1}{2}\int_{-1}^1 \lvert (1+t^2-2tz)^{-1/2}-(a+bz) \rvert\,\mathrm{d}z \le \frac{t}{3}$ |
| 47 | `N2Bridge.VectorShell` | `PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole` | [`N2Bridge/VectorShell.lean`](N2Bridge/VectorShell.lean) | Vector-valued shell spin integral $\le \frac{\langle \bar{f}, \bar{g}\rangle}{\max(r,s)} + \frac{\min(r,s)}{3\max(r,s)^2}\sqrt{1-\lVert \bar{f} \rVert^2}\sqrt{1-\lVert \bar{g} \rVert^2}$ |
| 48 | `N2Bridge.LogRadius` | `PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable` | [`N2Bridge/LogRadius.lean`](N2Bridge/LogRadius.lean) | Strong measurability of `radialDipoleTerm ρ a` on $\mu_{\mathrm{rad}} \times \mu_{\mathrm{rad}}$ |
| 49 | `N2Bridge.LogRadius` | `PerdewSunFx.N2.radialDipoleTerm_ae_nonneg` | [`N2Bridge/LogRadius.lean`](N2Bridge/LogRadius.lean) | Almost-everywhere non-negativity of `radialDipoleTerm ρ a` |
| 50 | `N2Bridge.LogRadius` | `PerdewSunFx.N2.radial_dipole_mass_two` | [`N2Bridge/LogRadius.lean`](N2Bridge/LogRadius.lean) | $\iint \mathrm{radialDipoleTerm}(\rho, a) \le \mathrm{angularCoefficient}(400/1089)\,J_{\mathrm{nonrad}}$ at mass $2$ |
| 51 | `N2Bridge.SlaterShellData` | `PerdewSunFx.N2.norm_blochPoint_le_one` | [`N2Bridge/SlaterShellData.lean`](N2Bridge/SlaterShellData.lean) | Pointwise bound $\lVert n(x) \rVert \le 1$ everywhere on $\mathbb{R}^3$ |
| 52 | `N2Bridge.SlaterShellData` | `PerdewSunFx.N2.blochPoint_aestronglyMeasurable` | [`N2Bridge/SlaterShellData.lean`](N2Bridge/SlaterShellData.lean) | Strong measurability of `blochPoint φ` on $\mathbb{R}^3$ |
| 53 | `N2Bridge.SlaterShellData` | `PerdewSunFx.N2.norm_shellMeanBloch_le_one` | [`N2Bridge/SlaterShellData.lean`](N2Bridge/SlaterShellData.lean) | Shell-average bound $\lVert \bar{n}(r) \rVert \le 1$ for all $r$ |
| 54 | `N2Bridge.SlaterShellData` | `PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable` | [`N2Bridge/SlaterShellData.lean`](N2Bridge/SlaterShellData.lean) | Strong measurability of `shellMeanBloch φ` under `radialVolume` |
| 55 | `N2Bridge.SlaterShellData` | `PerdewSunFx.N2.radialNonradialDeficit_nonneg` | [`N2Bridge/SlaterShellData.lean`](N2Bridge/SlaterShellData.lean) | Non-negativity $J_{\mathrm{nonrad}} \ge 0$ |
| 56 | `N2Bridge.SlaterShellData` | `PerdewSunFx.N2.radial_spin_balance` | [`N2Bridge/SlaterShellData.lean`](N2Bridge/SlaterShellData.lean) | Integrability and zero total radial spin $\int \rho_{\mathrm{rad}}(r)\bar{n}(r)\,\mathrm{d}\mu_{\mathrm{rad}}(r) = 0$ |
| 57 | `N2Bridge.SlaterShellEnergy` | `PerdewSunFx.N2.spin_radial_bound` | [`N2Bridge/SlaterShellEnergy.lean`](N2Bridge/SlaterShellEnergy.lean) | $\frac{1}{2}\sum_\alpha D(\rho n_\alpha) \le \frac{1}{2}N[\rho_{\mathrm{rad}}\bar{n}] + \iint \mathrm{radialDipoleTerm}$ |
| 58 | `N2Bridge.RadialSlaterN2` | `PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton` | [`N2Bridge/RadialSlaterN2.lean`](N2Bridge/RadialSlaterN2.lean) | `OneElectronRadialCoulombBound C` $\iff$ `OneElectronNewtonBound radialVolume C` |
| 59 | `N2Bridge.RadialSlaterN2` | `PerdewSunFx.N2.n2_radial_exchange_monopole_split` | [`N2Bridge/RadialSlaterN2.lean`](N2Bridge/RadialSlaterN2.lean) | Exact identity $-E_X[\Phi] = \frac{1}{2}N[\rho_{\mathrm{rad}}] + \frac{1}{2}\sum_\alpha D(\rho n_\alpha)$ |
| 60 | `N2Bridge.RadialSlaterN2` | `PerdewSunFx.N2.radialSlaterN2_deficit` | [`N2Bridge/RadialSlaterN2.lean`](N2Bridge/RadialSlaterN2.lean) | Conditional radial $N=2$ bound $-E_X[\Phi] \le C\int\rho^{4/3} - \frac{1}{1000}J_{\mathrm{nonrad}}$ ($C \ge 27/25$) |
| 61 | `N2Bridge.RadialSlaterN2` | `PerdewSunFx.N2.radialSlaterN2_bound` | [`N2Bridge/RadialSlaterN2.lean`](N2Bridge/RadialSlaterN2.lean) | Conditional radial $N=2$ transfer bound $-E_X[\Phi] \le C\int\rho^{4/3}$ ($C \ge 27/25$) |

---

## 6. Reproducibility

All commands below are executed from the root of the `FormalChem` repository with `elan` configured to the pinned toolchain `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`, precompiled `.olean` cache fetched via `lake exe cache get`).

### 6.1 Lean 4 Kernel Build & Axiom Audits

```bash
# 1. Build the top-level entry module exporting both Part A (Sub120) and Part B (N2Bridge)
lake build Conjectures.PerdewSunFx.Main

# 2. Axiom and declaration-ownership audit of the flagship Slater exchange bounds
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.PerdewSunFx.Sub120.Sub120MainBound \
  PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159 \
  PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857 \
  PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992 \
  PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths \
  PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120 \
  PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound \
  PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier

# 3. Axiom and declaration-ownership audit of the N=2 radial transfer theorems
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.PerdewSunFx.N2Bridge.RadialSlaterN2 \
  PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton \
  PerdewSunFx.N2.n2_radial_exchange_monopole_split \
  PerdewSunFx.N2.radialSlaterN2_deficit \
  PerdewSunFx.N2.radialSlaterN2_bound

# 4. Repository-wide metadata, public hygiene, and static/kernel checks
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py
```

Every registered declaration passes `verify_axioms.sh --profile standard_only`, confirming that each name is a Lean `theorem` owned by its registered module and depends exclusively on `{propext, Classical.choice, Quot.sound}` with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

### 6.2 Certificate Records & Companion Manuscript Figures

- [`certificates/lean_sub120_cert.json`](certificates/lean_sub120_cert.json): Exact-rational JSON source matching the embedded literals in [`Sub120/Sub120Inputs.lean`](Sub120/Sub120Inputs.lean) (5 channels, cutoff $A = 2$, depth 18, 721 knots, 167 sectors, 21,793 leaves; $C_{\mathrm{pol}} = 2789639/2500000$, $C_{\mathrm{unpol}} = 1107069/1250000$, $F_x = 2997917/2500000$).
- [`certificates/record_cert.json`](certificates/record_cert.json): Non-kernel exact-rational record certificate (14 channels, cutoff $A = 4$, depth 21, 925 knots, 62,968 leaves; $C_{\mathrm{pol}} = 2218943/2000000$, $F_x = 11923061/10000000$).
- **Manuscript figures and PDF:** From `Conjectures/PerdewSunFx/paper/`, run
  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B make_figures.py
  pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
  ```
  `make_figures.py` regenerates `figures/bounds.pdf`, `figures/envelope.pdf`, and `figures/search.pdf` solely from [`certificates/`](certificates/) and [`paper/data/`](paper/data/) (requiring `matplotlib`).

---

## References

1. E. H. Lieb and S. Oxford, *Improved lower bound on the indirect Coulomb energy*, Int. J. Quantum Chem. **19** (1981), 427–439.
2. G. K.-L. Chan and N. C. Handy, *Optimized Lieb–Oxford bound for the exchange-correlation energy*, Phys. Rev. A **59** (1999), 3075–3077.
3. J. Sun, A. Ruzsinszky, and J. P. Perdew, *Strongly Constrained and Appropriately Normed Semilocal Density Functional*, Phys. Rev. Lett. **115** (2015), 036402.
4. M. Lewin, E. H. Lieb, and R. Seiringer, *Improved Lieb–Oxford bound on the indirect and exchange energies*, Lett. Math. Phys. **112** (2022), 92 ([arXiv:2203.12473](https://arxiv.org/abs/2203.12473)).
5. J. P. Perdew and J. Sun, *The Lieb–Oxford lower bounds on the Coulomb energy, their importance to electron density functional theory, and a conjectured tight bound on exchange*, in *The Physics and Mathematics of Elliott Lieb*, vol. II, EMS Press (2022), 165–178.
6. Y. Li, *Improvement on the Lieb–Oxford Bound*, Phys. Rev. A **114** (2026), 062811.
