# The Perdew–Sun Exchange Bound and the Exact Two-Electron Radial Transfer Theorem

This directory contains a kernel-verified Lean 4 formalization suite (`Conjecture-PerdewSun-ExactExchangeBound`, domain `QuantumChemistry`, status `proved`) addressing the tight bound conjectured by Perdew and Sun (2022) for the Slater exact-exchange energy of a single spin channel. Two results are machine-checked: a universal exchange bound whose polarized requirement is strictly below the classical negative-correlation barrier, and an exact reduction of the two-electron exchange energy to a one-electron radial Newton problem for radially symmetric densities.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **290 Lean 4 modules**, with **61 kernel-verified declarations** registered from **19 of them** in [`formalization.yaml`](../../formalization.yaml), compiling with **zero `sorry`**, **zero `native_decide`**, and **`standard_only` axioms** (`{propext, Classical.choice, Quot.sound}`).

---

## Formal statement

For a single spin channel let $\{\varphi_i\}$ be an orthonormal orbital family with density $\rho = \sum_i |\varphi_i|^2$ and one-body reduced density matrix $\gamma(x,y) = \sum_i \varphi_i(x)\varphi_i^*(y)$. The Slater (Fock) exchange energy is

$$-E_X[\Phi] = \tfrac12 \iint_{\mathbb{R}^3 \times \mathbb{R}^3} |\gamma(x,y)|^2\, |x-y|^{-1}\, \mathrm{d}x\,\mathrm{d}y,$$

and the question is for the smallest constant $C_{\mathrm{pol}}$ with $-E_X \le C_{\mathrm{pol}} \int \rho^{4/3}$ for every such family. Perdew and Sun conjectured that the optimum is the Lane–Emden $n = 3$ value $C_1 = 1.0918171857861821\ldots$, equivalently an exchange enhancement factor $F_x = 1.1733336792\ldots < 1.174$ relative to the local-density (Dirac) constant $C_x^{\mathrm{LDA,pol}} = \tfrac34 (6/\pi)^{1/3}$. Published general-density bounds lie above this target: Lewin–Lieb–Seiringer (2022) give $C_{\mathrm{pol}} \le 1.2490$ and a more recent improvement gives $C_{\mathrm{pol}} \le 1.2097$. The results below are upper bounds only; they do not establish that $C_1$ is attained.

---

## Formally Proved Results

1. **Slater Exchange Bound Below the Negative-Correlation Barrier** (`Sub120/`, entry module [`Sub120/Sub120MainBound.lean`](Sub120/Sub120MainBound.lean) — 7 registered theorems)
   For every number of orbitals $N$ and every orthonormal Slater orbital family $\varphi$:
   - **Polarized bound:** $-E_X[\Phi] \le \frac{2789639}{2500000} \int \rho^{4/3} = 1.1158556 \int \rho^{4/3}$ (`PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159`).
   - **Enhancement factor:** $F_x \le \frac{2997917}{2500000} = 1.1991668 < \frac65 = 1.20$ (`PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992` and `PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120`).
   - **Unpolarized bound:** $2\,(-E_X[\Phi]) \le \frac{1107069}{1250000} \int \rho^{4/3} = 0.8856552 \int \rho^{4/3}$ (`PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857`), obtained from the polarized statement through the exact two-spin-channel reduction.
   - **Comparisons:** the constant $1.1158556$ is strictly below the previously available signed bound $\frac{5698489}{5000000} = 1.1396978$ (`PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound`) and strictly below the classical barrier $\tfrac32(\pi/6)^{1/3} = 1.2089940$ (`PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier`). The last theorem is the one that places the bound below what any purely additive one-point envelope can reach.
   - **Method:** the exchange energy is reduced to a scale-localized Schur–Bochner form. A sine-window certificate, whose data are embedded in the Lean sources as self-contained literals and re-parsed during elaboration, supplies rational lower bounds on a radial profile; signed step windows are legitimate there because the Schur product theorem applies to the positive-definite sine kernel, so the pair term is controlled without a one-point majorant. The cover is discharged by 160 chunked range tables joined into a single certified cover.

2. **Exact Two-Electron Radial Transfer** (`N2Bridge/` — 18 modules, 54 registered theorems)
   For two-electron Slater families with radially symmetric density the exchange energy splits exactly into a monopole term and a dipole remainder:
   - **Exact reduction:** the Coulomb self-energy and the exact-exchange quantity of a radially symmetric two-electron state are expressed through one-dimensional radial integrals over the sphere (`PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf`, `PerdewSunFx.N2.finiteCoulomb_radial_iff`), with the spherical shell measure built from a measure-preserving polar decomposition (`PerdewSunFx.N2.polar_preserves`, `PerdewSunFx.N2.integral_spherical_coordinates`).
   - **Shell geometry and monopole/dipole split:** the Newton shell theorem on the sphere and its dipole counterpart (`PerdewSunFx.N2.sphereArea_newton_shell`, `PerdewSunFx.N2.sphereArea_dipole_shell`), the shell-form calculus including symmetry, integrability and additivity (`PerdewSunFx.N2.shellForm_symmetric`, `PerdewSunFx.N2.shellForm_schur_add`), covariance of the dipole part under mean-zero perturbations (`PerdewSunFx.N2.shellForm_covariance_dipole`), and the surface-measure operator-norm theorem `PerdewSunFx.N2.sphereArea_coulomb_L2_dipole` together with the shell-kernel $L^2$ bound `PerdewSunFx.N2.unitShellKernel_L2_bound`.
   - **Transfer theorem:** `PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton` identifies the one-electron radial Coulomb problem with the one-electron Newton bound, and `PerdewSunFx.N2.radialSlaterN2_bound` concludes, for any $C \ge 27/25$ satisfying that one-electron hypothesis and any radially symmetric two-electron density,
     $$-E_X[\Phi] \le C \int \rho^{4/3}.$$
     The companion theorem `PerdewSunFx.N2.radialSlaterN2_deficit` strengthens the same inequality by an explicit strict spin deficit, subtracting $\tfrac{1}{1000}$ times the non-radial defect.
   - **Bloch-sphere data:** pointwise bounds on the normalized Bloch vector and its shell mean, measurability, nonnegativity of the radial non-radial defect, and the radial spin balance identity (`PerdewSunFx.N2.norm_blochPoint_le_one`, `PerdewSunFx.N2.radial_spin_balance`, `PerdewSunFx.N2.spin_radial_bound`).

3. **Shared Analyser Machinery** (`Core/` and `N2/` — 37 modules)
   The `Core/` modules supply the radially reduced exchange functional, the envelope and certificate-checking framework, and the reflective soundness bridge used by the `Sub120/` cover. The `N2/` modules supply the Bloch-sphere two-electron reduction: median and log-kernel estimates, multipole expansions, the angular constant, and the convex-slack analysis. These modules define the objects and auxiliary lemmas that the registered theorems depend on. The 31 public theorems exported by `N2/` belong to the compiled development but are not separately registered in [`formalization.yaml`](../../formalization.yaml), so they are not cited here as audited results.

---

## What the Kernel Verifies, and What It Does Not

The distinction below matters when these results are cited.

- **Kernel-verified.** The 61 declarations registered under `Conjecture-PerdewSun-ExactExchangeBound` are Lean theorems. Each was checked by `scripts/verify_axioms.sh` to be a theorem defined in the module it is registered under, depending only on `{propext, Classical.choice, Quot.sound}` and on no `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. The numerical side of the polarized bound and of the cover is carried inside the proof terms as embedded literal data re-parsed during elaboration, so the inequality the kernel checks is stated over that data, not over an opaque oracle.
- **Non-kernel numerical records.** The two JSON files under [`certificates/`](certificates/) are records of numerical certificate searches. [`certificates/lean_sub120_cert.json`](certificates/lean_sub120_cert.json) documents the sine-window certificate used by the kernel-checked bound, with the same constants ($C_{\mathrm{pol}} = 2789639/2500000$, $C_{\mathrm{unpol}} = 1107069/1250000$, $F_x = 2997917/2500000$), depth 18, cutoff 2 and 21,793 leaves. [`certificates/record_cert.json`](certificates/record_cert.json) is a **tighter exact-rational search record** at depth 21, cutoff 4 and 62,968 leaves, reaching $C_{\mathrm{pol}} \le 2218943/2000000 = 1.1094715$, $C_{\mathrm{unpol}} \le 0.8805881$ and $F_x \le 11923061/10000000 = 1.1923061$. That second record has **not** been ported to Lean and is **not** a formalized theorem: it is a numerical record only, and the repository does not claim otherwise.
- **Conditionality and scope of the $N = 2$ result.** `radialSlaterN2_bound` is conditional on the one-electron hypothesis `OneElectronRadialCoulombBound C` and requires $C \ge 27/25$; it applies only to densities that are radially symmetric. The sharp-Young value of the spin deficit is $\kappa = 0.01260856\ldots$, while the formalized deficit is the conservative $\kappa_{\mathrm{Lean}} = 1/1000$. The sharp general-density two-electron constant, and the non-radial and spherical-harmonic analysis, are not formalized here.
- **Upper bounds only.** No density attaining any of these constants is exhibited, and nothing here decides whether the optimum equals the Lane–Emden value $C_1$. The bounds do not exclude larger ratios on constructions outside the certificate cover, and the finite numerical searches described in the companion manuscript are finite variational configurations that bound the supremum from below only.
- **Prior literature.** Lieb and Oxford (1981) established the classical bound and the barrier that the first result crosses; Lewin, Lieb and Seiringer (2022) proved $C_{\mathrm{pol}} \le 1.2490$; Perdew and Sun (2022) conjectured the Lane–Emden optimum; optimized Lieb–Oxford constants for exchange were studied by Chan and Handy (1999), and a further improvement to $C_{\mathrm{pol}} \le 1.2097$ is due to Ye Li (2026). None of these works is formalized in this repository, and the comparison line in the companion manuscript is a literature statement rather than a formalized theorem.

---

## Directory Layout

The suite contains **290 Lean 4 modules** (with **19 entry modules** exporting **61 verified declarations** registered in [`formalization.yaml`](../../formalization.yaml)) plus the companion LaTeX manuscript:

| Path | Contents | Lean Modules | Registered Entry Modules / Declarations |
|---|---|---:|---|
| [`Core/`](Core/) | Radial exchange functional, envelope and sine-window machinery, certificate checking, reflective soundness, cover combine | 22 | — |
| [`N2/`](N2/) | Two-electron Bloch-sphere reduction: median, log kernel and its $L^p$ theory, multipoles, Newton term, angular constants, convex slack | 15 | — |
| [`N2Bridge/`](N2Bridge/) | Sphere and radial measures, shell-pair coordinates, Newton and dipole shell theorems, shell-form calculus, $L^2$ operator bound, Bloch data, radial transfer theorem | 18 | `N2Bridge.RadialSlaterN2` (4), `N2Bridge.SlaterShellData` (6), `N2Bridge.SlaterShellEnergy` (1), `N2Bridge.SphereMeasure` (4), `N2Bridge.SphereProjection` (2), `N2Bridge.DipoleProjection` (5), `N2Bridge.DipoleOperator` (4), `N2Bridge.AngularMoments` (1), `N2Bridge.PairCoordinates` (2), `N2Bridge.PolarTransport` (2), `N2Bridge.RadialVolume` (6), `N2Bridge.RadialCoulomb` (4), `N2Bridge.NewtonShell` (3), `N2Bridge.ShellForm` (3), `N2Bridge.ShellL2` (2), `N2Bridge.LogRadius` (3), `N2Bridge.VectorShell` (1), `N2Bridge.AffineResidual` (1) |
| [`Sub120/`](Sub120/) | Sine-window certificate, sector and knot data, sample proof, 160 cover chunks joined into one cover, flagship bound | 234 | `Sub120.Sub120MainBound` (7) |
| [`certificates/`](certificates/) | Numerical certificate records (see the trust-boundary section) | — | — |
| [`paper/`](paper/) | Companion manuscript ([`main.tex`](paper/main.tex)), bibliography ([`refs.bib`](paper/refs.bib)) and figure generator ([`make_figures.py`](paper/make_figures.py)) | — | — |
| **Total** | | **290** | **19 entry modules / 61 verified declarations** |

---

## Companion Manuscript

[`paper/main.tex`](paper/main.tex) is a self-contained LaTeX manuscript (standard `pdflatex` + `bibtex`; bibliography in [`paper/refs.bib`](paper/refs.bib)) covering both results, the certificate construction, the comparison table against published Lieb–Oxford constants, and the numerical searches. [`paper/make_figures.py`](paper/make_figures.py) regenerates the three figures from the certificate records and from the external search archives; it fails with a clear message when those archives are not supplied.

The Lean namespaces cited in the manuscript correspond directly to the module paths:

| Manuscript Namespace | FormalChem Module Path |
|---|---|
| `PerdewSunFx.Sub120.*` | `Conjectures/PerdewSunFx/Sub120/` (`Conjectures.PerdewSunFx.Sub120.*`) |
| `PerdewSunFx.N2.*` | `Conjectures/PerdewSunFx/N2Bridge/` (`Conjectures.PerdewSunFx.N2Bridge.*`) |
| `PerdewSunFx.*` (analyser) | `Conjectures/PerdewSunFx/Core/` and `Conjectures/PerdewSunFx/N2/` |

---

## Reproduction & Verification

From the root of the `FormalChem` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched via `lake exe cache get`):

```bash
# Build the entry module that exports both results
lake build Conjectures.PerdewSunFx.Main

# Build all Conjectures modules, then the entire repository
lake build Conjectures
bash scripts/build_all.sh

# Kernel axiom audit of the flagship bound and of the transfer theorem
scripts/verify_axioms.sh --profile standard_only \
  Conjectures.PerdewSunFx.Sub120.Sub120MainBound \
  PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159 \
  PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120

scripts/verify_axioms.sh --profile standard_only \
  Conjectures.PerdewSunFx.N2Bridge.RadialSlaterN2 \
  PerdewSunFx.N2.radialSlaterN2_bound \
  PerdewSunFx.N2.radialSlaterN2_deficit

# Full catalog synchronization, public hygiene and axiom verification of every registered entry
python3 -B scripts/check_repo.py
```

`verify_axioms.sh` also checks declaration ownership: it fails if a registered name is not a theorem, or is defined in a module other than the one it is registered under.

---

## References

- E. H. Lieb and S. Oxford, *Improved lower bound on the indirect Coulomb energy*, Int. J. Quantum Chem. **19** (1981), 427–439.
- G. K.-L. Chan and N. C. Handy, *Optimized Lieb–Oxford bound for the exchange-correlation energy*, Phys. Rev. A **59** (1999), 3075–3077.
- M. Lewin, E. H. Lieb, and R. Seiringer, *Improved Lieb–Oxford bound on the indirect and exchange energies*, Lett. Math. Phys. **112** (2022), 92 ([arXiv:2203.12473](https://arxiv.org/abs/2203.12473)).
- J. P. Perdew and J. Sun, *The Lieb–Oxford lower bounds on the Coulomb energy, their importance to electron density functional theory, and a conjectured tight bound on exchange*, in *The Physics and Mathematics of Elliott Lieb*, vol. II, EMS Press (2022), 165–178.
- Y. Li, *Improvement on the Lieb–Oxford Bound*, Phys. Rev. A **114** (2026), 062811.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
