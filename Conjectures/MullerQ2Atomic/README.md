# Müller's Lower-Bound Conjecture Fails at Physical Spin $q = 2$

> Registered as `Conjecture-Muller-AtomicQ2-PowerThreshold`, domain `QuantumChemistry`, kind `conjecture`, status `proved`.

This directory contains a kernel-verified Lean 4 formalization suite together with the companion manuscript sources for a counterexample to Müller's lower-bound conjecture in its physically relevant setting: real electrons (spin $q = 2$) in a single-nucleus atomic Coulomb potential ($M_{\mathrm{nuc}} = 1$), $N = 10$ closed-shell Neon-like occupation, in the continuum. The conjectured inequality is $\EM(N,Z) \le \Eex(N,Z)$ for the Müller functional
$$\EM[\gamma] = \Tr(h^{(Z)}\gamma) + \tfrac12 D[\rho_\gamma] - \tfrac12 \X(\gamma^{1/2}),$$
where $h^{(Z)} = -\tfrac12\Delta - Z/|\mathbf r|$, $D$ is the Hartree term and $\X$ the exchange-type term evaluated on $\gamma^{1/2}$. The suite proves the inequality **false**: the minimum of $\EM$ lies strictly *above* the exact ground-state energy. Two companion results establish that the corrected Hartree–Fock (CHF) functional is neither an upper nor a lower bound at $q = 2$, and that the power functionals $\EP[\gamma] = \Tr(h\gamma) + \tfrac12 D[\rho] - \tfrac12 \X(\gamma^{\alpha})$ have the sharp critical exponent $\alpha_c = 1/2$.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`, build flags `-DautoImplicit=false -DrelaxedAutoImplicit=false`):** **4 Lean 4 modules**, with **149 kernel-verified theorems** registered in [`formalization.yaml`](../../formalization.yaml), compiling with **zero `sorry`**, **zero `native_decide`**, no custom axioms, and the `standard_only` axiom profile (`{propext, Classical.choice, Quot.sound}`; the two purely algebraic projection identities use `propext` alone).

---

## Formally Proved Results

### 1. The Müller lower bound fails for the Neon-like atom (`MullerQ2NeonContinuum.lean`, `MullerQ2ShellMechanism.lean`)

For every real $Z \ge Z_0 = 933{,}035{,}176{,}847$,
$$\EM(10,Z) - \Eex(10,Z) \;\ge\; \frac{16210634797420223845659242421051492128862955704803961}{2500000000000000000000000000000000000000000000000000000} \;=\; 0.0064842539\ldots\ \mathrm{Ha} \;>\; 0 .$$

- Statement and arithmetic closure: `MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof`, its integer-charge form `muller_q2_neon_continuum_disproof_nat`, and the asymptotic form `muller_q2_neon_continuum_asymptotic`; the cutoff `finite_charge_cutoff` verifies that $Z_0$ is the exact ceiling of the rational charge required for half the certified coefficient gap.
- The two-sided envelope is `NeonContinuumModel.muller_lower` ($\EM(10,Z) \ge \mathsf{common}(Z) + \ell_0 - c_{\mathrm M}/Z$ with $c_{\mathrm M} = 5{,}000 \cdot 1100^2 = 6{,}050{,}000{,}000$) and `NeonContinuumModel.exact_upper` ($\Eex(10,Z) \le \mathsf{common}(Z) + u_0 + c_{\mathrm{exact}}/Z$ with $c_{\mathrm{exact}} = 37{,}002$). Every constant is an exact rational: $\mathsf{common}(Z) = -2Z^2 + \frac{2455271}{279936}Z$, while $\ell_0 = -158930174164427832766110690767692735475956005423983075203/10^{55}$ is the registered lower endpoint for the Müller offset and $u_0 = -159059859242807194556875964707061147412986909069621506891/10^{55}$ the registered upper endpoint for the exact trial offset, so that $\ell_0 - u_0 \ge 0.0129685078379361$ Ha.
- All 18 steps of the continuum operator chain are proved as implications: `spectral_gap`, `localization_norms`, `core_coulomb`, `prelocalization`, `prelocalization_quadratic`, `localized_quadratic_loss`, `localized_spectral_cut`, `rounding`, `rounding_angular_multiplicities`, `rounding_norms`, `exchange_monotonicity`, `virtual_projection`, `virtual_remainder`, `virtual_square_completion`, `singles_projection`, `singles_remainder`, `singles_square_completion`, `muller_lower_scaled`, together with `trace_sqrt_bound`, `shifted_kinetic_form` and the exact-energy side `exact_trial_interaction_bound`, `ten_electron_pair_bound`, `trial_rayleigh_identity`, `normalized_offset_upper`, `exact_trial_rayleigh_upper`. The two algebraic identities `virtual_projection_identity` and `singles_projection_identity` need only `propext`. The angular tail is handled by `angular_tail_constant`, `angular_tail_sum`, `muller_sturmian_offsets` and `muller_angular_tail`, with the `l > 100` tail value $10201/224450000$ recorded as `infiniteAngularUpper`.
- Non-vacuity: `neon_continuum_model_nonvacuous` exhibits a model instance, so the implications above are not vacuous.
- Mechanism (`MullerQ2ShellMechanism.lean`): within a degenerate shell of $K$ spatial orbitals, the pair-correlation channel count grows as $K(2K-1)$ while the convex-tangent response of $\EM$ grows only as $K$; their ratio is $2K - 1$ (`monopole_mp2_ratio`), the deficit is $K(K-1)F_0^2/\Delta$ (`monopole_muller_minus_mp2`), it vanishes exactly at $K = 1$ (`monopole_gap_zero_at_K1`) and is strictly positive for every $K \ge 2$ (`monopole_gap_pos_of_two_le`, `mullerMonopole_minimum`). Supporting arithmetic includes the exact closed-shell coefficients `neon_first_order_energy_exact` ($2455271/279936$), `neon_zeroth_order_energy_exact`, the hydrogenic Slater–Condon table `hydrogenic_slater_condon_table`, the Sylvester and centrifugal comparison lemmas, and the Li FCI comparison `li_muller_strictly_below_fci`.

### 2. The CHF functional is neither an upper nor a lower bound at $q = 2$ (`CHFContinuumDisproof.lean`)

- $\mathrm{H}_2^+$: for every internuclear distance $R \ge 19$ there is an admissible ensemble 1-RDM with $\EC < \Eex$; at $R = 20$ the certified gap is $\Eex - \EC \ge 131708237/7884868320 = 0.01670392\ldots$ Ha (`chf_h2plus_continuum_upper_bound_disproof`, `chf_h2plus_continuum_at_twenty`, gaps at $R = 20, 24, 32, 48, 64$: `sto_ims_gap_20` … `sto_ims_gap_64`). The exact side comes from an IMS partition identity whose only analytic input is $\pi < 22/7$ (`pi_lt_twenty_two_sevenths`, `hydrogen_ims_lower`, `ims_rational_lower`, `ims_integrated_quadratic_form`).
- Neutral hydrogen: the cheapest counterexample needs no molecule at all, a trial value strictly below $-50004/100000$ Ha against the exact ground energy $-1/2$ (`neutral_hydrogen_trial_strict_upper`, `neutral_hydrogen_exact_ground`, `chf_neutral_hydrogen_upper_bound_disproof`).
- Strictly neutral $\mathrm{H}_2$ at $R = 200000$: $\Eex - \EC \ge 17749240953649020637/489681500000000000000000 = 3.624650\ldots \times 10^{-5}$ Ha (`chf_neutral_h2_continuum_upper_bound_disproof`, `neutral_h2_gap_positive`), assembled from the radial cutoff integrals, the tail and error bounds, the transition-integral bound $112/6561 > 1/64$ and the disjoint-support site ansatz.
- The opposite direction: for He-like atoms $\EC = \EHF$ for every $Z \ge 256$ (`chf_eq_hf`) and $\EC - \Eex \ge 392/43046721$ for every $Z \ge 57397$ (`chf_he_like_lower_bound_disproof`, `chf_he_like_gap_positive`). Together these make $\EC$ and $\Eex$ incomparable, so no one-sided error bar can be attached to CHF.

### 3. The sharp critical exponent for power functionals is $\alpha_c = 1/2$ (`PowerFunctionalSharpThreshold.lean`)

- For every $\alpha \in (1/2, 1)$ there is an explicit integer threshold beyond which $\EP > \Eex$ (`power_functional_sharp_threshold_general`), instantiated at $\alpha = 3/4$, $2/3$, $3/5$ (`power_functional_alpha_three_quarters`, `power_functional_alpha_two_thirds`, `power_functional_alpha_three_fifths`) with $Z_0(3/4) = 298243$, $Z_0(2/3) = 1561785796$, $Z_0(3/5) = 48010279012118003$; the endpoint $\alpha = 1$ is `power_functional_alpha_one` with $Z_0(1) = 57397$. The uniform gaps are $784/129140163$ (`power_gap_positive`) and $392/43046721$.
- The proof machinery is kernel-checked: natural-orbital rounding (`power_natural_orbital_rounding`, `chf_natural_orbital_rounding`, `tail_power_trace`, `leading_two_trace_bound`, `chf_correction_trace_weights`), the Young minimum in both unscaled and scaled form (`power_young_minimum`, `power_young_scaled`), the two-configuration upper bound with the exact constants $d = 112/6561$ and $g = d^2/24 = 1568/129140163$ (`pair_coupling_radial_formula`, `pair_drop_exact`, `rayleigh_quotient_drop`, `centered_rayleigh_quotient`, `two_determinant_reference_upper`), and the HF reference error (`hf_square_completion`, `radial_response_slope_upper`, `hf_reference_lower_scaled`).
- The structure that makes $\alpha = 1/2$ the boundary is also formalized: projector idempotence at $\alpha = 1/2$, boundedness below, and monotonicity in $\alpha$ across $[1/2,1]$, giving $\EP(1/2) \le \EP(\alpha) \le \EHF$ (`power_le_hf`, `power_inf_mono`, `muller_le_power_and_hf`, `power_one_eq_hf`), plus a non-vacuity witness for the He-like continuum model (`heLikeContinuumModel_nonempty`).

---

## Interface and Trust Boundary

The four modules follow a two-tier architecture, and the two tiers carry different weight. This section states exactly which is which; nothing below is asserted more strongly than it is proved.

**What the kernel verifies unconditionally.** Every one of the 149 theorems is checked from source by the Lean kernel with no `sorry` and no axiom outside the standard three. That covers: the monopole algebra and the $2K-1$ ratio; every algebraic and trace-inequality step of the 18-step chain as a *conditional* implication; the directed-interval arithmetic in which the certified constants meet ($\ell_0$, $u_0$, $c_{\mathrm M}$, $c_{\mathrm exact}$, $U_{15:100}$, the $l > 100$ tail); the exact rational coefficient gap and the ceiling that produces $Z_0$; the rational IMS/STO closure for $\mathrm{H}_2^+$, neutral H and neutral $\mathrm{H}_2$; the rounding, Young-minimization, rescaling and threshold arithmetic for the power functionals; and the non-vacuity witnesses.

**What is an explicit interface, not a formalized continuum theory.** The modules do not build a theory of Schrödinger operators in operator domains. Continuum inputs enter as hypothesis-carrying structures whose fields are stated as equalities and inequalities on supplied data: `MullerSturmianData` and `ExactSturmianData` (Sturmian interval endpoints for the $Z^0$-order separation), `CoreCoulombData`, `LocalizationData`, `RoundingData`, `VirtualData`, `SinglesData` and `LowEnergyForms` (operator norms, the spectral gap $5/72$, translated Hardy, Ky Fan rounding), `HydrogenIMSData`, `HydrogenSTOData`, `HydrogenCutoffData`, `HydrogenTransitionData`, `CutoffHydrogenSite` and `NeutralH2TrialData` (the hydrogenic continuum comparison), `FockReferenceData`, `NaturalOrbitalData`, `HardyExchangeData` and `HeLikeContinuumModel` (the power-functional registry). `NeonContinuumModel` is the top-level interface for the main theorem and is proved inhabited by `neon_continuum_model_nonvacuous`. The strength of each theorem is therefore "given these interfaces, the conclusion follows", and the interfaces are supported outside Lean by an interval certificate (rational endpoints computed in directed arithmetic with no numerical quadrature, every Sturmian matrix element rational) and by cited standard theorems (translated Hardy, Ky Fan's principle, Müller convexity, natural-orbital pair Coulomb positivity, spherical averaging).

**What is not reproved here.** The endpoint $\alpha = 1/2$ case of the power-functional theorem rests on $\EM(2,Z) \le \Eex(2,Z)$ for the two-electron atom, which is Proposition 12 of Frank–Lieb–Seiringer–Siedentop (2007). It is recorded in the docstring of `PowerFunctionalSharpThreshold` and used as an external literature input, not derived in Lean.

**What is illustrative only.** The manuscript's finite-basis material — molecular scans, partial-wave tables, finite-$Z$ Galerkin diagnostics, CHF and power scans — uses binary arithmetic, carries no interval enclosure, and enters no theorem in this directory. In particular no finite-basis scan is claimed to establish the sign of $\EM - \Eex$ at any $Z$.

The threshold $Z_0 = 9.33 \times 10^{11}$ is a property of the certified constants, not of the physics: it is dominated by the deliberately slack localisation coefficient $1100^2$ and by the conservative coefficient gap, and the theorem makes no claim about $Z = 10$, $26$ or $92$.

## Relation to Prior Work

- **Frank, Lieb, Seiringer and Siedentop (2007)**, *Müller's exchange-correlation energy in density-matrix-functional theory*, Phys. Rev. A **76**, 052517 ([arXiv:0705.1587](https://arxiv.org/abs/0705.1587)). Establishes the two-electron lower bound $\EM(2,Z) \le \Eex(2,Z)$ (their Proposition 12) together with the convexity and monotonicity theory on which the analysis here rests. This is the source of the $\alpha = 1/2$ endpoint and of the convex-tangent picture behind the shell-multiplicity mechanism. The present suite does not reprove it.
- **Seiringer (2007)**, *On the failure of subadditivity of the Wigner–Yanase entropy*, Lett. Math. Phys. **80**, 285–288 ([arXiv:0704.1435](https://arxiv.org/abs/0704.1435)). The same square-root exchange structure underlies the trace-norm estimates of the chain.
- **Siedentop**, *Two correlation scales in homogeneous density-matrix functionals: the Müller logarithm and the sharp Csányi–Arias asymptotics*, [arXiv:2611.18018](https://arxiv.org/abs/2611.18018) (preprint). Treats the translation-invariant three-dimensional electron gas, where the Müller functional carries the larger logarithmic coefficient at high density — quantitative evidence *for* the lower-bound property in that homogeneous setting — and where no high-density lower bound survives once the spin multiplicity reaches $q \ge 5$. That is a different setting from the single-nucleus atomic Coulomb potential treated here; the two results are consistent and neither implies the other.
- **Xiuzhi Yang**, *A Unit-Nuclear-Charge Counterexample to the Müller Energy Lower-Bound Conjecture*, Zenodo, DOI [10.5281/zenodo.24884935](https://doi.org/10.5281/zenodo.24884935) (preprint). Establishes a non-constructive existence counterexample for general multi-nucleus potentials ($M_{\mathrm{nuc}} \gg 3$), arranging unit nuclei into a cavity that starves the exchange structure, without exhibiting constants or a threshold. Because the cavity mechanism requires many centres, it does not apply to a single nucleus ($M_{\mathrm{nuc}} = 1$). The construction in this directory is the complementary route: analytic and explicit, one nucleus, a high-multiplicity closed shell, a threshold and a rational gap. The two are logically independent and should be cited together as the two currently known mechanisms.
- **Müller (1984)**, Phys. Lett. A **105**, 446–452, and **Buijse–Baerends (2002)**, Mol. Phys. **100**, 401–421, for the functional itself. See [`paper/references.bib`](paper/references.bib) for the full bibliography.

## Directory Layout

| Path | Contents | Public theorems |
|---|---|---:|
| [`MullerQ2ShellMechanism.lean`](MullerQ2ShellMechanism.lean) | Shell-multiplicity mechanism: monopole deficit and ratio $2K-1$, resolvent identities and residual bounds, Sylvester minimum and positive semidefiniteness, centrifugal comparison, hydrogenic Slater–Condon table, exact Neon/Li arithmetic | 28 |
| [`CHFContinuumDisproof.lean`](CHFContinuumDisproof.lean) | CHF at $q=2$: occupation algebra, IMS partition identity and rational lower bound, $\mathrm{H}_2^+$ / neutral H / neutral $\mathrm{H}_2$ disproofs, hydrogenic radial and cutoff integrals | 43 |
| [`PowerFunctionalSharpThreshold.lean`](PowerFunctionalSharpThreshold.lean) | Power functionals: natural-orbital rounding, Young minimum, exact constants $d$ and $g$, two-determinant upper bound, He-like continuum model, $\alpha = 1/2$ endpoint structure, four thresholds | 35 |
| [`MullerQ2NeonContinuum.lean`](MullerQ2NeonContinuum.lean) | Main theorem: all 18 chain implications, $c_{\mathrm M}$, $c_{\mathrm{exact}}$, $Z_{\min}$, $Z_0$, angular tail, exact-trial certificate, non-vacuity witness | 43 |
| [`Main.lean`](Main.lean) | Aggregation module importing the four modules above | — |
| [`paper/`](paper/) | Companion manuscript ([`main.tex`](paper/main.tex), [`sections/`](paper/sections/), [`references.bib`](paper/references.bib)), 33 pages | — |
| **Total** | **4 theorem modules** | **149** |

## Companion Manuscript

[`paper/main.tex`](paper/main.tex) with its eleven section files under [`paper/sections/`](paper/sections/) is a 33-page manuscript (ChemRxiv formatting, `pdflatex` + `bibtex` + two further `pdflatex` passes) documenting the constructions, the certified rational constants, the 18 operator steps, the four-tier evidence architecture and the trust boundary. Namespace names in the manuscript correspond directly to module paths:

| Manuscript namespace | Module path |
|---|---|
| `MullerQ2NeonContinuum.*` | [`MullerQ2NeonContinuum.lean`](MullerQ2NeonContinuum.lean) |
| `MullerQ2ShellMechanism.*` | [`MullerQ2ShellMechanism.lean`](MullerQ2ShellMechanism.lean) |
| `CHFContinuumDisproof.*` | [`CHFContinuumDisproof.lean`](CHFContinuumDisproof.lean) |
| `PowerFunctionalSharpThreshold.*` | [`PowerFunctionalSharpThreshold.lean`](PowerFunctionalSharpThreshold.lean) |

## Reproduction & Verification

From the root of the `FormalChem` repository, with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched once via `lake exe cache get`:

```bash
# Build the aggregation module and everything it imports
lake build Conjectures.MullerQ2Atomic.Main

# Alternatively, build the whole repository
LEAN_NUM_THREADS=2 bash scripts/build_all.sh
```

Kernel axiom audit of a single module (exit status 0 means every listed declaration is a theorem whose axiom set lies inside the `standard_only` profile and whose defining module is the one named):

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower \
  MullerQ2NeonContinuum.NeonContinuumModel.exact_upper \
  MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

Full repository check (registry, metadata, statement hashes, public hygiene, Lean source policy, and the kernel audit of every registered declaration, including all 149 theorems here):

```bash
python3 -B scripts/check_repo.py
```

The manuscript sources are compiled from [`paper/`](paper/) with `pdflatex`, `bibtex`, then `pdflatex` twice more.

## References

- A. M. K. Müller, *Explicit approximate relation between reduced two- and one-particle density matrices*, Phys. Lett. A **105** (1984), 446–452.
- R. L. Frank, E. H. Lieb, R. Seiringer, and H. Siedentop, *Müller's exchange-correlation energy in density-matrix-functional theory*, Phys. Rev. A **76** (2007), 052517 ([arXiv:0705.1587](https://arxiv.org/abs/0705.1587)).
- R. Seiringer, *On the failure of subadditivity of the Wigner–Yanase entropy*, Lett. Math. Phys. **80** (2007), 285–288.
- H. Siedentop, *Two correlation scales in homogeneous density-matrix functionals: the Müller logarithm and the sharp Csányi–Arias asymptotics*, [arXiv:2611.18018](https://arxiv.org/abs/2611.18018) (preprint).
- Xiuzhi Yang, *A Unit-Nuclear-Charge Counterexample to the Müller Energy Lower-Bound Conjecture*, Zenodo, DOI [10.5281/zenodo.24884935](https://doi.org/10.5281/zenodo.24884935) (preprint).
- H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators with Application to Quantum Mechanics and Global Geometry*, Springer, 1987 (IMS localisation).
- E. P. Wigner and M. M. Yanase, *Information contents of distributions*, Proc. Natl. Acad. Sci. USA **49** (1963), 910–918.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
