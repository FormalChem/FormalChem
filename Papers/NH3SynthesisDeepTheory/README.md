# Ammonia Synthesis Deep Theory

Standard model suite for nitrogenase electron accounting, dynamic interfaces and non-CHE
barriers, subsurface exchange, apparent barriers of site ensembles, multimode isotope
effects, and a rational interval kernel with certified exclusion.

**Source.** This suite extends `Papers/NH3SynthesisMechanisms`. The four physical modules
(`NitrogenaseFeMoCo`, `DynamicInterfaceAndNonCHE`, `SubsurfaceAndDynamicEnsemble` and
`MultiModeKIE`) state their model assumptions in the `## ModelAssumptions` section of
their docstrings. `Common.lean` and `CertifiedIntervalKernel.lean` have no such section,
because they contain no chemical model. Every theorem is proved from those assumptions
together with the hypotheses in its signature.
The shared definitions are in `Papers/NH3SynthesisDeepTheory/Common.lean`. The public
statements are collected in `Papers/NH3SynthesisDeepTheory/Statement.lean`, 36 in total,
each under the name of the module theorem it forwards. No theorem refers to measured data.

## Shared definitions

`Common.lean` fixes the objects used by the interval kernel.

- `RatInterval` is a pair `lo hi : ℚ` with `valid : lo ≤ hi`. `InInterval I x` means
  `(I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)`.
- `RatBox n` is `Fin n → RatInterval`, and `InBox B x` means `InInterval (B i) (x i)` for
  every axis `i`.
- `dyadicScale k = 2 ^ k` in `ℚ`, positive by `dyadicScale_pos`. It is the divisor of the
  argument reduction in the exponential enclosure.
- `crossLT` and `ratLT` compare rationals by integer cross-multiplication with positive
  denominators. `crossLT_sound` and `ratLT_iff` (`ratLT a b = true ↔ a < b`) connect them
  to the order on `ℝ` and `ℚ`.
- `CertTree n k` is a binary tree. A `leaf` carries an observable index in `Fin k` and a
  rational interval. A `split` carries an axis in `Fin n`, a rational cut and two subtrees.
- `CertTree.Valid check` is defined by recursion on the tree from a root box. A leaf is
  valid when `check B j I` holds. A split is valid when the cut lies inside the parent
  interval on its axis, `(B i).lo ≤ c ≤ (B i).hi`, and both subtrees are valid on the
  boxes `CertTree.lower B i c` and `CertTree.upper B i c`. The child boxes are therefore
  fixed by the root box and the cuts, and a tree cannot omit part of an axis.

`DynamicInterfaceAndNonCHE.lean` reuses `singleBarrier`, `volcanoMinimum` and
`single_site_volcano_ceiling` from `Papers/NH3SynthesisMechanisms/VolcanoDecoupling.lean`,
and `ElementBalanced` from `Chemlib.Foundations.Stoichiometry`.

## Modules

| File | Role |
|---|---|
| `Common.lean` | `RatInterval`, `InInterval`, `RatBox`, `InBox`, dyadic scale, rational comparison, `CertTree` and `CertTree.Valid` |
| `NitrogenaseFeMoCo.lean` | Lowe–Thorneley electron balance, ATP floor, reductive-elimination thermodynamics, H₂ inhibition, D₂ to HD balance, ATP work window |
| `DynamicInterfaceAndNonCHE.lean` | Parabolic SEI supply, finite lithium inventory, Stark and pH shifted volcano minimum, bounded-field optimization, hydride-imide-amide balances, looping window, alkali work-function barrier |
| `SubsurfaceAndDynamicEnsemble.lean` | Subsurface steady states, isotope transient, apparent barrier of finite site ensembles with fixed and with inverse-temperature-dependent weights |
| `MultiModeKIE.lean` | Multimode zero-point product, single-temperature unidentifiability, Wigner ratio and its curvature, two- and three-temperature statements |
| `CertifiedIntervalKernel.lean` | Interval arithmetic soundness, rational Taylor enclosure of `exp` with dyadic reduction, one- and two-dimensional Krawczyk contraction, tree cover and joint multi-observable exclusion |
| `Statement.lean` | Public statements, one per result, each an explicit forward of the module theorem under the same name |

The public theorems live in the namespace `Papers.NH3SynthesisDeepTheory`. The module
theorems are one namespace deeper, for example
`Papers.NH3SynthesisDeepTheory.NitrogenaseFeMoCo`. The definitions in `Common.lean`,
including `dyadicScale`, are in `Papers.NH3SynthesisDeepTheory` itself. The `RatInterval`
operations (`add`, `sub`, `mul`, `inv`, `pow`, `taylor`) are in the subnamespace
`Papers.NH3SynthesisDeepTheory.RatInterval`, and `CertTree.Valid`, `CertTree.lower` and
`CertTree.upper` are in `Papers.NH3SynthesisDeepTheory.CertTree`. The interval-kernel
theorems, `expandedBand`, `separated`, `leafExcludes`, `Vec2`, `box2` and `rhoD` are in
`Papers.NH3SynthesisDeepTheory.CertifiedIntervalKernel`.

## Theorem mapping

Every row corresponds to one theorem in `Statement.lean`, listed in the order of that
file. The public declaration applies its module theorem by name, repeats the module
signature, and carries the same short name. The third column states the model
assumptions the theorem rests on. Hypotheses that appear in the signature are named in
the second column.

### A. Nitrogenase electron balance and H₂ elimination (6)

| Declaration | Statement and hypotheses | Model assumptions |
|---|---|---|
| `lt_mandatory_eight_electron_stoichiometry` | For `f ≥ 0`, `ltElectrons f = 8 + 2f` and `bioFE f = 6/(8 + 2f)`. Also `bioFE f ≤ 3/4`, `bioFE` is strictly antitone on `[0, ∞)`, and `bioFE f = 3/4` iff `f = 0`. | One N₂ gives two NH₃ at three electrons each, plus one obligatory H₂ at two electrons and `f` further H₂ equivalents. `f` is a nonnegative real. |
| `lt_atp_coupling_floor` | For `nATP ≥ 2`, `f ≥ 0` and `extra ≥ 0`, the total `nATP (8 + 2f) + extra` is at least `16`, with equality iff `nATP = 2`, `f = 0` and `extra = 0`. | The coupling cost is per transferred electron and the extra ATP cost is per N₂. |
| `re_oa_thermodynamic_rescue` | For all `ΔGre, ΔGbind`, `ΔGre + ΔGbind ≤ 0` iff `ΔGre ≤ -ΔGbind`. If `ΔGbind > 0` and `ΔGre ≤ -ΔGbind`, then `-ΔGbind < 0` and the net free energy is at most zero. | The net free energy is the sum of H₂ reductive elimination and N₂ binding. The reverse of elimination is oxidative addition of H₂ or D₂. |
| `re_oa_h2_inhibition_monotone` | For `pN₂, kf, kr, kcat > 0`, `n2Occupancy` lies in `(0,1)` at every `pH₂ > 0`. `turnover` is strictly antitone on `(0, ∞)` and tends to `0` as `pH₂ → ∞`. | Pre-equilibrium occupancy `kf pN₂ / (kf pN₂ + kr pH₂)` at fixed nitrogen pressure and fixed rate constants, with downstream turnover `kcat` times that occupancy. |
| `re_oa_d2_hd_stoichiometry_bound` | Given `re = 2 rD₂ + rOther`, `re = rHD + rOther`, `re > 0` and `rOther ≥ 0`: `rHD = 2 rD₂`, `rHD / re ≤ 1`, and `rHD / re = 1` iff `rOther = 0`. | D₂ + 2H⁺ + 2e⁻ → 2HD in protic solution. The two balances are hypotheses: the electron flux counted by D₂ consumption and by proton incorporation into HD. `rOther` collects every other electron sink. |
| `atp_conformational_ratchet_window` | For `W > 0`, `W ≤ 2 \|ΔGATP\|`, `F > 0` and `ΔGbare > 0`: `0 < W/F ≤ 2 \|ΔGATP\| / F`, and `ΔGbare - W < 0` iff `0 < ΔGbare ∧ ΔGbare < W`. | Usable work per electron `W` is capped by twice `\|ΔGATP\|` as a hypothesis. The redox shift is `W/F`. |

### B. Dynamic interface, non-CHE barriers and looping (8)

| Declaration | Statement and hypotheses | Model assumptions |
|---|---|---|
| `dynamic_sei_parabolic_flux_and_fe` | For `L₀, D, κ, c₀, α, A > 0`, `η ≥ 0` and `Kₕ, Kₙ ≥ 0`: `protonSupply` is strictly antitone on `[0, ∞)`, `instantaneousFE` along it is strictly increasing, stays strictly below `1/(1 + η)` at every `t ≥ 0`, and `ammoniaCurrent` along it is strictly antitone. | Thickness `L(t) = √(L₀² + 2Dt)`, supply `c(t) = c₀ / (1 + κ L(t))`, `FE(c) = 1/(1 + η + α c)` and current `A c / (1 + Kₕ c + Kₙ)`. Adsorption parameters are fixed and there is no extra LiH branch. |
| `finite_li_inventory_cumulative_fe_bound` | For `η ≥ 0`, `h ∈ [0,1)`, `0 < (1+η) QN`, `(1+η) QN ≤ Qtot` and `Qrec ≤ (1-h) QN`: `Qrec/Qtot ≤ (1-h)/(1+η)`, and strictly below `1/(1+η)` when `h > 0`. | Integrated charges. `h ∈ [0, 1)` is a lower bound on the unrecovered fraction of the integrated nitrogen charge `QN` (`h ≤ 1 - Qrec / QN`, encoded by `Qrec ≤ (1 - h) * QN`), rather than necessarily the exact unrecovered fraction. Ammonia recovered by hydrolysis of `Li₃N` contributes to `Qrec` and is not a loss. |
| `non_che_stark_ph_weighted_shift` | For `a₁, a₂ > 0`, `P.minimum E ΔpH` is the least value of `P.barrier E ΔpH` over all real descriptors, and equals `P.minimum 0 0 - μeff E - αeff E²/2 + ceff ΔpH`, where each effective coefficient is `(a₂ · first + a₁ · second)/(a₁ + a₂)`. | Two affine barriers with slopes `a₁` and `-a₂` and an unrestricted descriptor. Each intercept shifts by `-μE - αE²/2 + cΔpH` in common units. |
| `non_che_overpotential_common_mode_invariance` | For `a₁, a₂ > 0`, `P.floor U₀ eq E ΔpH = P.floor U₀ eq 0 0` for all `E, ΔpH` iff `μeff = μeq`, `αeff = αeq` and `ceff = ceq`. If both steps respond like the equilibrium (`P.first = eq` and `P.second = eq`), the invariance holds. | The floor is the equilibrium potential `U₀ + μeq E + αeq E²/2 - ceq ΔpH` plus the shifted volcano minimum. |
| `non_che_bounded_field_breakthrough_iff` | For `a₁, a₂ > 0` and `M > 0`, with `μ = μeff - μeq` and `α = αeff - αeq` on `D = [-M, M]` at `ΔpH = 0`: `f E - f 0 = -μE - αE²/2`. Case `α = 0`: a reduction exists iff `μ ≠ 0`, and the greatest reduction is `\|μ\| M`. Case `α < 0`: `f` is strictly convex on `D`, the unique minimizer is `max(-M, min(M, μ/\|α\|))`, and a reduction exists iff `μ ≠ 0`. Case `α > 0`: `f` is strictly concave on `D`, an endpoint `b ∈ {-M, M}` minimizes `f` over `D` with `f b < f 0` and `f 0 - f b = \|μ\| M + α M²/2`. In all cases a reduction exists iff `μ ≠ 0 ∨ 0 < α`. | The pH shift is zero and the field window is the finite interval `[-M, M]`. The floor is the quadratic of the previous row. For `α > 0` the theorem gives an endpoint minimizer and does not say which endpoint. |
| `hydride_imide_amide_stoichiometric_closure` | Every stage vector balances Li, N and H. `nitridation + imideHydrogenation = net`, and `1·nitridation + 2·amideFormation + 2·amideHydrogenation = net`, where `net` is N₂ + 3H₂ → 2NH₃. | Integer inventories only. Nitridation: 4LiH + N₂ → 2Li₂NH + H₂. Imide hydrogenation: 2Li₂NH + 4H₂ → 4LiH + 2NH₃. Amide formation: Li₂NH + H₂ → LiH + LiNH₂. Amide hydrogenation: LiNH₂ + H₂ → LiH + NH₃. |
| `chemical_looping_decoupling_window` | For any `ΔG₁, ΔG₂ : ℝ → ℝ → ℝ`, `max (ΔG₁ T₁ P₁) (ΔG₂ T₂ P₂) < 0` iff both are negative. | Logical equivalence (`max_lt_iff`) on two arbitrary stage free-energy functions evaluated at `(T₁, P₁)` and `(T₂, P₂)`. No inter-stage cycle work or thermodynamic coupling between the two stages is modeled, and the statement does not relate the sum of stage free energies to a single-condition reaction free energy. |
| `alkali_promoter_work_function_barrier_shift` | For `Φ, k, γ > 0`, `workFunctionShift Φ k` is strictly increasing and strictly concave on `[0,1]` with second derivative `-2kΦ/(1 + kθ)³ < 0`. `promotedBarrier E₀ γ Φ k` is strictly decreasing on `[0,1]`, at least `E₀ - γΦ/(1 + k)` there, with equality iff `θ = 1`. | Shift `Φ θ / (1 + kθ)` with a positive depolarization parameter `k`, and barrier `E₀ - γ · shift`. |

### C. Subsurface exchange and dynamic ensembles (6)

| Declaration | Statement and hypotheses | Model assumptions |
|---|---|---|
| `subsurface_steady_state_equilibrium_ratio` | For `kIn, kOut > 0` and `θs, θb ∈ (0,1)`, `kIn θs (1-θb) = kOut θb (1-θs)` iff `θb/(1-θb) = (kIn/kOut) · θs/(1-θs)`. | Surface and subsurface fluxes each need a vacancy at the destination. Steady state is zero net flux between the two layers at interior coverages. |
| `subsurface_steady_state_scale_invariance` | For `s > 0`, `steadyStates (s kIn) (s kOut) = steadyStates kIn kOut`. For every branch set and every observable `obs`, the image of `branch ∩ steadyStates` under `obs` is unchanged by the scaling. | The solution set is the flux equation on `ℝ × ℝ`, with no coverage or branch constraint imposed. No uniqueness is assumed. |
| `subsurface_transient_initial_slope_and_dilution` | For `Cs, r, J > 0`, `surfaceLabel Cs r J` and `baselineLabel Cs r` both have derivative `r/Cs` at `0`. For every `t > 0`, `surfaceLabel < baselineLabel`. `surfaceLabel` tends to `r/(r+J)` as `t → ∞`, and `r/(r+J) < 1`. | The subsurface reservoir stays unlabeled. The two curves are the closed forms `r/(r+J) · (1 - e^{-(r+J)t/Cs})` and `1 - e^{-rt/Cs}`. The theorem does not derive them from an ODE. |
| `dynamic_ensemble_apparent_ea_mean` | For finite nonempty `I`, `w i > 0` on `I` and any real `β`: `ensembleRate I w E β > 0`, the site probabilities sum to `1`, and `apparentEa (ensembleRate I w E) β = meanBarrier I w E β`, the probability-weighted mean of `E i`. | Rate `Σ w i · exp(-β E i)` over a finite ensemble with weights independent of `β` and fixed real barriers. `apparentEa R β` is `-d/dβ log R`. |
| `dynamic_ensemble_non_arrhenius_convexity` | Under the same hypotheses: `d/dβ apparentEa = -Var_p(E) ≤ 0` and `(log R)'' = Var_p(E) ≥ 0`, with each strict inequality iff `∃ i, j ∈ I, E i ≠ E j`. `log R` is convex on `ℝ` and strictly convex iff two active barriers differ. For every `c > 0`, `T ↦ apparentEa R (c/T)` is strictly increasing on `(0, ∞)` iff two active barriers differ. | The same finite ensemble with fixed positive weights. `Var_p` is the variance of `E i` under the site probabilities at `β`. |
| `dynamic_ensemble_temp_dependent_weight_shift` | For finite nonempty `I`, `w i β > 0` and `w i` differentiable at `β`: `variableRate I w E β > 0` and `apparentEa (variableRate I w E) β = Σ pᵢ Eᵢ - Σ pᵢ · w'ᵢ(β)/wᵢ(β)`, with `pᵢ` the site probabilities for the weights `wᵢ(β)`. | The weights are arbitrary functions of `β`. Only positivity and differentiability at the observation point are used. No model of how site density changes with temperature is assumed. |

### D. Multimode isotope effects (6)

| Declaration | Statement and hypotheses | Model assumptions |
|---|---|---|
| `multimode_zpe_product_factorization` | For any `M`, `ΔE : Fin M → ℝ` and `β`, `∏ exp(β ΔEᵢ) = exp(β Σ ΔEᵢ)`. If `M = 1`, the product equals the single factor `exp(β ΔEᵢ)`. | Independent harmonic modes with signed zero-point differences `ΔEᵢ`. |
| `multimode_single_temp_unidentifiable` | For arbitrary spectator modes `ΔE` and total anharmonic shift `anh`, with `Qt, β₀, p, K, r₀ > 0` and `ρ ∈ (0,1)`, there exist retained-mode shifts `δeq, δts` and scales `kd, ka` such that both channels have H rate `r₀` and H to D ratio `ρ`. In the pure channel the adsorption constants satisfy `KH/KD = R δeq` and, if `1 ≤ Qt`, `KD < KH`. In the assisted channel `kaH/ka = ρ`. | One temperature and one pressure. The pure channel (two vacant sites) shifts reciprocal H and D adsorption loads. The assisted channel keeps `K` and shifts the transition-state coefficient. A fixed tunneling ratio `Qt` multiplies the H rate in each channel. One signed retained mode and one positive scale are fitted per construction. |
| `wigner_tunneling_strict_gt_one_and_limit` | For `0 < cD < cH`, `wigner cH cD β > 1` for every `β > 0`, and `wigner cH cD` tends to `1` as `β → 0⁺`. | `wigner cH cD β = (1 + cH β²)/(1 + cD β²)`. |
| `wigner_log_second_deriv_exact_and_domain` | For `0 < cD < cH` and any `β`, `(ln wigner)''(β) = 2(cH - cD) · wignerMargin / ((1 + cH β²)² (1 + cD β²)²)`, with `wignerMargin = 1 - (cH + cD) β² - 3 cH cD β⁴`. The second derivative is positive iff `wignerMargin > 0`. The bound `cH β² < 1/3` is sufficient for positivity. | Same Wigner ratio. The exact curvature test is the margin. The `1/3` bound is a sufficient condition and is not equivalent to positivity. |
| `two_temperature_kie_linear_inversion` | For `β₁ ≠ β₂` and any `y₁, y₂`, the slope `ΔE = (y₂ - y₁)/(β₂ - β₁)` and intercept `logA = y₁ - ΔE β₁` fit both observations of `semiLogKIE`. Every pair `(a, e)` that fits both equals `(logA, ΔE)`. | Semiclassical `ln KIE = logA + ΔE β` with an intercept and an energy difference independent of temperature. No tunneling term. |
| `three_temperature_wigner_secant_separation` | For `0 < cD < cH`, `0 < wignerMargin cH cD βmax` and `0 < β₁ < β₂ < β₃ ≤ βmax`, the adjacent secant slopes of `semiLogKIE + logWigner` satisfy `slope(β₁,β₂) < slope(β₂,β₃)`. The adjacent slopes of `semiLogKIE` alone are equal. | Semiclassical line plus the Wigner log ratio. A positive margin at the endpoint `βmax` gives strict convexity of `logWigner` on `[0, βmax]`. |

### E. Certified interval kernel (10)

| Declaration | Statement and hypotheses | Model assumptions |
|---|---|---|
| `ratInterval_add_sound` | `InInterval A x` and `InInterval B y` give `InInterval (A.add B) (x + y)`. | Rational endpoints, exact addition of endpoints. |
| `ratInterval_sub_sound` | `InInterval A x` and `InInterval B y` give `InInterval (A.sub B) (x - y)`. | Endpoints `A.lo - B.hi` and `A.hi - B.lo`. |
| `ratInterval_mul_sound` | `InInterval A x` and `InInterval B y` give `InInterval (A.mul B) (x * y)`. | The enclosure is the minimum and maximum of the four endpoint products. |
| `ratInterval_inv_sound` | With `0 < A.lo ∨ A.hi < 0` and `InInterval A x`, `InInterval (A.inv h) x⁻¹`. | The interval excludes zero by hypothesis `h`. |
| `ratInterval_pow_sound` | For every `n : ℕ`, `InInterval A x` gives `InInterval (A.pow n) (x ^ n)`. | Even `n`, including `n = 0`, uses the distance to zero for the lower endpoint. Odd `n` uses the monotone endpoint powers. |
| `rat_exp_taylor_enclosure_sound` | For `x : ℚ`, `N, k : ℕ`, `0 < N` and `\|x / 2^k\| ≤ 1`, `InInterval ((RatInterval.taylor (x / dyadicScale k) N).pow (2 ^ k)) (Real.exp x)`. | `taylor z N` has endpoints `Σ_{m<N} z^m/m! ± \|z\|^N (N+1)/(N! N)`, from Mathlib `Real.exp_bound`. Argument reduction is `exp x = (exp (x/2^k))^(2^k)`. |
| `krawczyk_1d_root_exists_unique` | For `a < b`, `Y ≠ 0`, `q < 1` in `ℝ≥0`, a derivative `f'` of `f` within `[a,b]` at every point, `x ↦ x - Y f x` mapping `[a,b]` into itself, and `\|1 - Y f' x\| ≤ q` on `[a,b]`: `f` has exactly one zero in `[a,b]`. | The self-map and derivative-bound hypotheses are supplied by the caller. |
| `krawczyk_2d_normalized_contraction_sound` | For `Vec2 = Fin 2 → ℝ`, `D i > 0`, injective `Y`, `q < 1`, `HasFDerivAt f (J x) x` on `box2 m D`, the step `x - Y (f x)` mapping `box2 m D` into itself, and `rhoD (id - Y ∘ J x) D ≤ q` for every `x` in the box: `f` has exactly one zero in `box2 m D`. | `box2 m D = {x \| ∀ i, \|x i - m i\| ≤ D i}` is the physical box. `rhoD M D` is the larger of the two weighted row sums `rowBound M D i = Σ_j \|M i j\| D j / D i` of the physical derivative matrix. The proof conjugates by `diag D` into the unit sup-norm box and applies the contraction fixed-point theorem there. |
| `certTree_binary_split_cover_sound` | For `tree.Valid check B` and a leaf implication `check b j I → ∀ x, InBox b x → excluded x`, every `x` in `InBox B` satisfies `excluded x`. | Coverage is proved by induction on the tree: each point of a split box lies in the lower or the upper child. The tree, `check` and the leaf implication are premises. |
| `joint_multi_observable_certTree_falsification` | For a tree valid on `B` for `leafExcludes model bands`, with `bands j = expandedBand (obs j) (δ j)` and rational `δ j ≥ 0`: no `x` in `InBox B` has `model x j` inside `bands j` for all `j`. | A leaf supplies an observable index `j`, an interval `I` that encloses `model x j` for every `x` in the leaf box, and `separated I (bands j) = true`, a decidable rational comparison. The enclosure of `model` on each leaf box is a premise of the theorem. |

## Assumptions that the formalization fixes

- **D₂ to HD balance.** `re_oa_d2_hd_stoichiometry_bound` takes the two electron balances
  `re = 2 rD₂ + rOther` and `re = rHD + rOther` as hypotheses. The identity `rHD = 2 rD₂`
  follows from them by cancellation. The theorem does not derive either balance from a
  mechanism. `rOther` is a free nonnegative flux, so the bound `rHD / re ≤ 1` and its
  equality case restate that nothing beyond the other sinks reduces the HD share.
- **Bounded field optimum.** The window is the interval `[-M, M]` for a free `M > 0`, and
  the pH shift is fixed at zero. The sign of the net polarizability `α = αeff - αeq`
  selects the case. For `α < 0` the minimizer is the unconstrained vertex clipped to the
  window. For `α > 0` the floor is concave and the minimum over the window is at an
  endpoint, so a reduction always exists. The theorem fixes no value of `M`, and it makes
  no claim that an interface can sustain the field `M`.
- **Subsurface transient.** The labeled-fraction curves are given in closed form for an
  unlabeled subsurface reservoir. The theorem proves equal initial slopes, strict
  dilution at every positive time, and the limit `r/(r+J) < 1`. It does not derive the
  curves from rate equations.
- **Finite ensembles.** The index set is finite and nonempty, the weights are positive,
  and `β` is a free real variable in `exp(-β E)`. The apparent barrier is the negative
  logarithmic `β`-derivative of the total rate. Fixed weights give the mean barrier and a
  variance identity. Weights that depend on `β` add a correction from their logarithmic
  derivatives. The correction theorem requires positivity and differentiability at the
  observation point only, and it does not model how the weights arise.
- **Wigner ratio.** `wigner cH cD β = (1 + cH β²)/(1 + cD β²)` with `0 < cD < cH`. The
  curvature identity is exact for all `β`. Positive curvature is equivalent to a positive
  `wignerMargin`. The inequality `cH β² < 1/3` is only sufficient. The secant separation
  uses a positive margin at the right endpoint `βmax` of the temperature triple.
- **Single-temperature unidentifiability.** The statement is an existence result. At one
  temperature, one pressure and given spectator modes, a retained mode and a rate scale
  can be chosen separately in each channel to reproduce any target rate `r₀` and inverse
  ratio `ρ ∈ (0,1)`. It does not say which channel is realized by a given catalyst.
- **Hydride, imide and amide balances.** The closure is integer atom conservation and the
  two sums of stage vectors. The looping window theorem is `max_lt_iff` applied to the
  stage free energies. Neither adds energetic or kinetic content.
- **Rational Taylor enclosure and dyadic depths.** `rat_exp_taylor_enclosure_sound` holds
  at every depth `k : ℕ`, including `k = 0`, whenever the reduced argument satisfies
  `|x / 2^k| ≤ 1` and the order `N` is positive. The reduced argument bound is the only
  restriction. The enclosure is the `2^k`-th interval power of the Taylor interval for
  `exp (x / 2^k)`.
- **Physical two-dimensional box.** In `krawczyk_2d_normalized_contraction_sound`, the box
  `box2 m D`, the derivative `J`, the self-map and the weighted row bound `rhoD ≤ q` are
  all stated for points of the physical box. The proof passes to normalized coordinates
  `u = D⁻¹ (x - m)` in the unit sup-norm ball internally. A caller supplies no
  normalized quantities. Existence and uniqueness of the zero follow from these
  hypotheses.
- **Certificate premises and proved coverage.** The suite proves that a valid binary
  split tree covers its root box, and that valid leaf data exclude every point of that
  box. The tree, the per-leaf enclosure `∀ x ∈ b, model x j ∈ I`, the observation
  intervals and the Krawczyk hypotheses are premises. Lean constructs no tree and no
  enclosure, and the suite instantiates `model` with no ammonia-synthesis rate law. The
  rational comparison `separated` is decidable. A concrete certificate has to discharge
  these premises separately.

## Verification

The suite is compiled with Lean 4.36.0 through the repository `lake` project. Run the
block from the repository root. The final command checks, for each of the 36 names
extracted from `Statement.lean`, that it is a theorem defined in
`Papers.NH3SynthesisDeepTheory.Statement` and that its axioms are among
`propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`,
`Lean.ofReduceBool` or `Lean.trustCompiler`.

```bash
set -euo pipefail

lake build Papers.NH3SynthesisDeepTheory.Statement

mapfile -t names < <(
  sed -nE 's/^theorem ([A-Za-z0-9_]+).*/Papers.NH3SynthesisDeepTheory.\1/p' \
    Papers/NH3SynthesisDeepTheory/Statement.lean
)
test "${#names[@]}" -eq 36

scripts/verify_axioms.sh --profile standard_only \
  Papers.NH3SynthesisDeepTheory.Statement "${names[@]}"
```

## Not formalized

- Any quantitative comparison with measured rates, efficiencies, ATP consumption,
  isotope effects or catalyst-specific energetics. No experimental result is modeled or
  reproduced.
- The kinetics of the Lowe–Thorneley cycle, the electronic structure of FeMoCo, and the
  origin of the free energies `ΔGre`, `ΔGbind`, `ΔGbare` and `ΔGATP`.
- Derivation of the SEI growth law and of the proton supply, lithium inventory dynamics,
  ion transport, and the rate equations behind the subsurface isotope transient.
- The electronic origin of the response coefficients `μ`, `α` and `c`, the magnitude of
  an attainable interfacial field, and field-dependent solvation.
- Stage free energies, temperature and pressure dependence of the looping stages, and the
  inter-stage thermal and compression work.
- The physical origin of the work-function shift and the alkali coverage kinetics. The
  shift formula is a definition, and `k = 0` is outside the stated hypotheses.
- Surface to subsurface diffusion beyond a two-state vacancy-gated flux, and any
  coupling of that flux to a rate law.
- Models of how site density or site weights depend on temperature, such as surface
  premelting. The weight-shift theorem takes the weight functions as given.
- Anharmonic and tunneling models beyond a fixed tunneling ratio and the Wigner ratio,
  mode assignment, and fits of isotope data. The two- and three-temperature statements
  are exact algebra and curvature results.
- Construction or external checking of certificate trees and interval enclosures for any
  rate model, generators of Krawczyk hypotheses, outward rounding, enclosures of
  functions other than `exp`, and Krawczyk contraction in dimension three or higher.
