# Ammonia Synthesis Mechanisms

Standard model suite for five mechanism families in thermal-catalytic and electrochemical
ammonia synthesis.

**Source.** This suite formalizes a standard model whose families are defined here. Each
family has its own rate law and its own assumptions, and every theorem is proved from
those assumptions. The shared definitions are in
`Papers/NH3SynthesisMechanisms/Common.lean`. The mechanism assumptions of each family
are stated in the module docstring of its file. The public statements are collected in
`Papers/NH3SynthesisMechanisms/Statement.lean`, 39 in total, each under the name of the
module theorem it forwards.

## Shared definitions

`Common.lean` fixes the objects used throughout.

- `ModelAssumptions` is the equilibrium branch. It carries a positive dissociative
  adsorption constant `K`, an interaction parameter `a` with `-4 < a`, an interior
  coverage `θ p ∈ (0,1)` for every `p > 0`, differentiability of `θ`, and the
  Fowler–Guggenheim equilibrium condition
  `log √(K p) = logActivity a (θ p)`.
- `reactionOrder r p` is the point elasticity of a positive rate with respect to
  pressure.

  ```
  reactionOrder r p = p · d/dp log r(p)
  ```

  It is the order in the corresponding pressure. `reactionOrder_of_hasDerivAt` rewrites
  it as `p · (v / r p)` at a point where `r` has derivative `v` and positive value.
- The two single-site rates are `dissRate = A (1-θ)² e^{-b θ}` (two vacant sites) and
  `assistedRate = A θ (1-θ) e^{-b θ}` (one vacant and one occupied site). Here `A` is a
  positive rate prefactor and `b` is a transition-state interaction coefficient,
  distinct from the equilibrium interaction parameter `a`. The order functions `diss`
  and `assisted` are shared by the exact order theorems and the separation bounds.
- `langmuir_branch_exists` and `modelAssumptions_nonempty` record that the branch
  family is nonempty. Every positive `K` gives the `a = 0` Langmuir member.

## Modules

| File | Role |
|---|---|
| `Common.lean` | Order functional, `ModelAssumptions`, `dissRate`, `assistedRate`, order functions |
| `FrumkinTemkin.lean` | Fowler–Guggenheim equilibria, coverage cap, pure and assisted orders, Temkin site average |
| `VolcanoDecoupling.lean` | Affine barriers, volcano minimum, CHE limiting potential, bifunctional minimax and series TOF |
| `MvKDegeneracy.lean` | Vacancy odds, order triple `(α, β, γ)`, branch matching, pinned-vacancy transient |
| `ElectroLiSEI.lean` | Competitive Langmuir fluxes, loss ratio and share, FE ceiling, LiH branch, lithium phase window |
| `FalsificationKernel.lean` | Interval witnesses, box-cover exclusion, order-gap bound, single-mode isotope ratios, `RetainedMode`, `CleavageFit` |
| `Statement.lean` | Public statements, one per result, each an explicit forward of the module theorem under the same name |

The public theorems live in the namespace `Papers.NH3SynthesisMechanisms`. The module
theorems are one namespace deeper, for example
`Papers.NH3SynthesisMechanisms.FrumkinTemkin`.

## Theorem mapping

Every row corresponds to one theorem in `Statement.lean`. The public declaration applies
its module theorem by name, repeats the module signature, and carries the same short
name. The mapping therefore cites one public entry point per result.

### A. Frumkin equilibria and hydrogen orders (7)

| Declaration | Statement and hypotheses |
|---|---|
| `frumkin_equilibrium_exists_unique` | For `K > 0` and `a > -4` there is a branch with `M.K = K` and `M.a = a`, and at every `p > 0` and `x ∈ (0,1)` the condition `log √(K p) = logActivity a x` holds exactly when `θ p = x`. The coverage is unique at each positive pressure. |
| `frumkin_coverage_cap_iff` | For `p > 0` and `t ∈ (0,1)`, `θ p ≤ t` exactly when `K p ≤ (t/(1-t) · e^{a t})²`. |
| `frumkin_strict_slope_and_log_deriv` | `logActivity a` is strictly increasing on `(0,1)` iff `a ≥ -4`. At `a = -4` its derivative vanishes at `x = 1/2`. Its derivative is positive at every interior `x` iff `a > -4`. In addition `p · θ'(p) = θ(1-θ) / (2(1 + a θ (1-θ))) > 0`. |
| `frumkin_pure_dissoc_order_exact` | The order of `A (1-θ)² e^{-b θ}` is `diss(θ, a, b)`. When `a = b = 0` the coverage is the Langmuir isotherm at `√(K p)` and the order is `-θ`. |
| `frumkin_pure_dissoc_order_interval_bounds` | Three regimes. For `a ∈ [0,W]` and `b ∈ [0,B]`, `-(1 + B/8) < order < 0`. For `b ≥ -2`, `order < 0`. For `a ∈ [-W,W]` and `b ∈ [-B,B]` with `W < 4` and `B > 2`, `order ≤ (B-2)² / (8B(1 - W/4))`. |
| `frumkin_h_assisted_order_exact_and_ceiling` | The order of `A θ (1-θ) e^{-b θ}` is `assisted(θ, a, b)`, which equals `1/2 - θ (2 + (a+b)(1-θ)) / (2(1 + a θ (1-θ)))`. It is strictly below `1/2` when `a ≥ 0` and `a + b ≥ 0`. |
| `temkin_heterogeneous_pure_dissoc_order_neg` | For continuous `A ≥ 0` on `[0,1]` that is positive at some rank, the site average `∫₀¹ A(s)(1-θ_s)² ds` is positive, has derivative `-∫₀¹ A(s)(1-θ_s)² θ_s ds / p` at `p`, and has negative order. Every local distribution has interior occupancy. |

### B. Single-site and bifunctional scaling (5)

| Declaration | Statement and hypotheses |
|---|---|
| `single_site_volcano_ceiling` | For `a₁, a₂ > 0`, `volcanoMinimum a₁ a₂ b₁ b₂ ≤ max(a₁ x + b₁, -a₂ x + b₂)`, with equality exactly at `x = (b₂-b₁)/(a₁+a₂)`. The affine ceiling has a unique minimizer. |
| `electrochemical_che_overpotential_floor` | If `-(a₁+a₂) Ueq < a₂ b₁ + a₁ b₂`, the CHE overpotential `Ueq + volcanoMinimum` is positive and every descriptor gives an overpotential at least this value. The limiting potential is `-singleBarrier`, read as one transferred electron per limiting step. |
| `bifunctional_minimax_and_breakthrough_iff` | For `γ > 0`, `dualMinimum` is the least value attained by the bifunctional ceiling, and some pair beats the single-site minimum iff both transfer offsets `δ₀, δ₁` lie strictly below it. |
| `bifunctional_tof_general_comparison` | With positive `a₁, a₂`, positive prefactors `A₁, A₂, Atr` and positive `R, T`, the explicit `optimal_tof` is the greatest two-step TOF over the descriptor. The three-step TOF exceeds it iff the three-step waiting time is below the reciprocal of that maximum. |
| `bifunctional_tof_beats_sabatier_peak_symmetric` | With equal slopes and a common prefactor `A`, the two-step peak is `A e^{-V/RT}/2`. If the barrier saving `V - dualMinimum` exceeds `R T log(3/2)` at a minimax pair, the pair's TOF is strictly larger. |

The overpotential floor is a thermodynamic bound on the CHE pathway. The two TOF
comparisons add series kinetics with positive Arrhenius prefactors, and they quantify
turnover of the two-step and three-step cycles.

### C. Lattice vacancies and isotope exchange (5)

| Declaration | Statement and hypotheses |
|---|---|
| `mvk_vacancy_equilibrium_orders` | With `k, K, n, p, a > 0`, `m ∈ ℕ`, a positive natural `ν` and a surface factor `ψ` regular at `(p, a)`, the vacancy fraction lies in `(0,1)` and `α = 1`. The orders are `β = m/2 + (3ν/2)(1-vacancy) + bψ` and `γ = -ν(1-vacancy) + gψ`, with `β - m/2 - bψ ∈ (0, 3ν/2)` and `γ - gψ ∈ (-ν, 0)`. |
| `mvk_order_elimination_invariant` | For `m ∈ ℕ` and positive natural `ν`, `β + (3/2) γ = m/2 + bψ + (3/2) gψ`, so the vacancy term cancels. |
| `mvk_m0_m1_matched_beta_gamma_gap` | The `m = 0` and `m = 1` fits share the rate, the nitrogen order `α = 1` and the hydrogen order `β` exactly when `β - bψ ∈ (1/2, 3ν/2)`. Equal hydrogen orders force `γ₁ - γ₀ = 1/3`, and disjoint symmetric error intervals need `δ < 1/6`. |
| `mvk_m0_shared_kv_identity` | Two direct branches have identical `(α, β, γ)` at every positive `(n, p, a)` iff `K₁ = K₂`. |
| `mvk_prereduced_transient_nier_separability` | Both channels exchange at positive `p`. As `p → 0⁺` the `m = 0` direct-splitting channel tends to `η k₁ n φ₀^ν > 0` while the `m = 1` channel tends to `0`, for `φ₀ ∈ (0,1)` and `η ∈ (0,1]`. The exchange count `nier` is `η` times the pinned cleavage rate, so this is an exchange statement at fixed vacancy fraction. |

The exponent `ν` counts the vacancy power in the rate and is a positive natural number.
The cases `ν = 1` and `ν = 2` give single-vacancy and double-vacancy refill, with order
windows `(0, 3/2)` and `(-1, 0)`, and `(0, 3)` and `(-2, 0)`.

### D. Faradaic efficiency and lithium phases (15)

| Declaration | Statement and hypotheses |
|---|---|
| `sei_fe_from_fluxes` | For `η ≥ 0`, `e > 0` and `c > 0` the ammonia flux is positive and `FE = 1 / (1 + η + (hCoeff/(3 nCoeff)) c e)`. The site-balance denominator `1 + KH c e + KN aN` depends on `c`, and its common factor cancels from the ratio at positive feed. |
| `aqueous_her_suppression_and_sei_threshold` | With zero loss and `ε ∈ (0,1)`, both thresholds are positive and sharp. `FE < ε` iff `c` exceeds `threshold e ε`, and `1 - ε < FE` iff `c` is below `threshold e (1-ε)`. |
| `loss_ratio_and_share_from_fluxes` | For positive `F, rNH3, rLoss`, with both fluxes counted at `3F`, `jLoss/jN = rLoss/rNH3` and `jLoss/(jN + jLoss) = lossShare (rLoss/rNH3)`. |
| `loss_ratio_to_share` | For `η > 0`, `lossShare η ∈ (0,1)`, `lossRatio (lossShare η) = η`, and `1/(1+η) = 1 - lossShare η`. |
| `loss_share_to_ratio` | For `f ∈ (0,1)`, `lossRatio f > 0` and `lossShare (lossRatio f) = f`. |
| `li_sei_parasitic_fe_supremum` | For `η > 0` and `e > 0`, `1/(1+η)` is the least upper bound of the FE over `c > 0`, approached as `c → 0⁺`. Every positive-feed FE is strictly below it and the ammonia flux tends to `0`. |
| `sei_ceiling_requires_vanishing_flux` | Any positive-feed sequence whose FE tends to `1/(1+η)` has `c → 0⁺` and ammonia flux tending to `0`. |
| `sei_loss_disjoint_threshold` | `1/(1+η) < 94/100`, `η > 3/47` and `lossShare η > 6/100` are pairwise equivalent, and `[0, 1/(1+η)]` is disjoint from `[94/100, 1]` exactly when `η > 3/47`. |
| `sei_six_percent_ratio_overlap` | At `η = 6/100`, `lossShare = 3/53`, the least upper bound `50/53` exceeds `94/100`, the two closed intervals overlap, and some `c > 0` gives `FE ∈ (94/100, 1)`. |
| `sei_critical_ratio_endpoint` | At `η = 3/47`, `lossShare = 6/100` and the bound is `94/100`. The closed envelope `[0, 94/100]` and the band `[94/100, 1]` meet at the single point `94/100`. Every positive-feed FE is strictly below `94/100`, so the FE image over `c > 0` is disjoint from `[94/100, 1]`. |
| `sei_eight_percent_ratio_disjoint` | At `η = 8/100`, `lossShare = 2/27 > 6/100` and the bound `25/27` is below `94/100`. The closed envelope and the band `[94/100, 1]` are disjoint. |
| `lih_competing_branch_fe_ceiling` | With `vN = 3 F rNH3`, `vLiH = 2 F rLiH` and `fraction ∈ (0,1]`, the LiH-branch FE is at most `vN/(vN + fraction·vLiH) = 1/(1 + fraction·vLiH/vN) < 1`. Nonnegative `rH2` and `η ≥ 0` only lower it further. |
| `lih_fe_ceiling_strict_anti` | If the LiH to nitrogen electron ratio is strictly increasing in `c`, the normalized LiH-branch ceiling is strictly decreasing in `c`. |
| `underpotential_window_width` | For alloy activity in `(0,1)`, the Nernst window `equilibrium a - equilibrium 1 = (RT/F) log(1/a)` is positive. |
| `bulk_li0_vs_underpotential_alloy_separability` | The hypotheses are `0 < kAlloy`, `0 < aN`, `0 < c`, zero initial inventory, `jBulk ≥ 0`, `0 < jBulk + jBulkSide`, `jAlloySide ≥ 0`, a full iR-corrected history `effective t ∈ (E(1), E(a))` on `[0, duration]`, and the bulk condition that `0 < jBulk` requires a positive inventory or an excursion to `effective t ≤ E(1)`. Under these conditions the bulk current is `0`, the alloy current is positive, the bulk FE is `0`, and the alloy FE is larger. |

### E. Exclusion, order separation and isotope ambiguity (7)

| Declaration | Statement and hypotheses |
|---|---|
| `rat_disjoint_witness_sound` | Rational endpoints with `hi < yL` or `yH < lo` give disjoint real closed intervals. |
| `box_cover_contrapositive_falsification_linear` | A finite box cover of the domain, a per-box rational enclosure of the model, and an additive separation `H + δ < yL` or `yH < L - δ` exclude the observation interval for every domain point and every additive error `e` with `abs e ≤ δ`. |
| `box_cover_contrapositive_falsification_log` | This is the exclusion statement for multiplicative errors. Rational `fLo, fHi` enclose `exp(±δ)`, each `L` has a positive lower bound, and a multiplicative separation gives exclusion for every factor `exp(e)` with `abs e ≤ δ`. |
| `robust_low_pressure_order_separation_bound` | For `0 < x ≤ t < 1/2`, `a ∈ [0,A]`, `b ∈ [0,B]`, `z ∈ (0,1)`, `c, d ≥ 0` and `1 - 2t - B t (1-t) > 0`, `orderGapBound t A B > 0`, the assisted order is at least that bound, the pure order is negative, and the gap exceeds the bound. |
| `uniform_low_pressure_gap_iff` | A positive uniform gap between the assisted and the pure order over that region exists iff `1 - 2t - B t (1-t) > 0`, for `0 < t < 1/2`, `A ≥ 0` and `B ≥ 0`. |
| `harmonic_ratio_realization` | For `0 < H < D`, `T > 0` and any `κ > 0`, a single retained harmonic mode realizes the zero-point factor `κ`. The factor `κ > 1` gives a softened product mode with KIE `> 1`, and `κ < 1` a stiffened mode with KIE `< 1`. The ground-state ratio equals `κ` exactly. The full harmonic quotient at fixed temperature retains only the direction of each inequality. |
| `single_point_inverse_kie_unidentifiable_zpe` | At one positive feed `(n,p)`, every target rate `r₀ > 0` and inverse H to D ratio `ρ ∈ (0,1)` are realized together by the pure and the assisted channel of one `CleavageFit`, with `H/D = r_H/r_D = ρ`. The shifts act on `K_H` (`K_H/K_D > 1`) and on `k_a` (`k_a/k_aD = ρ`) respectively. |

## Assumptions that the formalization fixes

- **Interior Fowler–Guggenheim branch.** The field `interaction : -4 < a` is a hypothesis
  of the record. It yields a strictly positive derivative of `logActivity a` at every
  interior coverage, and `frumkin_strict_slope_and_log_deriv` uses it for everywhere
  positive slopes. The critical value `a = -4` enters only the monotonicity clause
  `a ≥ -4`, where the function is still strictly increasing and the tangent is horizontal
  at half coverage. Interior equilibrium exists at each positive pressure for every
  interaction value. `frumkin_coverage_cap_iff` reads its bound through the record field.
- **Temkin averaging is continuous.** The heterogeneous rate is an integral over a
  continuous rank weight `A(s)` with a continuous positive affinity `K(s)`. The weight may
  vanish on a subinterval and must be positive at one rank. No theorem covers a discrete
  site ensemble, a finite-site distribution or a site-blocking model.
- **One electron per CHE step.** `singleBarrier` is the larger of two affine descriptor
  energies and `limitingPotential` is its negative. The potentials are in volts with one
  transferred electron per limiting step. This module adds no kinetic content to either
  quantity, and the overpotential floor is a bound on that thermodynamic pathway.
- **Series kinetics for TOF.** `singleTOF` is the Mars–van Krevelen series rate of two
  irreversible steps with positive constant Arrhenius prefactors. `dualTOF` is the
  reciprocal of a three-step waiting time. The prefactors carry no coverage or potential
  dependence.
- **Vacancy odds and refill order.** The vacancy fraction is `coverage K (√p³ / a)`, the
  Langmuir coverage of the odds `K √p³ / a`. The exponent `m` in `√p ^ m` is a natural number and
  the vacancy power `ν` is a positive natural number, so `m = 0` and `m = 1` are both
  available and `ν ≥ 1` holds. The surface factor `ψ` is positive with both partial
  derivatives at the operating point. The nitrogen order `α = 1` is exact in this model.
- **Fixed Butler–Volmer factors.** The forward Butler–Volmer prefactors and the
  adsorption constants are fixed as the proton activity `c` varies. The site-balance
  denominator `1 + KH c e + KN aN` still depends on `c` through its hydrogen term. This
  dependence is common to both fluxes at positive supply and cancels from `seiFE`, which
  is why the ceiling and threshold results hold. One nitrogen turnover yields two ammonia
  molecules, at three electrons per NH₃ and two per H₂. The loss current is proportional
  to the nitrogen current, and `lossShare` refers to those two currents. The hydrogen
  current enters as a separate denominator term.
- **The FE ceiling is a least upper bound.** `1/(1+η)` is approached only as `c → 0⁺`,
  where the ammonia flux also vanishes. Every positive-feed FE is strictly below it, and
  `sei_ceiling_requires_vanishing_flux` states that any sequence reaching the ceiling
  loses all throughput. No theorem asserts an attained ceiling.
- **Rational endpoints.** `6/100`, `3/47`, `8/100` and the band edge `94/100` are fixed
  rational constants chosen once in this suite. The theorems locate where the closed
  envelope `[0, 1/(1+η)]` meets `[94/100, 1]`. At `η = 3/47` the two closed intervals share
  the single point `94/100`, while the FE image over positive `c` stays strictly below
  `94/100` and is therefore disjoint from the band. These numbers are not fitted to any
  dataset.
- **LiH stoichiometry.** Two electrons per LiH and three per ammonia. `fraction ∈ (0,1]`
  is the irreversible part of the LiH current charged against nitrogen. `lihFE` keeps the
  H₂ current and the nitrogen-scaled loss as separate denominator terms, so the ceiling
  formula omits both.
- **Pre-existing lithium and alloy kinetics.** The alloy branch is a six-electron Butler–Volmer factor
  below `E(a)` with a positive rate constant `kAlloy`. The separation theorem carries the
  following hypotheses, all explicit in its signature. The initial inventory is zero,
  `jBulk ≥ 0` and `jBulk + jBulkSide > 0`. The bulk condition `hrequires` states that a
  positive bulk current needs a positive initial inventory or an excursion to an
  effective potential at most `E(1)`. The history `hhistory` places the full iR-corrected
  potential inside `(E(1), E(a))` for the whole duration. The parameters `kAlloy`, `aN`
  and `c` are positive, and the alloy side current is nonnegative and finite. The
  thermodynamic window width is independent of `kAlloy`.
- **Box covers are external premises.** In the falsification kernel, the finite cover, the
  per-box rational enclosure and the separation are hypotheses. Lean proves the
  implication to exclusion. It constructs no cover, and it verifies no external envelope,
  interval-arithmetic certificate or measurement. The rational witness lemma handles the
  endpoint bookkeeping only.
- **Single retained harmonic mode.** The isotope results use one retained harmonic mode
  per direction and its zero-point factor `zpeKIE`, together with the ground-state rate
  `groundRate`. They are existence statements about fits. A single operating point cannot
  separate the two channels' shifts, and force constants realize both directions. The
  statements say nothing about a particular catalyst or about a measured isotope effect.

## Verification

The suite is compiled with Lean 4.36.0. Run the block from the repository root. `F` must
name a prebuilt checkout of the same FormalChem revision, also built with Lean 4.36.0.
The loop compiles the seven modules in dependency order into a temporary directory that
is prepended to `LEAN_PATH`, and removes it on exit.

```bash
set -euo pipefail

: "${F:?set F to a prebuilt FormalChem checkout built with Lean 4.36.0}"
test -d "$F/.lake/build/lib/lean"
lean --version | grep -F 'version 4.36.0' > /dev/null

P=Papers/NH3SynthesisMechanisms
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/$P"
export LEAN_PATH="$tmp:$F/.lake/build/lib/lean$(printf ':%s' "$F"/.lake/packages/*/.lake/build/lib/lean)"

for m in Common FrumkinTemkin VolcanoDecoupling MvKDegeneracy ElectroLiSEI FalsificationKernel Statement; do
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$tmp/$P/$m.olean" "$P/$m.lean"
done
```

## Not formalized

- Any quantitative comparison with measured rates, catalyst-specific energetics or
  reactor performance. No experimental result is modeled or reproduced.
- The electronic-structure origin of the scaling slopes and offsets `a₁, a₂, b₁, b₂, γ,
  δ₀, δ₁`, and any ab initio energy or scaling relation behind them.
- Coverage-dependent solvation, double-layer and field corrections.
- Discretization of the Temkin sites, heterogeneity beyond a continuous rank weight, and
  lateral interactions beyond the mean-field Fowler–Guggenheim form.
- Multi-mode or anharmonic zero-point energies, tunneling, and full Bigeleisen–Mayer
  partition functions. The isotope results cover a single retained harmonic mode.
- SEI growth kinetics, time-dependent lithium inventory, and ion transport. The
  efficiency statements are algebraic at a fixed proton activity.
- Explicit construction, checking or certification of the box covers and enclosures used
  by the falsification kernel.
- Reactor-level mass and energy balances, gas-phase thermodynamics of N₂/H₂/NH₃
  mixtures, and heat or mass transport.
