# Machine-Verified Strict Convexity of the $n$-Component NRTL Gibbs Energy: A Complete Derivation

*A GitHub-readable derivation companion to [`paper/main.tex`](paper/main.tex) and the Lean 4 modules [`Defs.lean`](Defs.lean), [`Wilson.lean`](Wilson.lean), [`TsubokaKatayama.lean`](TsubokaKatayama.lean), [`RegularSolution.lean`](RegularSolution.lean) and [`NRTL.lean`](NRTL.lean).*

## Executive Summary

A single-phase feed of composition $z$ is thermodynamically stable if and only if the molar Gibbs energy of mixing $g$ lies on or above its own tangent plane at $z$ everywhere on the composition simplex; the tangent-plane distance (TPD) measures the gap. Deciding stability is therefore a global, nonconvex minimization, and for the NRTL activity-coefficient model the rational structure of the excess energy makes the curvature awkward to control.

This suite proves, and checks in the Lean 4.36.0 kernel, that two scalars read off the tabulated matrices in $O(n^{2})$ arithmetic decide the question outright. Writing $d$ for a denominator oscillation measure and $b$ for a $\tau$-weighted oscillation measure, the kernel theorem [`PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound`](NRTL.lean#L344) establishes that, whenever every matrix entry is positive, a per-entry predicate [`NRTLConvexityBound`](NRTL.lean#L249) holds, and the strict inequality
$$2(1+d)\,b<1$$
is satisfied, the molar NRTL Gibbs energy is strictly convex on the open composition simplex. From that single fact follow the absence of any finite phase split ([`PhaseEqThermo.nrtl_no_phase_split_of_bound`](NRTL.lean#L368)) and the absence of any interior common-tangent equilibrium ([`PhaseEqThermo.nrtl_no_common_tangent_of_bound`](NRTL.lean#L374)), for any number of components.

Three qualifiers are part of the statement and not of its presentation: the conclusion is asserted on the **open** simplex, under a **strict** inequality, and as a **sufficient and not necessary** condition. The criterion's failure carries no information. To make that precise the suite also proves, by a purely analytic argument with no numerical input, that at physical parameters $\alpha=1/5$, $\tau=5\log 2$ — where the criterion fails by an order of magnitude — the model has a genuine three-liquid equilibrium ([`PhaseEqThermo.nrtl_symmetric_strict_LLLE`](NRTL.lean#L632)).

The development is five modules carrying **106 public theorems**, all registered individually in [`formalization.yaml`](../../formalization.yaml) under the id `Conjecture-PhaseEq-NRTL-Wilson`, all with the axiom profile `standard_only` (`{propext, Classical.choice, Quot.sound}`), with no `sorry`, `admit`, user `axiom` or `native_decide`. Alongside NRTL, the suite verifies the Wilson equation (unconditional strict convexity and a closed-form TPD), the Tsuboka–Katayama volume correction (equal-volume degeneracy and a binary witness where convexity breaks) and the regular ternary solution (spinodal identity, global positive-definiteness criteria, Meijering's interior island, the symmetric threshold chain and parameter-only coexistence criteria). This document reconstructs the mathematics behind each result and anchors every step to the Lean declaration that verifies it.

## 1. Thermodynamic Phase-Equilibrium Problem Statement

Fix $n\ge 2$ components. A composition is a vector $x\in\mathbb{R}^{n}$ with strictly positive entries summing to one; the set of such vectors is the open composition simplex
$$\Delta^{n-1}_{\circ}=\Big\{x\in\mathbb{R}^{n} : x_i>0\ \text{for all } i,\ \textstyle\sum_i x_i=1\Big\},$$
formalized as [`OpenSimplex`](Defs.lean#L17), with the ambient positive orthant [`PosOrthant`](Defs.lean#L15). Both are convex sets ([`PhaseEqThermo.convex_openSimplex`](Defs.lean#L28), [`PhaseEqThermo.convex_posOrthant`](Defs.lean#L19)). The simplex is kept **open** throughout: the ideal entropy term $\sum_i x_i\log x_i$ has a derivative $1+\log x_i$ that diverges to $-\infty$ as a component vanishes, so boundary compositions need separate limiting arguments and every theorem here concerns strictly positive compositions.

Given a molar Gibbs energy of mixing $g$ on the simplex and a chemical-potential field $\mu$, the tangent-plane distance admits two equivalent forms,
$$\mathrm{TPD}_\mu(x;z)=\sum_i x_i\big(\mu_i(x)-\mu_i(z)\big),\qquad
\mathrm{TPD}_{\nabla g}(x;z)=g(x)-g(z)-\sum_i(\partial_i g)(z)(x_i-z_i),$$
which are [`tpdFromChemPot`](Defs.lean#L34) and [`tpdFromGrad`](Defs.lean#L37). When the field satisfies the Euler identity $g(w)=\sum_i w_i\mu_i(w)$ on the positive orthant, the two forms coincide: this is [`PhaseEqThermo.tpdFromGrad_eq_tpdFromChemPot`](Defs.lean#L40), the formal licence for switching between the gradient form used in numerical codes and the chemical-potential form used in the theory. For every model in this suite $\mu=\nabla g$, so both forms equal the physical TPD.

A feed $z$ is **unstable** when it can lower its Gibbs energy by splitting into several phases. A $k$-phase split is a tuple of weights $\alpha_r>0$ summing to one and phases $p_r\in\Delta^{n-1}_{\circ}$ with mass balance $\sum_r\alpha_r p_r=z$, at least two phases distinct, and mixed energy no greater than the feed energy, $\sum_r\alpha_r g(p_r)\le g(z)$ (the inequality is non-strict, so an equal-energy split counts); this is [`IsPhaseSplit`](Defs.lean#L48). A **common-tangent equilibrium** is a pair of distinct interior compositions with equal chemical potentials and globally nonnegative TPD, the predicate [`IsCommonTangentEquilibrium`](Defs.lean#L54).

The pivot that converts a curvature statement into a statement about equilibria is [`PhaseEqThermo.StrictConvexOn_no_phase_split`](Defs.lean#L58): if $g$ is strictly convex on $\Delta^{n-1}_{\circ}$, then no phase split of any composition into any finite number of phases exists. Its proof is one line of mathematics — a nontrivial convex combination of distinct phases lies strictly below the chord, contradicting $\sum_r\alpha_r g(p_r)\le g(z)$ — and every "no phase split" corollary below is an instantiation of it. The computational problem this suite addresses is therefore: **certify strict convexity of $g$ cheaply, directly from the tabulated parameters, without any eigenvalue computation, root finding or iteration.**

## 2. Explicit Model Assumptions & Scope Boundaries

**Models.** Four Gibbs-energy models appear, each a definition in its module.

- **NRTL** ([`nrtlGmix`](NRTL.lean#L30)): with $G_{ij}=\exp(-\alpha_{ij}\tau_{ij})$ ([`nrtlGMatrix`](NRTL.lean#L18)), column denominator $D_i(x)=\sum_k G_{ki}x_k$ ([`nrtlDenom`](NRTL.lean#L21)) and numerator $N_i(x)=\sum_k\tau_{ki}G_{ki}x_k$ ([`nrtlNum`](NRTL.lean#L24)), the energy is $g^{\mathrm{NRTL}}(x)=\sum_i x_i\log(x_i/S)+\sum_i x_i N_i/D_i$ with $S=\sum_j x_j$. The model is a function of the pair $(\tau,G)$, not of the product $\alpha\odot\tau$ alone, because $N_i$ carries a separate explicit factor of $\tau$. Oscillations are taken within a fixed **column** (second index held fixed, first index $k$ running over $G_{ki}$); they may not be replaced by row oscillations, because an asymmetric $\alpha$ convention does not make $G$ symmetric.
- **Wilson** ([`wilsonGmix`](Wilson.lean#L15)): $g_\Lambda(x)=\sum_i x_i\log\big(x_i/(\Lambda x)_i\big)$ with $(\Lambda x)_i=\sum_j\Lambda_{ij}x_j$ ([`wilsonDenom`](Wilson.lean#L12)).
- **Tsuboka–Katayama** ([`tkWilsonGmix`](TsubokaKatayama.lean#L16)): Wilson plus a logarithmic volume correction $\sum_i x_i\log\big(\sum_j x_j v_j/(v_i\sum_j x_j)\big)$.
- **Regular ternary solution** ([`regSolGmix`](RegularSolution.lean#L27)): $g(x)=\sum_i x_i\log x_i+\sum_{i<j}\omega_{ij}x_ix_j$, with pair parameters packaged in [`RegParams`](RegularSolution.lean#L14).

**Standing hypotheses.** The NRTL criterion assumes $G_{ij}>0$ for all $i,j$ (automatic from $G_{ij}=\exp(\cdot)$), the per-entry predicate [`NRTLConvexityBound`](NRTL.lean#L249), and the strict scalar inequality $2(1+d)b<1$. Wilson's convexity assumes $\Lambda_{ij}\ge 0$ with a positive entry in each row; its strict convexity and ray characterization assume $\Lambda_{ij}>0$. The regular-solution criteria are stated for $n=3$.

**Scope boundaries, stated plainly.**

1. **Open simplex only.** Every conclusion is about strictly positive compositions; boundary/trace-component behaviour is covered only where separately proved (the interiority lemmas).
2. **Sufficiency only.** $2(1+d)b<1$ is sufficient, never claimed necessary. Its failure implies neither nonconvexity nor a split. The $L^1$ route is sharp for the ideal term but loses a constant factor in the excess estimate, so a gap between the certified region and the true stability boundary is expected at nonzero $\alpha$.
3. **Paper-level bridge, named as such.** The kernel theorems take the per-entry predicate `NRTLConvexityBound` as hypothesis. The passage from the closed-form column oscillations $d=\max_i\delta_i(d)$, $b=\max_i\delta_i(b)$ to that predicate is a short paper-level argument (pointwise $G_{ki}\ge\min_m G_{mi}$ and endpoint convexity of the shift map), **not** a kernel lemma for arbitrary matrices. For the symmetric cross-section the closed forms *are* instantiated inside the kernel ([`PhaseEqThermo.nrtl_symmetric_curvature_parameters`](NRTL.lean#L404)), and the concrete case $\tau=3/4$, $\alpha=1/5$ is discharged end to end ([`PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex`](NRTL.lean#L436)).
4. **Certificates are not kernel objects.** The two JSON files under [`certificates/`](certificates/) are independent 160-bit interval verifications; they are not hypotheses anywhere in the Lean development and their validity rests on the interval implementation, not the kernel. This document derives only the kernel-checked mathematics.
5. **Ternary existence results.** The convexity criterion holds for arbitrary $n$; the three-liquid *existence* constructions are carried out for $n=3$.

## 3. Proof Architecture & Dependency Map

The criterion is assembled from an exact second-derivative identity, a sharp lower bound on the ideal part, and an oscillation bound on the excess part; strict convexity then feeds the shared no-split and no-common-tangent pivot. The companion models reuse the same pivot.

```mermaid
flowchart TD
  subgraph Defs["Defs.lean: shared vocabulary"]
    OS["OpenSimplex, PosOrthant (convex)"]
    TPD["tpdFromGrad_eq_tpdFromChemPot"]
    PIVOT["StrictConvexOn_no_phase_split"]
  end

  subgraph NRTL["NRTL.lean: the criterion"]
    EULER["nrtl_euler, nrtl_hasFDerivAt"]
    D2["nrtl_second_deriv (exact directional D2)"]
    IDEAL["nrtl_ideal_curvature_lower (L1 bound)"]
    SHARP["nrtl_ideal_curvature_sharp"]
    BND["NRTLConvexityBound (per-entry predicate)"]
    EXC["nrtl_excess_curvature_bound"]
    POS["nrtl_curvature_pos_of_bound"]
    SC["nrtlGmix_strictConvexOn_of_bound"]
    NOSPLIT["nrtl_no_phase_split_of_bound"]
    NOCT["nrtl_no_common_tangent_of_bound"]
    SYMP["nrtl_symmetric_curvature_parameters"]
    CONCRETE["nrtl_ternary_three_quarters_strictConvex"]
    LLLE["nrtl_symmetric_strict_LLLE (criterion fails)"]
  end

  subgraph Companions["Companion models"]
    WIL["Wilson: wilsonGmix_strictConvexOn_openSimplex"]
    WTPD["wilson_tpd_nonneg (closed-form TPD)"]
    TK["TsubokaKatayama: tkWilson_binary_common_tangent"]
    REGSPIN["regHessDet_spinodal"]
    REGPD["regGlobal_posDef_iff"]
    REGSC["regStrictConvex_of_faces_nonneg"]
    REG4["regFourPhase_LLLE"]
  end

  EULER --> D2
  D2 --> POS
  IDEAL --> POS
  SHARP -. "sharpness only" .-> IDEAL
  BND --> EXC
  EXC --> POS
  POS --> SC
  SC --> NOSPLIT
  SC --> NOCT
  PIVOT --> NOSPLIT
  SYMP --> CONCRETE
  BND --> SYMP
  SC --> CONCRETE
  TPD --> NOCT

  EULER --> WIL
  WIL --> WTPD
  PIVOT --> WIL
  REGSPIN --> REGPD
  REGPD --> REGSC
  PIVOT --> REGSC
  PIVOT --> REG4
```

Read top to bottom: the Euler/derivative layer produces the exact curvature identity; the ideal lower bound and the excess upper bound combine into pointwise positive curvature; positive curvature is strict convexity; strict convexity meets the shared pivot to exclude splits and common tangents. The dotted edge marks `PhaseEqThermo.nrtl_ideal_curvature_sharp` as an interpretation result (it certifies that the $L^1$ constant cannot be improved), not a logical dependency.

## 4. Step-by-Step Mathematical Derivation

Each step names the unique Lean fully-qualified declaration (namespace `PhaseEqThermo`) that verifies it, linked to its source line.

### Step 0 — Domain, homogeneity and the Euler identity

On the open simplex $S=\sum_j x_j=1$, so the NRTL energy reduces to $g^{\mathrm{NRTL}}(x)=\sum_i x_i\log x_i+\mathcal{E}(x)$ with excess $\mathcal{E}(x)=\sum_i x_i N_i/D_i$; this normalization is [`PhaseEqThermo.nrtlGmix_simplex`](NRTL.lean#L37). The full energy is homogeneous of degree one, $g^{\mathrm{NRTL}}(cx)=c\,g^{\mathrm{NRTL}}(x)$ for $c>0$ — [`PhaseEqThermo.nrtlGmix_homogeneous`](NRTL.lean#L41) — because both the entropy and the rational excess scale linearly once $S$ scales with $x$.

Differentiability and the chemical potential come next. For $G_{ij}>0$ and $x$ in the positive orthant, the gradient is
$$\mu_i(x)=\log\frac{x_i}{S}+\frac{N_i}{D_i}+\sum_j\frac{x_j G_{ij}}{D_j}\Big(\tau_{ij}-\frac{N_j}{D_j}\Big),$$
the definition [`nrtlChemPot`](NRTL.lean#L33), and $\nabla g^{\mathrm{NRTL}}=\mu$ is [`PhaseEqThermo.nrtl_hasFDerivAt`](NRTL.lean#L81). The Euler identity $\sum_i x_i\mu_i(x)=g^{\mathrm{NRTL}}(x)$ is [`PhaseEqThermo.nrtl_euler`](NRTL.lean#L74); it is the hypothesis that makes the two TPD forms agree and is reused in every TPD computation below.

### Step 1 — The exact directional second derivative

The curvature along a mass-conserving line is the heart of the argument. Parametrize $t\mapsto g^{\mathrm{NRTL}}(x+tv)$ by [`nrtlLine`](NRTL.lean#L135) and fix a direction $v$ with $\sum_i v_i=0$. Despite the rational form of $\mathcal{E}$, the second derivative collapses to linear functionals of $v$. With $D^{(v)}_i=\sum_k G_{ki}v_k$ and $N^{(v)}_i=\sum_k\tau_{ki}G_{ki}v_k$,
$$
\frac{d^2}{dt^2}\Big|_{0}g^{\mathrm{NRTL}}(x+tv)
=\underbrace{\sum_i\frac{v_i^2}{x_i}}_{\text{ideal}}
+\underbrace{2\sum_i\Big(v_i-x_i\frac{D^{(v)}_i}{D_i}\Big)\frac{N^{(v)}_i-r_i D^{(v)}_i}{D_i}}_{\text{excess}},
\qquad r_i=\frac{N_i}{D_i}.
$$
This is [`PhaseEqThermo.nrtl_second_deriv`](NRTL.lean#L240); the excess summand is isolated as the definition [`nrtlExcessSecondDeriv`](NRTL.lean#L118). The proof differentiates the per-column ratios $N_i(t)/D_i(t)$ twice — the affine-in-$t$ slope manipulations [`PhaseEqThermo.nrtl_line_hasDerivAt`](NRTL.lean#L138) and [`PhaseEqThermo.nrtl_line_hasDerivAt_deriv`](NRTL.lean#L220) do the bookkeeping — and the point is that the whole curvature is driven by the four linear functionals $D_i$, $N_i$, $D^{(v)}_i$, $N^{(v)}_i$.

### Step 2 — A sharp $L^1$ lower bound for the ideal term

The ideal contribution is governed by the $L^1$ norm of the direction, not its $L^2$ norm:
$$\Big(\sum_i|v_i|\Big)^2\le\sum_i\frac{v_i^2}{x_i}\qquad\text{for }x\in\Delta^{n-1}_{\circ}.$$
This is [`PhaseEqThermo.nrtl_ideal_curvature_lower`](NRTL.lean#L123). The proof is one expansion: with $L=\sum_i|v_i|$, summing $0\le(|v_i|-Lx_i)^2/x_i$ and using $\sum_i x_i=1$ gives $2L^2-L^2\le\sum_i v_i^2/x_i$, i.e. $L^2$ on the left. The constant is best possible: at the **interior** point $x=(1/2,1/4,1/4)$ with $v=(1/2,-1/4,-1/4)$ one has $\sum_i v_i=0$, $v\ne 0$ and $\big(\sum_i|v_i|\big)^2=\sum_i v_i^2/x_i=1$, which is [`PhaseEqThermo.nrtl_ideal_curvature_sharp`](NRTL.lean#L146). Sharpness matters for interpretation: the residual slack in the final criterion lives entirely in the excess estimate, not in the ideal term.

### Step 3 — The per-entry curvature predicate

The hypothesis the kernel actually consumes is stated on raw matrix entries. [`NRTLConvexityBound`](NRTL.lean#L249) $(\tau,G,d,b)$ is the conjunction of $d\ge 0$, $b\ge 0$ and the two universally quantified column inequalities
$$G_{ji}-G_{ki}\le 2d\,G_{mi}\quad(\forall i,j,k,m),\qquad
G_{ji}(\tau_{ji}-\tau_{\ell i})-G_{ki}(\tau_{ki}-\tau_{\ell i})\le 2b\,G_{mi}\quad(\forall i,j,k,\ell,m).$$
The universally quantified $m$ is deliberate: the hypothesis must survive averaging against the composition vector, and a free $m$ is what lets $\min_m G_{mi}$ be replaced by the $x$-weighted denominator $D_i$. Testing only the two endpoints $\ell\in\{\arg\min,\arg\max\}$ of the shift is lossless because $r\mapsto\mathrm{osc}_k(G_{ki}(\tau_{ki}-r))$ is a difference of maxima and minima of affine functions, hence convex, and a convex function on an interval is maximized at an endpoint.

### Step 4 — The excess curvature bound

Under the predicate, the excess term is bounded by the same $L^1$ norm:
$$\big|\mathcal{E}_2(x,v)\big|\le 2(1+d)\,b\Big(\sum_i|v_i|\Big)^2,$$
where $\mathcal{E}_2$ is the excess summand of Step 1. This is [`PhaseEqThermo.nrtl_excess_curvature_bound`](NRTL.lean#L296). The proof averages the two predicate inequalities, first with weights $x_m$ and then with weights $G_{mi}x_m$ (the private helper `pair_bounds`), to get the two pointwise estimates
$$\Big|\frac{D^{(v)}_i}{D_i}\Big|\le dL,\qquad \Big|\frac{N^{(v)}_i-r_iD^{(v)}_i}{D_i}\Big|\le bL,$$
each an application of the tangent-functional bound (`tangent_dot`: $|\sum_j c_j v_j|\le B\sum_j|v_j|$ whenever $c_j-c_k\le 2B$ and $\sum_j v_j=0$). Substituting into the excess term and using $|v_i-x_iD^{(v)}_i/D_i|\le|v_i|+x_i dL$ together with $\sum_i x_i=1$ gives $2\sum_i(|v_i|+x_idL)\,bL=2(1+d)bL^2$. The factor $(1+d)$ is exactly the first estimate re-entering the second through the $x_i$-weighted term.

### Step 5 — Pointwise positive curvature

Combining Steps 1, 2 and 4: for $x\in\Delta^{n-1}_{\circ}$, $\sum_i v_i=0$ and $v\ne 0$ (so $L>0$),
$$
\frac{d^2}{dt^2}\Big|_0 g^{\mathrm{NRTL}}(x+tv)
\ge\sum_i\frac{v_i^2}{x_i}-2(1+d)bL^2
\ge\big(1-2(1+d)b\big)L^2>0
$$
precisely when $2(1+d)b<1$. This is [`PhaseEqThermo.nrtl_curvature_pos_of_bound`](NRTL.lean#L332).

### Step 6 — Strict convexity and its consequences

Strict positivity of the second derivative along every admissible direction upgrades, via `strictConvexOn_of_deriv2_pos'` on each segment, to strict convexity of the energy on the simplex: [`PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound`](NRTL.lean#L344). Feeding this into the Step-0/Section-1 pivot gives the two physical conclusions:

- no finite phase split for any number of phases — [`PhaseEqThermo.nrtl_no_phase_split_of_bound`](NRTL.lean#L368), a direct instance of [`PhaseEqThermo.StrictConvexOn_no_phase_split`](Defs.lean#L58);
- no interior common-tangent equilibrium — [`PhaseEqThermo.nrtl_no_common_tangent_of_bound`](NRTL.lean#L374), whose proof contradicts strict convexity at the midpoint of the two putative phases using the Euler identity.

This chain is the single novelty claim of the suite, stated on the open simplex, under a strict inequality, as a sufficient condition.

### Step 7 — Calibration on the symmetric cross-section

Set $G_{ii}=1$, $G_{ij}=q$ for $i\ne j$ ([`nrtlSymG`](NRTL.lean#L398)) and $\tau_{ii}=0$, $\tau_{ij}=t$ for $i\ne j$ ([`nrtlSymTau`](NRTL.lean#L396)); the identity [`PhaseEqThermo.nrtl_symmetric_matrix`](NRTL.lean#L400) shows this is exactly the family $\alpha_{ij}=\alpha$, $\tau_{ij}=\tau$ with $q=e^{-\alpha t}$. For $0<q\le 1$ and $t\ge 0$ the closed forms
$$d=\frac{1-q}{2q},\qquad b=\frac{t}{2q}$$
are instantiated **inside the kernel** and proved to satisfy `NRTLConvexityBound`: [`PhaseEqThermo.nrtl_symmetric_curvature_parameters`](NRTL.lean#L404). The criterion then reads $t(1+q)<2q^2$. The concrete ternary case $\tau=3/4$, $\alpha=1/5$ (so $q=e^{-3/20}$) is discharged end to end: [`PhaseEqThermo.nrtl_ternary_three_quarters_bound`](NRTL.lean#L418) verifies both the predicate and the strict inequality in the kernel using $17/20\le q\le 1$, and [`PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex`](NRTL.lean#L436) concludes strict convexity, with [`PhaseEqThermo.nrtl_ternary_three_quarters_no_phase_split`](NRTL.lean#L442) and [`PhaseEqThermo.nrtl_ternary_three_quarters_no_common_tangent`](NRTL.lean#L448) as corollaries.

### Step 8 — Where the criterion fails: a three-liquid equilibrium

Take $\alpha=1/5$, $\tau=5\log 2$, so $G_{ij}=1/2$ off the diagonal ([`PhaseEqThermo.nrtl_LLLE_matrix`](NRTL.lean#L457)). Reading off Step 7, $d=1/2$, $b=5\log 2$ and $2(1+d)b=15\log 2\approx 10.397$: the criterion fails by an order of magnitude. Yet the model has a genuine three-liquid equilibrium, proved with no numerical input.

The key simplification is that the denominators collapse: on the ternary simplex $D_i=(1+x_i)/2$, $N_i=\tfrac{5\log 2}{2}(1-x_i)$, and the energy separates,
$$g^{\mathrm{NRTL}}(x)=\sum_{i=1}^{3}\Big(x_i\log x_i+5\log 2\,\frac{x_i(1-x_i)}{1+x_i}\Big),$$
which is [`PhaseEqThermo.nrtl_LLLE_simplex_formula`](NRTL.lean#L501). From this separable exact reduction, [`PhaseEqThermo.nrtl_symmetric_strict_LLLE`](NRTL.lean#L632) constructs a strict three-phase equilibrium ([`IsThreePhaseEquilibriumNRTL`](NRTL.lean#L625)): a global minimizer on the closed simplex exists by compactness, the private lemmas establish that it is interior (`min_interior` via edge descent — transferring mass into a vanishing coordinate strictly lowers the energy because $1+\log t\to-\infty$), that it is not the centre (`nonconstant_min`, using $\log 3<\log 4$), and that at an interior minimizer the chemical potentials are equal across components (`contact_at_min`); the three cyclic permutations of the asymmetric minimizer are then distinct phases of equal energy, equal chemical potential and nonnegative TPD.

Two companion results make the failure concrete: the tangent plane at the equimolar composition lies strictly above the energy at the interior witnesses $(1/2,1/4,1/4)$ and permutations — [`PhaseEqThermo.nrtl_LLLE_negative_tpd`](NRTL.lean#L690) — and the energy is globally nonconvex because the equal-weight average of the three witnesses is the centre while each has strictly lower energy — [`PhaseEqThermo.nrtl_LLLE_not_convex`](NRTL.lean#L707). Together they certify the model is genuinely outside the certified region, not marginally so.

### Step 9 — Wilson: unconditional strict convexity and a closed-form TPD

For $\Lambda_{ij}\ge 0$ with a positive entry in each row, each denominator is positive ([`PhaseEqThermo.wilsonDenom_pos`](Wilson.lean#L21)) and the energy splits into ideal and excess parts ([`PhaseEqThermo.wilsonGmix_eq_ideal_add_excess`](Wilson.lean#L27)). Convexity on the positive orthant ([`PhaseEqThermo.wilsonGmix_convexOn_posOrthant_of_nonneg`](Wilson.lean#L107)) rests on a purely real perspective inequality [`PhaseEqThermo.perspective_log_convex`](Wilson.lean#L67) with equality case $u/a=v/b$ ([`PhaseEqThermo.perspective_log_eq_iff`](Wilson.lean#L73)). For strictly positive $\Lambda$, affineness along a segment forces the endpoints onto a common positive ray ([`PhaseEqThermo.wilsonGmix_eq_iff_ray`](Wilson.lean#L168), multiplicative form [`PhaseEqThermo.wilsonGmix_eq_iff_ratios`](Wilson.lean#L129)); since a positive ray meets the simplex once, the model is strictly convex there ([`PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex`](Wilson.lean#L182)). This is the classical explanation for Wilson's structural inability to predict liquid–liquid splitting ([`PhaseEqThermo.wilson_no_phase_split`](Wilson.lean#L208)).

The suite adds a closed-form positive-definite TPD. With $r_i=x_i(\Lambda z)_i/\big(z_i(\Lambda x)_i\big)$,
$$\mathrm{TPD}^{\mathrm{Wilson}}(x;z)=\sum_i x_i\Big(\log r_i+\frac1{r_i}-1\Big)\ge 0,$$
with equality iff $x=z$: [`PhaseEqThermo.wilson_tpd_closed`](Wilson.lean#L258), [`PhaseEqThermo.wilson_tpd_nonneg`](Wilson.lean#L298), [`PhaseEqThermo.wilson_tpd_zero_iff`](Wilson.lean#L304), from the scalar gap $s-1-\log s\ge 0$. The standard bookkeeping ([`PhaseEqThermo.wilson_euler`](Wilson.lean#L222), [`PhaseEqThermo.wilson_hasFDerivAt`](Wilson.lean#L227)) then yields no negative TPD ([`PhaseEqThermo.wilson_no_negative_tpd`](Wilson.lean#L322)), injective chemical potentials ([`PhaseEqThermo.wilson_chemPot_injective`](Wilson.lean#L326)) and no interior common tangent ([`PhaseEqThermo.wilson_no_common_tangent`](Wilson.lean#L330)).

### Step 10 — Tsuboka–Katayama: where the volume correction breaks convexity

The volume-corrected energy is still homogeneous of degree one ([`PhaseEqThermo.tkWilsonGmix_homogeneous`](TsubokaKatayama.lean#L39)) and reduces identically to Wilson when all volumes are equal ([`PhaseEqThermo.tkWilsonGmix_equal_volumes`](TsubokaKatayama.lean#L50)), so the equal-volume case inherits strict convexity and the no-split/no-common-tangent conclusions ([`PhaseEqThermo.tkWilsonGmix_strictConvexOn_equal_volumes`](TsubokaKatayama.lean#L58), [`PhaseEqThermo.tkWilson_no_phase_split_equal_volumes`](TsubokaKatayama.lean#L65), [`PhaseEqThermo.tkWilson_no_common_tangent_equal_volumes`](TsubokaKatayama.lean#L76)). For unequal volumes the correction term $\log(\sum_j x_j v_j)$ is concave and can destroy convexity: with $\Lambda=\big(\begin{smallmatrix}1&1/64\\1/64&1\end{smallmatrix}\big)$ and $v=(1,8)$ the midpoint inequality fails at $t=1/4$ ([`PhaseEqThermo.tkWilson_binary_midpoint_violation`](TsubokaKatayama.lean#L209)), hence nonconvexity ([`PhaseEqThermo.tkWilson_binary_not_convex`](TsubokaKatayama.lean#L225)), a strictly negative TPD against the equimolar point ([`PhaseEqThermo.tkWilson_binary_negative_tpd`](TsubokaKatayama.lean#L256)), and a genuine two-phase common-tangent equilibrium with both phases in the open simplex ([`PhaseEqThermo.tkWilson_binary_common_tangent`](TsubokaKatayama.lean#L433)). Interiority is a theorem, not inspection: the entropy derivative diverges at the endpoints, so no finite-slope supporting line can touch a corner.

### Step 11 — Regular ternary solution: spinodal, criteria and islands

The reduced Hessian determinant obeys the exact polynomial identity
$$\det H_{\mathrm{red}}\cdot x_1x_2x_3=1-2\sum_{i<j}\omega_{ij}x_ix_j-\Delta(\omega)\,x_1x_2x_3,\qquad
\Delta(\omega)=\sum_{i<j}\omega_{ij}^2-2\!\sum_{\mathrm{cyc}}\omega_{ij}\omega_{jk},$$
which is [`PhaseEqThermo.regHessDet_spinodal`](RegularSolution.lean#L102), turning the spinodal question into the sign of a cubic ([`regSpinodalPoly`](RegularSolution.lean#L99)). The directional second derivative [`PhaseEqThermo.regSol_directional_second`](RegularSolution.lean#L159) reduces ([`PhaseEqThermo.regSecondDeriv_reduced`](RegularSolution.lean#L165)) to a two-variable form whose positive definiteness is [`PhaseEqThermo.regHess_posDef_iff`](RegularSolution.lean#L172). Global positive definiteness is equivalent to three one-variable quadratic faces $F_k(t)=2-\omega_{ij}t-\omega_{ik}(1-t)+\omega_{jk}t(1-t)$ being positive on $(0,1)$ and nonnegative at the endpoints — [`PhaseEqThermo.regGlobal_posDef_iff`](RegularSolution.lean#L276) — with the discriminant reformulation [`PhaseEqThermo.regGlobal_posDef_discriminant_iff`](RegularSolution.lean#L375) resting on [`PhaseEqThermo.regQuadFace_discriminant_iff`](RegularSolution.lean#L330). Positive curvature yields strict convexity and the no-split/no-common-tangent conclusions through [`PhaseEqThermo.regConvex_curvature_nonneg`](RegularSolution.lean#L406), [`PhaseEqThermo.regStrictConvex_of_faces_nonneg`](RegularSolution.lean#L449), [`PhaseEqThermo.regNoPhaseSplit_of_faces_nonneg`](RegularSolution.lean#L503) and [`PhaseEqThermo.regNoCommonTangent_of_faces_nonneg`](RegularSolution.lean#L509).

**Meijering's island.** With $\omega=(-4,1.9,1.9)$ all three binary edges are convex ($\omega_{ij}<2$, [`PhaseEqThermo.regIsland_binary_edges`](RegularSolution.lean#L1386)), yet at $z=(1/4,1/4,1/2)$ the spinodal polynomial equals $-9/10$ ([`PhaseEqThermo.regIsland_spinodal`](RegularSolution.lean#L527)), so the model is nonconvex ([`PhaseEqThermo.regIsland_not_convex`](RegularSolution.lean#L534)): interior nonconvexity with miscible edges.

**Symmetric threshold chain.** Strict convexity holds for $\omega\le 2$ ([`PhaseEqThermo.regSym_strictConvex`](RegularSolution.lean#L541)); the centre spinodal polynomial is $(1-\omega/3)^2$ ([`PhaseEqThermo.regCenter_spinodal`](RegularSolution.lean#L560)); the centre curvature is $(3-\omega)\sum_i v_i^2$ ([`PhaseEqThermo.regCenter_curvature`](RegularSolution.lean#L564)), positive-definite exactly for $\omega<3$ ([`PhaseEqThermo.regCenter_posDef_iff`](RegularSolution.lean#L570)). At $\omega=4\log 2$ the centre and the three ordered points $(2/3,1/6,1/6)$ share a chemical potential ([`PhaseEqThermo.regFourPhase_contacts`](RegularSolution.lean#L586)), the centre is the global minimum ([`PhaseEqThermo.regFourPhase_global`](RegularSolution.lean#L740)) with value $-\log 3+\tfrac43\log 2$ ([`PhaseEqThermo.regFourPhase_minimum_value`](RegularSolution.lean#L761)), supported by a flat plane ([`PhaseEqThermo.regFourPhase_support`](RegularSolution.lean#L776)), and the three ordered points form a strict three-liquid equilibrium ([`PhaseEqThermo.regFourPhase_LLLE`](RegularSolution.lean#L790)).

**Parameter-only criteria.** Three-phase coexistence is guaranteed by $\min_{i<j}\omega_{ij}>\tfrac92\log 3$ ([`PhaseEqThermo.regThreePhase_of_large_pairs`](RegularSolution.lean#L1100), built from a supporting-plane/corner-contact analysis with the entropy bound [`PhaseEqThermo.regEntropy_lower`](RegularSolution.lean#L897) and central-region positivity [`PhaseEqThermo.regCentralRegion_positive`](RegularSolution.lean#L911)), and excluded by $|\omega_{23}|+|\omega_{12}-\omega_{31}|\le\tfrac14$ and its cyclic variants ([`PhaseEqThermo.regStrip_no_LLLE`](RegularSolution.lean#L1574), [`PhaseEqThermo.regStrip_no_LLLE_cyclic`](RegularSolution.lean#L1653)), proved by reducing to a one-dimensional profile with strictly positive fourth derivative, hence at most two zeros where three would be needed.

**Candidate tricritical locus.** On the isosceles section $\omega_{12}=\omega_{13}=\alpha$, $\omega_{23}=\beta$ ([`PhaseEqThermo.regIso_restriction`](RegularSolution.lean#L802)), after longitudinal relaxation at fixed field ([`PhaseEqThermo.regIso_relaxed_path_derivatives`](RegularSolution.lean#L1739), [`PhaseEqThermo.regIso_effective_quartic`](RegularSolution.lean#L1777)), the conditions $C_2=C_4=0$ are equivalent to $\beta=2/s$, $\alpha=1/(4s)+1/(2(1-s))$ ([`PhaseEqThermo.regIso_tcp_iff`](RegularSolution.lean#L818), with [`PhaseEqThermo.regIso_tcp_axis_curvature`](RegularSolution.lean#L846)); intersecting with $\alpha=\beta$ gives the single point $s=7/9$, $\alpha=\beta=18/7$ ([`PhaseEqThermo.regIso_tcp_symmetric_iff`](RegularSolution.lean#L854)). This is a *candidate* locus — stability additionally needs a positive sixth-order coefficient and the global supporting-plane condition, neither proved here. The tilted-support ordering $18/7<11/4<4\log 2$ ([`PhaseEqThermo.regTilted_parameter_interval`](RegularSolution.lean#L1791)) and the fact that a supporting plane with unequal coefficients touching an interior point lies strictly below the energy at the centre ([`PhaseEqThermo.regTilted_support_below_center`](RegularSolution.lean#L1136)) complete the picture. Homogeneity, the Euler identity and the gradient for this model are [`PhaseEqThermo.regSolGmix_simplex`](RegularSolution.lean#L43), [`PhaseEqThermo.regSolGmix_homogeneous`](RegularSolution.lean#L48), [`PhaseEqThermo.regSol_euler`](RegularSolution.lean#L54) and [`PhaseEqThermo.regSol_hasFDerivAt`](RegularSolution.lean#L61).

## 5. Complete Verified Theorem Index

All 106 public theorems registered in [`formalization.yaml`](../../formalization.yaml) under `Conjecture-PhaseEq-NRTL-Wilson`, grouped by module and linked to source by their registered fully qualified Lean names under namespace `PhaseEqThermo`. Counts: Defs 4, Wilson 23, Tsuboka–Katayama 14, RegularSolution 40, NRTL 25.

### `Defs.lean` (4)

| Declaration | Content |
|---|---|
| [`PhaseEqThermo.convex_posOrthant`](Defs.lean#L19) | positive orthant is convex |
| [`PhaseEqThermo.convex_openSimplex`](Defs.lean#L28) | open simplex is convex |
| [`PhaseEqThermo.tpdFromGrad_eq_tpdFromChemPot`](Defs.lean#L40) | gradient- and chemical-potential TPD agree under Euler |
| [`PhaseEqThermo.StrictConvexOn_no_phase_split`](Defs.lean#L58) | strict convexity excludes every $k$-phase split |

### `Wilson.lean` (23)

| Declaration | Content |
|---|---|
| [`PhaseEqThermo.wilsonDenom_pos`](Wilson.lean#L21) | positivity of the Wilson denominators |
| [`PhaseEqThermo.wilsonGmix_eq_ideal_add_excess`](Wilson.lean#L27) | ideal/excess decomposition |
| [`PhaseEqThermo.perspective_log_convex`](Wilson.lean#L67) | real perspective-log inequality |
| [`PhaseEqThermo.perspective_log_eq_iff`](Wilson.lean#L73) | its equality case $u/a=v/b$ |
| [`PhaseEqThermo.coordFunctional_apply`](Wilson.lean#L83) | coordinate functional evaluation |
| [`PhaseEqThermo.wilsonGmix_convexOn_posOrthant_of_nonneg`](Wilson.lean#L107) | convexity on orthant, nonnegative $\Lambda$ |
| [`PhaseEqThermo.wilsonGmix_convexOn_openSimplex_of_nonneg`](Wilson.lean#L117) | convexity on simplex, nonnegative $\Lambda$ |
| [`PhaseEqThermo.wilsonGmix_convexOn_posOrthant`](Wilson.lean#L121) | convexity on orthant, positive $\Lambda$ |
| [`PhaseEqThermo.wilsonGmix_convexOn_openSimplex`](Wilson.lean#L125) | convexity on simplex, positive $\Lambda$ |
| [`PhaseEqThermo.wilsonGmix_eq_iff_ratios`](Wilson.lean#L129) | affineness iff equal ratios |
| [`PhaseEqThermo.wilsonGmix_eq_iff_ray`](Wilson.lean#L168) | affineness iff common positive ray |
| [`PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex`](Wilson.lean#L182) | strict convexity, positive $\Lambda$ |
| [`PhaseEqThermo.wilsonGmix_strictConvexOn_standard`](Wilson.lean#L192) | strict convexity under the standard normalization |
| [`PhaseEqThermo.wilsonGmix_identity`](Wilson.lean#L200) | $g_I\equiv 0$ degenerate case |
| [`PhaseEqThermo.wilson_no_phase_split`](Wilson.lean#L208) | no finite phase split |
| [`PhaseEqThermo.wilson_euler`](Wilson.lean#L222) | Euler identity |
| [`PhaseEqThermo.wilson_hasFDerivAt`](Wilson.lean#L227) | gradient equals chemical potential |
| [`PhaseEqThermo.wilson_tpd_closed`](Wilson.lean#L258) | closed-form TPD |
| [`PhaseEqThermo.wilson_tpd_nonneg`](Wilson.lean#L298) | TPD nonnegativity |
| [`PhaseEqThermo.wilson_tpd_zero_iff`](Wilson.lean#L304) | TPD zero iff $x=z$ |
| [`PhaseEqThermo.wilson_no_negative_tpd`](Wilson.lean#L322) | no composition with negative TPD |
| [`PhaseEqThermo.wilson_chemPot_injective`](Wilson.lean#L326) | injective chemical-potential map |
| [`PhaseEqThermo.wilson_no_common_tangent`](Wilson.lean#L330) | no interior common tangent |

### `TsubokaKatayama.lean` (14)

| Declaration | Content |
|---|---|
| [`PhaseEqThermo.tkWilsonGmix_simplex`](TsubokaKatayama.lean#L23) | simplex normalization |
| [`PhaseEqThermo.tkWilsonGmix_eq_ideal_add_excess`](TsubokaKatayama.lean#L27) | ideal/excess decomposition |
| [`PhaseEqThermo.tkWilsonGmix_homogeneous`](TsubokaKatayama.lean#L39) | degree-one homogeneity |
| [`PhaseEqThermo.tkWilsonGmix_equal_volumes`](TsubokaKatayama.lean#L50) | reduces to Wilson for equal volumes |
| [`PhaseEqThermo.tkWilsonGmix_strictConvexOn_equal_volumes`](TsubokaKatayama.lean#L58) | strict convexity, equal volumes |
| [`PhaseEqThermo.tkWilson_no_phase_split_equal_volumes`](TsubokaKatayama.lean#L65) | no split, equal volumes |
| [`PhaseEqThermo.tkWilsonChemPot_equal_volumes`](TsubokaKatayama.lean#L71) | chemical potential, equal volumes |
| [`PhaseEqThermo.tkWilson_no_common_tangent_equal_volumes`](TsubokaKatayama.lean#L76) | no common tangent, equal volumes |
| [`PhaseEqThermo.tkWilson_euler`](TsubokaKatayama.lean#L109) | Euler identity |
| [`PhaseEqThermo.tkWilson_hasFDerivAt`](TsubokaKatayama.lean#L122) | gradient equals chemical potential |
| [`PhaseEqThermo.tkWilson_binary_midpoint_violation`](TsubokaKatayama.lean#L209) | midpoint convexity fails ($v=(1,8)$) |
| [`PhaseEqThermo.tkWilson_binary_not_convex`](TsubokaKatayama.lean#L225) | binary nonconvexity |
| [`PhaseEqThermo.tkWilson_binary_negative_tpd`](TsubokaKatayama.lean#L256) | strictly negative TPD |
| [`PhaseEqThermo.tkWilson_binary_common_tangent`](TsubokaKatayama.lean#L433) | interior two-phase common tangent |

### `RegularSolution.lean` (40)

| Declaration | Content |
|---|---|
| [`PhaseEqThermo.regSolGmix_simplex`](RegularSolution.lean#L43) | simplex normalization |
| [`PhaseEqThermo.regSolGmix_homogeneous`](RegularSolution.lean#L48) | degree-one homogeneity |
| [`PhaseEqThermo.regSol_euler`](RegularSolution.lean#L54) | Euler identity |
| [`PhaseEqThermo.regSol_hasFDerivAt`](RegularSolution.lean#L61) | gradient equals chemical potential |
| [`PhaseEqThermo.regHessDet_spinodal`](RegularSolution.lean#L102) | spinodal polynomial identity |
| [`PhaseEqThermo.regSol_directional_second`](RegularSolution.lean#L159) | directional second derivative |
| [`PhaseEqThermo.regSecondDeriv_reduced`](RegularSolution.lean#L165) | reduced two-variable curvature form |
| [`PhaseEqThermo.regHess_posDef_iff`](RegularSolution.lean#L172) | pointwise positive definiteness |
| [`PhaseEqThermo.regGlobal_posDef_iff`](RegularSolution.lean#L276) | global positive definiteness via three faces |
| [`PhaseEqThermo.regQuadFace_discriminant_iff`](RegularSolution.lean#L330) | face positivity via discriminant |
| [`PhaseEqThermo.regGlobal_posDef_discriminant_iff`](RegularSolution.lean#L375) | global discriminant criterion |
| [`PhaseEqThermo.regConvex_curvature_nonneg`](RegularSolution.lean#L406) | convexity gives nonnegative curvature |
| [`PhaseEqThermo.regStrictConvex_of_faces_nonneg`](RegularSolution.lean#L449) | strict convexity from positive faces |
| [`PhaseEqThermo.regNoPhaseSplit_of_faces_nonneg`](RegularSolution.lean#L503) | no split from positive faces |
| [`PhaseEqThermo.regNoCommonTangent_of_faces_nonneg`](RegularSolution.lean#L509) | no common tangent from positive faces |
| [`PhaseEqThermo.regIsland_spinodal`](RegularSolution.lean#L527) | Meijering island spinodal value $-9/10$ |
| [`PhaseEqThermo.regIsland_not_convex`](RegularSolution.lean#L534) | interior nonconvexity, miscible edges |
| [`PhaseEqThermo.regSym_strictConvex`](RegularSolution.lean#L541) | strict convexity for $\omega\le 2$ |
| [`PhaseEqThermo.regCenter_spinodal`](RegularSolution.lean#L560) | centre spinodal $(1-\omega/3)^2$ |
| [`PhaseEqThermo.regCenter_curvature`](RegularSolution.lean#L564) | centre curvature $(3-\omega)\sum v_i^2$ |
| [`PhaseEqThermo.regCenter_posDef_iff`](RegularSolution.lean#L570) | centre positive-definite iff $\omega<3$ |
| [`PhaseEqThermo.regFourPhase_contacts`](RegularSolution.lean#L586) | four-point equal chemical potential at $4\log 2$ |
| [`PhaseEqThermo.regFourPhase_global`](RegularSolution.lean#L740) | centre is the global minimum |
| [`PhaseEqThermo.regFourPhase_minimum_value`](RegularSolution.lean#L761) | minimum value $-\log 3+\tfrac43\log 2$ |
| [`PhaseEqThermo.regFourPhase_support`](RegularSolution.lean#L776) | supporting plane at the centre |
| [`PhaseEqThermo.regFourPhase_LLLE`](RegularSolution.lean#L790) | strict three-liquid equilibrium |
| [`PhaseEqThermo.regIso_restriction`](RegularSolution.lean#L802) | isosceles-section restriction |
| [`PhaseEqThermo.regIso_tcp_iff`](RegularSolution.lean#L818) | $C_2=C_4=0$ parametrization |
| [`PhaseEqThermo.regIso_tcp_axis_curvature`](RegularSolution.lean#L846) | axis curvature at the candidate locus |
| [`PhaseEqThermo.regIso_tcp_symmetric_iff`](RegularSolution.lean#L854) | symmetric point $s=7/9$, $\omega=18/7$ |
| [`PhaseEqThermo.regEntropy_lower`](RegularSolution.lean#L897) | entropy lower bound |
| [`PhaseEqThermo.regCentralRegion_positive`](RegularSolution.lean#L911) | central-region energy positivity |
| [`PhaseEqThermo.regThreePhase_of_large_pairs`](RegularSolution.lean#L1100) | coexistence for $\min\omega_{ij}>\tfrac92\log 3$ |
| [`PhaseEqThermo.regTilted_support_below_center`](RegularSolution.lean#L1136) | tilted support below centre at $\omega=11/4$ |
| [`PhaseEqThermo.regIsland_binary_edges`](RegularSolution.lean#L1386) | island binary edges convex |
| [`PhaseEqThermo.regStrip_no_LLLE`](RegularSolution.lean#L1574) | exclusion strip, no three-phase |
| [`PhaseEqThermo.regStrip_no_LLLE_cyclic`](RegularSolution.lean#L1653) | cyclic exclusion strips |
| [`PhaseEqThermo.regIso_relaxed_path_derivatives`](RegularSolution.lean#L1739) | relaxed-path jet derivatives |
| [`PhaseEqThermo.regIso_effective_quartic`](RegularSolution.lean#L1777) | effective quartic coefficient |
| [`PhaseEqThermo.regTilted_parameter_interval`](RegularSolution.lean#L1791) | ordering $18/7<11/4<4\log 2$ |

### `NRTL.lean` (25)

| Declaration | Content |
|---|---|
| [`PhaseEqThermo.nrtlGmix_simplex`](NRTL.lean#L37) | simplex normalization |
| [`PhaseEqThermo.nrtlGmix_homogeneous`](NRTL.lean#L41) | degree-one homogeneity |
| [`PhaseEqThermo.nrtl_euler`](NRTL.lean#L74) | Euler identity |
| [`PhaseEqThermo.nrtl_hasFDerivAt`](NRTL.lean#L81) | gradient equals chemical potential |
| [`PhaseEqThermo.nrtl_ideal_curvature_lower`](NRTL.lean#L123) | sharp $L^1$ lower bound on ideal term |
| [`PhaseEqThermo.nrtl_line_hasDerivAt`](NRTL.lean#L138) | first derivative along a line |
| [`PhaseEqThermo.nrtl_ideal_curvature_sharp`](NRTL.lean#L146) | interior equality witness for the $L^1$ bound |
| [`PhaseEqThermo.nrtl_line_hasDerivAt_deriv`](NRTL.lean#L220) | second derivative along a line |
| [`PhaseEqThermo.nrtl_second_deriv`](NRTL.lean#L240) | exact directional second-derivative identity |
| [`PhaseEqThermo.nrtl_excess_curvature_bound`](NRTL.lean#L296) | $|\mathcal{E}_2|\le 2(1+d)b\,L^2$ |
| [`PhaseEqThermo.nrtl_curvature_pos_of_bound`](NRTL.lean#L332) | pointwise positive curvature under $2(1+d)b<1$ |
| [`PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound`](NRTL.lean#L344) | **the criterion**: strict convexity |
| [`PhaseEqThermo.nrtl_no_phase_split_of_bound`](NRTL.lean#L368) | no finite phase split |
| [`PhaseEqThermo.nrtl_no_common_tangent_of_bound`](NRTL.lean#L374) | no interior common tangent |
| [`PhaseEqThermo.nrtl_symmetric_matrix`](NRTL.lean#L400) | symmetric family $q=e^{-\alpha t}$ |
| [`PhaseEqThermo.nrtl_symmetric_curvature_parameters`](NRTL.lean#L404) | kernel closed forms $d=(1-q)/2q$, $b=t/2q$ |
| [`PhaseEqThermo.nrtl_ternary_three_quarters_bound`](NRTL.lean#L418) | predicate + strict inequality at $\tau=3/4$, $\alpha=1/5$ |
| [`PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex`](NRTL.lean#L436) | strict convexity, concrete case |
| [`PhaseEqThermo.nrtl_ternary_three_quarters_no_phase_split`](NRTL.lean#L442) | no split, concrete case |
| [`PhaseEqThermo.nrtl_ternary_three_quarters_no_common_tangent`](NRTL.lean#L448) | no common tangent, concrete case |
| [`PhaseEqThermo.nrtl_LLLE_matrix`](NRTL.lean#L457) | $G_{ij}=1/2$ off diagonal at $\tau=5\log 2$ |
| [`PhaseEqThermo.nrtl_LLLE_simplex_formula`](NRTL.lean#L501) | separable exact reduction |
| [`PhaseEqThermo.nrtl_symmetric_strict_LLLE`](NRTL.lean#L632) | strict three-liquid equilibrium exists |
| [`PhaseEqThermo.nrtl_LLLE_negative_tpd`](NRTL.lean#L690) | negative TPD at the equimolar tangent |
| [`PhaseEqThermo.nrtl_LLLE_not_convex`](NRTL.lean#L707) | global nonconvexity |

## 6. Reproducibility

The development is checked by the Lean 4.36.0 kernel against Mathlib v4.36.0. From the repository root, with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled oleans available (`lake exe cache get`):

```bash
# Build the five modules through the aggregate import module
LEAN_NUM_THREADS=4 lake build Conjectures.PhaseEqThermo.Main

# Axiom audit of the central criterion against the compiled .olean artefacts
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.NRTL \
  PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound \
  PhaseEqThermo.nrtl_no_phase_split_of_bound \
  PhaseEqThermo.nrtl_no_common_tangent_of_bound \
  PhaseEqThermo.nrtl_symmetric_strict_LLLE

# Full repository audit: metadata synchronization, source policy, and the
# axiom audit of all 106 registered declarations
python3 -B scripts/check_repo.py
```

Each audit prints the axiom set of every named declaration; the expected output is `{propext, Classical.choice, Quot.sound}` in every case, with no occurrence of `sorryAx`. A textual scan of all five source files finds no `sorry`, `admit`, user-declared `axiom` or `native_decide`.

**What this document covers and does not cover.** Every statement above that carries a Lean declaration name is a kernel-checked theorem derived from the three standard axioms, with no numerical input. The two 160-bit interval certificates under [`certificates/`](certificates/) are independent high-precision numerical verifications; they are not kernel objects, are not used as hypotheses anywhere in the Lean development, and their validity rests on the interval implementation rather than on the kernel. The passage from the closed-form column oscillations $d,b$ to the per-entry predicate `NRTLConvexityBound` is a paper-level argument for general matrices (instantiated in the kernel only for the symmetric family); every other step reconstructed here is a kernel theorem. The companion manuscript is [`paper/main.tex`](paper/main.tex); the directory overview is [`README.md`](README.md).
