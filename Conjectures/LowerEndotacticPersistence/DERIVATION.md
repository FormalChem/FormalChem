# Uniform Persistence of Bounded Trajectories in Arbitrary-Dimension Lower-Endotactic Reaction Networks

### A machine-checked derivation companion

This document is a self-contained mathematical derivation of the results formalized in
`Conjectures/LowerEndotacticPersistence/`. It accompanies the manuscript
[`paper/main.tex`](paper/main.tex) and the seven Lean 4 modules of the suite, and it is written
to be read directly on GitHub: every displayed formula uses standard `$...$` / `$$...$$`
delimiters with no custom macros, and every derivation step is anchored to the unique Lean
declaration that verifies it, together with a link into the source file.

Throughout, a reference of the form
[`LowerEndotacticPersistence.name`](LowerEndotactic.lean) names a Lean declaration by its
fully qualified name (FQN) and links to the file that contains it. Declarations marked
*(private)* carry no qualified name outside their module; they are still named exactly as they
appear in the source, and the link resolves the location.

---

## Title & Executive Summary

**Result.** For every dimension $d \ge 1$ and every finite *lower-endotactic* reaction network
$N$ with arbitrary real complexes, every bounded positive Carathéodory solution whose
measurable rate history is confined to a compact positive box admits a positive lower bound on
each species that is **uniform** in the initial state, in the rate history, and in time. The
bound depends only on $(N, k_{\min}, k_{\max}, M, \delta_0)$.

**Why it is new.** Prior persistence theorems for this and neighbouring classes (weak
reversibility, ordinary endotacticity, positive transversality) rely on trapping a normalized
trajectory inside a *two-sided* box $[h, h^{-1}]^d$ whose logarithmic exponents range over
$[-1,1]^d$. Two-sidedness simultaneously excludes the extinction face and the blow-up face, but
it requires structural control in directions $r$ with negative entries — exactly what lower
endotacticity does **not** supply. The lower-endotactic hypothesis only constrains directions
$r \in \mathbb{R}^d_{\ge 0}$, so no two-sided certificate exists. Before this suite the problem
was settled only when the stoichiometric subspace has dimension $\le 2$.

**The mechanism.** The derivation builds a **one-sided affine certificate** on the cube
$[0,1]^d$, where every certificate slope lies in $\mathbb{R}^d_{\ge 0}$ and the
lower-endotactic hypothesis applies verbatim. After normalizing a bounded trajectory by $2M$
into $(0, \tfrac12]^d$, the upper face $u_i = 1$ of the one-sided trap $[h,1]^d$ is unreachable
by a strict margin of one half, which decouples the uncontrolled blow-up direction. A
Carathéodory monotonicity lemma for finite minima of absolutely continuous functions then rules
out first contact with the lower face.

**Scope boundaries, stated precisely.** Two quantifier distinctions are load-bearing and are
reflected exactly in the Lean statements:

1. *Uniform* persistence
   ([`LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory`](Main.lean))
   chooses the threshold $\varepsilon$ **before** quantifying over the rate history, the
   initial state, and the solution: $\exists \varepsilon\, \forall \kappa\, \forall x_0\,
   \forall x$.
2. *Per-trajectory* positive lower bound / positive $\liminf$
   ([`LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory`](Main.lean))
   fixes one admissible trajectory and then produces a threshold for it.

The a priori upper bound $x_i(t) \le M$ is an explicit hypothesis, not a derived consequence; a
companion counterexample shows it cannot be dropped, and an explicit three-dimensional
lower-endotactic network is exhibited that blows up in finite time.

---

## 1. Lower-Endotactic CRNT Persistence Problem Statement

A reaction network generates a dynamical system on the positive orthant
$\mathbb{R}^d_{>0}$ describing the evolution of species concentrations. An orbit is
**persistent** if no point of its $\omega$-limit set lies on the boundary
$\partial \mathbb{R}^d_{\ge 0}$, and **uniformly persistent** if a single positive threshold
keeps every species away from zero for all time. For a bounded orbit valued in
$\mathbb{R}^d_{>0}$ the absence of boundary $\omega$-limit points is equivalent to
$\liminf_{t\to\infty} x_i(t) > 0$ for every $i$; uniform persistence strengthens this by
demanding one threshold valid for an entire family of orbits.

Deciding persistence from the reaction graph alone is a central problem of chemical reaction
network theory. The **endotactic** condition of Craciun–Nazarov–Pantea weakens the readable
structural hypotheses (weak reversibility, complex balance, detailed balance) to a geometric
statement: every reaction that could drive a species to extinction in a test direction must be
dominated, through the source complex it draws on, by a reaction that drives the trajectory
inward.

Fix a finite set $\mathcal{R} \subset \mathbb{R}^d \times \mathbb{R}^d$ of ordered pairs
$(y_e, y'_e)$ with $y_e \ne y'_e$. Call $y_e$ the **source complex**, $y'_e$ the **target
complex**, and $\nu_e := y'_e - y_e$ the **reaction vector**. Complexes are *real* vectors, so
kinetic orders outside the stoichiometric cone — power-law kinetics with negative exponents —
are covered.

**Definition (endotacticity).** For $r \in \mathbb{R}^d$, a reaction $e$ is *$r$-essential* if
$r \cdot \nu_e \ne 0$. The network is *$r$-endotactic* if every $r$-essential reaction $e$
whose source minimizes $r \cdot y$ among $r$-essential sources satisfies $r \cdot \nu_e > 0$.
Then

- $N$ is **ordinary endotactic** if it is $r$-endotactic for every $r \in \mathbb{R}^d$;
- $N$ is **lower endotactic** if it is $r$-endotactic for every $r \in \mathbb{R}^d_{\ge 0}$.

Restricting to $r \ge 0$ controls the *minimal*-source face, hence the directions in which a
species is driven to extinction; testing all $r \in \mathbb{R}^d$ additionally controls the
*maximal*-source face, hence the directions in which a species escapes to infinity. Ordinary
endotacticity therefore excludes blow-up, while lower endotacticity does not. Every weakly
reversible network is ordinary endotactic, and every ordinary endotactic network is lower
endotactic; both inclusions are strict here.

**The problem.** Given a finite lower-endotactic network, a compact positive rate box, and a
bounded positive trajectory, produce a positive lower bound on every species, uniform over the
admissible family. The integer-complex, autonomous mass-action case is the problem of Pantea
and of Craciun–Nazarov–Pantea; this suite resolves it in every dimension $d \ge 1$ and extends
it to real complexes and measurable time-varying rates.

---

## 2. Explicit Model Assumptions & Quantifier Scope Boundaries

### 2.1 Networks, fields, and monomials

A network is a
[`LowerEndotacticPersistence.RealReactionNetwork`](Defs.lean) ($d$, a `Finset` of
source/target pairs with `source_ne_target`). The real monomial attached to an exponent vector
is

$$
x^{y} \;:=\; \exp\!\Big( \sum_{i=1}^{d} y_i \log x_i \Big)
\;=\; \texttt{realMonomial}\ x\ y ,
$$

positive for all $x \in \mathbb{R}^d_{>0}$ regardless of the sign of $y$
([`LowerEndotacticPersistence.realMonomial_pos`](Defs.lean)). The mass-action field is

$$
f_k(x)_i \;=\; \sum_{e \in \mathcal{R}} k_e\, x^{y_e}\, \nu_{e,i}
\;=\; \texttt{realMassAction}\ N\ k\ x
$$

([`LowerEndotacticPersistence.realMassAction`](Defs.lean)).

### 2.2 Admissible rate histories and Carathéodory solutions

A rate history $\kappa : \mathbb{R} \to (\text{reactions} \to \mathbb{R})$ is **admissible** in
$[k_{\min}, k_{\max}]$ — [`LowerEndotacticPersistence.IsAdmissibleRateHistory`](Defs.lean) — when
$0 < k_{\min} \le k_{\max}$, each $t \mapsto \kappa(t)_e$ is `AEMeasurable` on
$[0,\infty)$, and $k_{\min} \le \kappa(t)_e \le k_{\max}$ for almost every $t \ge 0$ and all
$e$. A **Carathéodory solution** — [`LowerEndotacticPersistence.IsCaratheodorySolution`](Defs.lean)
— is $x : \mathbb{R} \to \mathbb{R}^d$ with $x(0)=x_0$, $x(t) \in \mathbb{R}^d_{>0}$ for $t \ge
0$, each coordinate interval-integrable against the field, and

$$
x_i(t) \;=\; x_{0,i} + \int_0^t f_{\kappa(\tau)}(x(\tau))_i \, d\tau, \qquad t \ge 0 .
$$

Such $x$ is absolutely continuous on compact intervals
([`LowerEndotacticPersistence.IsCaratheodorySolution.continuousOn`](Defs.lean)), the regularity
that the monotonicity argument of §4.3 requires.

### 2.3 Quantifier scope — the three distinct conclusions

The precise logical shape of each conclusion matters and is kept exact in Lean.

| Statement | Lean quantifier prefix | Reading |
|---|---|---|
| Uniform persistence | $\exists \varepsilon > 0\ \forall \kappa\ \forall x_0\ \forall x\ \big(\text{hyps} \Rightarrow \forall t \ge 0\ \forall i,\ \varepsilon \le x_i(t)\big)$ | one threshold for the **whole admissible family** |
| Positive $\liminf$ | $\text{fix } \kappa, x\ \Rightarrow\ \exists \varepsilon > 0\ \forall i,\ \varepsilon \le \liminf_{t\to\infty} x_i(t)$ | **per trajectory** |
| Classical mass action | $\text{fix } \kappa, x\ \Rightarrow\ \exists \varepsilon > 0\ \forall t \ge 0\ \forall i,\ \varepsilon \le x_i(t)$ | **per trajectory** |

In the uniform statement
[`LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory`](Main.lean)
the existential $\exists \varepsilon$ **precedes** every $\forall$ over data; it is not obtained
by compactness over the (uncountable) set of rate histories, which would give no explicit
dependence. The per-trajectory forms derive from it by instantiating the uniform bound at the
trajectory's own initial minimum.

### 2.4 Boundary conditions and hypotheses that cannot be dropped

- **Initial box.** $\delta_0 \le x_{0,i} \le M$ for all $i$, with $0 < \delta_0 \le M$.
- **A priori upper bound.** $x_i(t) \le M$ for all $t \ge 0$, $i$. This is an *explicit*
  hypothesis. The two-species network $0 \to X$, $0 \to Y$, $X+Y \to Y$ with unit rates is
  lower endotactic yet admits a genuine global positive solution with $y(t)=2+t$ and $x(t) \to
  0$; so no $\varepsilon$ works without the bound. The three-dimensional network of §4.6 shows
  the bound cannot even be recovered from the network structure, since a positive trajectory
  there blows up in finite time.
- **Dimension.** $d \ge 1$ is an explicit hypothesis ($0 < d$ in Lean).
- **Imported black box.** The existence of a one-sided affine certificate on $[0,1]^d$
  (Proposition in `paper/main.tex §3.3`, the affine approximation theorem of the vendored
  development) is used only through its two defining properties; it is the single ingredient of
  the main theorem not re-proved inside this suite.

---

## 3. Proof Architecture & Dependency Map

The suite is seven Lean modules. `Defs` fixes the model; `LowerEndotactic` develops the
structural hypothesis and its witness forms; `CaratheodoryMono` proves the monotonicity engine;
`OneSidedBarrier` assembles the certificate, the drift budget and the first-touch argument;
`Main` states the three top-level persistence theorems; `Examples/BlowUp3D` and `GMASRegime2A`
apply them.

The following `flowchart TD` traces the logical dependencies between the key declarations
(module boundaries shown as subgraphs; the vendored certificate machinery enters at the dashed
node).

```mermaid
flowchart TD
  subgraph vendor["Imported (vendored, not re-proved here)"]
    CERT["one-sided affine certificate on [0,1]^d (C1: slopes in [0,1]^d; C2: activity bound)"]
    MARGIN["sign margins & uniform sign gap"]
  end

  subgraph defs["Defs.lean"]
    MONO_DOM["realMonomial_le_of_exponent_gap (monomial dominance)"]
    FIELD["realMassAction / IsCaratheodorySolution"]
    TOCAR["IsGlobalForwardSolution.toCaratheodory"]
  end

  subgraph le["LowerEndotactic.lean"]
    WIT["isLowerEndotactic_iff_witness"]
    SWIT["exists_single_strict_witness_of_lowerEndotactic"]
  end

  subgraph cm["CaratheodoryMono.lean"]
    ACINF["ac_finset_inf' (abs. continuity of finite min)"]
    MONOTONE["caratheodory_finset_inf'_monotoneOn"]
    AFFMIN["caratheodory_affineMinimum_monotoneOn"]
  end

  subgraph osb["OneSidedBarrier.lean"]
    DRIFT["exists_drift_ratio (drift budget)"]
    SCALEBOX["scaled_rate_box"]
    SCALESOL["scaled_solution"]
    FTOUCH["first_lower_touch"]
    CONSTBR["constant_active_at_end"]
    NORM["normalized_persistence"]
    AUX["uniform_persistence_..._caratheodory_aux"]
  end

  subgraph main["Main.lean"]
    UNIF["uniform_persistence_of_lowerEndotactic_caratheodory"]
    LIMINF["liminf_pos_of_lowerEndotactic_caratheodory"]
    BPERS["bounded_persistent_of_lowerEndotactic"]
  end

  subgraph apps["Examples/BlowUp3D.lean & GMASRegime2A.lean"]
    BLOW["blowup3D_* (structure, non-existence, persistence)"]
    GMAS["gmas_regime2A_* (linkage / global / 3D example)"]
  end

  SWIT --> WIT
  WIT --> DRIFT
  SWIT --> DRIFT
  MONO_DOM --> NORM
  CERT --> NORM
  MARGIN --> NORM
  DRIFT --> NORM
  ACINF --> MONOTONE
  MONOTONE --> AFFMIN
  AFFMIN --> CONSTBR
  CONSTBR --> NORM
  FTOUCH --> NORM
  SCALEBOX --> AUX
  SCALESOL --> AUX
  NORM --> AUX
  AUX --> UNIF
  UNIF --> LIMINF
  UNIF --> BPERS
  TOCAR --> BPERS
  FIELD --> AUX
  BPERS --> BLOW
  UNIF --> GMAS
  WIT --> GMAS
```

**Reading the map.** The structural hypothesis enters only at `exists_drift_ratio` through the
witness forms. The analytic engine (`caratheodory_*_monotoneOn`) is independent of the
structure and feeds `constant_active_at_end`. These two streams meet in
`normalized_persistence`, the scale-free core; `..._aux` restores the scale $M$ and the
original variables, `Main` repackages the result, and the two application modules consume the
uniform theorem as a black box.

---

## 4. Step-by-Step Mathematical Derivation

Each step below is anchored to a unique Lean declaration. Private helpers are named exactly as
in the source.

### 4.1 The structural hypothesis and its witness forms

**Direction and lower endotacticity.** For $r \in \mathbb{R}^d$ the network is
*$r$-directed-endotactic* — [`LowerEndotacticPersistence.IsDirEndotactic`](LowerEndotactic.lean)
— if every reaction $e$ with $r \cdot \nu_e \ne 0$ whose source minimizes $r \cdot y$ over all
essential sources satisfies $0 < r \cdot \nu_e$. Lower endotacticity
([`LowerEndotacticPersistence.IsLowerEndotactic`](LowerEndotactic.lean)) imposes this for all
$r \in \mathbb{R}^d_{\ge 0}$; ordinary endotacticity
([`LowerEndotacticPersistence.IsOrdinaryEndotactic`](LowerEndotactic.lean)) for all $r \in
\mathbb{R}^d$.

**Witness reformulation.** The minimal-source-face definition is equivalent, over a finite
network, to a per-adverse-reaction witness statement:

$$
N \text{ is lower endotactic} \iff
\forall\, r \in \mathbb{R}^d_{\ge 0},\ \forall e \text{ with } r\cdot\nu_e < 0,\
\exists j :\ 0 < r\cdot\nu_j \ \wedge\ r \cdot y_j < r \cdot y_e .
$$

This is [`LowerEndotacticPersistence.isLowerEndotactic_iff_witness`](LowerEndotactic.lean)
(fixed-$r$ form: [`LowerEndotacticPersistence.isDirEndotactic_iff_witness`](LowerEndotactic.lean)).
The forward direction is subtle: given an adverse $e$, one minimizes $r \cdot y$ over the
*essential* face, obtains the minimizer $j$, applies the directed hypothesis to conclude $0 < r
\cdot \nu_j$, and then shows strictness $r \cdot y_j < r \cdot y_e$ by contradiction against the
directed condition at $e$ itself.

**Single strict witness.** The budget argument needs more than one witness per adverse
reaction; it needs **one** reaction $e^\ast$ whose source strictly undercuts *every* adverse
source simultaneously:

$$
\exists\, e^\ast :\quad 0 < r \cdot \nu_{e^\ast}
\quad\text{and}\quad
r \cdot y_{e^\ast} < r \cdot y_e \ \text{ for every } e \text{ with } r\cdot\nu_e < 0 .
$$

This is [`LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic`](LowerEndotactic.lean),
proved by taking $e^\ast$ to be the minimizer of $r \cdot y$ over the whole essential face: its
drift is positive by the directed hypothesis, and any adverse reaction sits strictly above it
in source score, since an adverse reaction can never be a face minimizer.

### 4.2 Monomial dominance from an exponent gap

The bridge from the linear source comparison $r \cdot y_f < r \cdot y_e$ to a multiplicative
comparison of monomials is purely computational. Writing a cube point as $x = (h^{p_1}, \dots,
h^{p_d})$ for $0 < h \le 1$, one has $x^{y} = h^{\,p \cdot y}$
([`LowerEndotacticPersistence.realMonomial_rpow`](Defs.lean)), and since $t \mapsto h^t$ is
decreasing for $h \le 1$, a gap $H \le p \cdot (z - y)$ yields

$$
x^{z} \;\le\; h^{H}\, x^{y}
\qquad\text{whenever } H \le p \cdot (z - y),\ 0 < h \le 1 .
$$

This is [`LowerEndotacticPersistence.realMonomial_le_of_exponent_gap`](Defs.lean). The
multiplicativity identities it rests on —
[`LowerEndotacticPersistence.realMonomial_mul_pos`](Defs.lean),
[`LowerEndotacticPersistence.realMonomial_div_const`](Defs.lean),
[`LowerEndotacticPersistence.realMonomial_neg_mul`](Defs.lean) — also drive the scale-change and
the GMAS fiber sum later. With the factor $h^H$ playing the role of the budget parameter $q$,
this lemma is what makes the drift budget of §4.4 applicable on the cube.

### 4.3 Carathéodory monotonicity of a finite minimum

The certificate produces the function $F(u) = \min_{\lambda \in \mathcal{L}}(r_\lambda \cdot u +
c_\lambda(h))$, and the heart of the barrier is that $F$, evaluated along the trajectory, is
nondecreasing. Under Carathéodory regularity the trajectory is only absolutely continuous, so
pointwise differentiation of the minimum is unavailable; the substitute is built in three
layers.

**Absolute continuity is preserved by finite minima.** Using
$\min(u,v) = \tfrac12(u + v - |u - v|)$ and the fact that $|\cdot|$ is $1$-Lipschitz
([`LowerEndotacticPersistence.ac_abs`](CaratheodoryMono.lean),
[`LowerEndotacticPersistence.ac_min`](CaratheodoryMono.lean)), a nonempty finite minimum of
absolutely continuous functions is absolutely continuous
([`LowerEndotacticPersistence.ac_finset_inf'`](CaratheodoryMono.lean)), by induction over the
`Finset`.

**Monotonicity from active-branch drift.** Let $F(t) = \inf'_{\lambda} g_\lambda(t)$ with each
$g_\lambda$ absolutely continuous on $[0,T]$. If, for almost every interior $t$, every branch
*active* at $t$ (i.e. attaining the minimum) has nonnegative derivative, then $F$ is monotone
on $[0,T]$:

$$
\Big( g_\lambda(t) = \min_\mu g_\mu(t) \implies 0 \le g_\lambda'(t) \Big)
\ \text{a.e.}
\quad\Longrightarrow\quad
F \text{ is monotone on } [0,T] .
$$

This is [`LowerEndotacticPersistence.caratheodory_finset_inf'_monotoneOn`](CaratheodoryMono.lean).
The proof selects, at a.e. $t$, a minimizing index $i$, observes that $u \mapsto g_i(u) - F(u)$
has an interior local minimum at $t$, applies Fermat (`IsLocalMin.hasDerivAt_eq_zero`) to get
$F'(t) = g_i'(t) \ge 0$, and integrates $F' \ge 0$ via the fundamental theorem of calculus for
absolutely continuous functions.

**Affine specialization along a Carathéodory curve.** When $g_\lambda(t) = r_\lambda \cdot x(t)
+ c_\lambda$ and $x_i(t) = x_i(0) + \int_0^t v_i$, each $g_\lambda$ is absolutely continuous
with a.e. derivative $r_\lambda \cdot v(t)$, so the hypothesis reduces to the drift condition
$0 \le r_\lambda \cdot v(t)$ at active $\lambda$:

$$
t \mapsto \min_{\lambda}\big( r_\lambda \cdot x(t) + c_\lambda \big)
\ \text{ is monotone on } [0,T],
$$

which is [`LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn`](CaratheodoryMono.lean),
with the endpoint corollary
[`LowerEndotacticPersistence.caratheodory_affineMinimum_le_end`](CaratheodoryMono.lean) giving
$F(x(0)) \le F(x(T))$. This is the exact interface the barrier consumes.

### 4.4 The drift budget

This is where lower endotacticity is spent. Fix a slope $r \in \mathbb{R}^d_{\ge 0}$ and a rate
box $[\ell, L]$ (here $0 < \ell \le L$). The claim is the existence of a positive constant $C =
C(N, r, \ell, L)$ such that a single favorable reaction pays for the entire adverse flux,
provided the adverse monomials are $q$-dominated by the witness monomial with $q \le C$:

$$
\Big( q \le C \ \wedge\ \big( r\cdot y_f < r\cdot y_e \Rightarrow x^{y_e} \le q\, x^{y_f} \big) \Big)
\ \Longrightarrow\
0 \le r \cdot f_k(x)
$$

for every $x \in \mathbb{R}^d_{>0}$ and every $k$ with $\ell \le k_e \le L$. This is
[`LowerEndotacticPersistence.exists_drift_ratio`](OneSidedBarrier.lean) *(private)*.

**Construction of $C$.** Write $a_e := r \cdot \nu_e$ and let $E^- = \{e : a_e < 0\}$ be the
adverse set. If $E^- = \varnothing$ every term of $r \cdot f_k(x) = \sum_e k_e x^{y_e} a_e$ is
nonnegative and $C = 1$ works. Otherwise take the single strict witness $e^\ast$ of §4.1 and set

$$
B := \sum_{e \in E^-} L\,|a_e| > 0, \qquad C := \frac{\ell\, a_{e^\ast}}{B} > 0 .
$$

**Why it closes.** Abbreviate $m_e := x^{y_e} > 0$. Dropping the nonnegative non-adverse terms,
and using $m_e \le q\, m_{e^\ast}$ for each adverse $e$ (valid since $r \cdot y_{e^\ast} < r
\cdot y_e$),

$$
-\!\!\sum_{e \in E^-}\! k_e m_e a_e
= \sum_{e \in E^-}\! k_e m_e (-a_e)
\le \sum_{e \in E^-}\! L\, q\, m_{e^\ast}\, (-a_e)
= B\, q\, m_{e^\ast},
$$

while the non-adverse witness term alone is at least $\ell\, a_{e^\ast} m_{e^\ast}$. Therefore

$$
r \cdot f_k(x) \ \ge\ \ell\, a_{e^\ast} m_{e^\ast} - B\, q\, m_{e^\ast}
= m_{e^\ast}\big( \ell\, a_{e^\ast} - B q \big) \ \ge\ 0,
$$

the last step being $q \le C = \ell a_{e^\ast}/B$. No sign condition on the complexes is used;
$m_e$ is a positive monomial regardless. The field-slope identity $r \cdot f_k(x) = \sum_e k_e
x^{y_e}\, (r \cdot \nu_e)$ used throughout is
[`LowerEndotacticPersistence.dot_field`](OneSidedBarrier.lean) *(private)*.

### 4.5 The one-sided barrier and the first-touch argument

This is the scale-free core,
[`LowerEndotacticPersistence.normalized_persistence`](OneSidedBarrier.lean) *(private)*. It
produces a single $h \in (0,1)$, depending only on $(N, \ell, L, \delta)$, such that every
admissible normalized trajectory $u$ with $u_j(0) \ge \delta$ and $u_j(s) \le \tfrac12$ for all
$s \ge 0$ satisfies $u_i(t) > h$ for all $t \ge 0$ and all $i$.

**The comparison set.** Fix the finite set
[`LowerEndotacticPersistence.comparisonDirections`](OneSidedBarrier.lean)

$$
D \;:=\; \{ e_1, \dots, e_d \}\ \cup\ \{\, y - z : y, z \in \mathcal{C}(N) \,\},
$$

the coordinate directions together with all differences of complexes. The coordinate
directions convert a bound on logarithmic coordinates into a statement about the active slope
itself; the complex differences convert source-score comparisons into monomial comparisons.

**Imported certificate and sign control.** From the vendored development one obtains a
sign-margin tolerance $\rho$ on $D$, a $(0,1;\rho)$-certificate $\mathcal{L}$ with scale bound
$h_0$ whose slopes satisfy $r_\lambda \in [0,1]^d \subset \mathbb{R}^d_{\ge 0}$ — property (C1)
— and a uniform activity bound — property (C2). A uniform sign gap $H \in (0,1]$ for the finite
slope set against $D$ gives, for any active label $\lambda$ at a cube point $h^p$ and any $v
\in D$ with $r_\lambda \cdot v \ne 0$,

$$
\big( 0 < p \cdot v \iff 0 < r_\lambda \cdot v \big)
\quad\text{and}\quad
H < |p \cdot v| .
$$

These are the local facts packaged in `hcontrol` inside `normalized_persistence`. (C1) is
exactly where the interval $[0,1]$, rather than $[-1,1]$, is used: it forces every slope to be
nonnegative, so §4.4 applies at every label.

**Inward drift at every cube point.** Combining the sign gap with monomial dominance (§4.2) and
the drift budget (§4.4): choosing $h$ small enough that $q := h^{H} \le C_{\min} := \min(\{1\}
\cup \{C_\lambda\})$, for every active $\lambda$ at $u = h^{p}$ and every rate vector $k$ in the
box,

$$
r_\lambda \cdot y_f < r_\lambda \cdot y_e
\ \Longrightarrow\
p \cdot (y_e - y_f) > H
\ \Longrightarrow\
u^{y_e} \le h^{H} u^{y_f} = q\, u^{y_f}
\ \Longrightarrow\
0 \le r_\lambda \cdot f_k(u) .
$$

This is the `hinward` block, feeding the drift hypothesis of
`caratheodory_affineMinimum_monotoneOn` through `constant_active_at_end` below.

**The constant branch.** Since $0 < H \le 1$ and $h^H < \delta$, the initial exponents satisfy
$0 < p_i(0) < H$, so any label $\lambda_0$ active at $u(0)$ has $r_{\lambda_0} = 0$: a nonzero
entry $r_{\lambda_0,i} \ne 0$ would, via the coordinate direction $e_i \in D$ and the sign gap,
force $H \le |p_i(0)| < H$. This is the `hz` step, using
[`GAC.Persistence.affineActive_slope_eq_zero`](OneSidedBarrier.lean). A zero-slope branch that
minimizes at time $0$ still minimizes at the end of any segment on which active branches have
nonnegative drift —
[`LowerEndotacticPersistence.constant_active_at_end`](OneSidedBarrier.lean) *(private)* — which
is precisely the affine-minimum monotonicity of §4.3 applied to
$F(u) = \min_\lambda (r_\lambda \cdot u + c_\lambda(h))$, giving $F(u(0)) \le F(u(\tau))$ and
hence $F(u(\tau)) = c_{\lambda_0}(h)$.

**First lower touch.** Suppose for contradiction $u_i(T) \le h$ for some $T, i$. By continuity
there is a first time $\tau \in (0, T]$ at which some coordinate $i^\ast$ reaches the lower face
$h$, with all coordinates $\ge h$ on $[0, \tau]$ —
[`LowerEndotacticPersistence.first_lower_touch`](OneSidedBarrier.lean) *(private)*, built from
the least element of the closed hitting set. On $[0,\tau]$ the trajectory stays in the trap $h
\le u_i \le \tfrac12 \le 1$, so $p(t) \in [0,1]^d$.

**Contradiction at the boundary.** The constant branch $\lambda_0$ is active at $u(\tau) =
h^{p(\tau)}$ by the previous paragraph, but $p_{i^\ast}(\tau) = \log_h u_{i^\ast}(\tau) =
\log_h h = 1$, so $|p_{i^\ast}(\tau)| = 1$; property (C2) with $\rho \le \tfrac12$ says a
zero-slope label cannot be active when some exponent equals $1$
([`GAC.Persistence.constant_branch_not_active_on_boundary`](OneSidedBarrier.lean)). This
contradiction shows no first touch occurs, so $u_i(t) > h$ for all $t \ge 0$. The strict margin
$u_i \le \tfrac12 < 1$ is exactly what keeps the uncontrolled upper face $u_i = 1$ out of
reach.

### 4.6 Scale restoration and the main theorems

**Normalization.** Set $S := 2M$, $u := x/S$, and rescale the rates by
$\widetilde\kappa(t)_e := \kappa(t)_e\, S^{\sigma_e - 1}$ with $\sigma_e := \sum_i y_{e,i}$.
Then $u$ is a Carathéodory solution under $\widetilde\kappa$
([`LowerEndotacticPersistence.scaled_solution`](OneSidedBarrier.lean) *(private)*), and
$\widetilde\kappa$ is admissible in a box $[\ell, L]$ depending only on
$(N, k_{\min}, k_{\max}, S)$
([`LowerEndotacticPersistence.scaled_rate_box`](OneSidedBarrier.lean) *(private)*). With the a
priori bound in force, $u$ lands in the regime of §4.5: $0 < u_i(t) \le \tfrac12$ and $u_i(0)
\ge \delta := \delta_0/(2M)$.

**Unscaled uniform bound.** Feeding the normalized constant $h$ back through the scaling gives
[`LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory_aux`](OneSidedBarrier.lean):
with $\varepsilon := 2Mh$, every admissible bounded trajectory satisfies $x_i(t) \ge
\varepsilon$. The empty-network case ($\mathcal{R} = \varnothing$) is handled separately with
$\varepsilon = \delta_0$, since then the field vanishes and $x \equiv x_0$.

**Main theorem (uniform persistence).**
[`LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory`](Main.lean)
is the direct repackaging of `..._aux`:

$$
\exists\, \varepsilon > 0\ \ \forall\, \kappa, x_0, x:\quad
\big(\text{admissible} \wedge \delta_0 \le x_{0,i} \le M \wedge \text{Carathéodory} \wedge x_i(t)\le M\big)
\ \Rightarrow\ \forall t \ge 0,\ \forall i,\ \varepsilon \le x_i(t).
$$

The $\exists \varepsilon$ stands outermost: one threshold for the whole admissible family.

**Positive $\liminf$ (per trajectory).** Fixing one bounded trajectory, the private bridge
[`LowerEndotacticPersistence.persistent_trajectory`](Main.lean) instantiates the uniform bound
at the trajectory's own initial minimum $\delta_0 := \min_i x_{0,i}$, then
[`LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory`](Main.lean) upgrades
the uniform-in-time bound to $\varepsilon \le \liminf_{t\to\infty} x_i(t)$ via
`Filter.le_liminf_of_le` (the a priori bound supplies the required coboundedness). Note the
quantifier shift: here $\varepsilon$ depends on the chosen trajectory.

**Classical mass action.** For an integer-complex network with a constant positive rate
vector, the canonical real-complex embedding
[`LowerEndotacticPersistence.ofNatNetwork`](Defs.lean) carries a global forward solution to a
Carathéodory solution
([`LowerEndotacticPersistence.IsGlobalForwardSolution.toCaratheodory`](Defs.lean)), and a
constant admissible rate box exists
([`LowerEndotacticPersistence.exists_admissibleRateHistory_const`](Defs.lean)). The result is
[`LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic`](Main.lean), the
higher-dimensional resolution of the classical lower-endotactic persistence problem, now also
covering real complexes and measurable rate histories.

### 4.7 A lower-endotactic network with finite-time blow-up

The separation example $N_{3\mathrm{D}}$ ([`Examples/BlowUp3D.lean`](Examples/BlowUp3D.lean))
has seven reactions on species $X, Y, Z$:

$$
X \to X{+}Y,\quad Y \to Y{+}Z,\quad Z \to X{+}Z,\quad
2X \to 0,\quad 2Y \to Y,\quad 2Z \to Z,\quad 3Z \to 4Z,
$$

with rates $1,1,1,\tfrac12,1,2,1$. Expanding the mass-action sum gives the field

$$
f(x) = \big( z - x^2,\ \ x - y^2,\ \ y - 2z^2 + z^3 \big),
$$

computed, not postulated — [`LowerEndotacticPersistence.blowup3D_massAction`](Examples/BlowUp3D.lean).
Source scores and drifts for $r = (a,b,c)$ are tabulated via
[`LowerEndotacticPersistence.sourceScore`](Examples/BlowUp3D.lean) *(private)* and
[`LowerEndotacticPersistence.driftScore`](Examples/BlowUp3D.lean) *(private)*.

- **Lower endotactic.**
  [`LowerEndotacticPersistence.blowup3D_isLowerEndotactic`](Examples/BlowUp3D.lean). The three
  cyclic reactions $X\to Y\to Z\to X$ witness each quadratic degradation: whenever a
  degradation is adverse, a cyclic reaction has positive drift and strictly smaller source
  score. The Lean proof reduces to a `fin_cases`/`grind` case split over the support of $r \in
  \mathbb{R}^3_{\ge 0}$.
- **Not ordinary endotactic.**
  [`LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic`](Examples/BlowUp3D.lean). At $r
  = (0,0,-1)$ the essential reactions are $Y\to Y{+}Z$, $2Z\to Z$, $3Z\to 4Z$ with source
  scores $0, -2, -3$; the minimizer $3Z\to 4Z$ has drift $-1 < 0$, violating the test in a
  direction with a negative entry.
- **Not weakly reversible.**
  [`LowerEndotacticPersistence.blowup3D_not_weaklyReversible`](Examples/BlowUp3D.lean). The zero
  complex $0 = (0,0,0)$ is the target of $2X\to 0$ and the source of nothing, so it has
  out-degree zero and lies on no directed cycle.
- **Finite-time obstruction.**
  [`LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed`](Examples/BlowUp3D.lean).
  From $(1,1,4)$ there is no global positive solution. The machine-checked argument shows $z$
  stays above $3$ (a first-exit argument), hence $\dot z = y + z^2(z-2) > z^2$, and then
  $w(t) := z(t)^{-1} + t$ is antitone on $[0, \tfrac14]$ with $w(0) = \tfrac14$, forcing $z(T)^{-1}
  + T \le \tfrac14$ — impossible past $t = \tfrac14$. (The sharper classical statement that the
  maximal solution explodes with $z \to +\infty$ by $t = \tfrac14$ is an analytical complement,
  not part of the formal development.)
- **Bounded trajectory and persistence.**
  [`LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent`](Examples/BlowUp3D.lean).
  The point $(1,1,1)$ is a positive equilibrium (the field vanishes there, giving a bounded
  constant solution), and every bounded positive solution under any positive rate vector is
  persistent, by applying `bounded_persistent_of_lowerEndotactic`. So blow-up and uniform
  persistence of bounded trajectories coexist inside one lower-endotactic network.

### 4.8 Generalized mass-action systems in Regime 2A

A generalized mass-action network ([`LowerEndotacticPersistence.GMASNetwork`](GMASRegime2A.lean))
separates the stoichiometric source $y^s_e$, target $y^t_e$, and an independent kinetic complex
$y^k_e$ driving the monomial
([`LowerEndotacticPersistence.gmasMassAction`](GMASRegime2A.lean)). The network is in
**Regime 2A** ([`LowerEndotacticPersistence.Regime2A`](GMASRegime2A.lean)) for a class map
$\mathrm{cls} : G \to L$ when there are $D \in \mathbb{R}^d_{>0}$, $\alpha : L \to
\mathbb{R}_{>0}$ and $c : L \to \mathbb{R}^d$ with

$$
y^k_e \;=\; \alpha_{\mathrm{cls}(e)}\, (D \odot y^s_e) + c_{\mathrm{cls}(e)},
\qquad (D \odot y)_i := D_i y_i .
$$

A negative coordinate of $c_{\mathrm{cls}(e)}$ can produce a **negative inhibitory kinetic
order**, so the regime genuinely extends mass action.

**Diagonal change of variables.** Set $z := D \odot x$ and define the transformed real-complex
network by the edge map
[`LowerEndotacticPersistence.Regime2A.edge`](GMASRegime2A.lean) /
[`LowerEndotacticPersistence.Regime2A.network`](GMASRegime2A.lean), with the **fiber-summed
rate** [`LowerEndotacticPersistence.Regime2A.mergedRate`](GMASRegime2A.lean)

$$
\hat k_q \;=\; \sum_{e :\ \phi(e) = q} \frac{k_e}{\alpha_{\mathrm{cls}(e)}}\, D^{-y^k_e},
$$

a sum of positive numbers over each nonempty fiber
([`LowerEndotacticPersistence.Regime2A.fiber_card_bounds`](GMASRegime2A.lean)). The core
identity is the fiber-summed isomorphism

$$
D_i\, f^{G}_k(x)_i \;=\; f^{\hat N}_{\hat k}(D \odot x)_i,
$$

[`LowerEndotacticPersistence.Regime2A.massAction_eq`](GMASRegime2A.lean), which merges distinct
reactions sharing an image without any injectivity assumption, because merged reactions share
kinetic source and transformed reaction vector.

**Transfer lemmas.** The rate box transfers to $[\ell, L]$ chosen before the time dependence
([`LowerEndotacticPersistence.Regime2A.admissible_rate_box`](GMASRegime2A.lean)), and
solvability transfers both ways: $x$ solves $G$ under $\kappa$ iff $z = D \odot x$ solves $\hat
N$ under $\hat\kappa$ ([`LowerEndotacticPersistence.Regime2A.solution_iff`](GMASRegime2A.lean)).

**Structure is preserved.** Classwise lower endotacticity
([`LowerEndotacticPersistence.IsClasswiseLowerEndotactic`](GMASRegime2A.lean)) of $(G,
\mathrm{cls})$ implies lower endotacticity of $\hat N$
([`LowerEndotacticPersistence.Regime2A.lowerEndotactic`](GMASRegime2A.lean)): with $w := D
\odot r \in \mathbb{R}^d_{\ge 0}$, the reaction-vector and source-score computations
($r \cdot (q_2 - q_1) = \alpha\, w \cdot (y^t - y^s)$ and $r \cdot q_1 = \alpha\, w \cdot y^s +
r \cdot c$) move the witness from $G$ to $\hat N$ inside a single class. The single-class
reduction is
[`LowerEndotacticPersistence.isClasswiseLowerEndotactic_of_single_class`](GMASRegime2A.lean).

**Persistence theorems.** Composing the transfers with the main theorem gives
[`LowerEndotacticPersistence.gmas_regime2A_linkage_persistence`](GMASRegime2A.lean): with
$m := \min_i D_i$, $B := \max_i D_i$, the transformed trajectory lies in $[m\delta_0, BM]$, the
main theorem yields $\eta > 0$, and $\varepsilon := \eta/B$ works. The single-class corollary
is [`LowerEndotacticPersistence.gmas_regime2A_global_persistence`](GMASRegime2A.lean).

**Inhibitory 3D example.** The five-reaction system
([`LowerEndotacticPersistence.Inhibitory3D`](GMASRegime2A.lean)) with a directed triangle
$s_0 \to s_1 \to s_2 \to s_0$ and a reversible pair $s_3 \rightleftarrows s_4$, data
$D = (\tfrac32, \tfrac{7}{10}, 2)$, $\alpha = (\tfrac12, \tfrac95)$, $c = ((0,0,-\tfrac25),
(\tfrac3{10}, -\tfrac15, 0))$, has genuine negative kinetic orders $-\tfrac25$ in $Z$ and
$-\tfrac15$ in $Y$
([`LowerEndotacticPersistence.Inhibitory3D.inhibitory_orders`](GMASRegime2A.lean)); both classes
are classwise lower endotactic by the cycle/pair argument
([`LowerEndotacticPersistence.Inhibitory3D.classwiseLowerEndotactic`](GMASRegime2A.lean)); and
uniform persistence follows
([`LowerEndotacticPersistence.gmas_regime2A_3D_example`](GMASRegime2A.lean)).

---

## 5. Complete Verified Theorem Index

The entry `Conjecture-LowerEndotacticPersistence` in
[`formalization.yaml`](../../formalization.yaml) (status `proved`, axioms `standard_only`)
registers exactly **14** verified declarations across five modules. Each is listed below with
its fully qualified name and the statement it certifies. All names carry the namespace prefix
`LowerEndotacticPersistence`.

### Module `Conjectures.LowerEndotacticPersistence.LowerEndotactic` — [`LowerEndotactic.lean`](LowerEndotactic.lean)

| # | FQN | Statement |
|---|---|---|
| 1 | `isLowerEndotactic_iff_witness` | Lower endotacticity is equivalent to the per-adverse-reaction witness form over all $r \in \mathbb{R}^d_{\ge 0}$. |
| 2 | `exists_single_strict_witness_of_lowerEndotactic` | One reaction $e^\ast$ with positive drift whose source strictly undercuts every adverse source simultaneously. |

### Module `Conjectures.LowerEndotacticPersistence.CaratheodoryMono` — [`CaratheodoryMono.lean`](CaratheodoryMono.lean)

| # | FQN | Statement |
|---|---|---|
| 3 | `caratheodory_affineMinimum_monotoneOn` | An affine minimum along a coordinatewise-integral curve is monotone when every active functional has nonnegative drift a.e. |

### Module `Conjectures.LowerEndotacticPersistence.Main` — [`Main.lean`](Main.lean)

| # | FQN | Statement |
|---|---|---|
| 4 | `uniform_persistence_of_lowerEndotactic_caratheodory` | Uniform persistence: one $\varepsilon$ for all admissible bounded trajectories ($\exists\varepsilon$ outermost). |
| 5 | `liminf_pos_of_lowerEndotactic_caratheodory` | Per-trajectory positive $\liminf$ of every species for a bounded Carathéodory solution. |
| 6 | `bounded_persistent_of_lowerEndotactic` | Classical integer-complex mass-action networks inherit persistence through the real-complex embedding. |

### Module `Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D` — [`Examples/BlowUp3D.lean`](Examples/BlowUp3D.lean)

| # | FQN | Statement |
|---|---|---|
| 7 | `blowup3D_isLowerEndotactic` | The seven-reaction 3D network $N_{3\mathrm{D}}$ is lower endotactic. |
| 8 | `blowup3D_not_ordinaryEndotactic` | $N_{3\mathrm{D}}$ is not ordinary endotactic (fails at $r=(0,0,-1)$). |
| 9 | `blowup3D_not_weaklyReversible` | $N_{3\mathrm{D}}$ is not weakly reversible (zero complex has out-degree zero). |
| 10 | `blowup3D_no_global_positive_solution_from_blowup_seed` | No global positive solution from $(1,1,4)$. |
| 11 | `blowup3D_has_bounded_solution_and_persistent` | A bounded positive equilibrium at $(1,1,1)$ exists, and all bounded positive solutions are persistent. |

### Module `Conjectures.LowerEndotacticPersistence.GMASRegime2A` — [`GMASRegime2A.lean`](GMASRegime2A.lean)

| # | FQN | Statement |
|---|---|---|
| 12 | `gmas_regime2A_linkage_persistence` | Uniform persistence for Regime 2A generalized mass-action systems with classwise lower endotacticity. |
| 13 | `gmas_regime2A_global_persistence` | Single-class corollary: global affine-diagonal kinetics over a lower-endotactic stoichiometric network. |
| 14 | `gmas_regime2A_3D_example` | The two-linkage inhibitory 3D system (negative kinetic orders) is uniformly persistent. |

Each of these 14 declarations depends only on the three standard foundational axioms of Mathlib
— `propext`, `Classical.choice`, `Quot.sound` — consistent with the `axioms: standard_only`
registration.

---

## 6. Reproducibility

**Source layout.** All modules are under
[`Conjectures/LowerEndotacticPersistence/`](.): `Defs.lean`, `LowerEndotactic.lean`,
`CaratheodoryMono.lean`, `OneSidedBarrier.lean`, `Main.lean`, `Examples/BlowUp3D.lean`,
`GMASRegime2A.lean`. The companion manuscript is [`paper/main.tex`](paper/main.tex) with
bibliography [`paper/references.bib`](paper/references.bib).

**Registry check.** The repository checker validates the registry, metadata, public hygiene,
statement hashes, and Lean source scan:

```
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

This passes with no regressions; it inspects `.lean` sources and registry files only, so this
Markdown document does not affect it.

**Full build.** Compiling the Lean development (Lean 4 + Mathlib, via the project's `lakefile`
and pinned toolchain) checks every declaration in the index above. The `--skip-axioms` flag
above omits only the separate axiom audit; running the checker without it re-verifies that the
14 registered declarations rest on the standard foundation.

**What is and is not formalized.** The three top-level persistence theorems, the structural and
non-existence results for $N_{3\mathrm{D}}$, and the Regime 2A theorems are machine-checked. The
linearized stability of the equilibrium $(1,1,1)$, the uniform bound on compact subsets of its
basin, the classical finite-time explosion statement, and the two-species counterexample to the
necessity of the upper bound are analytical complements, proved conventionally in the
manuscript and deliberately outside the formal development. The existence of the one-sided
affine certificate (§4.5) is imported from the vendored library and used only through its two
defining properties.

