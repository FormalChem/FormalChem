# Derivation: Mohar's Median Eigenvalue Conjecture and its Spectral Extensions

> Companion derivation note for the kernel-verified Lean 4 suite `Conjecture-Mohar-MedianEigenvalues` (domain `Structure`, status `proved`, axioms `standard_only`). This document reconstructs the mathematics of the full proof and anchors every verified step to its registered Lean declaration. The authoritative statements live in the `.lean` modules and in the companion manuscript [`paper/main.tex`](paper/main.tex); the registry of verified declarations is [`formalization.yaml`](../../formalization.yaml) and the human-readable overview is [`README.md`](README.md).

## Executive Summary

Let $G=(V,E)$ be a nonempty finite simple graph on $n=|V|\ge 1$ vertices with adjacency matrix $A_G\in\{0,1\}^{n\times n}$ and real eigenvalues $\lambda_1(G)\ge\lambda_2(G)\ge\cdots\ge\lambda_n(G)$. Writing the $1$-based median indices $h=\lfloor(n+1)/2\rfloor$ and $\ell=\lceil(n+1)/2\rceil$, the **upper** and **lower median eigenvalues** are $\lambda_h(G)$ and $\lambda_\ell(G)$. In the $0$-based convention of Mathlib's nonincreasing sequence `Matrix.IsHermitian.eigenvalues₀`, these are the indices $\lfloor(n-1)/2\rfloor$ and $\lfloor n/2\rfloor$. This suite establishes four results, all cross-checked in the Lean 4 kernel.

1. **Complete resolution of Mohar's (2015) conjecture for every integer $d\ge 2$.** For every nonempty finite simple graph with maximum degree $\Delta(G)\le d$,
   $$-\sqrt{d-1}\le\lambda_\ell(G)\le\lambda_h(G)\le\sqrt{d-1},\qquad |\lambda_h(G)|,|\lambda_\ell(G)|\le\sqrt{d-1}.$$
   This closes the $64$ open degrees left by Acharya–Jiang–Zhang (2026) by combining a uniform five-interval analytic argument for all $d\ge 40$, the perfect-square case $d=k^2+1$, an odd-degree neighborhood-wedge moment inequality for $d\in\{3,7\}$, pure-kernel reflective Sylvester-resultant integrality certificates for the $32$ finite non-square degrees below $40$, and a dedicated quartic argument for $d=2$.

2. **Disproof of the Acharya–Jiang–Zhang average-degree relaxation (Conjecture 6.4), for both connected and disconnected graphs.** The disconnected witness $\mathrm{Petersen}\sqcup(K_4\square K_4)$ ($26$ vertices, $63$ edges, $\bar d=63/13$, with $\lambda_\ell \le -2$ Lean-proved and $\lambda_\ell = -2$ from the explicit spectrum) refutes the conjecture on $d\in[63/13,5)$; an explicit $16$-vertex, $39$-edge connected $E_8$-root graph ($\bar d=39/8$, $\lambda_\ell=-2$ Lean-proved) refutes the connected version on $d\in[39/8,5)$.

3. **Quantitative strict spectral gaps below $\sqrt{d-1}$** at the non-projective-plane degrees $d=7$ (unconditional, via a self-contained rational Bruck–Ryser proof for order $6$) and $d=11$ (conditional on the nonexistence of a projective plane of order $10$), and for connected non-bipartite graphs at $d=4$.

4. **Structural bounds and moment obstructions toward Conjecture 6.2** ($|\lambda_h|,|\lambda_\ell|\le\sqrt 2$ for connected non-bipartite quartic graphs): a bound of $5/4$ at girth $\ge 7$, $7/5$ for triangle-free sparse-cycle graphs and for cubic line graphs, induced-subgraph and balanced-partition criteria, and a formalized degree-$\le 8$ moment no-go theorem at girth $6$.

The suite comprises **52 Lean 4 modules** with **64 kernel-verified declarations** registered from **8 entry modules**, compiling under `Lean 4.36.0` / `Mathlib v4.36.0` with zero `sorry`, zero `native_decide`, and transitive axioms restricted to $\{\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}\}$.

---

## 1. Chemical Graph Theory and the Spectral Problem Statement

In Hückel molecular orbital theory, the $\pi$-electron skeleton of a conjugated hydrocarbon is modeled by a graph $G$ whose vertices are carbon $p$-orbitals and whose edges are $\pi$-bonds. Within the Hückel approximation the orbital energies are the eigenvalues of the adjacency matrix $A_G$ (in units of the resonance integral $\beta$, relative to the Coulomb integral $\alpha$). For a closed-shell system with $n$ orbitals filled by $n$ electrons in pairs, the highest occupied and lowest unoccupied molecular orbitals (HOMO and LUMO) are precisely the two **median eigenvalues** $\lambda_h(G)$ and $\lambda_\ell(G)$, and the HOMO–LUMO gap $\lambda_h-\lambda_\ell$ controls kinetic stability, optical response, and conductivity. Fowler and Pisanski made the graph-theoretic study of these median levels systematic through their HOMO–LUMO maps.

Because carbon is at most tetravalent, the relevant graphs have bounded maximum degree. Mohar (2015) proved $R(d)\le\sqrt d$ for $d\ge 3$ (where $R(d)$ is the supremum of $\max(|\lambda_h|,|\lambda_\ell|)$ over graphs of maximum degree $\le d$), showed $R(3)=\sqrt 2$, and conjectured the sharp bound

$$R(d)\le\sqrt{d-1}\qquad\text{for every integer }d\ge 3.$$

The extremal configurations are the incidence graphs of finite projective planes $PG(2,q)$ with $q=d-1$, whose spectrum $\{d^{(1)},(\sqrt q)^{(q^2+q)},(-\sqrt q)^{(q^2+q)},(-d)^{(1)}\}$ attains $|\lambda_h|=|\lambda_\ell|=\sqrt{d-1}$. Mohar and Tayfeh-Rezaie established the stronger bipartite dichotomy ($\le\sqrt{d-2}$ off the projective-plane incidence graphs), and Acharya, Jiang, and Zhang (2026) proved the general upper bound $\lambda_h(G)\le\sqrt{d-1}$ together with the lower bound $\lambda_\ell(G)\ge-\sqrt{d-1}$ in three regimes (triangle-free graphs; perfect-square thresholds $d-1=k^2$; and all $d\ge 75$), leaving $64$ open degrees $d\in\{4,\dots,74\}\setminus\{5,10,17,26,37,50,65\}$ and posing Conjectures 6.2 and 6.4.

The central object throughout is the **normalized $r$-th spectral moment**
$$M_r(G):=\frac1n\operatorname{tr}(A_G^r)=\frac1n\sum_{i=1}^n\lambda_i(G)^r,$$
whose low orders encode graph combinatorics: $M_1=0$, $M_2=\bar d(G)=\tfrac{2|E|}{n}$, $\tfrac n2 M_3=\#\{\text{triangles}\}\cdot 3$, and $\operatorname{tr}(A_G^4)=\sum_v(2d_v^2-d_v)+(\text{4-cycle terms})$. The proofs reduce spectral tail counts to moment inequalities combined with the algebraic integrality of the characteristic polynomial.

## 2. Explicit Model Assumptions and Scope Boundaries

**Graph model.** All graphs are finite, simple (no loops, no multi-edges), and undirected, formalized as Mathlib `SimpleGraph V` with `[Fintype V] [DecidableRel G.Adj]`. The adjacency matrix is symmetric $0/1$, so `adjHermitian G` is Hermitian and its eigenvalues are real. Nonemptiness ($n\ge 1$) is carried as `[Nonempty V]` or `0 < n`; the median indices are total functions of $n$ under the $0$-based convention above.

**Degree hypothesis.** Results of type 1, 3, and 4 assume the **maximum-degree** bound $\Delta(G)\le d$, stated as `∀ v, G.degree v ≤ d`. Result 2 concerns the strictly weaker **average-degree** hypothesis $\bar d(G)\le d$ and shows it does *not* suffice.

**What is Lean-verified versus analytically verified.** The suite maintains a strict separation of evidence tiers, mirrored in [`README.md`](README.md) and the manuscript's status table:

- **Kernel-verified (the 64 registered declarations):** Theorem 1 for all $d\ge 2$; the Conjecture 6.4 disproofs (disconnected and connected); the $P_d(A)^2$ spectral-defect gaps at $d=4,7,11$ with the axiom-free Bruck–Ryser order-$6$ theorem; and the Conjecture 6.2 structural bounds, cubic line-graph bounds, majority/partition criteria, and the degree-$\le 8$ girth-$6$ no-go theorem.
- **Analytically / exact-rational verified, not in the 64:** the average-degree positive theorems (minimum-eigenvalue bound, large-independence-number case, star-bridged exclusion, four-moment obstruction), the sixth-moment weighted-Laplacian low-triangle gaps, and the high-triangle dual / mid-triangle LP certificates. These rest on explicit algebraic proofs and exact rational certificates, and are flagged as such below and in [`paper/main.tex`](paper/main.tex).

**Conditional hypotheses.** The $d=11$ gap is stated under the explicit hypothesis `¬ HasProjectivePlane 10` (the Lam–Thiel–Swiercz 1989 result, not re-proved here); the $d=7$ gap is unconditional because order $6$ is excluded inside the suite. No numerical value in this document is a conjecture: every displayed constant is either kernel-checked or backed by an exact rational certificate as indicated.

## 3. Proof Architecture and the 52-Module Dependency Map

The suite is organized into three source trees. [`D4/`](D4/) (6 modules) is the standalone $d=4$ lower-median certificate. [`General/`](General/) (41 modules) carries the complete proof for all $d\ge 2$: a shared moment/integrality base, the reflective kernel checker and its $31$ non-square degree certificates (`Pilot6`, `Pilot7`, and the $29$ files under `General/SmallDegrees/`), the uniform large-$d$ analytic proof, and the assembly modules `MoharTheorem` and `MoharAllD`. [`Extensions/`](Extensions/) (5 modules) hosts the Conjecture 6.4 disproofs, the non-projective-plane gaps, and the Conjecture 6.2 structural results. The diagram collapses the $29$ degree-certificate files under `General/SmallDegrees/` into a single node; expanded, the three trees total $6+41+5=52$ modules.

```mermaid
flowchart TD
    subgraph D4["D4/ (6 modules): standalone d=4 certificate"]
        D4P["D4/Polynomials.lean"]
        D4GM["D4/GraphMoments.lean"]
        D4IB["D4/IntervalBounds.lean"]
        D4CB["D4/CertificateBounds.lean"]
        D4INT["D4/Integrality.lean"]
        D4M["D4/Main.lean (4 exports)"]
        D4P --> D4IB
        D4P --> D4INT
        D4IB --> D4CB
        D4GM --> D4M
        D4INT --> D4M
        D4CB --> D4M
    end

    subgraph GEN["General/ (41 modules): all d >= 2"]
        GGM["General/GraphMoments.lean"]
        GINT["General/Integrality.lean"]
        GRA["General/ReflectiveArithmetic.lean"]
        GRP["General/ReflectivePolynomials.lean"]
        GRC["General/ReflectiveChecker.lean"]
        GP6["General/Pilot6.lean (d=6)"]
        GP7["General/Pilot7.lean (d=7)"]
        GSD["General/SmallDegrees/D*.lean (29 modules)"]
        GUS["General/UpperAndSquare.lean"]
        GLD["General/LargeD.lean (d >= 40)"]
        GSDA["General/SmallDegreesAll.lean"]
        GMT["General/MoharTheorem.lean (5 exports)"]
        GMAD["General/MoharAllD.lean (2 exports)"]
        GGM --> GINT
        GINT --> GRA
        GRA --> GRP
        GRP --> GRC
        GRC --> GP6
        GRC --> GP7
        GRC --> GSD
        GINT --> GUS
        GINT --> GLD
        GUS --> GSDA
        GP6 --> GSDA
        GP7 --> GSDA
        GSD --> GSDA
        GSDA --> GMT
        GLD --> GMT
        GMT --> GMAD
    end

    subgraph EXT["Extensions/ (5 modules): 6.4 disproof, gaps, 6.2 bounds"]
        X64D["Extensions/Conjecture64Disproof.lean (9 exports)"]
        X64C["Extensions/Conjecture64Connected.lean (8 exports)"]
        X62G["Extensions/Conjecture62Girth.lean (5 exports)"]
        X62E["Extensions/Conjecture62Extensions.lean (21 exports)"]
        XNPP["Extensions/NonProjectivePlaneGaps.lean (10 exports)"]
    end

    D4M --> GSDA
    GGM --> X64D
    GGM --> X64C
    GINT --> X62G
    GINT --> X62E
    GUS --> XNPP
```

The eight entry modules carrying the $64$ registered declarations are the shaded leaves `D4/Main.lean` (4), `General/MoharTheorem.lean` (5), `General/MoharAllD.lean` (2), `Extensions/Conjecture64Disproof.lean` (9), `Extensions/Conjecture64Connected.lean` (8), `Extensions/Conjecture62Girth.lean` (5), `Extensions/Conjecture62Extensions.lean` (21), and `Extensions/NonProjectivePlaneGaps.lean` (10). The reflective checker triad (`ReflectiveArithmetic` → `ReflectivePolynomials` → `ReflectiveChecker`) is the trusted computational core: it reduces each finite-degree certificate to integer cross-multiplication inequalities discharged by `decide +kernel`, never `native_decide`.

## 4. Step-by-Step Mathematical Derivation

Each step names the registered Lean declaration that discharges it (fully qualified) together with a link to its source module.

### 4.1 Moment constraints, the odd-degree wedge, and resultant integrality

For any $n$-vertex simple graph with $\Delta(G)\le d$, writing $\delta_{v,w}:=(A_G^2)_{v,w}\in\mathbb Z_{\ge 0}$ for the number of $2$-walks from $v$ to $w$, the basic constraints are
$$|\lambda_v|\le d,\qquad M_1=0,\qquad M_2=\tfrac1n\textstyle\sum_v d_v\le d,\qquad M_3\ge 0.$$
Since $\operatorname{tr}(A_G^4)=\sum_{v,w}\delta_{v,w}^2$, $\delta_{v,v}=d_v$, and $\delta_{v,w}^2\ge\delta_{v,w}$ for $w\ne v$, one has the exact identity
$$\operatorname{tr}(A_G^4)=\sum_{v}(2d_v^2-d_v)+\sum_{v}\sum_{w\ne v}(\delta_{v,w}^2-\delta_{v,w}),$$
and the pointwise completion of the square $(4d-1)d_v-(2d_v^2-d_v)=2d^2-2(d-d_v)^2\le 2d^2$ yields the **fourth-moment inequality** $(4d-1)M_2-M_4\le 2d^2$.

For odd $d$ (crucially $d=7$, and $d=3$) this sharpens by coupling triangles against $4$-cycles. Dropping nonnegative terms off the neighborhoods and using that an induced $1$-regular subgraph on all $d$ neighbors is impossible for odd $d$ (handshake parity) gives the **odd-degree neighborhood-wedge inequality**
$$(4d-1)M_2-M_4+M_3\le 2d^2+d-1.$$

To convert moment inequalities into eigenvalue tail bounds, the characteristic polynomial $\chi_{A_G}(X)\in\mathbb Z[X]$ is factored over $\mathbb Z$ by Gauss's lemma. For monic irreducible $P_i\in\mathbb Z[X]$, each Sylvester resultant $\operatorname{Res}(g,P_i)$ is a nonzero integer, so $\sum_v\log|P_i(\lambda_v)|\ge 0$ (with $\log 0:=0$). Pairing a nonnegative combination of the moment functionals with a jump term $-h\cdot\mathbf 1_{x<-\sqrt{d-1}}$ and a strictly negative dual expectation $E_{\mathrm{dual}}<0$ forces $2\cdot\#\{v:\lambda_v<-\sqrt{d-1}\}<n$, hence $\lambda_\ell(G)\ge-\sqrt{d-1}$. This is the reflective-certificate schema; its soundness is the content of the `General/ReflectiveChecker.lean` core underlying the entry theorems below.

### 4.2 The four-pillar proof of Mohar's bound for $d\ge 3$, and $d=2$

**Pillar A (upper bound, all $d\ge 3$).** With $s=\sqrt{d-1}$, $A=d+2s$, $B=d^2+2ds+2s^2$, the quartic $f(x)=(B-Ax)(x+s)^2(x+d)$ expands in the moment basis with nonpositive cubic coefficient and satisfies $f(x)\ge 0$ on $[-d,s]$ and $f(x)\ge f(d)$ on $[s,d]$. The squeeze $\tfrac{f(d)}2 n\le\sum_v f(\lambda_v)\le\tfrac{f(d)}2 n$ forces every $\lambda_v$ above $s$ to equal $d$, contradicting $M_2\le d$ for $d\ge 3$. Hence $\lambda_h(G)\le\sqrt{d-1}$.

**Pillar C (perfect-square lower bound $d=k^2+1$).** Applying the resultant inequality to $P(X)=X+k$ and the pointwise bound derived from $\log u\le u-1$ (using $(s-k)(s+k)=1$) shows $2\#\{v:\lambda_v<-k\}\ge n$ forces $\lambda_v^2=d$ for all $v$, which violates the fourth-moment inequality. This covers $d\in\{2,5,10,17,26,37,\dots\}$.

**Pillar B (uniform five-interval analytic proof, all $d\ge 40$).** A single explicit quartic family $q_s$ with fixed rational constants $r=\tfrac{11}{10}$, $k=\tfrac{50}{121}$, $\rho=\tfrac{18}{5}$, $\delta=\tfrac1{2000}$ bounds $\log|x^2-s^2|\le\varphi_s(x)$ pointwise on $[-d,d]$ across five regimes (near-root, central-left, central-right, far-right, left-tail), while the dual expectation $E(s)$ satisfies $E(\tfrac{156}{25})<-\tfrac1{2000}$ and $E'(s)\le-\tfrac1{20s}<0$ for $s\ge 6$. Applying the resultant inequality to $A_G^2$ and the always-irreducible $Y-(d-1)$ then gives $\lambda_\ell(G)\ge-\sqrt{d-1}$ uniformly for all $d\ge 40$.

**Pillar D (the $32$ finite non-square degrees below $40$).** Each degree is certified by Lemma-4.1 reflective packets: $d=4$ uses $5$ irreducible polynomials across $85$ rational leaves with dual bound $E=-1863/2{,}000{,}000$; $d=6$ uses $9$ polynomials ($181$ leaves); $d=7$ and $d=3$ invoke the odd-degree wedge with positive multiplier $j$; the remaining $28$ degrees use $2$–$6$ polynomials each. All $31$ non-$d{=}4$ files aggregate to $89$ polynomial packets and $1{,}919$ leaf intervals, reduced by `decide +kernel`.

**Completion to $d=2$.** The lower bound follows from Pillar C at $k=1$; the upper bound $\lambda_h\le 1$ uses the dedicated quartic $f_2(x)=(\tfrac52-x)(x+1)^2(x+2)$ with the shifted-second-moment squeeze.

These pillars are assembled, for $d\ge 3$, into the five exports of [`General/MoharTheorem.lean`](General/MoharTheorem.lean):

- **`MoharGeneral.mohar_neg_tail_lt`** — the strict negative-tail count $2\#\{v:\lambda_v<-\sqrt{d-1}\}<n$.
- **`MoharGeneral.mohar_lower_bound`** — $\lambda_\ell(G)\ge-\sqrt{d-1}$.
- **`MoharGeneral.mohar_median_bounds`** — the two-sided chain $-\sqrt{d-1}\le\lambda_\ell\le\lambda_h\le\sqrt{d-1}$.
- **`MoharGeneral.mohar_median_abs_bounds`** — $|\lambda_h|,|\lambda_\ell|\le\sqrt{d-1}$ over an abstract vertex type.
- **`MoharGeneral.mohar_median_abs_bounds_fin`** — the same specialized to `SimpleGraph (Fin n)`.

The standalone $d=4$ lower-median certificate is exported from [`D4/Main.lean`](D4/Main.lean): **`MoharD4.mohar_d4_neg_tail_lt_general`** and **`MoharD4.mohar_d4_neg_tail_lt`** (negative-tail counts), **`MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general`** and **`MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three`** ($\lambda_\ell(G)\ge-\sqrt 3$).

### 4.3 Assembly to all integer $d\ge 2$

The extension from $d\ge 3$ to $d\ge 2$ is the case split in [`General/MoharAllD.lean`](General/MoharAllD.lean): for $d=2$ it combines the Pillar-C lower bound at $k=1$ with the dedicated upper bound and the antitone ordering of `eigenvalues₀`, and for $d\ge 3$ it defers to §4.2. The two user-facing theorems are **`MoharGeneral.mohar_median_abs_bounds_ge_two`** (abstract vertex type) and **`MoharGeneral.mohar_median_abs_bounds_ge_two_fin`** (`Fin n`), each concluding
$$\Big|(\text{adjHermitian }G).\mathrm{eigenvalues}_0\,\lfloor(n-1)/2\rfloor\Big|\le\sqrt{d-1}\ \wedge\ \Big|(\text{adjHermitian }G).\mathrm{eigenvalues}_0\,\lfloor n/2\rfloor\Big|\le\sqrt{d-1}.$$
This is the complete, unconditional resolution of Mohar's conjecture.

### 4.4 Disproof of Conjecture 6.4: the disconnected witness

Let $G_0:=\mathrm{Petersen}\sqcup(K_4\square K_4)$, the disjoint union of the Petersen graph $\mathrm{srg}(10,3,0,1)$ (spectrum $\{3^{(1)},1^{(5)},(-2)^{(4)}\}$) and the $4\times 4$ rook graph $\mathrm{srg}(16,6,2,2)$ (spectrum $\{6^{(1)},2^{(6)},(-2)^{(9)}\}$). Then $G_0$ has $n=26$, $m=63$, degree sum $126$, average degree $\bar d(G_0)=63/13\approx 4.846$, and spectrum $\{6^{(1)},3^{(1)},2^{(6)},1^{(5)},(-2)^{(13)}\}$, so the lower median is $\lambda_{14}(G_0)=-2$. For every $d\in[63/13,5)$ the hypothesis $\bar d(G_0)\le d$ holds while $|\lambda_\ell(G_0)|=2>\sqrt{d-1}$. The proof builds $13$ explicit integer eigenvectors of eigenvalue $-2$, proves them independent, and counts the tail. The derivation chain in [`Extensions/Conjecture64Disproof.lean`](Extensions/Conjecture64Disproof.lean):

- **`MoharExtensions.petersenRook_degree_sum`** — $\sum_v\deg v=126$; **`MoharExtensions.petersenRook_average_degree`** — $\bar d=63/13$; **`MoharExtensions.petersenRook_average_degree_range`** — $2\le 63/13<5$.
- **`MoharExtensions.petersenRookVector_eigen`** — the explicit vectors are $(-2)$-eigenvectors; **`MoharExtensions.petersenRookVector_independent`** — they are linearly independent.
- **`MoharExtensions.petersenRook_card_eigenvalues_le_neg_two`** — at least $13$ eigenvalues are $\le-2$; **`MoharExtensions.petersenRook_lower_median_le_neg_two`** — $\lambda_\ell(G_0)\le-2$.
- **`MoharExtensions.conjecture64_disproved`** and **`MoharExtensions.not_conjecture64`** — the refutation on $[63/13,5)$.

### 4.5 Disproof of Conjecture 6.4: the connected $E_8$-root witness

Because a simple star-bridged union of Petersen and $\mathrm{srg}(16,6,2,2)$ copies cannot violate the bound (a rank-$2$ resolvent exclusion, analytically verified; §4.6 of the manuscript), a genuinely connected witness is built inside the $E_8$ root system. The integer matrix $R_{\mathbb Z}\in\mathbb Z^{16\times 8}$ of $16$ scaled roots satisfies $\|r_i\|_2^2=8$ and $r_i\cdot r_j\in\{0,4\}$; defining $i\sim j\iff r_i\cdot r_j=4$ gives a connected $16$-vertex, $39$-edge graph $G_{\mathrm{conn}}$ with $\bar d=78/16=39/8$. The Gram identity $R_{\mathbb Z}R_{\mathbb Z}^\top=4A_{G_{\mathrm{conn}}}+8I_{16}$ gives $(\tfrac12 R_{\mathbb Z})(\tfrac12 R_{\mathbb Z})^\top=A_{G_{\mathrm{conn}}}+2I\succeq 0$, so all eigenvalues are $\ge-2$; since $\operatorname{rank}(R_{\mathbb Z})\le 8$, the kernel of $A+2I$ has dimension $\ge 8$, pinning $\lambda_9=\cdots=\lambda_{16}=-2$ and hence $\lambda_\ell=-2$. For $d\in[39/8,5)$ this refutes the connected version. From [`Extensions/Conjecture64Connected.lean`](Extensions/Conjecture64Connected.lean):

- **`MoharExtensions.connectedWitness_connected`** — connectivity via a depth-$2$ spanning tree at vertex $0$.
- **`MoharExtensions.connectedWitness_degree_sum`** ($=78$) and **`MoharExtensions.connectedWitness_average_degree`** ($=39/8$).
- **`MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two`** — $\ge 8$ eigenvalues $\le-2$ via the $8$ integer eigenvectors with diagonal pivots $(3,3,1,3,3,1,1,1)$.
- **`MoharExtensions.connectedWitness_lower_median_le_neg_two`** and **`MoharExtensions.connectedWitness_lower_median_eq_neg_two`** — $\lambda_\ell=-2$ (the Gram bound supplies the matching lower side).
- **`MoharExtensions.conjecture64_connected_disproved`** and **`MoharExtensions.not_conjecture64_connected`** — the refutation on $[39/8,5)$.

### 4.6 Non-projective-plane gaps and the axiom-free Bruck–Ryser order-$6$ theorem

A projective plane of order $q$ has an incidence matrix $N\in\{0,1\}^{m\times m}$ ($m=q^2+q+1$) with $NN^\top=qI+J$, formalized as `HasProjectivePlane q`. For order $6$, the suite gives a self-contained rational proof: any $N\in\mathbb Q^{43\times 43}$ with $NN^\top=6I_{43}+J_{43}$ is impossible. Using the Euler four-square identity for the norm form (the map $\Phi_4$ with $\sum\Phi_4(x)_i^2=6\sum x_i^2$) blockwise over $11$ blocks, a $43$-step signed Gaussian elimination collapses the quadratic identity to $6u^2=v^2+w^2$ with $(u,v,w)\ne 0$ integral, which is impossible by descent modulo $3$. From [`Extensions/NonProjectivePlaneGaps.lean`](Extensions/NonProjectivePlaneGaps.lean):

- **`MoharGeneral.bruck_ryser_order_six`** — no rational $N$ with $NN^\top=6I_{43}+J_{43}$; **`MoharGeneral.not_hasProjectivePlane_six`** — $\neg\,\texttt{HasProjectivePlane }6$.

The quantitative gaps use the degree-$8$ defect $P_d(x):=(x^2-(d-1))(x^2-d^2)$. Penalizing the Pillar-A quartic by $\tfrac1{4d^4}P_d(x)^2$ preserves nonnegativity while extracting, on any component that is not $d$-regular with $P_d(A)=0$, a defect of at least $1/B(d)$ (radius-$3$ ball bound $B(d)=1+d+d(d-1)+d(d-1)^2$), by integrality of the entries of $P_d(A)$. The relevant declarations:

- **`MoharGeneral.projectivePlane_spectral_defect`** — the structural defect bound $(d-M_2(G))+\mathbb E[P_d(X)^2]\ge 1/B(d)$ when $\neg\texttt{HasProjectivePlane}(d-1)$.
- **`MoharGeneral.mohar_non_pp_upper_gap`** and **`MoharGeneral.mohar_non_pp_triangle_free_lower_gap`** — the generic non-projective-plane upper and triangle-free lower gaps at general $d$.
- **`MoharGeneral.mohar_d7_upper_gap`**: $\lambda_h(G)<\sqrt 6-\tfrac1{47{,}752{,}317{,}312}$; **`MoharGeneral.mohar_d7_triangle_free_lower_gap`**: $\operatorname{tr}(A_G^3)=0\Rightarrow\lambda_\ell(G)>-\sqrt6+\tfrac1{47{,}752{,}317{,}312}$.
- **`MoharGeneral.mohar_d11_upper_gap`** and **`MoharGeneral.mohar_d11_triangle_free_lower_gap`** — the $d=11$ analogues with gap $\tfrac1{4{,}572{,}158{,}008{,}704}$, under the hypothesis `¬ HasProjectivePlane 10`.
- **`MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap`**: for connected non-bipartite $G$ with $\Delta(G)\le 4$, $\lambda_h(G)<\sqrt 3-\tfrac1{166{,}723{,}584}$. The $4$-regular case is excluded by a $\bmod\,3$ triangle-parity contradiction ($\operatorname{tr}(A^3)\equiv 1$ versus $\equiv 0$).

The sixth-moment weighted-Laplacian refinement $Q(x)=(x^2-q)^2(d^2-x^2)$, which raises the low-triangle negative gaps by five orders of magnitude, is proved analytically and by exact rational certificates (manuscript Theorem on the combined fourth-slack defect); it is outside the $64$ kernel exports and is flagged as such here.

### 4.7 Conjecture 6.2: girth and sparse-cycle bounds

Toward $|\lambda_h|,|\lambda_\ell|\le\sqrt 2$ for connected non-bipartite quartic graphs, [`Extensions/Conjecture62Girth.lean`](Extensions/Conjecture62Girth.lean) uses globally nonnegative sextics $p(x)=(x+3)^2(x+1)^2\big(u(x-3)^2-\tfrac5{3456}(x-3)+\tfrac1{576}\big)$ whose coefficients satisfy $a_4+18a_6<0$, so the nonnegative $4$-cycle excess $\Delta_4(G)$ enters $\operatorname{tr}(p(A_G))$ with a negative sign and is absorbed automatically.

- **`MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces`** — the trace-hypothesis form yielding $|\lambda_h|,|\lambda_\ell|\le 5/4$.
- **`MoharExtensions.girth7_adjacency_moments`** — at girth $\ge 7$, $\operatorname{tr}(A_G^3)=\operatorname{tr}(A_G^5)=\Delta_4(G)=\Delta_6(G)=0$ (combinatorial).
- **`MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths`** — $|\lambda_h|,|\lambda_\ell|\le 5/4$ at girth $\ge 7$ (the sextic sum is $\le\tfrac{1473553}{2996352}<\tfrac12$).
- **`MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two`** — the corollary $5/4<\sqrt 2$.
- **`MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths`** — $|\lambda_h|,|\lambda_\ell|\le 7/5$ for triangle-free $G$ with $\tfrac{\operatorname{tr}(A_G^5)}{10}+\tfrac{\max(0,\Delta_6(G))}{12}\le\tfrac43 n$.

### 4.8 Conjecture 6.2: line graphs, structural criteria, and the degree-$\le 8$ no-go

The results in [`Extensions/Conjecture62Extensions.lean`](Extensions/Conjecture62Extensions.lean) split into four groups.

**Courant–Fischer codimension counting.** **`MoharExtensions.card_eigenvalue_tail_add_finrank_le`** and **`MoharExtensions.card_eigenvalue_tail_le_compl`** bound strict-tail eigenvalue counts by the dimension of a subspace on which the shifted form is definite — the engine behind every criterion below. The abstract median packaging is **`MoharExtensions.median_abs_le_of_principal_form`** and **`MoharExtensions.lower_median_of_principal_form`** (median bounds from a principal submatrix form) and **`MoharExtensions.median_abs_le_of_weighted_adjacency`** (a diagonally reweighted bound).

**Induced-subgraph majority criteria.** If $|V|<2|S|$ and $G[S]$ is a disjoint union of $\{K_1,K_2,P_3\}$ components, a weighting ($\sqrt 2$ on degree-$2$ vertices, $1$ elsewhere) certifies $|\lambda_h|,|\lambda_\ell|\le\sqrt 2$: **`MoharExtensions.median_abs_le_sqrt_two_of_induced_paths`**. If $G[S]$ is a disjoint union of cliques, $A_{SS}+I\succeq 0$ gives $\lambda_\ell\ge-1$: **`MoharExtensions.lower_median_ge_neg_one_of_induced_cliques`**.

**Balanced-partition single-vector criteria.** For $V=U\sqcup W$ with $U$ independent and $|W|\le|U|+1$: **`MoharExtensions.block_tail_le_of_one_vector`** (the block tail bound from one test vector), **`MoharExtensions.median_abs_le_of_independent_part_vector`** (median bound from an independent-part vector), and the ready-to-use **`MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference`** (nonadjacent $u,v\in W$ with $|N_U(u)\triangle N_U(v)|\le 4$ give $z=e_u-e_v$).

**Cubic line graphs.** For the line graph $L(H)$ of a $3$-regular $H$, the incidence matrix $B$ satisfies $BB^\top=A_H+3I$ and $B^\top B=A_{L(H)}+2I$, so $\operatorname{spec}L(H)=\{\lambda_i(H)+1\}\cup\{(-2)^{(n_H/2)}\}$. The supporting identities are **`MoharExtensions.cubic_adjacency_tail_counts`**, **`MoharExtensions.edgeIncidence_mul_transpose`**, and **`MoharExtensions.edgeIncidence_transpose_mul`**; the main bound $|\lambda_h|,|\lambda_\ell|\le 7/5$ under $\operatorname{tr}(A_H^4)\le\tfrac{63}4|V(H)|$ is **`MoharExtensions.lineGraph_median_abs_le_seven_fifths`**. For $C_4$-free cubic roots, **`MoharExtensions.squareFree_regular_fourth_diag`** and **`MoharExtensions.cubic_squareFree_fourth_trace`** give $\operatorname{tr}(A_H^4)=15|V(H)|$, so **`MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths`** holds unconditionally.

**Local $P_4(A)$ indefiniteness.** For $C_4$-free $4$-regular $G$, the diagonal of $P_4(A_G)=A_G^4-19A_G^2+48I$ vanishes (**`MoharExtensions.projectivePlanePolynomial_diagonal_zero`**), so whenever $P_4(A_G)\ne 0$ it is indefinite (**`MoharExtensions.projectivePlanePolynomial_indefinite`**).

**Degree-$\le 8$ moment no-go at girth $6$.** For the explicit $78$-vertex girth-$6$ $4$-regular non-bipartite graph with adjacency traces $\operatorname{tr}(A^0),\dots,\operatorname{tr}(A^8)=(78,0,312,0,2184,0,24624,56,343880)$, two explicit $10$-point positive rational measures supported in $(-4,4]$ match all moments $M_0,\dots,M_8$ yet place strict $\pm\sqrt 2$ tail mass $W_+\approx 0.50964$ and $W_-\approx 0.51008$, both above $1/2$: **`MoharExtensions.degreeEight_moment_matching_tail_obstruction`**. By LP duality, no degree-$\le 8$ real polynomial majorant can prove the $\sqrt 2$ bound from moments alone: **`MoharExtensions.no_degreeEight_tail_majorant`**. Both statements concern this example's moments, not a general girth-$6$ obstruction.

## 5. Complete Verified Theorem Index

All $64$ declarations registered under `Conjecture-Mohar-MedianEigenvalues` in [`formalization.yaml`](../../formalization.yaml), grouped by entry module. Every declaration is kernel-verified with axioms contained in $\{\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}\}$.

### 5.1 `Conjectures.Mohar.D4.Main` — [`D4/Main.lean`](D4/Main.lean) (4)

| Fully qualified name | Statement |
|---|---|
| `MoharD4.mohar_d4_neg_tail_lt_general` | $2\#\{v:\lambda_v<-\sqrt 3\}<n$ for $\Delta(G)\le 4$ (abstract vertex type) |
| `MoharD4.mohar_d4_neg_tail_lt` | same negative-tail count on `SimpleGraph (Fin n)` |
| `MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general` | $\lambda_\ell(G)\ge-\sqrt 3$ for $\Delta(G)\le 4$ (abstract) |
| `MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three` | $\lambda_\ell(G)\ge-\sqrt 3$ on `Fin n` |

### 5.2 `Conjectures.Mohar.General.MoharTheorem` — [`General/MoharTheorem.lean`](General/MoharTheorem.lean) (5)

| Fully qualified name | Statement |
|---|---|
| `MoharGeneral.mohar_neg_tail_lt` | $2\#\{v:\lambda_v<-\sqrt{d-1}\}<n$ for $d\ge 3$ |
| `MoharGeneral.mohar_lower_bound` | $\lambda_\ell(G)\ge-\sqrt{d-1}$ for $d\ge 3$ |
| `MoharGeneral.mohar_median_bounds` | $-\sqrt{d-1}\le\lambda_\ell\le\lambda_h\le\sqrt{d-1}$ for $d\ge 3$ |
| `MoharGeneral.mohar_median_abs_bounds` | $|\lambda_h|,|\lambda_\ell|\le\sqrt{d-1}$ for $d\ge 3$ (abstract) |
| `MoharGeneral.mohar_median_abs_bounds_fin` | same on `SimpleGraph (Fin n)` |

### 5.3 `Conjectures.Mohar.General.MoharAllD` — [`General/MoharAllD.lean`](General/MoharAllD.lean) (2)

| Fully qualified name | Statement |
|---|---|
| `MoharGeneral.mohar_median_abs_bounds_ge_two` | $|\lambda_h|,|\lambda_\ell|\le\sqrt{d-1}$ for all $d\ge 2$ (abstract) — full resolution |
| `MoharGeneral.mohar_median_abs_bounds_ge_two_fin` | same on `SimpleGraph (Fin n)` |

### 5.4 `Conjectures.Mohar.Extensions.Conjecture64Disproof` — [`Extensions/Conjecture64Disproof.lean`](Extensions/Conjecture64Disproof.lean) (9)

| Fully qualified name | Statement |
|---|---|
| `MoharExtensions.petersenRook_degree_sum` | $\sum_v\deg v=126$ for $\mathrm{Petersen}\sqcup(K_4\square K_4)$ |
| `MoharExtensions.petersenRook_average_degree` | $\bar d=63/13$ |
| `MoharExtensions.petersenRook_average_degree_range` | $2\le 63/13<5$ |
| `MoharExtensions.petersenRookVector_eigen` | explicit integer $(-2)$-eigenvectors |
| `MoharExtensions.petersenRookVector_independent` | the $13$ eigenvectors are independent |
| `MoharExtensions.petersenRook_card_eigenvalues_le_neg_two` | $\ge 13$ eigenvalues $\le-2$ |
| `MoharExtensions.petersenRook_lower_median_le_neg_two` | $\lambda_\ell\le-2$ |
| `MoharExtensions.conjecture64_disproved` | refutes Conjecture 6.4 on $[63/13,5)$ |
| `MoharExtensions.not_conjecture64` | negation of the Conjecture 6.4 statement |

### 5.5 `Conjectures.Mohar.Extensions.Conjecture64Connected` — [`Extensions/Conjecture64Connected.lean`](Extensions/Conjecture64Connected.lean) (8)

| Fully qualified name | Statement |
|---|---|
| `MoharExtensions.connectedWitness_connected` | the $16$-vertex $E_8$-root graph is connected |
| `MoharExtensions.connectedWitness_degree_sum` | $\sum_v\deg v=78$ |
| `MoharExtensions.connectedWitness_average_degree` | $\bar d=39/8$ |
| `MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two` | $\ge 8$ eigenvalues $\le-2$ |
| `MoharExtensions.connectedWitness_lower_median_le_neg_two` | $\lambda_\ell\le-2$ |
| `MoharExtensions.connectedWitness_lower_median_eq_neg_two` | $\lambda_\ell=-2$ |
| `MoharExtensions.conjecture64_connected_disproved` | refutes connected Conjecture 6.4 on $[39/8,5)$ |
| `MoharExtensions.not_conjecture64_connected` | negation of the connected statement |

### 5.6 `Conjectures.Mohar.Extensions.Conjecture62Girth` — [`Extensions/Conjecture62Girth.lean`](Extensions/Conjecture62Girth.lean) (5)

| Fully qualified name | Statement |
|---|---|
| `MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces` | $|\lambda_h|,|\lambda_\ell|\le 5/4$ from a trace budget, $\Delta(G)\le 4$ |
| `MoharExtensions.girth7_adjacency_moments` | girth $\ge 7$ $\Rightarrow$ $\operatorname{tr}(A^3)=\operatorname{tr}(A^5)=\Delta_4=\Delta_6=0$ |
| `MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths` | girth $\ge 7$ $\Rightarrow |\lambda_h|,|\lambda_\ell|\le 5/4$ |
| `MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two` | girth $\ge 7$ $\Rightarrow |\lambda_h|,|\lambda_\ell|\le\sqrt 2$ |
| `MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths` | triangle-free sparse-cycle $\Rightarrow |\lambda_h|,|\lambda_\ell|\le 7/5$ |

### 5.7 `Conjectures.Mohar.Extensions.Conjecture62Extensions` — [`Extensions/Conjecture62Extensions.lean`](Extensions/Conjecture62Extensions.lean) (21)

| Fully qualified name | Statement |
|---|---|
| `MoharExtensions.card_eigenvalue_tail_add_finrank_le` | tail-count + subspace-rank codimension bound |
| `MoharExtensions.card_eigenvalue_tail_le_compl` | tail count bounded by a complementary subspace |
| `MoharExtensions.median_abs_le_of_principal_form` | median-$|\cdot|$ bound from a principal-submatrix form |
| `MoharExtensions.lower_median_of_principal_form` | lower-median bound from a principal form |
| `MoharExtensions.lower_median_ge_neg_one_of_induced_cliques` | induced disjoint cliques (majority) $\Rightarrow\lambda_\ell\ge-1$ |
| `MoharExtensions.median_abs_le_of_weighted_adjacency` | median bound from a diagonally reweighted adjacency |
| `MoharExtensions.median_abs_le_sqrt_two_of_induced_paths` | majority $\{K_1,K_2,P_3\}$ $\Rightarrow |\lambda_h|,|\lambda_\ell|\le\sqrt 2$ |
| `MoharExtensions.block_tail_le_of_one_vector` | block tail bound from a single test vector |
| `MoharExtensions.median_abs_le_of_independent_part_vector` | median bound from an independent-part vector |
| `MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference` | cross-neighbor $\triangle\le 4$ $\Rightarrow |\lambda_h|,|\lambda_\ell|\le\sqrt 2$ |
| `MoharExtensions.cubic_adjacency_tail_counts` | tail counts for $3$-regular $H$ |
| `MoharExtensions.edgeIncidence_mul_transpose` | $BB^\top=A_H+3I$ |
| `MoharExtensions.edgeIncidence_transpose_mul` | $B^\top B=A_{L(H)}+2I$ |
| `MoharExtensions.lineGraph_median_abs_le_seven_fifths` | $\operatorname{tr}(A_H^4)\le\tfrac{63}4|V(H)|\Rightarrow |\lambda_h(L(H))|,|\lambda_\ell(L(H))|\le 7/5$ |
| `MoharExtensions.squareFree_regular_fourth_diag` | $C_4$-free $d$-regular diagonal of $A^4$ |
| `MoharExtensions.cubic_squareFree_fourth_trace` | $C_4$-free cubic $\Rightarrow\operatorname{tr}(A_H^4)=15|V(H)|$ |
| `MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths` | $C_4$-free cubic root $\Rightarrow |\lambda_h|,|\lambda_\ell|\le 7/5$ |
| `MoharExtensions.projectivePlanePolynomial_diagonal_zero` | $C_4$-free $4$-regular $\Rightarrow\operatorname{diag}P_4(A)=0$ |
| `MoharExtensions.projectivePlanePolynomial_indefinite` | $P_4(A)\ne 0\Rightarrow P_4(A)$ indefinite |
| `MoharExtensions.degreeEight_moment_matching_tail_obstruction` | $78$-vertex girth-$6$ measures matching $M_0$–$M_8$ with $\pm\sqrt 2$ tail mass $>1/2$ |
| `MoharExtensions.no_degreeEight_tail_majorant` | no degree-$\le 8$ moment majorant proves the $\sqrt 2$ bound here |

### 5.8 `Conjectures.Mohar.Extensions.NonProjectivePlaneGaps` — [`Extensions/NonProjectivePlaneGaps.lean`](Extensions/NonProjectivePlaneGaps.lean) (10)

| Fully qualified name | Statement |
|---|---|
| `MoharGeneral.bruck_ryser_order_six` | no rational $N$ with $NN^\top=6I_{43}+J_{43}$ |
| `MoharGeneral.not_hasProjectivePlane_six` | $\neg\,\texttt{HasProjectivePlane }6$ |
| `MoharGeneral.projectivePlane_spectral_defect` | $(d-M_2)+\mathbb E[P_d(X)^2]\ge 1/B(d)$ under $\neg\texttt{HasProjectivePlane}(d-1)$ |
| `MoharGeneral.mohar_non_pp_upper_gap` | generic non-PP upper gap, $\Delta(G)\le d$ |
| `MoharGeneral.mohar_non_pp_triangle_free_lower_gap` | generic non-PP triangle-free lower gap |
| `MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap` | $\lambda_h<\sqrt 3-\tfrac1{166{,}723{,}584}$ (connected non-bipartite, $d=4$) |
| `MoharGeneral.mohar_d7_upper_gap` | $\lambda_h<\sqrt 6-\tfrac1{47{,}752{,}317{,}312}$ |
| `MoharGeneral.mohar_d7_triangle_free_lower_gap` | $\operatorname{tr}(A^3)=0\Rightarrow\lambda_\ell>-\sqrt 6+\tfrac1{47{,}752{,}317{,}312}$ |
| `MoharGeneral.mohar_d11_upper_gap` | $\neg\texttt{HasProjectivePlane }10\Rightarrow\lambda_h<\sqrt{10}-\tfrac1{4{,}572{,}158{,}008{,}704}$ |
| `MoharGeneral.mohar_d11_triangle_free_lower_gap` | triangle-free $d=11$ lower gap under $\neg\texttt{HasProjectivePlane }10$ |

**Namespace note.** The `NonProjectivePlaneGaps` exports live in the `MoharGeneral` namespace (they share the general moment/integrality base), whereas the other four `Extensions` modules export into `MoharExtensions`; both match the registration in [`formalization.yaml`](../../formalization.yaml) exactly.

## 6. Reproducibility

**Toolchain.** `Lean 4.36.0` with `Mathlib v4.36.0`, selected via `elan` (see [`lean-toolchain`](../../lean-toolchain) and [`lakefile.toml`](../../lakefile.toml)). The precompiled Mathlib `.olean` cache is fetched with `lake exe cache get`. All modules compile under the strict project options `autoImplicit = false` and `relaxedAutoImplicit = false`.

**Build and verify.** From the repository root:

```bash
# Fetch the precompiled Mathlib cache, then build the Mohar suite (with the rest of Conjectures)
lake exe cache get
lake build Conjectures

# Build the entire repository
bash scripts/build_all.sh

# Full catalog sync, static source hygiene, and Lean 4 kernel axiom verification of all 64 declarations
python3 -B scripts/check_repo.py
```

**Static guarantees.** Source scans confirm zero occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, or `csimp` across the $52$ modules. The finite non-square degree certificates reduce in-kernel via `decide +kernel`; no step uses `native_decide` or floating-point arithmetic.

**Axiom audit.** For each of the $8$ entry modules, `scripts/verify_axioms.sh --profile standard_only <module> <declarations...>` runs `#print axioms` and checks the transitive axiom set of every registered declaration against $\{\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}\}$. The registry [`formalization.yaml`](../../formalization.yaml) drives this audit through `scripts/check_repo.py`; the per-conjecture overview and directory layout are in [`README.md`](README.md), and the statement-level tables are in [`STATEMENTS.md`](../../docs/STATEMENTS.md) and [`PROOFS.md`](../../docs/PROOFS.md).

**Scope reminder.** The $64$ declarations indexed in §5 are exactly the kernel-verified results. The average-degree positive theorems, the sixth-moment weighted-Laplacian gaps, and the high-triangle dual / mid-triangle LP certificates are proved analytically and by exact rational certificates, and are not part of the kernel-verified set; see the status discussion in §2 and the manuscript [`paper/main.tex`](paper/main.tex).

---

*References: B. Mohar, "Median eigenvalues and the HOMO–LUMO index of graphs," J. Combin. Theory Ser. B 112 (2015); B. Mohar and B. Tayfeh-Rezaie, "Median eigenvalues of bipartite graphs," J. Algebraic Combin. 41 (2015); P. W. Fowler and T. Pisanski, "HOMO–LUMO maps for chemical graphs," MATCH Commun. Math. Comput. Chem. 64 (2010); C. W. H. Lam, L. Thiel, and S. Swiercz, "The non-existence of finite projective planes of order 10," Canad. J. Math. 41 (1989); H. Acharya, Z. Jiang, and S. Zhang, "Bounds on median eigenvalues of graphs of bounded degree" (2026). Full bibliographic data is in [`paper/references.bib`](paper/references.bib).*

