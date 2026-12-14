# A Kernel-Verified Derivation of Clar (ZZ) Polynomial Unimodality for Benzenoid Systems

*A reading guide to the Lean 4 formalization suite [`Conjectures/ZZUnimodality/`](.) — written so that a chemist or mathematician can follow the complete proof logic on GitHub without opening Lean.*

---

## Executive Summary

The **Zhang–Zhang polynomial** (equivalently the **Clar covering polynomial**) of a benzenoid hydrocarbon encodes, in a single generating function, the resonance structures of the molecule: its constant term counts Kekulé structures, and the coefficient of $X^k$ counts the resonant structures ("Clar covers") that use exactly $k$ aromatic sextets. A long-standing question in mathematical chemistry asks whether this coefficient sequence is always **weakly unimodal** — rising and then falling, permitting a tied plateau at the peak rather than forcing a unique mode.

This suite settles the question in several precise directions and, just as importantly, delimits where the naive conjecture **fails**. Every statement below is checked by the Lean 4 kernel against the `standard_only` axiom profile ($\{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$), with **zero** `sorry` and **zero** `native_decide`.

1. **A first-principles model of hexagonal chemistry.** Benzenoids are built directly from cells on the hexagonal lattice; the Clar cover predicate and the ZZ polynomial are defined from lattice geometry, not postulated. A single benzene ring gives $ZZ = 2 + X$.
2. **Log-concavity is false, and unboundedly so.** An explicit "comb" family of catacondensed benzenoids violates log-concavity by an arbitrarily large factor, so no universal log-concavity constant exists on the class of all benzenoids.
3. **Unimodality is recovered under structure.** For *catacondensed* systems (those whose rings form a tree), the ZZ polynomial equals the shifted independence polynomial of a block graph, $ZZ(H;X) = I(B(H); X+1)$. Through this identity we prove: right-half monotonicity for **every** catacondensed system and every ring count; full weak unimodality for all systems of at most $24$ hexagons; unimodality of all linear acenes; the Darroch mode bound; and the general catacondensed theorem under two explicitly isolated hypotheses.
4. **Infinite pericondensed families, exactly.** A pinned family of genuine pericondensed benzenoids has ZZ polynomial $(3+2X)^2(2+X)^n$ computed from first principles, with exact roots, moments, and a variance-to-mean ratio converging to $1/2$; each member is log-concave.
5. **An honest boundary.** Two explicit finite posets have non-unimodal cube polynomials, showing unimodality is not automatic on the wider combinatorial class. The general conjecture for arbitrary pericondensed benzenoids **remains open**; nothing here claims otherwise.

The registry [`formalization.yaml`](../../formalization.yaml) pins **86 representative declarations** across **10 entry modules**; the suite comprises **84 Lean modules** in total. This document walks through the mathematics behind those declarations and anchors every core lemma to its fully qualified Lean name and source file.

---

## 1. Mathematical Chemistry Background and Problem Statement

### 1.1 Benzenoid systems

A **benzenoid system** is a finite, connected, hole-free union of regular hexagons drawn on the hexagonal (honeycomb) lattice — the carbon skeleton of a polycyclic aromatic hydrocarbon such as naphthalene, anthracene, or pyrene. In the formalization a hexagon is identified with its center **cell** $c \in \mathbb{Z}^2$, and the six lattice directions are fixed vectors $\mathrm{dir}(0),\dots,\mathrm{dir}(5) \in \mathbb{Z}^2$ ([`HexSystem.lean`](HexagonalSystems/HexSystem.lean)). Each cell $c$ carries six **corner** vertices and six boundary **edges**; the vertex and edge sets of a system $H$ are the unions $V(H) = \bigcup_{c \in H} \mathrm{faceVerts}(c)$ and $E(H) = \bigcup_{c \in H} \mathrm{faceEdges}(c)$.

Benzenoid-ness is captured by exactly three conditions (`ZZUnimodality.IsBenzenoid`):

$$H \neq \varnothing, \qquad \mathrm{dualGraph}(H)\text{ is connected}, \qquad |V(H)| + |H| = |E(H)| + 1 .$$

The **dual graph** has one vertex per hexagon, with two hexagons adjacent when they share an edge. The Euler-characteristic equality $|V| + |H| = |E| + 1$ is the hole-free condition: it forces the planar complex to be simply connected, ruling out interior cavities (the smallest coronoid, a ring of six hexagons around an empty center, fails it — `ZZUnimodality.not_isBenzenoid_sixCoronoid`). A subtle but important geometric fact is proved rather than assumed: distinct cells of the hexagonal lattice that meet at a single vertex must already share an entire edge (`ZZUnimodality.adj_of_common_vertex`, `ZZUnimodality.adj_shared_edges`), so "two hexagons cannot touch at only one point" is a *theorem* about the lattice, not an extra clause of the definition.

A benzenoid is **catacondensed** when no vertex belongs to three hexagons — equivalently, when its dual graph is a tree. The formalization defines the catacondensed class inductively as `ZZUnimodality.IsCatacondensedTree` (start from one hexagon; repeatedly attach a new hexagon fused to exactly one existing hexagon) and proves this is equivalent to the dual graph being a tree (`ZZUnimodality.catacondensedTree_iff_dual_isTree`). For a catacondensed system with $h$ hexagons the vertex and edge counts are exact:

$$|V(H)| = 4h + 2, \qquad |E(H)| = 5h + 1$$

(`ZZUnimodality.IsCatacondensedTree.counts`), and every catacondensed system is a benzenoid (`IsCatacondensedTree.isBenzenoid`). Systems with an internal vertex shared by three rings are **pericondensed** (pyrene, coronene, and the pinned families of §4.6 below).

### 1.2 Clar covers and the ZZ polynomial

Fix a benzenoid $H$. A **Clar cover** is a pair $(S, M)$ where $S \subseteq H$ is a set of pairwise vertex-disjoint hexagons (the "aromatic sextets" / resonant rings) and $M$ is a set of pairwise vertex-disjoint edges (the "double bonds" / dimers), such that together they cover every vertex of $H$ exactly once. Formally (`ZZUnimodality.IsClarCover`):

$$S \subseteq H,\quad M \subseteq E(H),\quad S\text{ vertex-disjoint},\quad M\text{ a matching},\quad V(S) \cap V(M) = \varnothing,\quad V(S) \cup V(M) = V(H).$$

The **Zhang–Zhang (ZZ) polynomial**, a.k.a. the Clar covering polynomial, is the generating function that marks each cover by the number of sextets it uses (`ZZUnimodality.zzPoly`):

$$ZZ(H; X) \;=\; \sum_{(S,M)\ \text{Clar cover of } H} X^{|S|} .$$

Its coefficients therefore have a direct chemical meaning (`ZZUnimodality.zzPoly_coeff`): $[X^k]\,ZZ(H;X)$ is the number of Clar covers using exactly $k$ sextets. In particular $ZZ(H;0)$ counts the **Kekulé structures** (perfect matchings, the covers with $S = \varnothing$), and $ZZ(H;1)$ counts all Clar covers. A system is **Kekuléan** when $ZZ(H;0) > 0$ (`ZZUnimodality.IsKekulean`).

The smallest nontrivial computation grounds the whole model (`ZZUnimodality.zzPoly_benzene`):

$$ZZ(\{(0,0)\}; X) = 2 + X .$$

The constant term $2$ counts the two Kekulé structures of a single ring (the two alternating perfect matchings); the linear term $X$ counts the one Clar cover whose sextet set is the ring itself. Thus $ZZ(\text{benzene}; 1) = 3$, the single ring contributing one sextet cover and two Kekulé covers.

### 1.3 Unimodality and log-concavity

Write $ZZ(H;X) = \sum_k c_k X^k$ with $c_k \ge 0$. The sequence $(c_k)$ is:

- **weakly unimodal** if there is a peak index $m$ with $c_0 \le \cdots \le c_m \ge \cdots \ge c_{\deg}$ (formalized as `WeaklyUnimodal`/`IsWeaklyUnimodal`: $\exists m,\ (\forall k<m,\ c_k \le c_{k+1}) \wedge (\forall k\ge m,\ c_{k+1}\le c_k)$);
- **log-concave** if $c_{k-1}\,c_{k+1} \le c_k^2$ for all $k$.

Log-concavity (with no internal zeros) implies unimodality, so it is the stronger property. The **ZZ unimodality conjecture** asks whether $(c_k)$ is unimodal for every benzenoid system. This suite proves unimodality in structured regimes, exhibits the exact failure of log-concavity in general, and isolates the precise hypotheses under which the full catacondensed case follows.

---

## 2. Scope and Explicit Assumptions

This suite is deliberate about what is proved unconditionally inside the kernel versus what is carried as an explicit, named hypothesis. The distinction matters: several deep inputs from the literature are stated as Lean `Prop`s and threaded through the proofs, so that every downstream theorem is honest about its dependencies.

**Proved unconditionally (no hypotheses beyond the stated binders):**

- the hexagonal-lattice model, the Clar-cover predicate, and $ZZ(\text{benzene}) = 2 + X$;
- the catacondensed grammar and the block-graph identity $ZZ(H;X) = I(B(H); X+1)$ for **all** catacondensed $H$;
- the linear acene and anthracene ZZ polynomials, and the weighted-forest obstruction for a six-hexagon system;
- the **unbounded** failure of log-concavity on general benzenoids;
- right-half antitonicity for all catacondensed systems and every ring count;
- weak unimodality for all graphs on $\le 24$ vertices, hence all catacondensed systems with $\le 24$ hexagons;
- the Darroch mode bound for the suite's clique-factor products;
- the activity table (55 rows) and the 42 rational rank boxes;
- the pinned poset and pinned benzenoid families with their exact ZZ polynomials, roots, moments, and ratio limit;
- the two explicit non-unimodal posets.

**The two hypotheses of the general catacondensed theorem.** `ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses` proves weak unimodality for every catacondensed system from exactly two named inputs, neither discharged in the kernel:

1. **`BlockEnclosureCertificateHolds`** ([`Catacondensed/Enclosure.lean`](Catacondensed/Enclosure.lean)) — a real-valued enclosing certificate for every branch shape. The published data decode, by the same total decoder the proposition uses, into 18 slabs totalling exactly **9,727 cells** (17 variance slabs with 8,737 cells, 1 tail slab with 990 cells). What the kernel checks is the per-row arithmetic closure of each slab; the certificate has not been connected inside Lean to the universal real closure it is meant to imply, so it remains an assumption at the points of use (`ZZCatacondensedUnimod.Statements.certified_variance`, `ZZCatacondensedUnimod.Statements.certified_tail_price`).
2. **`LVZGeneralTheorem56`** ([`Catacondensed/Window.lean`](Catacondensed/Window.lean)) — the zero-offset specialization of Theorem 5.6 of Li–Vallier–Zhang (2026), stated as an explicit `Prop` quantifying over the 55-row activity table.

The third classical input, the **Darroch mode bound**, was formerly a hypothesis and is now *discharged in the kernel* (`ZZDarrochAndPinned.Statements.darrochModeBound_holds`), which is exactly why the general theorem drops from three hypotheses to two.

**A companion "forest route."** The `ShiftedUnimodality` interface registers an independent route with the same conclusion shape and different explicit inputs: `LVZBridgeHypotheses` (Proposition 2.3(b), Theorem 3.9, and Theorem 5.6 of Li–Vallier–Zhang specialized to a finite forest) and `BoxCertificateHolds` (the bounded-domain scalar criterion of the centred-reserve reduction). On this route `ZZUnimodalityProof.Statements.catacondensed_unimodal` additionally restricts to `AlternatingSides H`. Neither input is discharged in the kernel, and this route neither implies nor is implied by the two-hypothesis theorem.

**What is not claimed.** The ZZ unimodality conjecture for **arbitrary pericondensed benzenoids remains open.** The suite proves specific infinite pericondensed families and the catacondensed class under the two hypotheses above; it proves no general pericondensed theorem. The entries in [`formalization.yaml`](../../formalization.yaml) cover exactly the statements discussed here.

---

## 3. Proof Architecture and Dependency Map

Six subsystems build on the shared hexagonal model. The hexagonal primitives and the Clar-cover/independent-set bijection feed the block-graph identity, which is the hinge: it converts every question about ZZ coefficients of catacondensed systems into a question about shifted independence polynomials of block graphs, where the shifted-unimodality, Darroch, and activity-table machinery applies. The pericondensed poset subsystem supplies both the exact pinned families and the explicit non-unimodal counterexamples.

```mermaid
flowchart TD
    HEX["HexagonalSystems: lattice model, IsBenzenoid, IsClarCover, zzPoly, Clar-cover/independent-set bijection"]
    BLK["BlockGraph: catacondensed grammar, identity ZZ(H;X) = I(B(H); X+1), acenes"]
    SHIFT["ShiftedUnimodality: shifted independence polynomials, small-order theorem, LVZ bridge"]
    CATA["Catacondensed: 42 rational boxes, activity table, coupling and tail recurrences, enclosure data"]
    DARR["DarrochAndPinned: Darroch mode bound, general catacondensed theorem, pinned benzenoids"]
    PERI["PericondensedPoset: cube/antichain polynomials, N^3 filters, pinned poset, non-unimodal posets"]

    HEX --> BLK
    HEX --> PERI
    BLK --> SHIFT
    BLK --> CATA
    SHIFT --> CATA
    CATA --> DARR
    PERI --> DARR
    HEX -->|"log-concavity fails (comb family)"| DARR
```

---


## 4. Step-by-Step Mathematical Derivation

The argument rests on six pillars. Pillar 1 establishes the structural identity that converts chemistry into graph combinatorics. Pillar 2 shows why the conjecture must be handled with care by exhibiting unbounded log-concavity failure. Pillars 3–6 then recover unimodality: unconditional partial results, the Darroch mode bound, the real-analytic activity machinery, and the exact pericondensed families together with the honest counterexamples.

### 4.1 Pillar 1 — The block-graph identity for catacondensed systems

**Goal.** For every catacondensed $H$ produce a finite graph $B$ (the *block graph*) with $|V(B)| = |H|$ and
$$ZZ(H; X) = I(B; X+1),$$
where $I(G;X) = \sum_{\text{independent } J \subseteq V(G)} X^{|J|}$ is the independence polynomial.

**The bijection behind the shift.** The identity is powered by a bijection between Clar covers and *marked independent sets* ([`HexagonalSystems/CatacondensedBijection.lean`](HexagonalSystems/CatacondensedBijection.lean)). Fix a base perfect matching of $H$ (available for alternating-sided catacondensed systems, `AlternatingSides.isKekulean`). Relative to this base, any Clar cover is obtained by choosing an **independent set $J$ of faces** of the dual graph — faces that are pairwise non-adjacent, so their sextets do not clash — and then, within $J$, marking a subset $S \subseteq J$ to carry an explicit aromatic sextet while the faces in $J \setminus S$ are "flipped" dimer patterns (`clarCoverPairEquiv`, and `ZZUnimodality.clarCoverPairEquiv_marks`: the marked set equals the cover's sextet set $S$). Summing $X^{|S|}$ over all subsets $S$ of a fixed independent set $J$ gives
$$\sum_{S \subseteq J} X^{|S|} = (1 + X)^{|J|},$$
and summing over all independent $J$ reproduces $I(B; X+1)$. This is precisely the origin of the $X \mapsto X+1$ shift (`ZZUnimodality.zzPoly_eq_indepPoly_shift`):
$$ZZ(H;X) = \bigl(I(\mathrm{dualGraph}(H))\bigr)(X+1).$$

**From one shape to all shapes.** The alternating-sides hypothesis is then removed. A constructive **grammar** (`catacondensed_grammar_complete`, [`BlockGraph/CatacondensedGrammar.lean`](BlockGraph/CatacondensedGrammar.lean)) enumerates every catacondensed shape by rooted branches with `leaf`, `straight`, `angular`, and `fork` constructors. Each shape carries a block graph whose vertices are the hexagons and whose membership lists have size at most three (`isBlockGraph`). Tracking the "port" generating polynomials through the grammar yields `ZZBlockGraph.catacondensed_shape_identity`, and hence the unconditional identity for all catacondensed systems (`ZZBlockGraph.catacondensed_zzPoly_eq_blockGraph_indepPoly_shift`):
$$\forall\, H \text{ catacondensed},\ \exists B:\quad |V(B)| = |H| \ \wedge\ ZZ(H;X) = I(B; X+1).$$

**Worked values.** The linear acene of $n$ rings has $ZZ(\text{acene } n; X) = (n+1) + nX$ (`ZZBlockGraph.acene_zzPoly`); anthracene ($n=3$) gives $4 + 3X$ (`ZZBlockGraph.anthracene_zzPoly`). These are plainly unimodal. A six-hexagon system has $ZZ = 22 + 43X + 30X^2 + 9X^3 + X^4$ (`ZZBlockGraph.hex6_zzPoly`), and a separate obstruction (`ZZBlockGraph.no_positive_weighted_forest_for_hex6`) shows this polynomial admits **no** positive integer vertex-weighted forest realization — the block graph genuinely needs cycles, so the forest-based route cannot by itself reach every catacondensed system.

### 4.2 Pillar 2 — Unbounded failure of log-concavity

Log-concavity, the stronger neighbour of unimodality, is **false** on general benzenoids, and not marginally so. The explicit planar **comb** family `combSystem k` ([`HexagonalSystems/UnboundedLogConcavityFailure.lean`](HexagonalSystems/UnboundedLogConcavityFailure.lean)) consists of $18k+4$ hexagons (`ZZUnimodality.combSystem_card`), is benzenoid, catacondensed, and Kekuléan. Its ZZ polynomial is computed by a transfer recurrence `combTransfer k` (`ZZUnimodality.zzPoly_comb`), and the three coefficients around the defect satisfy (`combTransfer_tail`):

$$c_{9k+1} \ge (5\cdot 2^{k} - 4)^3, \qquad c_{9k+2} + 9k + 39 = 45\cdot 2^{k}, \qquad c_{9k+3} = 1 .$$

The outer coefficient grows like $2^{3k}$ while the middle one grows only like $2^{k}$, so the ratio $c_{9k+1}c_{9k+3}/c_{9k+2}^2$ is forced above any prescribed bound. Precisely (`ZZUnimodality.combTransfer_unbounded`, lifted to benzenoids as `ZZUnimodality.zz_log_concavity_unbounded_failure`):

$$\forall M,\ \exists H \text{ benzenoid, Kekuléan},\ \exists m > 0:\quad c_{m-1}\,c_{m+1} > M\,c_m^2 .$$

Taking $M = 1$ gives the plain statement that benzenoid ZZ polynomials need not be log-concave (`ZZUnimodality.zz_log_concavity_false`). The consequence for the program is structural: **no uniform log-concavity constant** can hold across the benzenoid class, so any route to unimodality must argue it directly rather than through log-concavity. This is why the later pillars work with means, variances, and mode bounds rather than coefficient ratios.

### 4.3 Pillar 3 — Unconditional partial unimodality

Two unconditional results hold for **every** catacondensed system, with no literature hypotheses.

**Right-half monotonicity.** The core lemma is purely about the binomial shift (`ZZUnimodality.right_half_antitone`, [`HexagonalSystems/RightHalfMonotone.lean`](HexagonalSystems/RightHalfMonotone.lean)): for $p \in \mathbb{N}[X]$ with $\deg p \le 2k+1$,

$$[X^{k+1}]\,p(X+1) \ \le\ [X^{k}]\,p(X+1).$$

Here the $c_j = [X^j]\,p(X+1) = \sum_i [X^i]\,p(X)\binom{i}{j}$ are the coefficients of the *translated* polynomial, not of $p$ itself. The proof is a counting inequality: shifting by $+1$ spreads coefficient mass according to binomial weights, and past the midpoint $k$ the weight $\binom{i}{k+1}$ is dominated. Combined with the block-graph identity (where $ZZ(H) = I(B)(X+1)$ is already a shift), this gives unconditionally, for every ring count (`ZZCatacondensedUnimod.Statements.catacondensed_right_half_antitone`):

$$c_{k+1} \le c_k \quad\text{whenever}\quad \deg ZZ(H;\cdot) \le 2k+1 .$$

So the *descending* half of unimodality is free for every catacondensed system; the work lies in the ascending half.

**Small orders and acenes.** Combining graph fiber decomposition (`ShiftedUnimodality/ShiftedWindowAndSmallOrders.lean`) with a finite kernel computation verifying the $25 \times 13$ small-order table bounds establishes that **every** simple graph on at most $24$ vertices has weakly unimodal shifted independence polynomial $I(G; X+1)$ (`ZZUnimodalityProof.Statements.small_graph_unimodal`). Through the block-graph identity this transfers to chemistry: every catacondensed system with at most $24$ hexagons is weakly unimodal (`ZZCatacondensedUnimod.Statements.catacondensed_small_unimodal`) and has no interior valley (`ZZCatacondensedUnimod.Statements.catacondensed_small_no_valley`, the public registered wrapper around the implementation-layer theorem `ZZCatacondensedUnimod.catacondensed_small_no_valley`: $\min(c_i, c_k) \le c_j$ for $i \le j \le k$). Since acenes have the two-term ZZ polynomial $(n+1) + nX$, they are unimodal for **all** $n$ (`ZZCatacondensedUnimod.Statements.acene_zzPoly_unimodal`).

### 4.4 Pillar 4 — The Darroch mode bound

To push beyond small orders one needs to locate the peak of the sequence, and this is where a probabilistic idea enters. The block graph decomposes into cliques (the maximal sets of mutually fused rings), and the shifted independence polynomial factors, up to a comparison, into **clique factors**
$$\mathrm{linearFactor}(m) = 1 + m(1 + X)$$
(note: $1 + m(1+X)$, *not* $1 + mX$; [`Catacondensed/RankOrder.lean`](Catacondensed/RankOrder.lean)). A product $\prod_i \bigl(1 + m_i(1+X)\bigr)$ is, after normalization, the probability generating function of a sum of independent (non-identical) indicator variables — a **Poisson–binomial** law. Darroch's 1964 theorem pins the mode of such a law near its mean.

The suite proves this bound outright in the kernel (`ZZDarrochAndPinned.Statements.darrochModeBound_holds`, [`DarrochAndPinned/Darroch.lean`](DarrochAndPinned/Darroch.lean)). Writing $v_j$ for the coefficients of the product, there is a first mode $h$ with

$$v_j < v_h \ (\forall j < h), \qquad v_j \le v_h \ (\forall j), \qquad h - 1 \,<\, \sum_i \frac{m_i}{1 + 2m_i},$$

where $\mathrm{weight}(m_i) = \dfrac{m_i}{1 + 2m_i}$ ([`Catacondensed/Price.lean`](Catacondensed/Price.lean)) is the success probability of the $i$-th indicator. Two facts combine here: the product is strongly log-concave (`ZZCatacondensedUnimod.Statements.product_logConcave`, defined via non-strict inequalities in `Catacondensed/RankOrder.lean`), which ensures unimodality while still permitting tied adjacent modes to the right of the first mode $h$ (e.g., `[1, 1]` gives $(2 + X)^2 = 4 + 4X + X^2$ with tied modes at $k = 0, 1$, as allowed by `DarrochModeBound` in `Catacondensed/Window.lean`); and the one-sided mean bound locates that first mode $h$. The proof proceeds by the log-concave ascent/first-mode argument rather than by any floating-point evaluation.

The payoff is immediate: the Darroch bound **discharges** the former `DarrochModeBound` hypothesis of the upstream assembly, collapsing the three-input general catacondensed statement to the two-hypothesis form `ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses`.

### 4.5 Pillar 5 — The real-analytic activity machinery and the general catacondensed theorem

The remaining gap is the *ascending* half past the small-order range: one must show $c_k \le c_{k+1}$ below the mode and bridge to the right-half antitonicity above it. The suite recasts the shifted coefficients as a one-parameter exponential family ("activity" $t$) and controls its mean and variance.

**Moments of the tilted family.** For activity $t > 0$ and $P \in \mathbb{N}[X]$, define the partition function $Z_t(P) = P(t)$ and the tilted **mean** and **variance** ([`ShiftedUnimodality/RootedTreeHardCore.lean`](ShiftedUnimodality/RootedTreeHardCore.lean)):
$$\mu_t(P) = \frac{t\,P'(t)}{P(t)}, \qquad \mathrm{Var}_t(P) = \frac{t^2 P''(t) + t P'(t)}{P(t)} - \mu_t(P)^2 .$$
These are the mean and variance of the coefficient-weighted degree distribution under activity $t$ (giving the rank of a random Clar cover when $P$ counts Clar covers). For nonzero $P \in \mathbb{N}[X]$, once the variance stays below the mean on the entire interval $[1, 4/3]$, the shifted coefficients $c_j = [X^j]\,P(X+1)$ satisfy strict ascent $c_k < c_{k+1}$ for every $k \in \mathbb{N}$ meeting the integer threshold $k + 1 \le \mu_{4/3}(P)/4$ (weakening $k + 1 \le \mu_{4/3}(P)/4$ to $k \le \mu_{4/3}(P)/4$ fails: e.g., $P = 1 + X$ has $\mu_{4/3}(P)/4 = 1/7 > 0$ yet shifted coefficients $(2, 1)$ decrease at $k = 0$).

**The mean-ratio prefix.** For any nonzero $P \in \mathbb{N}[X]$ under the explicit full-interval hypothesis $\mathrm{Var}_t(P) \le \mu_t(P)$ for every $t \in [1, 4/3]$, differentiating $\mu_t(P)/t$ shows that the normalized mean $\mu_t(P)/t$ is antitone on $[1, 4/3]$ (`ZZCatacondensedUnimod.Statements.mean_div_antitone`), giving the window bound $\mu_{4/3}(P)/4 \le \mu_1(P)/3$ (`ZZCatacondensedUnimod.Statements.marked_prefix_upper`) and the strict ascent $c_k < c_{k+1}$ for every $k \in \mathbb{N}$ with $k + 1 \le \mu_{4/3}(P)/4$ (`ZZCatacondensedUnimod.Statements.marked_prefix_strict`, where $c_j = [X^j]\,P(X+1)$). The scalar ratio inequality `ZZCatacondensedUnimod.Statements.shifted_mean_ratio` ($\mu_1(P) - k \le (k+1)\,b_{k+1}/b_k$ whenever $b_k > 0$, with $b_j = [X^j]\,P(X+1)$) drives this strict ascent.

**Clique coupling and comparison.** To relate a genuine block graph to its clique-factor product, `ZZCatacondensedUnimod.Statements.clique_partition_rank_ratio` establishes, for a clique partition of $G$, that the shifted coefficients $b_k$ are dominated by the comparison coefficients $v_k$ with the cross inequality $b_{k+1} v_k \le b_k v_{k+1}$; and `ZZCatacondensedUnimod.Statements.clique_partition_mode_tail` transports the mode of the comparison polynomial to a descending tail $b_{k+1} \le b_k$ above the mode. An explicit inclusion coupling (`ZZCatacondensedUnimod.Statements.clique_mark_inclusion_coupling`) realizes the mass transport between adjacent ranks as a nonnegative, support-restricted transport plan.

**Branch recurrences.** The grammar's `straight`, `angular`, and `fork` constructors each induce closed-form updates of occupancy, excess, mean, variance, and a "reserve" potential (`ZZCatacondensedUnimod.Statements.straight_polynomials`, `ZZCatacondensedUnimod.Statements.straight_state`, `ZZCatacondensedUnimod.Statements.angular_state`, `ZZCatacondensedUnimod.Statements.node_costs`, `ZZCatacondensedUnimod.Statements.tail_merge`). These are proved without external certificate hypotheses (under their explicit positive-activity $t > 0$ and node-profile premises `AngularProfile` / `AngularNode`) and are what let the real-analytic bounds be assembled branch by branch across an arbitrary catacondensed tree.

**Rational boxes and the activity table.** The hardest ranges combine finite rational table checks with real-interval deductive steps. The 42 **rank boxes** cover $t \in [4/3, 10/3]$ for ranks $k \in \{1,2,3\}$ (`ZZCatacondensedUnimod.Statements.rank_boxes_cover`): each box's finite rational validity predicate (`RankBox.Valid`) is a kernel-decided finite table check, from which a deductive real-interval argument establishes the pointwise inequality for all real $t \in [b.\mathrm{lo}, b.\mathrm{hi}]$ and all $i \in \mathbb{N}$ (`ZZCatacondensedUnimod.Statements.pointwise`), yielding the local unimodal step `ZZCatacondensedUnimod.Statements.low_rank_real_unimodal_step` (under its explicit nonnegativity, calibration, mean, and variance-bound hypotheses). The **Li–Vallier–Zhang activity table** is likewise verified row by row via kernel-decided finite rational table checks (`ZZCatacondensedUnimod.Statements.lvz_table_checks`: 55 rows, 56 band overlaps, and 275 rational rates), after which `ZZCatacondensedUnimod.Statements.activity_row_moments` deductively derives per-row real-interval moment bounds (under its explicit $P \ne 0$, `VarianceBands P`, $k \ge 4$, calibration, and row-interval hypotheses). The enclosing-certificate consumers `ZZCatacondensedUnimod.Statements.certified_variance` (yielding `VarianceBands`) and `ZZCatacondensedUnimod.Statements.certified_tail_price` ($\mathrm{fullCost}(s) < \tfrac{7}{10}\mu_{10/3}(\mathrm{total}\,s)$) package the external `BlockEnclosureCertificateHolds` hypothesis into the two forms the assembly consumes.

**Assembly.** Feeding the discharged Darroch bound, the activity-table input `LVZGeneralTheorem56`, the variance bands, and the tail-price bound into the shift-unimodality criterion yields weak unimodality of $I(G)(X+1)$ for the relevant $G$, and hence — through the block-graph identity — of $ZZ(H)$ for every catacondensed $H$, under the two isolated hypotheses (`ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses`):

$$ZZ(H;X)\ \text{is weakly unimodal for every catacondensed } H.$$

### 4.6 Pillar 6 — Pericondensed poset structure, exact pinned families, and honest counterexamples

Beyond the tree-like catacondensed class lies the pericondensed world, where rings share internal vertices. Here the suite does two things: it builds genuine infinite pericondensed benzenoid families whose ZZ polynomials are computed **exactly** and proved log-concave, and it exhibits explicit finite posets that are **not** unimodal, marking the honest boundary of the method.

**Cube and antichain polynomials.** For a finite poset $P$, the antichain polynomial $\mathrm{antichainPoly}(P) = \sum_A X^{|A|}$ sums over antichains $A$, and the cube polynomial is the shift (`ZZPericondensedPoset.Statements.cubePoly_eq_antichainPoly_shift`):
$$\mathrm{cubePoly}(P) = \mathrm{antichainPoly}(P)(X+1).$$
The two count different objects: $[X^k]\,\mathrm{antichainPoly}(P)$ is the number of antichains of size exactly $k$ (`ZZPericondensedPoset.Statements.antichainPoly_coeff`), whereas $[X^k]\,\mathrm{cubePoly}(P) = \sum_A \binom{|A|}{k}$ sums over *all* antichains without a size restriction (`ZZPericondensedPoset.Statements.cubePoly_coeff`). Antichain coefficients are positive up to the width (`ZZPericondensedPoset.Statements.antichainPoly_coeff_pos_of_le_width`), and the right half of the cube polynomial is strictly decreasing below the width (`ZZPericondensedPoset.Statements.cubePoly_right_half_strict_anti`). Order ideals are classified by the antichain of their maximal elements (`ZZPericondensedPoset.Statements.antichainEquivOrderIdeal_spec`), and every Boolean interval of the ideal lattice has the form $J = I \setminus S$ (`ZZPericondensedPoset.Statements.booleanInterval_classification`).

**The $\mathbb{N}^3$-filter hypothesis.** The structural hypothesis `HasN3PrincipalFilters P` states that every principal filter $\uparrow p$ embeds as a finite lower set of $\mathbb{N}^3$ (`ZZPericondensedPoset.Statements.principalFilter_orderIso`). That each element then has at most three upper covers is a *consequence*, not the content (`ZZPericondensedPoset.Statements.upper_cover_degree_le_three`). Under this hypothesis closed intervals are products of three chains (`ZZPericondensedPoset.Statements.closedInterval_product_of_chains`), and for $L, w \ge 2$ no order-convex subset is order-isomorphic to the ordinal sum $C_L \oplus A_w$ (`ZZPericondensedPoset.Statements.no_order_convex_ordinal_sum_iso`). This captures, abstractly, the geometry of the hexagonal lattice's three fusion directions.

**The pinned benzenoid family — exact ZZ polynomial.** For every $n$, `pinnedSystem n` is a genuine pericondensed benzenoid: it is a benzenoid (`ZZPericondensedPoset.Statements.pinnedSystem_benzenoid`), has $2n+6$ hexagons (`ZZPericondensedPoset.Statements.pinnedSystem_card`), carries an internal vertex met by three distinct faces (`pinnedSystem_internal_vertex`), and is **not** catacondensed (`pinnedSystem_not_catacondensed`). From first principles its ZZ polynomial is (`ZZDarrochAndPinned.Statements.pinnedSystem_zzPoly`, `ZZDarrochAndPinned.Statements.pinnedSystem_first_principles`):
$$ZZ(\text{pinnedSystem } n; X) = (3 + 2X)^2 (2 + X)^n,$$
matching the cube polynomial of the associated pinned poset (`ZZDarrochAndPinned.Statements.pinnedSystem_cubePoly`). After the reverse shift $X \mapsto X - 1$ it becomes $(1 + 2X)^2 (1 + X)^n$ (`ZZDarrochAndPinned.Statements.pinnedSystem_reverse_shift`). For $n \ge 1$ the polynomial has exactly two distinct roots $-3/2$ and $-2$, and the shifted form two distinct roots $-1/2$ and $-1$ (`ZZDarrochAndPinned.Statements.pinnedSystem_roots`); at $n = 0$ the shifted form degenerates to $(1+2X)^2$ with the single root $-1/2$. Because the polynomial is a product of real-rooted factors, **each member is log-concave and weakly unimodal** (`ZZPericondensedPoset.Statements.pinnedZZ_logConcave_unimodal`, `ZZPericondensedPoset.Statements.pinned_logConcave_unimodal`).

**Moments and the ratio limit.** The pinned moments are $\mu_1 = 4/3 + n/2$ and $\mathrm{Var}_1 = 4/9 + n/4$ (`ZZPericondensedPoset.Statements.pinned_moments`), so the variance-to-mean ratio at $t = 1$ is (`ZZDarrochAndPinned.Statements.pinnedSystem_variance_ratio`, `ZZPericondensedPoset.Statements.pinned_ratio_eq`):
$$\frac{V_1}{\mu_1} = \frac{9n + 16}{18n + 48} = \frac12 - \frac{8}{18n + 48} \ \nearrow\ \frac12 \quad (n \to \infty)$$
(`ZZDarrochAndPinned.Statements.pinnedSystem_ratio_tendsto`, `pinned_ratio_strictMono`). At $n = 247$ the system has $500$ hexagons and the ratio equals $2239/4494$ (`ZZDarrochAndPinned.Statements.pinnedSystem_ratio_500`, `ZZPericondensedPoset.Statements.pinned_ratio_247`). This exact infinite family provides a concrete pericondensed benchmark with strictly increasing ratio approaching $1/2$ from below (comfortably below the $t = 1$ variance-band upper bound $18/25$ and the prefix-ascent bound $1$).

**Two honest counterexamples.** Weak unimodality is **not** automatic on general finite posets. The suite builds two explicit *poset spines* (`ZZPericondensedPoset.Statements.Spine.antichainPoly_spine` gives their antichain polynomials in closed form) and proves them non-unimodal; neither is claimed to satisfy `HasN3PrincipalFilters` or to arise from a benzenoid.

- `posetC2305A9` is the ordinal sum $C_{2305} \oplus A_9$ of a $2305$-element chain over a $9$-element antichain. Its cube polynomial has $(c_1, c_2, c_3) = (4609, 4608, 5376)$, so $c_1 > c_2 < c_3$ is a genuine interior valley (`ZZPericondensedPoset.Statements.cubePoly_C2305A9_coeffs`, `ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_C2305A9`).
- `posetCombTree3073` has lower-cover degree $\le 1$ and upper-cover degree $\le 2$, with $(c_1, c_2, c_3) = (6401, 6400, 7168)$ (`ZZPericondensedPoset.Statements.cubePoly_combTree3073_coeffs`, `ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_combTree3073`).

These show that the $\mathbb{N}^3$-filter structure (or an equivalent chemical constraint) is genuinely needed: drop it, and unimodality fails. The general pericondensed benzenoid conjecture is therefore left **open** by design — the method proves exact families and the structured catacondensed case, and is honest about the rest.

---

## 5. Verified Theorem Index

The registry [`formalization.yaml`](../../formalization.yaml) pins **86 declarations** across **10 entry modules** under the `standard_only` axiom profile. They are grouped below by entry module using their exact registered fully qualified names (for the four `*.Statements` entry modules, each registered declaration is the public wrapper re-exporting the corresponding implementation-layer theorem); every declaration is checked by the Lean kernel.

### 5.1 Hexagonal model and the Clar-cover bijection

| FQN | Statement |
|---|---|
| `ZZUnimodality.IsCatacondensedTree.counts` | $\|V\| = 4h+2$, $\|E\| = 5h+1$ for $h$ hexagons |
| `ZZUnimodality.catacondensedTree_iff_dual_isTree` | catacondensed $\iff$ dual graph is a tree |
| `ZZUnimodality.right_half_antitone` | $[X^{k+1}]p(X{+}1) \le [X^{k}]p(X{+}1)$ when $\deg p \le 2k{+}1$ |
| `ZZUnimodality.zzPoly_eq_indepPoly_shift` | $ZZ(H;X) = I(\mathrm{dualGraph}\,H)(X{+}1)$ (alternating sides) |
| `ZZUnimodality.clarCoverPairEquiv_marks` | marked set of a cover equals its sextet set $S$ |

Source: [`HexagonalSystems/HexSystem.lean`](HexagonalSystems/HexSystem.lean), [`HexagonalSystems/RightHalfMonotone.lean`](HexagonalSystems/RightHalfMonotone.lean), [`HexagonalSystems/CatacondensedBijection.lean`](HexagonalSystems/CatacondensedBijection.lean).

### 5.2 Block-graph identity and log-concavity failure

| FQN | Statement |
|---|---|
| `ZZBlockGraph.catacondensed_zzPoly_eq_blockGraph_indepPoly_shift` | $ZZ(H;X) = I(B(H))(X{+}1)$ for all catacondensed $H$ |
| `ZZBlockGraph.catacondensed_shape_identity` | grammar shape realizes the identity |
| `ZZBlockGraph.acene_zzPoly` | $ZZ(\text{acene } n) = (n{+}1) + nX$ |
| `ZZBlockGraph.anthracene_zzPoly` | $ZZ(\text{acene } 3) = 4 + 3X$ |
| `ZZBlockGraph.hex6_zzPoly` | $ZZ(\text{hex6}) = 22 + 43X + 30X^2 + 9X^3 + X^4$ |
| `ZZBlockGraph.no_positive_weighted_forest_for_hex6` | no positive weighted-forest realization of hex6 |
| `ZZUnimodality.zz_log_concavity_unbounded_failure` | $\forall M,\ \exists H,m:\ c_{m-1}c_{m+1} > M c_m^2$ |
| `ZZUnimodality.zz_log_concavity_false` | benzenoid ZZ need not be log-concave |
| `ZZUnimodality.combTransfer_unbounded` | comb transfer defect unbounded |
| `ZZUnimodality.zzPoly_comb` | $ZZ(\mathrm{combSystem}\,k) = \mathrm{combTransfer}\,k$ |
| `ZZUnimodality.combSystem_card` | $\|\mathrm{combSystem}\,k\| = 18k + 4$ |

Source: [`BlockGraph/BlockGraphIdentity.lean`](BlockGraph/BlockGraphIdentity.lean), [`BlockGraph/WeightedForestCounterexample.lean`](BlockGraph/WeightedForestCounterexample.lean), [`HexagonalSystems/UnboundedLogConcavityFailure.lean`](HexagonalSystems/UnboundedLogConcavityFailure.lean).

### 5.3 Catacondensed assembly (`ZZCatacondensedUnimod.Statements`, 25 declarations)

Unimodality conclusions: `ZZCatacondensedUnimod.Statements.catacondensed_small_unimodal`, `ZZCatacondensedUnimod.Statements.catacondensed_small_no_valley`, `ZZCatacondensedUnimod.Statements.catacondensed_right_half_antitone`, `ZZCatacondensedUnimod.Statements.acene_zzPoly_unimodal`, `ZZCatacondensedUnimod.Statements.general_catacondensed_zzPoly_unimodal` (three-hypothesis form). Mean/variance window: `ZZCatacondensedUnimod.Statements.shifted_mean_ratio`, `ZZCatacondensedUnimod.Statements.mean_div_antitone`, `ZZCatacondensedUnimod.Statements.marked_prefix_upper`, `ZZCatacondensedUnimod.Statements.marked_prefix_strict`. Clique machinery: `ZZCatacondensedUnimod.Statements.product_logConcave`, `ZZCatacondensedUnimod.Statements.clique_mark_inclusion_coupling`, `ZZCatacondensedUnimod.Statements.clique_partition_rank_ratio`, `ZZCatacondensedUnimod.Statements.clique_partition_mode_tail`. Branch recurrences: `ZZCatacondensedUnimod.Statements.straight_polynomials`, `ZZCatacondensedUnimod.Statements.straight_state`, `ZZCatacondensedUnimod.Statements.angular_state`, `ZZCatacondensedUnimod.Statements.node_costs`, `ZZCatacondensedUnimod.Statements.tail_merge`. Rational boxes and activity table: `ZZCatacondensedUnimod.Statements.rank_boxes_cover`, `ZZCatacondensedUnimod.Statements.pointwise`, `ZZCatacondensedUnimod.Statements.low_rank_real_unimodal_step`, `ZZCatacondensedUnimod.Statements.certified_variance`, `ZZCatacondensedUnimod.Statements.certified_tail_price`, `ZZCatacondensedUnimod.Statements.activity_row_moments`, `ZZCatacondensedUnimod.Statements.lvz_table_checks`.

Source: [`Catacondensed/Statements.lean`](Catacondensed/Statements.lean).

### 5.4 Darroch and pinned benzenoids (`ZZDarrochAndPinned.Statements`, 10 declarations)

`ZZDarrochAndPinned.Statements.darrochModeBound_holds`, `ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses`, `ZZDarrochAndPinned.Statements.pinnedSystem_zzPoly`, `ZZDarrochAndPinned.Statements.pinnedSystem_first_principles`, `ZZDarrochAndPinned.Statements.pinnedSystem_cubePoly`, `ZZDarrochAndPinned.Statements.pinnedSystem_reverse_shift`, `ZZDarrochAndPinned.Statements.pinnedSystem_roots`, `ZZDarrochAndPinned.Statements.pinnedSystem_variance_ratio`, `ZZDarrochAndPinned.Statements.pinnedSystem_ratio_tendsto`, `ZZDarrochAndPinned.Statements.pinnedSystem_ratio_500`.

Source: [`DarrochAndPinned/Statements.lean`](DarrochAndPinned/Statements.lean).

### 5.5 Pericondensed posets (`ZZPericondensedPoset.Statements`, 28 declarations)

Cube/antichain polynomials: `ZZPericondensedPoset.Statements.cubePoly_eq_antichainPoly_shift`, `ZZPericondensedPoset.Statements.antichainPoly_coeff`, `ZZPericondensedPoset.Statements.antichainPoly_coeff_pos_of_le_width`, `ZZPericondensedPoset.Statements.cubePoly_coeff`, `ZZPericondensedPoset.Statements.cubePoly_right_half_strict_anti`, `ZZPericondensedPoset.Statements.cubePoly_eq_booleanIntervals`, `ZZPericondensedPoset.Statements.antichainEquivOrderIdeal_spec`, `ZZPericondensedPoset.Statements.booleanInterval_classification`. $\mathbb{N}^3$ filters: `ZZPericondensedPoset.Statements.principalFilter_orderIso`, `ZZPericondensedPoset.Statements.closedInterval_product_of_chains`, `ZZPericondensedPoset.Statements.upper_cover_degree_le_three`, `ZZPericondensedPoset.Statements.no_order_convex_ordinal_sum_iso`, `ZZPericondensedPoset.Statements.Spine.antichainPoly_spine`. Counterexamples: `ZZPericondensedPoset.Statements.antichainPoly_C2305A9`, `ZZPericondensedPoset.Statements.cubePoly_C2305A9_coeffs`, `ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_C2305A9`, `ZZPericondensedPoset.Statements.cubePoly_combTree3073_coeffs`, `ZZPericondensedPoset.Statements.not_weaklyUnimodal_cubePoly_combTree3073`. Pinned poset: `ZZPericondensedPoset.Statements.pinned_shift`, `ZZPericondensedPoset.Statements.pinned_roots`, `ZZPericondensedPoset.Statements.pinned_moments`, `ZZPericondensedPoset.Statements.pinned_ratio_eq`, `ZZPericondensedPoset.Statements.pinned_ratio_tendsto`, `ZZPericondensedPoset.Statements.pinned_ratio_247`, `ZZPericondensedPoset.Statements.pinned_logConcave_unimodal`, `ZZPericondensedPoset.Statements.pinnedZZ_logConcave_unimodal`, `ZZPericondensedPoset.Statements.pinnedSystem_benzenoid`, `ZZPericondensedPoset.Statements.pinnedSystem_card`.

Source: [`PericondensedPoset/Statements.lean`](PericondensedPoset/Statements.lean).

### 5.6 Shifted unimodality / forest route (`ZZUnimodalityProof.Statements`, 7 declarations)

`ZZUnimodalityProof.Statements.small_graph_unimodal`, `ZZUnimodalityProof.Statements.centered_reserve_of_box_certificate`, `ZZUnimodalityProof.Statements.forest_shift_unimodal`, `ZZUnimodalityProof.Statements.catacondensed_unimodal`, `ZZUnimodalityProof.Statements.sellitto_C52_unimodal`, `ZZUnimodalityProof.Statements.comb_unimodal`, `ZZUnimodalityProof.Statements.sellitto_C52_counts`.

Source: [`ShiftedUnimodality/Statements.lean`](ShiftedUnimodality/Statements.lean).

---

## 6. Reproducibility

The suite builds against `Lean 4.36.0` and `Mathlib v4.36.0`. From the repository root (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib oleans fetched via `lake exe cache get`):

```bash
# Build the suite entry point
lake build Conjectures.ZZUnimodality.Main

# Build every library in the repository
bash scripts/build_all.sh

# Catalogue synchronization, static hygiene, and kernel axiom verification
python3 -B scripts/check_repo.py

# Static checks only (registry, hashes, hygiene, Lean source scan), skipping kernel replay
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

A single registered module can be audited directly; every declaration must pass the `standard_only` profile, which rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and any axiom outside $\{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$:

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.ZZUnimodality.DarrochAndPinned.Statements \
  ZZDarrochAndPinned.Statements.darrochModeBound_holds \
  ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses \
  ZZDarrochAndPinned.Statements.pinnedSystem_zzPoly \
  ZZDarrochAndPinned.Statements.pinnedSystem_ratio_500
```

### References

- H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Appl. Math. **69** (1996), 147–167.
- J. N. Darroch, *On the distribution of the number of successes in independent trials*, Ann. Math. Statist. **35** (1964), 1317–1321.
- W. Li, K. Vallier, and T. Zhang, *Unimodality of Forest Independence Polynomials*, [arXiv:2610.07943](https://arxiv.org/abs/2610.07943) (2026), Theorem 5.6.
- I. Gutman and S. J. Cyvin, *Introduction to the Theory of Benzenoid Hydrocarbons*, Springer, 1989.
