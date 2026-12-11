# Clar (ZZ) Polynomials of Benzenoid Systems and ZZ Unimodality

This directory contains a kernel-verified Lean 4 formalization suite (`Conjecture-Clar-ZZ-Unimodality`, domain `OrganicAndInorganic`) studying the Zhang–Zhang (ZZ) polynomial of benzenoid systems: its definition from Clar covers, its identification with the shifted independence polynomial of a block graph, the failure of log-concavity on general benzenoids, partial unimodality results for catacondensed systems, a kernel-checked Darroch mode bound, and explicit infinite pericondensed families.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **86 kernel-verified declarations** across **84 Lean 4 modules** (**10 registered entry modules** in [`formalization.yaml`](../../formalization.yaml)), compiling with **zero `sorry`**, **zero `native_decide`**, and **`standard_only` axioms** (`{propext, Classical.choice, Quot.sound}`).

---

## Formal Proved Results

For a benzenoid system $H$ (a finite, connected, hole-free union of hexagons on the hexagonal lattice), a **Clar cover** is a pair $(S, M)$ of pairwise vertex-disjoint hexagons $S \subseteq H$ and pairwise vertex-disjoint edges $M$ that cover every vertex of $H$ without overlap between the two parts. The **ZZ polynomial** is
$$ZZ(H; X) = \sum_{(S,M) \text{ Clar cover}} X^{|S|},$$
so that $ZZ(H;0)$ counts perfect matchings (Kekulé structures) and $ZZ(H;1)$ counts Clar covers.

1. **First-principles model of hexagonal chemistry** (`HexagonalSystems/HexSystem.lean`)
   - Cells are pairs in $\mathbb{Z}^2$ with six lattice directions; a benzenoid is defined by connectedness of its dual graph together with the Euler-characteristic condition $|V| + |H| = |E| + 1$ that rules out interior holes, plus absence of vertex-only pinch points (`IsBenzenoid`).
   - The Clar cover predicate `IsClarCover` and the polynomial `zzPoly` are defined directly from these primitives, with coefficient formula `zzPoly_coeff`; a single hexagon satisfies `zzPoly {(0,0)} = 2 + X` (`zzPoly_benzene`): the constant coefficient $2$ counts the two Kekulé structures and the linear coefficient counts the single Clar cover.
   - A catacondensed system is characterised by its dual graph being a tree (`catacondensedTree_iff_dual_isTree`), with $|V| = 4h + 2$ vertices and $|E| = 5h + 1$ edges for $h$ hexagons (`IsCatacondensedTree.counts`); every catacondensed system is a benzenoid (`IsCatacondensedTree.isBenzenoid`).

2. **Unbounded failure of log-concavity** (`HexagonalSystems/UnboundedLogConcavityFailure.lean`)
   - The explicit planar comb family `combSystem k` ($18k+4$ hexagons, benzenoid, catacondensed, Kekuléan) has ZZ polynomial `combTransfer k` with
     $$c_{9k+1} \ge (5\cdot 2^k - 4)^3, \qquad c_{9k+2} + 9k + 39 = 45\cdot 2^k, \qquad c_{9k+3} = 1 .$$
   - Consequently, for every bound $M$ there is a benzenoid $H$ and an index $m > 0$ with $c_{m-1}c_{m+1} > M\,c_m^2$ (`zz_log_concavity_unbounded_failure`), and in particular the ZZ polynomial of a benzenoid need not be log-concave (`zz_log_concavity_false`). The adjacent-ratio defect is unbounded, so no uniform log-concavity constant can hold on the class of all benzenoids.

3. **Right-half antitonicity for every catacondensed system** (`HexagonalSystems/RightHalfMonotone.lean`, `Catacondensed/Applications.lean`)
   - For any polynomial $p$ with $\deg p \le 2k+1$ one has $c_{k+1} \le c_k$ (`right_half_antitone`); applied through the block-graph identity this gives, unconditionally and for every ring count,
     $$c_{k+1} \le c_k \quad\text{whenever } \deg ZZ(H;\cdot) \le 2k+1$$
     for every catacondensed $H$ (`catacondensed_right_half_antitone`).

4. **Block-graph identity for all catacondensed systems** (`BlockGraph/`)
   - A constructive grammar enumerates the whole catacondensed class without any `AlternatingSides` restriction (`catacondensed_grammar_complete`), each shape carrying a block graph with one vertex per hexagon (`isBlockGraph`, membership lists of size at most three).
   - **Identity:** for every catacondensed $H$ there is a finite block graph $B$ with $|V(B)| = |H|$ and
     $$ZZ(H; X) = I(B; X+1),$$
     where $I$ is the independence polynomial (`catacondensed_zzPoly_eq_blockGraph_indepPoly_shift`); under alternating sides the same statement is obtained from a bijection between Clar covers and independent sets (`zzPoly_eq_indepPoly_shift`, `clarCoverPairEquiv_marks`).
   - Linear acenes satisfy $ZZ(\text{acene } n; X) = (n+1) + nX$ (`acene_zzPoly`), anthracene gives $4 + 3X$ (`anthracene_zzPoly`), and the six-hexagon system `hex6Counterexample` has $ZZ = 22 + 43X + 30X^2 + 9X^3 + X^4$ with no positive integer vertex-weighted forest realisation (`no_positive_weighted_forest_for_hex6`).

5. **Unconditional weak unimodality on small orders and for acenes** (`ShiftedUnimodality/Statements.lean`, `Catacondensed/Applications.lean`)
   - Every simple graph on at most $24$ vertices has weakly unimodal shifted independence polynomial $I(G; X+1)$ (`small_graph_unimodal`); by the block-graph identity every catacondensed system with at most $24$ hexagons is weakly unimodal (`catacondensed_small_unimodal`) and has no interior valley (`catacondensed_small_no_valley`), and every acene is unimodal for all $n$ (`acene_zzPoly_unimodal`).

6. **Darroch mode bound and the catacondensed end-to-end theorem** (`DarrochAndPinned/`)
   - The Poisson–binomial mode bound of Darroch (1964) is proved outright for products of clique factors: the coefficient sequence of $\prod_i (1 + m_i X)$ admits a mode $h$ with strict ascent before $h$ and $\sum_i m_i > h - 1$ (`darrochModeBound_holds`). This eliminates the `DarrochModeBound` hypothesis from the upstream assembly.
   - The resulting general statement is
     $$ZZ(H; X) \text{ is weakly unimodal for every catacondensed } H$$
     (`general_catacondensed_zzPoly_unimodal_two_hypotheses`), under **two explicit hypotheses** — see the scope section below.

7. **Kernel-checked activity table, rational boxes and tail estimates** (`Catacondensed/`)
   - 42 rational rank boxes cover $t \in [4/3, 10/3]$ for ranks $k \in \{1,2,3\}$ (`rank_boxes_cover`, `box_band`), with a kernel-decided pointwise inequality in every box (`RankBox.pointwise`).
   - The Li–Vallier–Zhang activity table is verified row by row in the kernel: 55 rows, 56 band overlaps and 275 rational rates satisfy all required inequalities (`lvz_table_checks`), together with `activity_row_moments`, `certified_variance` and `certified_tail_price`.
   - Mean prefix windows (`marked_prefix_upper`, `marked_prefix_strict`), inclusion coupling (`clique_mark_inclusion_coupling`), clique-partition rank ratios (`clique_partition_rank_ratio`, `clique_partition_mode_tail`) and the straight/angular branch recurrences (`straight_state`, `angular_state`, `tail_merge`) are all proved unconditionally.

8. **Infinite pericondensed family from first principles** (`PericondensedPoset/`, `DarrochAndPinned/`)
   - For every $n$, `pinnedSystem n` is a genuine pericondensed benzenoid with $2n+6$ hexagons and an internal vertex met by three faces (`pinnedSystem_benzenoid`, `pinnedSystem_card`, `pinnedSystem_internal_vertex`, `pinnedSystem_not_catacondensed`), and
     $$ZZ(\text{pinnedSystem } n; X) = (3 + 2X)^2 (2 + X)^n$$
     (`pinnedSystem_zzPoly`, `pinnedSystem_first_principles`), matching the cube polynomial of the associated pinned poset (`pinnedSystem_cubePoly`).
   - After the reverse shift $X \mapsto X-1$ the polynomial is $(1+2X)^2(1+X)^n$, with roots $-1/2$ and $-1$ (`pinnedSystem_roots`); its variance-to-mean ratio at $t=1$ is
     $$\frac{V_1}{\mu_1} = \frac{9n+16}{18n+48} = \frac12 - \frac{8}{18n+48} \nearrow \frac12$$
     (`pinnedSystem_variance_ratio`, `pinnedSystem_ratio_tendsto`), and at $n = 247$ (500 hexagons) it equals $2239/4494$ (`pinnedSystem_ratio_500`). Each member is log-concave and weakly unimodal.

9. **Finite distributive lattices, $\mathbb{N}^3$ filters and explicit non-unimodal posets** (`PericondensedPoset/`)
   - For every finite poset $P$, the cube polynomial is the shifted antichain polynomial, $ZZ$-type coefficients count antichains of each size, and positivity holds up to the width (`cubePoly_eq_antichainPoly_shift`, `antichainPoly_coeff`, `antichainPoly_coeff_pos_of_le_width`); the right half is strictly decreasing below the width (`cubePoly_right_half_strict_anti`).
   - Order ideals are classified by their maximal elements (`antichainEquivOrderIdeal_spec`), every Boolean interval of an ideal lattice is of the form $J = I \setminus S$ (`booleanInterval_classification`), and under the hypothesis `HasN3PrincipalFilters P` (at most three upper covers) principal filters embed as lower sets of $\mathbb{N}^3$ and closed intervals are products of three chains (`principalFilter_orderIso`, `closedInterval_product_of_chains`), with the gated-chain lower bound $|C|\cdot|A| + 1 \le |P|$ (`gated_chain_antichain_card_bound`) and the impossibility of an order-convex ordinal sum $C_L \oplus A_w$ (`no_order_convex_ordinal_sum_iso`).
   - Two explicit abstract counterexamples show that weak unimodality is not automatic for such posets: `posetC2305A9` has coefficients $4609 > 4608 < 5376$, and `posetCombTree3073` (lower cover degree $\le 1$, upper cover degree $\le 2$) has $6401 > 6400 < 7168$ (`not_weaklyUnimodal_cubePoly_C2305A9`, `not_weaklyUnimodal_cubePoly_combTree3073`).

---

## Scope and Trust Boundary

The suite deliberately separates what is proved unconditionally inside the Lean kernel from what is carried as an explicit hypothesis.

**Unconditionally kernel-verified (no hypotheses beyond the stated binders):** the hexagonal-lattice model and Clar-cover definition, `zzPoly_benzene`, the catacondensed grammar and the block-graph identity $ZZ(H;X) = I(B(H); X+1)$ for all catacondensed $H$, `acene_zzPoly` and `anthracene_zzPoly`, the weighted-forest obstruction for the six-hexagon system, the unbounded log-concavity failure, right-half antitonicity for all catacondensed systems, weak unimodality for all graphs with at most $24$ vertices and hence for all catacondensed systems with at most $24$ hexagons, the Darroch mode bound, the full activity table and 42 rational boxes, the pinned poset and pinned benzenoid families with their exact ZZ polynomials, roots, moments and ratio limit, and the two explicit non-unimodal posets.

**The two hypotheses of the general catacondensed theorem.** `general_catacondensed_zzPoly_unimodal_two_hypotheses` states weak unimodality for every catacondensed system and is proved from two named inputs, neither of which is discharged in the kernel:

1. `BlockEnclosureCertificateHolds` — a real-valued enclosing certificate for every branch shape, checked externally by exact rational arithmetic over the 9,709 data rows of `Catacondensed/EnclosureData.lean` (57,025,922 variance transitions and 8,397,464 tail transitions in the external certificate). The certificate data have **not** been connected inside Lean to the universal real closure it is meant to imply; the hypothesis remains an explicit assumption at the point of use (`certified_variance`, `certified_tail_price`).
2. `LVZGeneralTheorem56` — the zero-offset specialization of Theorem 5.6 of Li–Vallier–Zhang (2026), stated as an explicit `Prop` in `Catacondensed/Window.lean` together with the 55-row activity table it quantifies over.

**What is not claimed.** The ZZ unimodality conjecture for **arbitrary benzenoid (pericondensed) systems remains open**; this suite proves individual infinite pericondensed families, the catacondensed class under the two hypotheses above, and no general pericondensed theorem. Nothing here settles the general conjecture, and the entries registered in `formalization.yaml` cover exactly the statements listed in this document.

**Counts.** The suite contains **84 Lean modules**; registering every one of them would audit auxiliary scaffolding, so `formalization.yaml` registers **10 entry modules** exporting **86 representative declarations** — the four frozen `Statements` interfaces (70 declarations) together with the block-graph identity, the unbounded log-concavity family, the Clar-cover bijection, the weighted-forest obstruction, the benzenoid primitives and the right-half lemma.

---

## Directory Layout

| Path | Contents | Lean Modules | Registered Entry Modules / Declarations |
|---|---|---:|---|
| [`HexagonalSystems/`](HexagonalSystems/) | Hexagonal-lattice primitives, `IsBenzenoid`, `IsClarCover`, `zzPoly`, right-half antitonicity, Clar-cover/independent-set bijection, unbounded log-concavity failure | 4 | `HexSystem` (2), `RightHalfMonotone` (1), `CatacondensedBijection` (2), `UnboundedLogConcavityFailure` (5) |
| [`BlockGraph/`](BlockGraph/) | Catacondensed grammar, block-graph identity $ZZ(H;X) = I(B(H);X+1)$, acenes, weighted-forest counterexample | 4 | `BlockGraphIdentity` (4), `WeightedForestCounterexample` (2) |
| [`ShiftedUnimodality/`](ShiftedUnimodality/) | Shifted unimodality of forest and graph independence polynomials, small-order theorem, LVZ bridge, Sellitto $C_{52}$ system | 18 | `Statements` (7) |
| [`Catacondensed/`](Catacondensed/) | End-to-end catacondensed assembly: 42 rational boxes, activity table, coupling and tail recurrences, enclosure data, frozen statements | 27 | `Statements` (25) |
| [`PericondensedPoset/`](PericondensedPoset/) | Finite distributive lattices, cube/antichain polynomials, $\mathbb{N}^3$ filters, explicit non-unimodal posets, pinned poset family | 15 | `Statements` (28) |
| [`DarrochAndPinned/`](DarrochAndPinned/) | Darroch mode bound, general catacondensed theorem, pinned benzenoid family from first principles | 10 | `Statements` (10) |
| [`Main.lean`](Main.lean) | Root import module for the suite | 6 entry files at the root | — |
| **Total** | | **84** | **10 entry modules / 86 verified declarations** |

---

## Reproduction & Verification

From the root of the `FormalChem` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched via `lake exe cache get`):

```bash
# Build the suite entry point
lake build Conjectures.ZZUnimodality.Main

# Build every library in the repository
bash scripts/build_all.sh

# Run catalogue synchronization, static hygiene, and kernel axiom verification
python3 -B scripts/check_repo.py
```

A single registered module can be audited directly; every declaration must pass the `standard_only` profile, which rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` and any axiom outside `{propext, Classical.choice, Quot.sound}`:

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.ZZUnimodality.DarrochAndPinned.Statements \
  ZZDarrochAndPinned.Statements.darrochModeBound_holds \
  ZZDarrochAndPinned.Statements.general_catacondensed_zzPoly_unimodal_two_hypotheses \
  ZZDarrochAndPinned.Statements.pinnedSystem_zzPoly \
  ZZDarrochAndPinned.Statements.pinnedSystem_ratio_500
```

---

## References

- H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Appl. Math. **69** (1996), 147–167.
- J. N. Darroch, *On the distribution of the number of successes in independent trials*, Ann. Math. Statist. **35** (1964), 1317–1321.
- S.-C. Li, N. Vallier, and Y. Zhang, *Activity-dependent bounds for independence polynomials of subcubic graphs*, [arXiv:2610.07943](https://arxiv.org/abs/2610.07943) (2026), Theorem 5.6.
- I. Gutman and S. J. Cyvin, *Introduction to the Theory of Benzenoid Hydrocarbons*, Springer, 1989.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
