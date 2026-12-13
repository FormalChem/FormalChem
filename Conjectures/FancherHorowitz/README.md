# Fancher–Horowitz Nonequilibrium Response Conjectures: Sharp Thresholds, Refutations, and a \(Q_3\) Erratum

This directory contains a complete, kernel-verified Lean 4 formalization suite (`Conjecture-FancherHorowitz-TUR`, domain `StatisticalMechanics`, status `proved`) analysing the nonequilibrium response conjectures of Fancher and Horowitz (arXiv:2607.12096v1). The suite proves that the uncentered rate-only formulation and the centered perturbation-independent formulation of their Eq. (6) are strictly equivalent, establishes exact state-count and graph-minor thresholds separating the graphs on which those conjectures hold from the graphs on which they fail, constructs the minimal positive-rate counterexamples, proves that fixed-\((W,d)\) Conjecture C is equivalent to the Eq. (8) covariance bound holding for every observable \(Q\), proves that bound unconditionally on the binary-cut families listed in item 6 below, and corrects the source paper's \(3\)-cube minimal-sensitivity statement. Conjecture C itself remains open for general networks with \(N \ge 5\); what is proved for all state counts is the equivalence and the listed cut families, not the conjecture.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **63 core theorems registered** in [`formalization.yaml`](../../formalization.yaml) across **24 Lean 4 source files** (23 library modules plus the `Main.lean` barrel entry), drawn from **224 public theorems** and 775 private helper lemmas in the audited inventory, compiling with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and the **`standard_only`** axiom profile (`{propext, Classical.choice, Quot.sound}`).

---

## Setting and Notation

For a finite state type `Fin N`, a loopless relation `G : Fin N → Fin N → Prop` (a parallel-channel `MultiDigraph` in the multigraph modules), real weights `W`, and real logarithmic sensitivities `d_e`, [`Defs.lean`](Defs.lean) defines:

- a rooted in-arborescence `RootedTree G r` as a parent map with `parent r = r`, `G v (parent v)` for `v ≠ r`, and `(parent^[N]) v = r`;
- a tree family `TreeFamily G := ∀ r, RootedTree G r`, its edge multiset `edgeMultiset`, and uniqueness `IsUniquelyConstructable`;
- the tree sum `treeSum W r`, steady state `steadyState W r`, edge marginals `P_mat W r e`, factor vector `G_factor d σ r`, response vector `F_vec W d r`, and centered log-response `logResponse W d r`;
- the three conjecture predicates `ConjectureA`, `ConjectureB`, and `ConjectureC` (`C'` is the uncentered fixed-\((W,d)\) variant proved alongside it).

All of these are explicit finite sums over `Fintype` instances, so every statement below is a statement about those finite sums, not about an analytic derivative; see [Honest Scope and Trust Boundary](#honest-scope-and-trust-boundary).

---

## Formally Proved Results

1. **Equivalence of the uncentered and centered rate-only conjectures** (`GeneralTheorems.lean`, `MultigraphLifting.lean`)
   - On every finite loopless directed graph and every parallel-channel multigraph, with `∀ r, 0 < treeSum W r`, the two formulations coincide: `ConjectureA G W ↔ ConjectureB G W` (`FancherHorowitz.conjectureA_iff_conjectureB`) and `MultiConjectureA M W ↔ MultiConjectureB M W` (`FancherHorowitz.multiConjectureA_iff_multiConjectureB`).
   - The feasible weight polytopes agree, so Eq. (6) of the source paper is insensitive to whether it is stated in uncentered or steady-state-centered form.

2. **Sharp state-count threshold: \(N \le 4\) versus \(N \ge 5\)** (`N3Complete.lean`, `N4Complete.lean`, `RefutationAB_N5.lean`, `RefutationCompleteGraphs.lean`, `MultigraphLifting.lean`)
   - Every loopless, strongly connected, positively weighted digraph on \(N\) states satisfies Conjectures A and B if and only if \(N \le 4\) (`FancherHorowitz.sharp_dimension_threshold_AB`), with the complete \(N \le 3\) and \(N \le 4\) proofs (`FancherHorowitz.conjectures_four_state_of_strongly_connected`, `FancherHorowitz.conjectureADom_K4`) and the multigraph counterpart `FancherHorowitz.multiConjectures_at_most_four_states`.
   - For every \(N \ge 5\), the complete bidirected graph \(K_N\) admits strictly positive rates refuting both A and B (`FancherHorowitz.not_conjectureB_completeGraph_all_ge_five`). The minimal witness is the explicit \(5\)-state, \(8\)-arc digraph `G_n5` with exact rates in \(\{1,2\}^8\) and normalized separation gap \(13/7125\) (`FancherHorowitz.not_conjectureA_G_n5`, `FancherHorowitz.not_conjectureB_G_n5`, `FancherHorowitz.L_n5_separation_gap`).
   - An independent \(6\)-state, \(11\)-arc counterexample `G_ce` is formalized in [`RefutationAB.lean`](RefutationAB.lean) as a second, unrelated witness.

3. **Sharp graph-minor threshold: \(K_4\)-minor-free versus \(K_4\)-minor** (`TreewidthTwoComplete.lean`)
   - Every loopless, strongly connected, positively weighted directed multigraph of arbitrary size whose underlying undirected graph is \(K_4\)-minor-free (treewidth \(\le 2\), series-parallel) satisfies Conjectures A and B (`FancherHorowitz.sharp_minor_threshold_AB`, `FancherHorowitz.multiConjectures_noK4Minor`, `FancherHorowitz.conjectureADom_noK4Minor`, `FancherHorowitz.balancedFlux_conjectureADom_noK4Minor`, `FancherHorowitz.P_mat_balFlux`).
   - The proof formalizes Dirac's (1952) low-degree theorem (`FancherHorowitz.noK4Minor_exists_deg_le_two`), closure of \(K_4\)-minor-freeness under subgraphs (`noK4Minor_of_subgraph`) and connected-fiber contractions (`noK4Minor_of_contract`), and an all-\(N\) induction alternating symmetric-pair contraction with degree-\(2\) vertex suppression.
   - The complementary direction exhibits a \(5\)-vertex graph with a \(K_4\) minor that refutes A and B at positive rates (`FancherHorowitz.G_n5_hasK4Minor`), so the \(K_4\)-minor boundary is attained on both sides.

4. **Strict logical separation \(\mathrm{A} \iff \mathrm{B} \subsetneq \mathrm{C}' \implies \mathrm{C}\)** (`StrictSeparationN5.lean`)
   - On `G_n5`, Conjectures A and B fail for explicit positive rates, while the fixed-\((W,d)\) uncentered Conjecture \(\mathrm{C}'\) and the centered Conjecture C hold identically for all positive rates and all \(d \in \mathbb{R}^8\) (`FancherHorowitz.strict_separation_AB_vs_C`, `FancherHorowitz.conjectureC_prime_G_n5`, `FancherHorowitz.conjectureC_G_n5`).

5. **Adjoint trilinear collapse, strict accretivity, and complete Eq. (8) duality** (`BinaryCutConjectureC.lean`, `OneSidedBinaryCutC.lean`, `AdjointDualityC.lean`)
   - Determinant-free all-\(N\) Kirchhoff stationarity (`FancherHorowitz.kirchhoff_stationary_all_N`), the adjoint edge identity (`FancherHorowitz.adjoint_edge_identity_all_N`), and the trilinear collapse `(uᵀ P(q))_{a→b} = q_{a→b}(v_b − v_a)` (`FancherHorowitz.adjoint_trilinear_identity_all_N`, multigraph form `FancherHorowitz.multi_adjoint_trilinear_gap_all_N`).
   - Strict accretivity of the balanced Laplacian (`FancherHorowitz.balLaplacian_strictly_accretive`), surjectivity onto the zero-sum hyperplane (`FancherHorowitz.adjObs_surjective_zeroSum`), and the Hahn–Banach equivalence of Conjecture C, universal adjoint-observable bounds, and the Eq. (8) covariance bound (`FancherHorowitz.conjectureC_iff_forall_adjObs_bound`, `FancherHorowitz.conjectureC_iff_forall_eq8`, `FancherHorowitz.globalW_potential_implies_adjObs_bound`).

6. **Unconditional all-\(N\) binary-cut Conjecture C and Eq. (8) hierarchy** (`BinaryCutConjectureC.lean`, `OneSidedBinaryCutC.lean`, `BipartiteCutC.lean`)
   - Two-sided strongly connected cuts (`FancherHorowitz.binaryCut_conjectureC_all_N`), one-sided and singleton cuts (`FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N`, `FancherHorowitz.singletonCut_conjectureC_all_N`, multigraph form `FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N`) with the matching Eq. (8) statement (`FancherHorowitz.oneSidedBinaryCut_eq8_all_N`).
   - All pure bipartite cuts with \(\min(|L|,|R|) = 2\) (`FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N`, `FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N`, `FancherHorowitz.bipartite_minSideTwo_eq8_all_N`), all Voronoi-strongly-connected bipartite cuts (`FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N`), and all two-component cuts on bidirected graphs (`FancherHorowitz.bidirected_twoComponent_binaryCut_all_N`, `FancherHorowitz.bidirected_allCuts_N_le_five`).
   - A companion obstruction shows that edge-wise Global Cut Separation (GCS) provably fails on \(K_{2,2}\): every one of the \(256\) tree families violates the separation inequality for the listed sensitivities (`FancherHorowitz.not_gcs_K22_all_families`). This refutes GCS itself, not an equal-scale incoming-potential certificate; the equal-scale potentials are refuted separately, and only in the \(\min(|L|,|R|) \ge 3\) campaign, not here.

7. **Positive infinite families** (`BidirectedCycles.lean`, `CactusClosure.lean`, `DetailedBalance.lean`, `SingleBranching.lean`, `GeneralizedTheta.lean`, `ThetaK23Complete.lean`, `SubgraphClosure.lean`)
   - Bidirected cycles \(C_N\) for all \(N \ge 3\): the exact characterization \(\mathcal{U}(C_N) = \mathcal{D}(C_N)\) (`FancherHorowitz.isUniquelyConstructable_bidirCycle_iff`) and the conditioned-Bernoulli proof of the dominant-family and rate-only conjectures (`FancherHorowitz.conjectureADom_bidirCycle`, `FancherHorowitz.conjectureA_bidirCycle`, `FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs`).
   - Cut-vertex wedge gluing and spanning-subgraph closure (`FancherHorowitz.conjectureADom_wedge`, `FancherHorowitz.conjectureA_of_spanning_supergraph`, `FancherHorowitz.conjectures_cactus_spanning_subgraph`), arbitrary-size detailed balance (`FancherHorowitz.conjectureADom_detailedBalance`), single-branching and bicyclic multigraphs via a rational Plackett–Luce argument (`FancherHorowitz.pl_first_hit_prob`, `FancherHorowitz.conjectureADom_singleBranching`, `FancherHorowitz.multiConjectures_singleBranching_all_multigraphs`, `FancherHorowitz.multiConjectures_bicyclic`), generalized Theta graphs \(\Theta(a_1,\dots,a_k)\) and all \(K_{2,k}\) (`FancherHorowitz.conjectureADom_generalizedTheta`, `FancherHorowitz.conjectures_K2k`, `FancherHorowitz.multiConjectures_K2k_all_multigraphs`), and unit-integer balanced-flux certificates for \(K_{2,3}\) and \(\Theta(1,2,3)\) (`FancherHorowitz.conjectureADom_K23`, `FancherHorowitz.conjectureADom_Theta123`).

8. **Erratum on the \(Q_3\) minimal sensitivity: \(1/4\), not \(3/4\)** (`Q3Erratum.lean`, `Q3ErratumLimit.lean`)
   - For the bidirected \(3\)-cube \(Q_3\) in the two-state limit \(\pi_{000} = \pi_{111} = 1/2\), the Gray-code \(8\)-cycle family is dominant and uniquely constructable, with \(G_{000} = 3\), \(G_{111} = 4\), and observable covariance at most \(1/4\): `FancherHorowitz.q3_erratum_refutation` disproves the source paper's claim that no uniquely constructable family pushes the minimum below \(3/4\).
   - Strictly positive finite rates arbitrarily approximate \(1/4\) (`|obsResponse - 1/4| < δ`) in the physical two-state limit, refuting the original \(3/4\) lower bound (`FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter`, `FancherHorowitz.q3_finite_rate_refutes_three_quarters`).

---

## Honest Scope and Trust Boundary

**What is established.** Every theorem above is a kernel-checked statement about explicitly defined finite sums over spanning-tree families. The suite determines the exact logical structure of the Fancher–Horowitz hierarchy and its exact thresholds; it is not a programme that verifies the source conjectures in their original generality.

**What is *not* established, and what is outright refuted.**

- The rate-only conjectures as universally quantified statements are **false**, and the suite says so: for every \(N \ge 5\), the complete bidirected graph \(K_N\) **admits** strictly positive rates at which A and B both fail (`FancherHorowitz.not_conjectureB_completeGraph_all_ge_five`), and there **exist** a five-vertex graph with a \(K_4\) minor together with positive rates at which A and B both fail (`FancherHorowitz.sharp_minor_threshold_AB`). The \(K_4\)-minor side of the threshold is therefore an existence statement, not a universal one: the bidirected \(K_4\) itself carries a \(K_4\) minor, yet the \(N = 4\) theorem shows that A and B hold on it at every positive rate. The positive results are threshold theorems (all \(N \le 4\); all \(K_4\)-minor-free multigraphs of arbitrary size), not a proof of the original claims.
- Conjecture C at fixed \((W,d)\) remains **open for general networks with \(N \ge 5\)**; the suite proves it for the cut families listed in item 6 and for the small counterexample graph, and proves only the equivalence with Eq. (8), not the conjecture itself.
- The source paper's Supplementary Information Theorem 1 (\(\mathcal{U}(G) = \mathcal{D}(G)\)) remains **open for \(N \ge 6\)**; the Lean suite proves it in the specific families where uniqueness is characterized, not in general. The \(N \le 5\) case is *not* a Lean result: the companion manuscript reports it as a computational certificate result obtained by an exact-arithmetic census of bidirected \(K_5\) (all \(125^5\) families enumerated, every one of the \(21{,}589\) unique families strictly exposed by an exact integer normal vector). The script that replays those certificates (`verify_fraction.py`) is **not included in this repository**, so this claim is reported, is not kernel-checked, and cannot be reproduced from the repository alone.
- The \(Q_3\) result corrects a numerical claim of the source paper; it is an erratum, not a confirmation.

**Modelling assumptions.** The formal objects are combinatorial and algebraic, not dynamical. `P_mat`, `treeSum`, `F_vec`, and `logResponse` are defined as finite sums over trees; the identification with the physical derivative \(\partial_\lambda \ln \pi_r\) (Eq. (5) of the source paper, the steady-state logarithmic-response tree-family expansion; Eq. (1) of the source paper is the time master equation and plays no role here) is a modelling step that is *not* formalized by differentiation. No continuous-time generator, master-equation semigroup, trajectory ensemble, or thermodynamic limit is formalized. Positivity and connectivity enter only as explicit hypotheses (`G v (parent v)` on tree edges, `0 < treeSum W r`, strong connectivity `∀ u v, ReflTransGen G u v`, `0 < W u v` on edges); rates outside those hypotheses are unconstrained. Statements quantify over all finite loopless (multi)digraphs satisfying the listed hypotheses, not over chemically realizable networks.

**Trust boundary.** Each registered declaration is audited individually by [`scripts/verify_axioms.sh`](../../scripts/verify_axioms.sh) under `--profile standard_only`: the checker confirms that the declaration resolves to a theorem, that it is defined in the registered module, and that its complete axiom set is contained in `{propext, Classical.choice, Quot.sound}`; `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` are rejected outright. No custom axiom, `unsafe` declaration, `implemented_by`, `extern`, or `native_decide` appears anywhere in the 24 source files. Finite combinatorial checks use kernel reduction (`decide +kernel`), which is trusted kernel evaluation rather than compiled code. The remaining trust boundary is definitional: the Lean predicates `ConjectureA`, `ConjectureB`, and `ConjectureC` are named after the source paper's equations, and the correspondence between those definitions and the paper's prose statements is a human review step, not itself machine-checked. Every statement is directly inspectable in the module listed against it.

**Inventory honesty.** The directory holds 24 `.lean` files: 23 library modules and the `Main.lean` barrel entry that imports them for a single build target. The paper's master table counts 23 library modules and 224 public theorems; the 63 entries registered in [`formalization.yaml`](../../formalization.yaml) are the subset of headline declarations that the per-declaration axiom audit certifies.

---

## Directory Layout

| Dependency Layer | Module | Lines | Public Theorems | Registered Core Declarations | Primary Contents |
|---|---|---:|---:|---:|---|
| Root entry | [`Main.lean`](Main.lean) | 23 | 0 | 0 | Barrel importing all 23 library modules |
| 1. Core definitions | [`Defs.lean`](Defs.lean) | 123 | 1 | 0 | Rooted trees, tree families, `ConjectureA/B/C` |
| | [`GeneralTheorems.lean`](GeneralTheorems.lean) | 173 | 5 | 1 | \(\pi\)-elimination, \(\mathrm{A} \iff \mathrm{B}\) |
| | [`SubgraphClosure.lean`](SubgraphClosure.lean) | 1,072 | 4 | 1 | Spanning-subgraph closure |
| | [`MultigraphLifting.lean`](MultigraphLifting.lean) | 704 | 25 | 3 | Parallel-channel factorization and lifting |
| 2. Dimension threshold | [`N3Complete.lean`](N3Complete.lean) | 751 | 9 | 0 | Complete \(N \le 3\) proof |
| | [`N4Complete.lean`](N4Complete.lean) | 1,099 | 10 | 3 | Balanced-flux \(K_4\) decomposition, \(N \le 4\) threshold |
| | [`RefutationAB.lean`](RefutationAB.lean) | 496 | 15 | 0 | Independent \(6\)-state, \(11\)-arc counterexample `G_ce` |
| | [`RefutationAB_N5.lean`](RefutationAB_N5.lean) | 546 | 20 | 3 | Minimal \(5\)-state, \(8\)-arc `G_n5`, gap \(13/7125\) |
| | [`StrictSeparationN5.lean`](StrictSeparationN5.lean) | 885 | 3 | 3 | Universal \(\mathrm{C}'\) and C on `G_n5` |
| | [`RefutationCompleteGraphs.lean`](RefutationCompleteGraphs.lean) | 144 | 6 | 1 | Vertex attachment, \(K_N\) refutation for \(N \ge 5\) |
| 3. Graph-minor threshold | [`TreewidthTwoComplete.lean`](TreewidthTwoComplete.lean) | 2,416 | 10 | 9 | Dirac (1952), all-\(N\) \(K_4\)-minor-free induction |
| | [`BidirectedCycles.lean`](BidirectedCycles.lean) | 1,428 | 10 | 2 | \(\mathcal{U}(C_N) = \mathcal{D}(C_N)\), conditioned Bernoulli |
| | [`CactusClosure.lean`](CactusClosure.lean) | 1,192 | 15 | 3 | Wedge gluing, all cactus subgraphs |
| | [`DetailedBalance.lean`](DetailedBalance.lean) | 275 | 5 | 1 | Arbitrary-size detailed balance |
| | [`SingleBranching.lean`](SingleBranching.lean) | 492 | 11 | 4 | Plackett–Luce proof, bicyclic \(\beta_1 \le 2\) |
| | [`ThetaK23Complete.lean`](ThetaK23Complete.lean) | 1,414 | 8 | 2 | \(K_{2,3}\) and \(\Theta(1,2,3)\) certificates |
| | [`GeneralizedTheta.lean`](GeneralizedTheta.lean) | 2,197 | 6 | 3 | \(\Theta(a_1,\dots,a_k)\) and \(K_{2,k}\) |
| 4. Adjoint duality and cut C | [`BinaryCutConjectureC.lean`](BinaryCutConjectureC.lean) | 823 | 11 | 4 | Kirchhoff balance, trilinear collapse, two-sided SC |
| | [`OneSidedBinaryCutC.lean`](OneSidedBinaryCutC.lean) | 1,053 | 18 | 5 | One-sided SC, singletons, \(K_{2,2}\) obstruction |
| | [`AdjointDualityC.lean`](AdjointDualityC.lean) | 380 | 11 | 6 | Accretivity, surjectivity, \(\mathrm{C} \iff\) Eq. (8) |
| | [`BipartiteCutC.lean`](BipartiteCutC.lean) | 1,855 | 7 | 6 | Bipartite \(\min(\lvert L\rvert,\lvert R\rvert)=2\), Voronoi SC |
| 5. \(Q_3\) erratum | [`Q3Erratum.lean`](Q3Erratum.lean) | 155 | 10 | 1 | Gray-code \(8\)-cycle family, covariance \(1/4\) |
| | [`Q3ErratumLimit.lean`](Q3ErratumLimit.lean) | 356 | 4 | 2 | Finite-rate limit \(\partial_\lambda\langle Q\rangle \to 1/4\) |
| **Total** | **24 files (23 modules + entry)** | **20,052** | **224** | **63** | |

---

## Companion Manuscript

[`paper/main.tex`](paper/main.tex) (23 pages when compiled) and [`paper/references.bib`](paper/references.bib) contain the companion manuscript with the analytical proofs, exact rational certificates, and the mapping from every headline result to its Lean declaration. Build it with `make -C Conjectures/FancherHorowitz/paper`. The Lean namespace `FancherHorowitz` corresponds directly to the module path `Conjectures/FancherHorowitz/`.

---

## Reproduction and Verification

From the root of the `FormalChem` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched via `lake exe cache get`):

```bash
# Build the suite through its barrel entry
lake build Conjectures.FancherHorowitz.Main

# Audit a single registered theorem's axiom profile
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.N4Complete FancherHorowitz.sharp_dimension_threshold_AB

# Build the whole repository and run the full metadata, hygiene, and kernel audit
bash scripts/build_all.sh
python3 -B scripts/check_repo.py
```

`scripts/verify_axioms.sh` prints one `[standard_only] <name> #[propext, Classical.choice, Quot.sound]` line per audited declaration and exits non-zero on any unknown declaration, any declaration defined outside the named module, any non-theorem, or any axiom outside the standard set.

---

## References

- S. Fancher and J. M. Horowitz, *Topological building blocks of nonequilibrium response*, [arXiv:2607.12096](https://arxiv.org/abs/2607.12096) (2026).
- G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. Chem. (1847).
- W. T. Tutte, *The dissection of equilateral triangles into equilateral triangles*, Proc. Cambridge Philos. Soc. (1948).
- S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Algebraic Discrete Methods **3** (1982), 319–329.
- T. L. Hill, *Studies in irreversible thermodynamics IV. Diagrammatic representation of steady state fluxes for unimolecular systems*, J. Theor. Biol. **10** (1966), 442–459.
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation systems*, Rev. Mod. Phys. **48** (1976), 571–585.
- J. A. Owen, T. R. Gingrich, and J. M. Horowitz, *Universal thermodynamic bounds on nonequilibrium response with biochemical applications*, Phys. Rev. X **10** (2020), 011066.
- G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London Math. Soc. **27** (1952), 85–92.
- R. J. Duffin, *Topology of series-parallel networks*, J. Math. Anal. Appl. **10** (1965), 303–318.
- R. D. Luce, *Individual Choice Behavior: A Theoretical Analysis*, Wiley (1959); R. L. Plackett, *The analysis of permutations*, J. R. Stat. Soc. Ser. C **24** (1975), 193–202.

## Attribution

Gemini, Claude, GPT, Keqin Hu (`Oasis Era`, `hkq@lvzhou.tech`); human academic responsibility: `Keqin Hu`.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
