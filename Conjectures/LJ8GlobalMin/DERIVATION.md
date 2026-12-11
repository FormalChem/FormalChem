# Exact Global Optimality and Uniqueness of the Eight-Particle 3D Lennard-Jones Cluster: Complete Mathematical Derivation

> **Companion Document.** This derivation accompanies the manuscript [paper/main.tex](paper/main.tex), the overview [README.md](README.md), and the four Lean 4.36.0 modules under `Conjectures/LJ8GlobalMin/` (catalog entry `Conjecture-LJ8-GlobalOptimality` in [formalization.yaml](../../formalization.yaml), domain `Structure`, status `proved`, axiom profile `standard_only`). Every formalized step below is anchored to its exact Lean fully qualified name (FQN) and source line.

## Executive Summary

We establish the complete mathematical derivation for the ground-state problem of eight identical particles in $\mathbb{R}^3$ interacting through the untruncated Lennard-Jones pair potential

$$E_8(X) = \sum_{1 \le i < j \le 8} \Bigl(\lVert x_i - x_j \rVert^{-12} - 2\,\lVert x_i - x_j \rVert^{-6}\Bigr), \qquad X = (x_1, \dots, x_8) \in (\mathbb{R}^3)^8.$$

The main result consists of three statements:

1. **Existence.** A collision-free global minimizer of $E_8$ exists on $(\mathbb{R}^3)^8$.
2. **Uniqueness.** Every collision-free global minimizer $X$ is congruent to the $C_s$-symmetric capped pentagonal bipyramid $Y_{C_s}$ under the full Euclidean group $\mathrm{E}(3)$ (including reflections) composed with particle relabelling $S_8$.
3. **Energy enclosure.** The global minimum value lies in the certified rational interval

   $$[-19.821489192154760636229140601244399040831505629415,\;-19.821489192154760636229140601244399040831505628484],$$

   of raw rational width $9.3054976\ldots \times 10^{-46}$ (outward-rounded to $9.31 \times 10^{-46}$), strictly below the exact rational threshold

   $$U_8 = -\frac{396429783843}{20000000000} = -\frac{1982148919215}{100000000000} = -19.82148919215.$$

The verification is organized across an explicit three-tier trust boundary:

- **Lean 4.36.0 kernel (78 audited theorem declarations across 4 modules):** unconditionally certifies all pair-potential, virial, distance-geometry, LP/Farkas/SDP-cut soundness, witness upper-bound, sparse-graph exclusion, orthogonal Procrustes, Taylor-integrated sliced-Hessian rigidity, certificate-constant, and global assembly theorems under `{propext, Classical.choice, Quot.sound}` only, with zero `sorry` and zero `native_decide`.
- **Exact-rational replay outside Lean:** independently replays the 36-case interval separation cover, the Burnside graph census ($24\,821\,333$ labelled $\to 1\,501$ unlabelled $\to 1\,056$ surviving weak graphs), the 10-stage exact rational exclusion of all $1\,055$ non-$C_s$ graphs (tightest certified lower bound $-19.821475441$, clearing $U_8$ by $1.375115 \times 10^{-5}$), and the $5\,927$-node $C_s$ localization tree ($2\,964$ leaves: $2\,685$ excluded, $279$ uniqueness-glued, $0$ open), without importing any semidefinite solver (`clarabel_imported = false`).
- **Imported constants from prior work:** four published rational constants ($L_5$, $L_6$, $L_7$, and $D_8 < 24827/10000$) from the $N \le 7$ exact proofs (arXiv:2611.37098), whose downstream subcluster tables and diameter energy margin are re-verified by the replay.

---

## 1. Lennard-Jones Cluster Optimization Problem Statement

### 1.1 Configurations, Pair Potential, and Symmetries

For $N \in \mathbb{N}$, a spatial configuration of $N$ identical particles is a map $X : \mathrm{Fin}\,N \to \mathrm{Fin}\,3 \to \mathbb{R}$, denoted `Config N` in [LJ8SoundnessKernel.lean#L11](LJ8SoundnessKernel.lean#L11) and equivalently as an $N \times 3$ real matrix `Points N := Matrix (Fin N) (Fin 3) ℝ` in [LJ8RigidityUniqueness.lean#L17](LJ8RigidityUniqueness.lean#L17). Let the set of unordered distinct pairs be

$$\mathcal{P}_N = \{(i, j) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N \mid i < j\}, \qquad \lvert \mathcal{P}_N \rvert = \binom{N}{2},$$

formalized as `unorderedPairs N` ([LJ8SoundnessKernel.lean#L13-L14](LJ8SoundnessKernel.lean#L13-L14)), with subtype `Edge N` ([LJ8SoundnessKernel.lean#L16](LJ8SoundnessKernel.lean#L16)). At $N = 8$, $\lvert \mathcal{P}_8 \rvert = 28$.

For each pair $(i, j)$, define the squared Euclidean distance and the pair potential in terms of squared distance $q = r^2$:

$$q_{ij}(X) = \sum_{a=0}^{2} (X_{ia} - X_{ja})^2, \qquad v_{\mathrm{LJ}}(\sqrt{q}) = q^{-6} - 2 q^{-3}.$$

In Lean these are `sqDist` ([LJ8SoundnessKernel.lean#L20-L21](LJ8SoundnessKernel.lean#L20-L21)), `ljPair` ([LJ8SoundnessKernel.lean#L26](LJ8SoundnessKernel.lean#L26)), and total energy `ljEnergy` ([LJ8SoundnessKernel.lean#L28-L29](LJ8SoundnessKernel.lean#L28-L29)):

$$E_N(X) = \sum_{(i, j) \in \mathcal{P}_N} \bigl(q_{ij}(X)^{-6} - 2\,q_{ij}(X)^{-3}\bigr).$$

A configuration $X$ is **collision-free** (`CollisionFree X`, [LJ8SoundnessKernel.lean#L23-L24](LJ8SoundnessKernel.lean#L23-L24)) if $q_{ij}(X) > 0$ for all $i \ne j$, which is equivalent to positivity on all unordered pairs (`LJ8SoundnessKernel.collisionFree_iff_pair_positive`, [LJ8SoundnessKernel.lean#L211-L220](LJ8SoundnessKernel.lean#L211-L220)).

The energy $E_N$ is invariant under particle relabelling $\sigma \in S_N$, uniform translation $x_i \mapsto x_i + b$ ($b \in \mathbb{R}^3$), and orthogonal transformations $X \mapsto XQ$ ($Q \in \mathrm{O}(3)$, i.e., $QQ^\top = I_3$). Two configurations $X, Y$ are **congruent** (`congruent X Y`, [LJ8RigidityUniqueness.lean#L1009-L1011](LJ8RigidityUniqueness.lean#L1009-L1011)), written $X \cong Y$, if there exist $\sigma \in S_N$, $b \in \mathbb{R}^3$, and $Q \in \mathrm{O}(3)$ such that

$$\operatorname{translate}(b, \operatorname{relabel}(\sigma, X))\,Q = Y.$$

A configuration $X \in (\mathbb{R}^3)^8$ is a **global minimizer** (`globalMinimizer X`, [LJ8RigidityUniqueness.lean#L1016-L1017](LJ8RigidityUniqueness.lean#L1016-L1017)) if $X$ is collision-free and

$$E_8(X) \le E_8(Z) \qquad \text{for every collision-free } Z \in (\mathbb{R}^3)^8.$$

### 1.2 Strong/Weak Pair Dichotomy

Because $v_{\mathrm{LJ}}(\sqrt{q}) \ge -1$ for all $q > 0$, pairs are classified by an exact energy threshold of $-1/4$:

- A pair $(i, j) \in \mathcal{P}_8$ is **weak** if $v_{\mathrm{LJ}}(\sqrt{q_{ij}(X)}) \ge -\frac{1}{4}$, and **strong** if $v_{\mathrm{LJ}}(\sqrt{q_{ij}(X)}) < -\frac{1}{4}$.
- The **weak graph** $G(X)$ has vertex set $\{0, \dots, 7\}$ and edge set `weakEdges X` ([LJ8RigidityUniqueness.lean#L21-L23](LJ8RigidityUniqueness.lean#L21-L23)).

For $N \le 4$ all pairs can simultaneously realize $q_{ij} = 1$, giving exact minima $-1, -3, -6$. Geometric frustration begins at $N = 5$; for $N = 8$ the putative ground state $Y_{C_s}$ is a $C_s$-symmetric capped pentagonal bipyramid with exactly $9$ weak edges and $19$ strong edges.

### 1.3 Why Global Minimality Cannot Be Replaced by a Sublevel Condition

The uniqueness theorem quantifies over **global minimizers**, not over the sublevel set $\{X : E_8(X) \le U_8\}$. Two distinct obstructions make this distinction indispensable:

1. **Dilation continuum inside the sublevel set.** Scaling the high-precision rational $C_s$ witness $X_{\mathrm{rat}}$ by $t = 1 + 10^{-8}$ produces $X' = t X_{\mathrm{rat}}$ with exact energy $E_8(X') = -19.821489192154689278873\ldots < U_8$ (margin $4.689 \times 10^{-12}$), yet $X'$ is not congruent to $Y_{C_s}$: its virial residual is $\sum_{i<j}(q_{ij}^{-6} - q_{ij}^{-3}) = -1.18928923854680\ldots \times 10^{-6} \ne 0$, violating stationarity.
2. **Competing local minima.** Stationarity alone does not force global optimality: the $D_{2d}$ bisdisphenoid is a strict local minimum with energy $-19.765297850906462628\ldots > U_8$.

Global minimality simultaneously supplies (i) sublevel membership $E_8(X) \le E_8(Y_{C_s}) < U_8$, (ii) full first-order stationarity $\nabla E_8(X) = 0$ (yielding both the virial identity and axial force balance), and (iii) the comparison $E_8(X) \le E_8(Y_{C_s})$ that closes the local rigidity ball by contradiction.

### 1.4 Existence of a Collision-Free Global Minimizer

Since $E_8$ diverges at collisions and $(\mathbb{R}^3)^8$ is non-compact, existence is established by a three-step compactness argument (Section 2 of [paper/main.tex](paper/main.tex)):

1. **Coercivity at collisions.** Let $(X^{(n)})$ be a centred minimizing sequence with $E_8(X^{(n)}) \to m = \inf E_8 < U_8 < -19$. If some pair has $q_{ij}^{(n)} = \rho \le \frac{1}{2}$, then every other pair contributes at least $-1$, giving $E_8(X^{(n)}) \ge \rho^{-6} - 2\rho^{-3} - 27 \ge 64 - 16 - 27 = 21$, impossible for large $n$. Thus $q_{ij}^{(n)} \ge \frac{1}{2}$ uniformly for all large $n$.
2. **Non-dissociation.** If diameters $D^{(n)} = \max_{i,j} \lVert x_i^{(n)} - x_j^{(n)} \rVert$ were unbounded, passing to a subsequence where $r_{ij}^{(n)} \to r_{ij}^\infty \in (0, \infty]$ partitions $\{1, \dots, 8\}$ into bonded equivalence classes ($r_{ij}^\infty < \infty$). With at least two non-empty classes $S$ and $S^c$, cross interactions vanish as $v_{\mathrm{LJ}}(r) \to 0$, yielding $E_8(X^{(n)}) = E_{\lvert S \rvert}(X_S^{(n)}) + E_{8-\lvert S \rvert}(X_{S^c}^{(n)}) + o(1)$. Using the small-cluster minima $\inf E_1 = 0$, $\inf E_2 = -1$, $\inf E_3 = -3$, $\inf E_4 = -6$ and the published bounds $L_5, L_6, L_7$ (Section 2.2),

   $$\inf E_k + \inf E_{8-k} \ge \min\{L_7,\; L_6 - 1,\; L_5 - 3,\; -12\} = L_7 = -16.5053841681 > U_8,$$

   contradicting $E_8(X^{(n)}) \to m < U_8$. Hence $(D^{(n)})$ is uniformly bounded.
3. **Compactness.** Centering $\sum_i x_i^{(n)} = 0$ and bounded diameter give $\lVert x_i^{(n)} \rVert \le \bar{D}$, while $q_{ij}^{(n)} \ge \frac{1}{2}$ keeps $(X^{(n)})$ inside a compact collision-free region where $E_8$ is continuous. Any convergent subsequence limit $X^\ast$ is a collision-free global minimizer.

---

## 2. Explicit Model Assumptions & Verified Certificate Boundaries

The full proof is the conjunction of three clearly separated verification layers.

### 2.1 Three-Tier Trust Boundary

| Trust Tier | Scope and Verification Mechanism | Exact Quantitative Summary |
|---|---|---|
| **(A) Lean 4.36.0 Kernel** | Unconditional type-checking under `standard_only` axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`, zero `native_decide`, no custom `axiom` declarations | **4 modules**, **78 audited theorem declarations** (`28 + 14 + 8 + 28`): pair-potential & virial algebra, rank-3 moment & traceless-tensor/Gram inequalities, LP/Farkas/RLT/SDP-cut soundness, vertex deletion, rational $C_s$ and $D_{2d}$ witnesses, energy-only separation $r_{\min} > 0.83647$, axial force balance, short-weak elimination, analytic zero/one-weak-edge exclusions, Procrustes alignment, Taylor-integrated sliced-Hessian strict minimum, certificate-constant checks, and conditional global assembly `lj8_global_uniqueness_assembly` |
| **(B) Exact-Rational Replay** | Independent Python exact-rational drivers ([scripts/verify_all_non_cs.py](scripts/verify_all_non_cs.py), [scripts/verify_cs_v5.py](scripts/verify_cs_v5.py)) using `fractions.Fraction`; asserts `clarabel_imported = false` | Replays 36-case separation cover ($273\,236$ upper-band + $27\,509$ lower-band boxes), 525-entry subcluster tables (`exact_agreement = true`), Burnside census ($24\,821\,333 \to 1\,501 \to 1\,056$), 10 exclusion stages over all $1\,055$ non-$C_s$ graphs (tightest bound $-19.821475441$, margin $1.375 \times 10^{-5}$ above $U_8$), and the $C_s$ localization tree ($5\,927$ nodes, $2\,964$ leaves: $2\,685$ excluded, $279$ glued, $0$ open). Manifest [manifest/master_non_cs_manifest.json](manifest/master_non_cs_manifest.json) pins **459 distinct files** by SHA-256; receipts stored in [manifest/master_full_lj8_report.json](manifest/master_full_lj8_report.json) and [manifest/master_cs_localization_receipt.json](manifest/master_cs_localization_receipt.json) |
| **(C) Imported Prior Constants** | Published theorems for $N \in \{5, 6, 7\}$ and arrangement-free $N = 8$ diameter from X. Li (arXiv:2611.37098) under identical normalization $v_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6}$ | Four rational constants: $L_5 = -71123847/7812500$, $L_6 = -3267/257$, $L_7 = -165053841681/10^{10}$, and $D_8 < 24827/10000$. The replay re-derives the 1024-subinterval diameter energy margin ($\approx 1.311 \times 10^{-4}$ above $U_8$) and recomputes the 525 pattern-specific subcluster table entries conditional on $L_5, L_6, L_7$, but does not re-prove those four prior constants |

> **Scope of the Lean Assembly Implication.** The Lean kernel proves the conditional implication `LJ8RigidityUniqueness.lj8_global_uniqueness_assembly`: any arbitrary global minimizer $X$ satisfying the abstract hypotheses `(i)–(ix)` must satisfy $E_8(X) = E_8(Y)$ and $X \cong Y$. The replay does not run inside Lean, and Lean does not parse the replay JSON files; the concrete numerical hypotheses are discharged by Layer (B) over the exact same mathematical definitions.

### 2.2 Exact Rational Certificate Constants

All constants appearing in the Lean modules and replay receipts are exact rational numbers:

| Symbol / Lean Constant | Exact Rational Value | Decimal / Role | Source |
|---|---|---|---|
| $U_8$ (`energyUpper`, `witnessUpper`) | $-1982148919215 / 10^{11} = -396429783843 / 2 \cdot 10^{10}$ | $-19.82148919215$; global threshold | [LJ8RigidityUniqueness.lean#L19](LJ8RigidityUniqueness.lean#L19), [LJ8SparseGraphExclusion.lean#L14](LJ8SparseGraphExclusion.lean#L14) |
| $L_5$ | $-71123847 / 7812500$ | $-9.103852416$; imported $N=5$ lower bound | Layer (C), [paper/main.tex](paper/main.tex) |
| $L_6$ | $-3267 / 257$ | $-12.7120622568\ldots$; imported $N=6$ lower bound | Layer (C), [paper/main.tex](paper/main.tex) |
| $L_7$ | $-165053841681 / 10^{10}$ | $-16.5053841681$; imported $N=7$ lower bound | [LJ8UpperAndSeparation.lean#L242](LJ8UpperAndSeparation.lean#L242) |
| $r_{\min}$ (energy-only) | $83647 / 100000$ | $0.83647$; Lean energy-only lower bound | [LJ8UpperAndSeparation.lean#L245](LJ8UpperAndSeparation.lean#L245) |
| $r_{\min}$ (energy + virial) | $42727 / 50000$ | $0.85454$; replay virial coarse bound | Layer (B), [paper/main.tex](paper/main.tex) |
| $r_{\min}$ (stationary) | $9013 / 10000$ | $0.9013$; strict separation threshold | [LJ8SparseGraphExclusion.lean#L10](LJ8SparseGraphExclusion.lean#L10), [LJ8RigidityUniqueness.lean#L1014](LJ8RigidityUniqueness.lean#L1014) |
| $D_8$ (`diameterSq` $= D_8^2$) | $24827 / 10000$ | $2.4827$; strict diameter upper bound | [LJ8SparseGraphExclusion.lean#L13](LJ8SparseGraphExclusion.lean#L13) |
| `strongLo` | $(9013 / 10000)^2$ | $0.81234169$; strong box lower endpoint | [LJ8SparseGraphExclusion.lean#L10](LJ8SparseGraphExclusion.lean#L10) |
| `weakLo` (`QLOW`) | $2200352685077939 / 2^{50}$ | $1.9543057706154511\ldots < q^\ast$; weak box lower endpoint | [LJ8SparseGraphExclusion.lean#L12](LJ8SparseGraphExclusion.lean#L12), [LJ8UpperAndSeparation.lean#L136](LJ8UpperAndSeparation.lean#L136) |
| `strongHi` | $4400705370155879 / 2^{51}$ | $1.9543057706154516\ldots > q^\ast$; strong box upper endpoint | [LJ8SparseGraphExclusion.lean#L11](LJ8SparseGraphExclusion.lean#L11) |
| Lean weak lower bound | $1954305 / 10^6$ | $1.954305 < \text{weakLo} < q^\ast$; loose rational lower bound | [LJ8UpperAndSeparation.lean#L123](LJ8UpperAndSeparation.lean#L123) |
| Tightest non-$C_s$ bound | $-19821475441 / 10^9$ | $-19.821475441$; Stage 10 minimum (margin $275023 / 2 \cdot 10^{10}$) | Layer (B), [manifest/master_full_lj8_report.json](manifest/master_full_lj8_report.json) |
| $\lambda_0$ (`lambdaZero`) | $4262231 / 5000000 = 8524462 / 10^7$ | $0.8524462$; lower bound on $Y^\top Y$ | [LJ8RigidityUniqueness.lean#L760](LJ8RigidityUniqueness.lean#L760) |
| $R_{\max}$ (`radiusMax`) | $403 / 10000$ | $0.0403$; Frobenius rigidity ball radius | [LJ8RigidityUniqueness.lean#L762](LJ8RigidityUniqueness.lean#L762) |
| $\varepsilon_{\max}$ (`epsilonMax`) | $74567703466829592062431309512894095783802733625 / 2^{160}$ | $0.0510212931\ldots$; Gram Frobenius budget | [LJ8RigidityUniqueness.lean#L764-L765](LJ8RigidityUniqueness.lean#L764-L765) |
| $D_{\max}$ (`distanceMax`) | $118891895548773518859280558688087399473031155 / 2^{154}$ | $0.0052063447\ldots$; distance-branch budget | [LJ8RigidityUniqueness.lean#L767-L768](LJ8RigidityUniqueness.lean#L767-L768) |
| `gramMax` | $\frac{1390085600079257490743566029862016023445287649482808289812033087326391679230625317931896611561}{533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144}$ | $2.6031723540 \times 10^{-3}$; centred-Gram budget | [LJ8RigidityUniqueness.lean#L770-L772](LJ8RigidityUniqueness.lean#L770-L772) |
| `referenceErrorSq` | $7 / 365375409332725729550921208179070754913983135744$ | $1.915838 \times 10^{-47}$; reference error squared | [LJ8RigidityUniqueness.lean#L774](LJ8RigidityUniqueness.lean#L774) |
| `criticalPointRadius` | $71464804 / 1440692591519955116215883414243200479240620250223$ | $4.9604478 \times 10^{-41}$; Krawczyk ball radius | Layer (B), [paper/main.tex](paper/main.tex) |

### 2.3 Hypothesis-to-Certificate Discharge Map for Global Assembly

The eleven hypotheses of `LJ8RigidityUniqueness.lj8_global_uniqueness_assembly` ([LJ8RigidityUniqueness.lean#L1066-L1083](LJ8RigidityUniqueness.lean#L1066-L1083)) are discharged as follows:

| Hypothesis | Formal Statement in Lean | Discharge Mechanism |
|---|---|---|
| `hmin` | `globalMinimizer X` | Universal hypothesis of the Main Theorem; existence guaranteed by Section 1.4 |
| `hYfree` | `CollisionFree Y` | Krawczyk ball around the canonically relabelled, centred stationary root $Y_{C_s}$ |
| `hYupper` | `ljEnergy Y ≤ energyUpper` | Certified stationary energy interval lies strictly below $U_8$ (witness margin $4.7606 \times 10^{-12}$); independently, `csConfig` proves $\inf E_8 < U_8$ inside Lean |
| `hY` | `centered Y` | Explicit barycenter subtraction $Y_i = y_{p(i)} - \bar{y}$ with canonical permutation $p = (3,2,4,5,6,7,1,0)$ |
| `hgram` | `gramLower lambdaZero (Yᵀ * Y)` | Exact-rational rigidity replay (`rigidity_certificate_v4.json`, $\lambda_0 = 4262231/5000000$) |
| `hRef` | `referenceError Y ref ≤ referenceErrorSq` | Exact-rational evaluation over the Krawczyk ball ($\le 1.9158 \times 10^{-47}$) |
| `hsep` | `∀ W, globalMinimizer W → separated W` | 36-case exact interval cover ($273\,236 + 27\,509$ boxes, 0 violations) building on energy-only $r_{\min} > 0.83647$ and axial force balance |
| `hincident` | `∀ W, globalMinimizer W → ljEnergy W ≤ energyUpper → passesIncidentFilters W` | Vertex-deletion lower bound with $L_5, L_6, L_7$ (`incident_edge_caps = {1: 4, 2: 7, 3: 9}`, 445 exclusions) |
| `hexclude` | Non-$C_s$ separated minimizers with $\le 10$ weak edges passing incident filters satisfy `energyUpper < ljEnergy W` | 10-stage exact-rational LP/SDP dual and Farkas replay over all $1\,055$ non-$C_s$ graphs (`total_failures = 0`, tightest margin $1.375 \times 10^{-5}$) |
| `hleaves` | Separated minimizers on `csWeakEdges` satisfy `energyUpper < ljEnergy W` or admit $\tau \in S_8$ preserving `csWeakEdges` with distance error $\le \text{distanceMax}$ or Gram error $\le \text{gramMax}$ | $C_s$ localization tree v5 ($5\,927$ nodes, $2\,964$ leaves: $2\,685$ excluded, $276$ distance-glued, $2$ centred-Gram-glued, $1$ Krawczyk-glued, $0$ open) |
| `cert` | `SlicedHessianCertificate ljEnergy Y radiusMax 32 κ` | 160-bit, 32-slice Taylor-integrated projected Hessian certificate with Gershgorin margin $1 - 3.2 \times 10^{-19}$ |

---

## 3. Proof Architecture & Dependency Map

```mermaid
flowchart TD
    EXT["External Constants (Layer C): L5, L6, L7, D8 < 24827/10000"]

    subgraph M1["LJ8SoundnessKernel.lean (28 theorems)"]
        K1["Pair Potential & Virial Shift (ljPair_ge_neg_one, stationary_virial_identity, ljEnergy_virial_shift)"]
        K2["Distance Geometry & Moments (traceless_tensor_gram_psd, centered_gram_psd, rank3_distance_moment_ineq)"]
        K3["Abstract Certificate & Deletion Soundness (lp_dual_certificate_sound, vertex_deletion_lower_bound)"]
        K4["Zero-Long Stationary Exclusion (lj8_zero_long_stationary_excluded)"]
    end

    subgraph M2["LJ8UpperAndSeparation.lean (14 theorems)"]
        U1["Rational Witnesses (lj8_Cs_witness_upper_bound, lj8_D2d_witness_upper_bound)"]
        U2["Strong/Weak Dichotomy & Short-Weak Elimination (ljPair_ge_neg_quarter_iff_branches, rmin_9013_eliminates_short_weak)"]
        U3["Sublevel r_min > 0.83647 & Axial Force Balance (lj8_sublevel_rmin_83647, stationary_axial_force_balance)"]
    end

    subgraph M3["LJ8SparseGraphExclusion.lean (8 theorems)"]
        S1["Concrete Cut & Certificate Soundness (TracelessCut, GramCut, RLTCut, DualLowerCertificate, FarkasCertificate)"]
        S2["Zero-Weak & One-Weak Analytic Exclusions (lj8_zero_weak_a_minus_excluded, lj8_one_weak_a_minus_excluded)"]
    end

    subgraph REP["Exact-Rational Replay (Layer B, no Clarabel)"]
        R1["36-Case Interval Separation Cover (r_min > 9013/10000)"]
        R2["Burnside Census (1501 -> 1056) & 10-Stage Exclusion (1055 non-Cs graphs)"]
        R3["Cs Localization Tree v5 (5927 nodes, 2964 leaves, 0 open) & 32-Slice Rigidity Data"]
    end

    subgraph M4["LJ8RigidityUniqueness.lean (28 theorems)"]
        G1["Weak-Edge Cap w <= 10 (lj8_at_most_ten_weak_edges)"]
        G2["Orthogonal Procrustes & Rigid Slice (exists_orthogonal_procrustes, procrustes_displacement_bound)"]
        G3["Taylor-Integrated Gershgorin Strict Minimum (sliced_hessian_strict_minimum, certificate_*)"]
        ASM["Global Assembly Theorem (lj8_global_uniqueness_assembly)"]
    end

    MAIN["Main Theorem: Existence, Congruence X ~= Y_Cs, Energy Interval (width 9.31e-46)"]

    K1 --> K4
    K2 --> K4
    K1 --> U2
    K1 --> U3
    K3 --> U3
    EXT --> U3
    EXT --> R1
    EXT --> R2

    K2 --> S1
    K3 --> S1
    U2 --> S2
    S1 --> S2

    U1 --> R1
    U3 --> R1
    R1 --> R2
    S1 --> R2
    K3 --> R2
    R2 --> R3

    K1 --> G1
    G2 --> ASM
    G3 --> ASM
    G1 --> ASM
    R1 --> ASM
    R2 --> ASM
    R3 --> ASM
    U1 --> ASM
    ASM --> MAIN
```

---

## 4. Step-by-Step Mathematical Derivation

### 4.1 Pair-Potential Algebra, Virial Identity, and Dilation Shifting

**Step 1 (Completing the square and universal pair floor).**
Writing $\xi = q^{-3}$ for $q = r^2 > 0$, the pair potential is quadratic in $\xi$:

$$v_{\mathrm{LJ}}(\sqrt{q}) = q^{-6} - 2q^{-3} = (q^{-3} - 1)^2 - 1 \ge -1,$$

with equality if and only if $q = 1$.
- **Lean anchors:** `LJ8SoundnessKernel.ljPair_eq_square` ([LJ8SoundnessKernel.lean#L34-L37](LJ8SoundnessKernel.lean#L34-L37)), `LJ8SoundnessKernel.ljPair_ge_neg_one` ([LJ8SoundnessKernel.lean#L39-L41](LJ8SoundnessKernel.lean#L39-L41)).

**Step 2 (Exact algebraic characterization of the $-1/4$ weak threshold).**
For any $q > 0$, multiplying $v_{\mathrm{LJ}}(\sqrt{q}) + \frac{1}{4}$ by $4q^6 > 0$ yields the exact polynomial identity

$$\Bigl(v_{\mathrm{LJ}}(\sqrt{q}) + \frac{1}{4}\Bigr)(4q^6) = q^6 - 8q^3 + 4 = (q^3 - 4)^2 - 12.$$

Therefore, for $q > 0$,

$$v_{\mathrm{LJ}}(\sqrt{q}) \ge -\frac{1}{4} \iff (q^3 - 4)^2 \ge 12 \iff q^3 \le 4 - 2\sqrt{3} \quad \text{or} \quad q^3 \ge 4 + 2\sqrt{3}.$$

In particular, whenever $q^3 \ge 4 + 2\sqrt{3}$, we have $v_{\mathrm{LJ}}(\sqrt{q}) \ge -\frac{1}{4}$. Furthermore, on $[1, \infty)$, $q \mapsto v_{\mathrm{LJ}}(\sqrt{q})$ is strictly increasing (since for $1 \le a < b$, $b^{-3} < a^{-3} \le 1$, so $v_{\mathrm{LJ}}(\sqrt{b}) - v_{\mathrm{LJ}}(\sqrt{a}) = (a^{-3} - b^{-3})(2 - a^{-3} - b^{-3}) > 0$), while on $(0, 1]$ it is strictly decreasing.
- **Lean anchors:** `LJ8SoundnessKernel.ljPair_ge_neg_quarter` ([LJ8SoundnessKernel.lean#L460-L468](LJ8SoundnessKernel.lean#L460-L468)), `LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff` ([LJ8UpperAndSeparation.lean#L71-L82](LJ8UpperAndSeparation.lean#L71-L82)), `LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff_branches` ([LJ8UpperAndSeparation.lean#L84-L96](LJ8UpperAndSeparation.lean#L84-L96)), `LJ8UpperAndSeparation.ljPair_strictMonoOn` ([LJ8UpperAndSeparation.lean#L141-L155](LJ8UpperAndSeparation.lean#L141-L155)).

**Step 3 (Exact dilation scaling, virial identity, and shifted energy).**
Under uniform dilation $(\operatorname{dilate} \sigma X)_i = \sigma X_i$, every squared pair distance scales by $\sigma^2$, so

$$E_N(\sigma X) = \sum_{(i, j) \in \mathcal{P}_N} \Bigl(\sigma^{-12} q_{ij}^{-6} - 2 \sigma^{-6} q_{ij}^{-3}\Bigr).$$

Differentiating at $\sigma = 1$ gives

$$\left.\frac{d}{d\sigma}\right|_{\sigma=1} E_N(\sigma X) = -12 \sum_{(i, j) \in \mathcal{P}_N} \bigl(q_{ij}^{-6} - q_{ij}^{-3}\bigr).$$

If $\sigma \mapsto E_N(\sigma X)$ has a local extremum at $\sigma = 1$ (in particular, at any collision-free global minimizer), then this derivative vanishes, yielding the **exact Lennard-Jones virial identity**

$$\sum_{(i, j) \in \mathcal{P}_N} \bigl(q_{ij}^{-6} - q_{ij}^{-3}\bigr) = 0.$$

Adding $s$ times the zero virial sum to $E_N(X)$ produces the **virial-shifted energy representation**, valid for every real shift parameter $s \in \mathbb{R}$ at any dilation-stationary configuration:

$$E_N(X) = \sum_{(i, j) \in \mathcal{P}_N} \Bigl((1 + s)\,q_{ij}^{-6} - (2 + s)\,q_{ij}^{-3}\Bigr).$$

At $s = 2$, the shifted pair kernel $3q^{-6} - 4q^{-3}$ preserves the value $-1$ and zero slope at $q = 1$ while increasing the second derivative at $q = 1$ by a factor of $13/3$ in $q$ (or $25/6$ in $r$), which sharply tightens quadratic lower envelopes in the exclusion certificates.
- **Lean anchors:** `LJ8SoundnessKernel.ljEnergy_dilate` ([LJ8SoundnessKernel.lean#L51-L61](LJ8SoundnessKernel.lean#L51-L61)), `LJ8SoundnessKernel.ljEnergy_hasDerivAt_dilate_one` ([LJ8SoundnessKernel.lean#L63-L79](LJ8SoundnessKernel.lean#L63-L79)), `LJ8SoundnessKernel.dilation_stationary_of_isLocalExtr` ([LJ8SoundnessKernel.lean#L81-L85](LJ8SoundnessKernel.lean#L81-L85)), `LJ8SoundnessKernel.stationary_virial_identity` ([LJ8SoundnessKernel.lean#L87-L92](LJ8SoundnessKernel.lean#L87-L92)), `LJ8SoundnessKernel.ljEnergy_virial_shift` ([LJ8SoundnessKernel.lean#L94-L109](LJ8SoundnessKernel.lean#L94-L109)).

---

### 4.2 Rational Upper-Bound Witnesses ($C_s$ and $D_{2d}$) and Krawczyk Localization

**Step 4 (Kernel-verified rational upper-bound witnesses).**
In [LJ8UpperAndSeparation.lean](LJ8UpperAndSeparation.lean), two explicit rational 8-particle configurations are constructed with common integer denominators:

- **`csConfig`** (denominator $1\,322\,949$, mirror-symmetric in $z = 0$): its eight integer-scaled vertices are $(0, 0, 0)$, $(2607230, 0, 0)$, $(1863017, 1081881, 0)$, $(1303500, -146012, 0)$, $(754864, 853150, \mp 663039)$, and $(1894460, 320940, \mp 1071958)$, divided by $1\,322\,949$. Exact rational evaluation inside the Lean kernel proves `CollisionFree csConfig` and

  $$E_8(\mathrm{csConfig}) < -\frac{1982148919215}{100000000000} = U_8,$$

  with exact rational value $E_8(\mathrm{csConfig}) = -19.821489192150273054959747369904\ldots$ (gap $\approx 2.73 \times 10^{-13}$ below $U_8$).
- **`d2dConfig`** (denominator $141\,931$, bisdisphenoid competitor): exact rational evaluation proves `CollisionFree d2dConfig` and

  $$E_8(\mathrm{d2dConfig}) < -\frac{1976529785}{100000000} = -19.76529785,$$

  confirming the competing $D_{2d}$ local minimum lies roughly $0.0562$ above $U_8$.
- **Lean anchors:** `LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound` ([LJ8UpperAndSeparation.lean#L47-L56](LJ8UpperAndSeparation.lean#L47-L56)), `LJ8UpperAndSeparation.lj8_D2d_witness_upper_bound` ([LJ8UpperAndSeparation.lean#L60-L69](LJ8UpperAndSeparation.lean#L60-L69)).

**Step 5 (Distinction between rational witnesses and the exact Krawczyk stationary point $Y_{C_s}$).**
In Layer (B), the high-precision rational center $X_{\mathrm{rat}}$ (denominators of $1, 39, 40, 41$ digits) has exact energy $E_8(X_{\mathrm{rat}}) = -19.821489192154760636229140601244399040831505628953\ldots$, clearing $U_8$ by $4.760636229140602 \times 10^{-12}$, but retains a nonzero virial residual $3.976058 \times 10^{-39}$. Applying the Krawczyk interval Newton operator in $18$-dimensional gauge-fixed Cartesian coordinates certifies a unique exact stationary point $y$ inside the rational ball of radius `criticalPointRadius` $\approx 4.9604478 \times 10^{-41}$, whose energy is enclosed in the width-$9.31 \times 10^{-46}$ interval of the Executive Summary.

Applying the canonical vertex permutation $p = (3, 2, 4, 5, 6, 7, 1, 0)$ (mapping the raw weak mask $184551011$ to the canonical mask $223711232$, i.e., `csWeakEdges` in [LJ8RigidityUniqueness.lean#L1055-L1056](LJ8RigidityUniqueness.lean#L1055-L1056)) and subtracting the barycenter $\bar{y} = \frac{1}{8}\sum_k y_k$ defines the centred canonical reference configuration

$$Y_i = y_{p(i)} - \bar{y}, \qquad \sum_{i=0}^{7} Y_i = 0,$$

with canonical nine-edge weak graph

$$G_{C_s} = \bigl\{\{1,7\},\,\{2,5\},\,\{2,6\},\,\{3,4\},\,\{3,6\},\,\{4,5\},\,\{4,7\},\,\{5,7\},\,\{6,7\}\bigr\}, \qquad \lvert \mathrm{Aut}(G_{C_s}) \rvert = 2.$$

Because relabelling by a permutation matrix $\Pi$ leaves $E_8$, $Y^\top Y = y^\top \Pi^\top \Pi y = y^\top y$, and the rigid-motion space invariant, $Y$ inherits all local Krawczyk and rigidity properties of $y$.

---

### 4.3 Sublevel Separation, Axial Force Balance, and Short-Weak Elimination

**Step 6 (Energy-only sublevel lower bound $r_{\min} > 0.83647$).**
Let $X \in (\mathbb{R}^3)^8$ be collision-free with $E_8(X) \le U_8$, and assume the 7-particle global lower bound $E_7(Z) \ge L_7 = -165053841681 / 10^{10}$ for all collision-free $Z \in (\mathbb{R}^3)^7$. For any distinct $i \ne j$, decompose $E_8(X)$ by deleting vertex $i$ and isolating pair $(i, j)$ from the remaining $6$ star edges incident to $i$:

$$E_8(X) = E_7(X_{-i}) + v_{\mathrm{LJ}}(\sqrt{q_{ij}}) + \sum_{k \notin \{i, j\}} v_{\mathrm{LJ}}(\sqrt{q_{ik}}).$$

Using $E_7(X_{-i}) \ge L_7$ and $v_{\mathrm{LJ}}(\sqrt{q_{ik}}) \ge -1$ for each of the $6$ remaining star pairs gives

$$v_{\mathrm{LJ}}(\sqrt{q_{ij}}) \le U_8 - L_7 + 6 = -19.82148919215 + 16.5053841681 + 6 = 2.68389497595 < \frac{26839}{10000}.$$

On the other hand, exact rational arithmetic verifies $v_{\mathrm{LJ}}\bigl(83647 / 100000\bigr) > \frac{2684}{1000} > \frac{26839}{10000}$. Since $q \mapsto v_{\mathrm{LJ}}(\sqrt{q})$ is strictly decreasing on $(0, 1]$, we necessarily have

$$q_{ij} > \left(\frac{83647}{100000}\right)^2 > \left(\frac{8364}{10000}\right)^2 > \left(\frac{5}{6}\right)^2.$$

- **Lean anchors:** `LJ8UpperAndSeparation.lj8_sublevel_rmin_83647` ([LJ8UpperAndSeparation.lean#L241-L270](LJ8UpperAndSeparation.lean#L241-L270)), `LJ8UpperAndSeparation.lj8_sublevel_rmin_8364` ([LJ8UpperAndSeparation.lean#L272-L278](LJ8UpperAndSeparation.lean#L272-L278)), `LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6` ([LJ8UpperAndSeparation.lean#L280-L286](LJ8UpperAndSeparation.lean#L280-L286)).

**Step 7 (Single-particle translation derivative and axial force balance).**
Translating particle $i$ alone along $u \in \mathbb{R}^3$, $X_i(t) = X_i + t u$, leaves $E_{N-1}(X_{-i})$ constant and varies each incident squared distance as $q_{ij}(t) = q_{ij} + 2\langle X_i - X_j, u \rangle t + \lVert u \rVert^2 t^2$. Differentiating at $t = 0$ yields

$$\left.\frac{d}{dt}\right|_{t=0} E_N\bigl(\operatorname{translateParticle}(X, i, u, t)\bigr) = \sum_{j \ne i} \bigl(12\,q_{ij}^{-4} - 12\,q_{ij}^{-7}\bigr)\,\langle X_i - X_j, u \rangle.$$

Setting $u = X_i - X_j$ at a stationary configuration ($\nabla_{x_i} E_N(X) = 0$) separates the repulsive force of the close pair $(i, j)$ from the six background particles $k \notin \{i, j\}$:

$$12\bigl(q_{ij}^{-7} - q_{ij}^{-4}\bigr)\,q_{ij} = \sum_{k \notin \{i, j\}} \bigl(12\,q_{ik}^{-4} - 12\,q_{ik}^{-7}\bigr)\,\langle X_i - X_k, X_i - X_j \rangle.$$

- **Lean anchors:** `LJ8UpperAndSeparation.ljEnergy_hasDerivAt_translateParticle_zero` ([LJ8UpperAndSeparation.lean#L328-L338](LJ8UpperAndSeparation.lean#L328-L338)), `LJ8UpperAndSeparation.stationary_axial_force_balance` ([LJ8UpperAndSeparation.lean#L340-L354](LJ8UpperAndSeparation.lean#L340-L354)).

**Step 8 (Strengthening to $r_{\min} > 9013/10000$ and short-weak elimination).**
In Layer (B), combining the virial identity first raises the coarse bound to $r_{\min} > 42727/50000 = 0.85454$. Then projecting stationarity onto the axis of a hypothetical close pair with $r_{ij} \le 9013/10000$ partitions the six background particles by axial depth into $36$ force-profile cases ($15$ $(n_0, n_1)$ partitions plus $21 = \binom{7}{2}$ depth-subdivided $(1, 1)$ cases). Using the virial-shifted potential at shift $\sigma = 31/20$ and force multiplier $303/100$, exact rational interval arithmetic refutes all $273\,236$ upper-band boxes (minimum slack $742508207651/5140000000000 \approx 0.14446$) and all $27\,509$ lower-band boxes, establishing $r_{\min} > 9013/10000$. Together with the imported diameter bound $D_8 < 24827/10000$ (whose 1024-subinterval endpoint margin $\approx 1.311 \times 10^{-4}$ above $U_8$ is re-verified in [scripts/verify_all_non_cs.py](scripts/verify_all_non_cs.py)), all pairwise squared distances lie in the compact box $[(9013/10000)^2, (24827/10000)^2]$.

Now let $q \ge (9013/10000)^2$. Since

$$4 - 2\sqrt{3} \approx 0.535898 < \left(\frac{9013}{10000}\right)^6 \approx 0.536063 \le q^3,$$

the short branch $q^3 \le 4 - 2\sqrt{3}$ of Step 2 is strictly empty! Consequently:

1. Every weak pair ($v_{\mathrm{LJ}}(\sqrt{q}) \ge -1/4$) must lie on the long branch: $q^3 \ge 4 + 2\sqrt{3}$, hence $q > 1954305 / 10^6$.
2. Conversely, every pair with $(9013/10000)^2 \le q$ and $q^3 < 4 + 2\sqrt{3}$ — in particular every pair with $q \le \mathrm{weakLo} = 2200352685077939 / 2^{50} = 1.9543057706154511\ldots$ — is strictly strong ($v_{\mathrm{LJ}}(\sqrt{q}) < -1/4$).

The relaxation boxes use the outward-rounded dyadic endpoints $\mathrm{weakLo} = 2200352685077939 / 2^{50}$ and $\mathrm{strongHi} = 4400705370155879 / 2^{51}$, which straddle $q^\ast = (4 + 2\sqrt{3})^{1/3} = 1.9543057706154512\ldots$ with an intentional overlap $\mathrm{strongHi} - \mathrm{weakLo} = 2^{-51}$ so that the strong/weak box partition is strictly exhaustive.
- **Lean anchors:** `LJ8UpperAndSeparation.rmin_9013_eliminates_short_weak` ([LJ8UpperAndSeparation.lean#L107-L112](LJ8UpperAndSeparation.lean#L107-L112)), `LJ8UpperAndSeparation.rmin_9013_weak_sqDist_gt` ([LJ8UpperAndSeparation.lean#L122-L127](LJ8UpperAndSeparation.lean#L122-L127)), `LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_lt_weak_root` ([LJ8UpperAndSeparation.lean#L129-L132](LJ8UpperAndSeparation.lean#L129-L132)), `LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow` ([LJ8UpperAndSeparation.lean#L135-L139](LJ8UpperAndSeparation.lean#L135-L139)).

---

### 4.4 Combinatorial Reduction: Weak-Edge Counting, Vertex Deletion, and Incident Filters

**Step 9 (Weak-edge counting bound and the $w \le 10$ cap).**
Let $w = \lvert \mathrm{weakEdges}(X) \rvert$ be the number of weak pairs among the $28$ pairs of an 8-particle configuration $X$. Every strong pair contributes at least $-1$ and every weak pair contributes at least $-1/4$, so

$$E_8(X) \ge -(28 - w) - \frac{1}{4} w = -28 + \frac{3}{4} w.$$

If $w \ge 11$, then $E_8(X) \ge -28 + \frac{33}{4} = -\frac{79}{4} = -19.75 > U_8$ (margin $1429783843 / 20000000000 = 0.07148919215$). Therefore every configuration with $E_8(X) \le U_8$ has at most $10$ weak edges: $w \le 10$.
- **Lean anchors:** `LJ8RigidityUniqueness.lj8_energy_ge_weak_edge_count` ([LJ8RigidityUniqueness.lean#L25-L42](LJ8RigidityUniqueness.lean#L25-L42)), `LJ8RigidityUniqueness.lj8_at_most_ten_weak_edges` ([LJ8RigidityUniqueness.lean#L44-L50](LJ8RigidityUniqueness.lean#L44-L50)).

**Step 10 (Vertex-deletion lower bound).**
For any subset of retained vertices $S \subseteq \mathrm{Fin}\,N$, partitioning $\mathcal{P}_N$ into induced pairs $\mathcal{P}_{\mathrm{ind}}(S) = \{(i,j) \in \mathcal{P}_N : i \in S \land j \in S\}$ and remaining incident pairs $\mathcal{P}_{\mathrm{rem}}(S) = \mathcal{P}_N \setminus \mathcal{P}_{\mathrm{ind}}(S)$ gives the exact decomposition

$$E_N(X) = E_{\mathrm{ind}}(X, S) + \sum_{p \in \mathcal{P}_{\mathrm{rem}}(S)} v_{\mathrm{LJ}}(\sqrt{q_p(X)}).$$

If $L \le E_{\mathrm{ind}}(X, S)$ is any certified lower bound on the subcluster $X_S$, and $W$ is a set of pairs known to satisfy $v_{\mathrm{LJ}}(\sqrt{q_p}) \ge -1/4$ on $\mathcal{P}_{\mathrm{rem}}(S) \cap W$, then bounding non-$W$ pairs by $-1$ and $W$ pairs by $-1/4$ yields

$$E_N(X) \ge L - \lvert \mathcal{P}_{\mathrm{rem}}(S) \setminus W \rvert - \frac{1}{4}\lvert \mathcal{P}_{\mathrm{rem}}(S) \cap W \rvert = L - \lvert \mathcal{P}_{\mathrm{rem}}(S) \rvert + \frac{3}{4} m_{\mathrm{rem}}.$$

- **Lean anchors:** `LJ8SoundnessKernel.vertex_deletion_sound` ([LJ8SoundnessKernel.lean#L443-L447](LJ8SoundnessKernel.lean#L443-L447)), `LJ8SoundnessKernel.vertex_deletion_lower_bound` ([LJ8SoundnessKernel.lean#L471-L488](LJ8SoundnessKernel.lean#L471-L488)).

**Step 11 (Burnside census and incident-edge filter caps).**
The total number of labelled graphs on $8$ vertices with $w \le 10$ edges is $\sum_{m=0}^{10} \binom{28}{m} = 24\,821\,333$. Quotienting by $S_8$ via Burnside's lemma yields exactly $1\,501$ unlabelled isomorphism classes.

Applying Step 10 when deleting $k \in \{1, 2, 3\}$ vertices (so $\lvert S \rvert = 8 - k \in \{7, 6, 5\}$ and $\lvert \mathcal{P}_{\mathrm{rem}} \rvert = 28 - \binom{8-k}{2} \in \{7, 13, 18\}$) with $L \in \{L_7, L_6, L_5\}$ gives immediate contradictions with $E_8(X) \le U_8$ whenever the number of deleted weak edges $m_S$ exceeds the caps:

- $k = 1$: $m_S \ge 5 \implies E_8 \ge L_7 - 7 + \frac{15}{4} = -19.7553841681 > U_8$ (cap $m_S \le 4$; removes $367$ graphs: $303$ at $m_S=5$, $55$ at $m_S=6$, $9$ at $m_S=7$);
- $k = 2$: $m_S \ge 8 \implies E_8 \ge L_6 - 13 + 6 = -5066/257 \approx -19.712062 > U_8$ (cap $m_S \le 7$; removes $60$ graphs);
- $k = 3$: $m_S \ge 10 \implies E_8 \ge L_5 - 18 + \frac{15}{2} = -153155097/7812500 = -19.603852416 > U_8$ (cap $m_S \le 9$; removes $18$ graphs).

These three conditions form `LJ8RigidityUniqueness.passesIncidentFilters` ([LJ8RigidityUniqueness.lean#L1059-L1062](LJ8RigidityUniqueness.lean#L1059-L1062)). Removing the $367 + 60 + 18 = 445$ filtered graphs leaves exactly **$1\,056$ surviving unlabelled weak graphs**: $1\,055$ non-$C_s$ competitors plus the unique ground-state weak graph $G_{C_s}$.

---

### 4.5 Euclidean Distance-Geometry Inequalities and Certificate Soundness

To certify energy lower bounds over squared-distance vectors $q = (q_e)_{e \in \mathcal{P}_N}$ without solving non-convex 3D coordinate problems directly, the relaxation enforces exact Euclidean realizability cuts whose soundness is proved unconditionally in Lean.

**Step 12 (Edge inner products and traceless symmetric tensor Gram cuts).**
For each edge $e = (i, j) \in \mathrm{Edge}\,N$, let $d_e = X_i - X_j \in \mathbb{R}^3$ and $q_e = \lVert d_e \rVert^2$. Polarization expresses every pair inner product linearly in the squared distances:

$$\langle d_e, d_f \rangle = \frac{1}{2}\bigl(q_{e_1 f_2} + q_{e_2 f_1} - q_{e_1 f_1} - q_{e_2 f_2}\bigr).$$

Associate to each edge $e$ the $3 \times 3$ traceless symmetric tensor

$$T_e(X) = d_e d_e^\top - \frac{q_e}{3} I_3.$$

Contracting $T_e$ and $T_f$ yields $\operatorname{tr}(T_e T_f) = \langle d_e, d_f \rangle^2 - \frac{1}{3} q_e q_f$. Therefore, for any real weight vector $\alpha : \mathrm{Edge}\,N \to \mathbb{R}$,

$$\sum_{e, f} \alpha_e \alpha_f \Bigl(\langle d_e, d_f \rangle^2 - \frac{1}{3} q_e q_f\Bigr) = \sum_{a, b = 0}^{2} \left(\sum_e \alpha_e (T_e)_{ab}\right)^2 \ge 0.$$

Replacing every quadratic product $q_g q_h$ by the lifted variable $W_{gh}$ defines the linear operator `liftedTensorEntry W e f`, which coincides identically with $\langle d_e, d_f \rangle^2 - \frac{1}{3} q_e q_f$ on every realizable rank-1 lift $W_{gh} = q_g q_h$, proving nonnegativity of every lifted traceless-tensor cut.
- **Lean anchors:** `LJ8SoundnessKernel.edge_inner_eq_sqDist` ([LJ8SoundnessKernel.lean#L121-L126](LJ8SoundnessKernel.lean#L121-L126)), `LJ8SoundnessKernel.traceless_tensor_gram_sum_squares` ([LJ8SoundnessKernel.lean#L158-L163](LJ8SoundnessKernel.lean#L158-L163)), `LJ8SoundnessKernel.traceless_tensor_gram_psd` ([LJ8SoundnessKernel.lean#L165-L169](LJ8SoundnessKernel.lean#L165-L169)), `LJ8SoundnessKernel.lifted_tensor_entry_eq` ([LJ8SoundnessKernel.lean#L222-L226](LJ8SoundnessKernel.lean#L222-L226)), `LJ8SoundnessKernel.traceless_tensor_lifted_cut_nonneg` ([LJ8SoundnessKernel.lean#L228-L231](LJ8SoundnessKernel.lean#L228-L231)).

**Step 13 (Centered Gram matrix and the rank-3 distance-moment inequality).**
Define the centred coordinates $\tilde{X}_{ia} = X_{ia} - \frac{1}{N}\sum_{j} X_{ja}$ and centred Gram matrix $G_{ij} = \langle \tilde{X}_i, \tilde{X}_j \rangle$. Then:

1. **Positive semidefiniteness:** $\sum_{i,j} u_i u_j G_{ij} = \sum_{a=0}^2 \bigl(\sum_i u_i \tilde{X}_{ia}\bigr)^2 \ge 0$ for all $u \in \mathbb{R}^N$.
2. **Distance expansion:** $q_{ij} = G_{ii} + G_{jj} - 2G_{ij}$.
3. **Rank-3 trace-Frobenius bound:** Letting $C_{ab} = \sum_i \tilde{X}_{ia} \tilde{X}_{ib}$ be the $3 \times 3$ covariance matrix, $\operatorname{tr}(G) = \operatorname{tr}(C)$ and $\lVert G \rVert_F^2 = \lVert C \rVert_F^2 \ge \sum_{a=0}^2 C_{aa}^2$. By 3-term Cauchy-Schwarz,

   $$\left(\sum_{i} G_{ii}\right)^2 = \left(\sum_{a=0}^{2} C_{aa}\right)^2 \le 3 \sum_{a=0}^{2} C_{aa}^2 \le 3 \sum_{i,j} G_{ij}^2.$$

4. **Exact distance moment identities:** Since $\sum_j G_{ij} = 0$, summing $q_{ij}$ and $q_{ij}^2 = (G_{ii} + G_{jj} - 2G_{ij})^2$ over all unordered pairs yields, for $N > 0$:

   $$S_1 := \sum_{(i,j) \in \mathcal{P}_N} q_{ij} = N \sum_{i} G_{ii},$$

   $$S_2 := \sum_{(i,j) \in \mathcal{P}_N} q_{ij}^2 = 2\sum_{i,j} G_{ij}^2 + N\sum_{i} G_{ii}^2 + \left(\sum_{i} G_{ii}\right)^2.$$

5. **Rank-3 distance-moment inequality:** Combining $3\sum_{i,j} G_{ij}^2 \ge (\sum_i G_{ii})^2$ with Cauchy-Schwarz $N \sum_i G_{ii}^2 \ge (\sum_i G_{ii})^2$ gives

   $$3 S_2 = 6\sum_{i,j} G_{ij}^2 + 3N\sum_i G_{ii}^2 + 3\left(\sum_i G_{ii}\right)^2 \ge (2 + 3 + 3)\left(\sum_i G_{ii}\right)^2 = 8 \left(\frac{S_1}{N}\right)^2,$$

   that is,

   $$8\,S_1^2 \le 3 N^2\,S_2.$$

   Specializing to $N = 8$ gives $S_1^2 \le 24\,S_2$, and specializing to $N = 7$ gives $8\,S_1^2 \le 147\,S_2$.
- **Lean anchors:** `LJ8SoundnessKernel.centered_gram_psd` ([LJ8SoundnessKernel.lean#L238-L242](LJ8SoundnessKernel.lean#L238-L242)), `LJ8SoundnessKernel.centered_gram_sqDist` ([LJ8SoundnessKernel.lean#L244-L251](LJ8SoundnessKernel.lean#L244-L251)), `LJ8SoundnessKernel.centered_gram_trace_sq_le` ([LJ8SoundnessKernel.lean#L328-L340](LJ8SoundnessKernel.lean#L328-L340)), `LJ8SoundnessKernel.sum_sqDist` ([LJ8SoundnessKernel.lean#L342-L351](LJ8SoundnessKernel.lean#L342-L351)), `LJ8SoundnessKernel.sum_sqDist_sq` ([LJ8SoundnessKernel.lean#L353-L382](LJ8SoundnessKernel.lean#L353-L382)), `LJ8SoundnessKernel.rank3_distance_moment_ineq` ([LJ8SoundnessKernel.lean#L384-L395](LJ8SoundnessKernel.lean#L384-L395)), `LJ8SoundnessKernel.rank3_distance_moment_ineq_eight` ([LJ8SoundnessKernel.lean#L397-L402](LJ8SoundnessKernel.lean#L397-L402)), `LJ8SoundnessKernel.rank3_distance_moment_ineq_seven` ([LJ8SoundnessKernel.lean#L404-L408](LJ8SoundnessKernel.lean#L404-L408)).

**Step 14 (LP duality, Farkas infeasibility, and concrete rational cut soundness).**
For any linear inequality system $\sum_i M_{ki} z_i \le b_k$ on a box $\ell_i \le z_i \le u_i$ and any nonnegative dual multiplier vector $\mu_k \ge 0$, setting reduced costs $\xi_i = c_i + \sum_k \mu_k M_{ki}$ satisfies $\min(\xi_i \ell_i, \xi_i u_i) \le \xi_i z_i$ pointwise, whence

$$-\sum_k \mu_k b_k + \sum_i \min(\xi_i \ell_i, \xi_i u_i) \le \sum_i c_i z_i.$$

Wrapping this abstract inequality in exact rational data structures certifies:
- `TracelessCut.sound` (lifted traceless-tensor PSD cuts),
- `GramCut.sound` (centred-Gram PSD cuts),
- `RLTCut.sound` (Sherali-Adams product-of-slacks cuts $\mathrm{slack}_1 \cdot \mathrm{slack}_2 \ge 0$ on box endpoints),
- `DualLowerCertificate.sound` (exact rational dual lower bound `(cert.bound : ℝ) ≤ ∑ c_i z_i`), and
- `FarkasCertificate.sound` (specializing $c \equiv 0$ with `cert.dual.bound > 0` derives `False`, proving infeasibility).
- **Lean anchors:** `LJ8SoundnessKernel.lp_dual_certificate_sound` ([LJ8SoundnessKernel.lean#L411-L432](LJ8SoundnessKernel.lean#L411-L432)), `LJ8SparseGraphExclusion.TracelessCut.sound` ([LJ8SparseGraphExclusion.lean#L31-L34](LJ8SparseGraphExclusion.lean#L31-L34)), `LJ8SparseGraphExclusion.GramCut.sound` ([LJ8SparseGraphExclusion.lean#L36-L38](LJ8SparseGraphExclusion.lean#L36-L38)), `LJ8SparseGraphExclusion.RLTCut.sound` ([LJ8SparseGraphExclusion.lean#L43-L51](LJ8SparseGraphExclusion.lean#L43-L51)), `LJ8SparseGraphExclusion.DualLowerCertificate.sound` ([LJ8SparseGraphExclusion.lean#L68-L80](LJ8SparseGraphExclusion.lean#L68-L80)), `LJ8SparseGraphExclusion.FarkasCertificate.sound` ([LJ8SparseGraphExclusion.lean#L88-L96](LJ8SparseGraphExclusion.lean#L88-L96)).

---

### 4.6 Analytic & Certified Exclusion of Degenerate Sparse Graphs and Non-$C_s$ Survivors

Three sparse-graph regimes are excluded directly inside the Lean kernel, illustrating the exact mechanism scaled across all $1\,055$ non-$C_s$ graphs in Layer (B).

**Step 15 (Zero-long-pair stationary exclusion via virial shift and rank-3 moment).**
Suppose $X \in (\mathbb{R}^3)^8$ is dilation-stationary and every pair satisfies $0 < q_{ij} \le (73/50)^2 = 5329/2500$. Using the virial shift $s = 2$ (Step 3), $E_8(X) = \sum_{p} (3q_p^{-6} - 4q_p^{-3})$. Construct the exact rational quadratic lower support $A q^2 + B q + C$ (`zeroLongCurvature`, `zeroLongSlope`, `zeroLongOffset`) tangent to $3q^{-6} - 4q^{-3}$ at $q = 49/50$ and intersecting it at $q = 5329/2500$; its numerator factors identically as

$$3 - 4q^3 - (A q^2 + B q + C) q^6 = \left(q - \frac{49}{50}\right)^2 \left(\frac{5329}{2500} - q\right) R(q),$$

where $R(q)$ is a degree-$5$ polynomial with strictly positive rational coefficients, so $A q^2 + B q + C \le 3q^{-6} - 4q^{-3}$ on $(0, 5329/2500]$. Summing over all $28$ pairs and substituting the $N=8$ rank-3 moment inequality $S_2 \ge S_1^2 / 24$ (Step 13, with $A > 0$) gives

$$E_8(X) \ge A S_2 + B S_1 + 28 C \ge \frac{A}{24}\left(S_1 + \frac{12 B}{A}\right)^2 + \left(28 C - \frac{6 B^2}{A}\right) > -\frac{87}{5} = -17.4 > U_8.$$

- **Lean anchors:** `LJ8SoundnessKernel.lj8_zero_long_pair_lower` ([LJ8SoundnessKernel.lean#L503-L518](LJ8SoundnessKernel.lean#L503-L518)), `LJ8SoundnessKernel.lj8_zero_long_stationary_energy_gt` ([LJ8SoundnessKernel.lean#L520-L558](LJ8SoundnessKernel.lean#L520-L558)), `LJ8SoundnessKernel.lj8_zero_long_stationary_excluded` ([LJ8SoundnessKernel.lean#L560-L566](LJ8SoundnessKernel.lean#L560-L566)).

**Step 16 (Zero-weak-edge exclusion without stationarity).**
Suppose every pair lies in the strong box $[\mathrm{strongLo}, \mathrm{strongHi}] \subset (0, 195431/100000]$. Applying the same polynomial factorization directly to the unshifted potential $v_{\mathrm{LJ}}(\sqrt{q})$ with tangency at $q = 22/25$ and contact at $q = 195431/100000$,

$$1 - 2q^3 - (a_0 q^2 + b_0 q + c_0) q^6 = \left(q - \frac{22}{25}\right)^2 \left(\frac{195431}{100000} - q\right) F_0(q) \ge 0,$$

and substituting $S_2 \ge S_1^2 / 24$ yields

$$E_8(X) \ge 28 c_0 - \frac{6 b_0^2}{a_0} > -\frac{89}{5} = -17.8 > U_8.$$

- **Lean anchors:** `LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_energy_gt` ([LJ8SparseGraphExclusion.lean#L132-L159](LJ8SparseGraphExclusion.lean#L132-L159)), `LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_excluded` ([LJ8SparseGraphExclusion.lean#L161-L166](LJ8SparseGraphExclusion.lean#L161-L166)).

**Step 17 (One-weak-edge exclusion by $S_2 \times S_6$ orbit-reduced dual certificates).**
Suppose exactly one pair $(i_0, j_0)$ lies in the weak box $[\mathrm{weakLo}, D_8^2]$ and all other $27$ pairs lie in $[\mathrm{strongLo}, \mathrm{strongHi}]$. Relabelling sends $(i_0, j_0)$ to $(0, 1)$. Averaging over the color-preserving symmetry subgroup $H = S_2 \times S_6 \le S_8$ (preserving $\{0, 1\}$ and $\{2, \dots, 7\}$) collapses the variables into exactly $20$ orbit coordinates (3 pair distances, 12 pair-distance products, 3 pair energies, the constant $1$, and the zero diagonal). Splitting the single weak squared distance $q_{01}$ into two rational slabs:

- **Slab 0:** $q_{01} \in [19543/10000,\; 3]$, certified by an 18-row rational dual certificate (2 RLT cuts, 5 rational quadratic/linear pair envelopes, 9 sum-of-squares distance forms, and 2 lifted traceless-tensor cuts);
- **Slab 1:** $q_{01} \in [3,\; 1541/250]$ (note $D_8^2 = (24827/10000)^2 = 6.16379929 \le 1541/250 = 6.164$), certified by a second 18-row rational dual certificate (2 RLT cuts, 3 pair envelopes, 9 sum-of-squares forms, and 4 lifted traceless-tensor cuts),

both slabs evaluate via `DualLowerCertificate.sound` strictly above $U_8$, proving $U_8 < E_8(X)$ unconditionally.
- **Lean anchor:** `LJ8SparseGraphExclusion.lj8_one_weak_a_minus_excluded` ([LJ8SparseGraphExclusion.lean#L1538-L1590](LJ8SparseGraphExclusion.lean#L1538-L1590)).

**Step 18 (Ten-stage exact exclusion of all $1\,055$ non-$C_s$ survivors in Layer B).**
Across the $1\,055$ non-$C_s$ graphs surviving Step 11, Layer (B) executes ten progressive exact-rational stages (Stages 2–11). Stages 2–4 apply LP relaxations over pair-product variables and pattern-specific subcluster deletions; Stage 5 transitions to semidefinite relaxations with spectral lifting of $W_{ef} = s_e s_f$ and Sherali-Adams order-RLT cuts on canonical ordering regions; Stages 6–11 apply pure binary-partition SDP relaxations:

| Stage | Excluded Graphs | Dominant Methods | Tightest Certified Lower Bound | Dual / Farkas Certs | Order-RLT Certs |
|---:|---:|---|---:|---:|---:|
| 2 | 483 | root LP (76), deletion (405), cover (2) | $-9910728003 / 500000000$ | 100 / 1 | 0 |
| 3 | 165 | LP roots (18), deep (6), quick (24), deletion (117) | $-4955112651 / 250000000$ | 219 / 0 | 0 |
| 4 | 11 | LP roots (9), polish (2) | $-19821370289 / 10^9$ | 11 / 0 | 0 |
| 5 | 182 | SDP roots (68), binary (102), rank (9), deletion (3) | $-19821326439 / 10^9$ | 625 / 12 | 515 |
| 6 | 133 | SDP binary partition | $-9910719137 / 500000000$ | 5\,286 / 16 | 4\,440 |
| 7 | 47 | SDP binary partition | $-9910696871 / 500000000$ | 5\,893 / 14 | 5\,179 |
| 8 | 13 | SDP binary partition | $-9910702021 / 500000000$ | 2\,912 / 37 | 2\,949 |
| 9 | 6 | SDP binary partition | $-1982141183 / 10^8$ | 1\,948 / 36 | 1\,307 |
| 10 | 12 | SDP binary partition (incl. $D_{2d}$ mask $126126144$) | $-19821475441 / 10^9$ | 5\,784 / 69 | 3\,009 |
| 11 | 3 | SDP binary partition (masks $206934016, 57868288, 189923328$) | $-9910673787 / 500000000$ | 2\,192 / 7 | 2\,125 |
| **Total** | **1\,055** | **Zero failures, zero missing graphs** | **$-19.821475441$ (margin $+1.375115 \times 10^{-5}$)** | | |

---

### 4.7 Orthogonal Procrustes Alignment and Frobenius Displacement Geometry

Once a global minimizer $X$ is forced onto the canonical weak graph $G_{C_s}$ and localized to a leaf close to $Y$ in either squared distances or centred Gram matrix, we must convert invariant distance/Gram proximity into an explicit Euclidean coordinate displacement $D = Z - Y$ inside the rigid slice.

**Step 19 (Double-centering contraction from squared distances to Gram matrices).**
Let $J_N = I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^\top$ (`centering N`) be the symmetric idempotent centering projector ($J_N^\top = J_N$, $J_N^2 = J_N$). For any symmetric idempotent projector $P$ and square matrix $A$, decomposing $A = PA + (I - P)A$ gives $\lVert PA \rVert_F^2 + \lVert (I-P)A \rVert_F^2 = \lVert A \rVert_F^2$, hence the two-sided Frobenius contraction

$$\lVert P A P \rVert_F^2 \le \lVert A \rVert_F^2.$$

For any centred configuration $X$ ($\sum_i X_{ia} = 0$), $J_N X = X$ and $D(X)_{ij} = \lVert X_i \rVert^2 + \lVert X_j \rVert^2 - 2(XX^\top)_{ij}$. Because $J_N$ annihilates rank-1 row/column sums $\lVert X_i \rVert^2 + \lVert X_j \rVert^2$, double centering recovers the Gram matrix $G(X) = X X^\top$ exactly:

$$G(X) = -\frac{1}{2} J_N D(X) J_N.$$

Applying the projector contraction to $D(X) - D(Y)$ and noting $\lVert D(X) - D(Y) \rVert_F^2 = 2\,\operatorname{distanceError}(X, Y)$ yields

$$\lVert G(X) - G(Y) \rVert_F^2 \le \frac{1}{4}\lVert D(X) - D(Y) \rVert_F^2 = \frac{1}{2}\operatorname{distanceError}(X, Y).$$

Identical algebra for a reference squared-distance vector $\mathrm{ref} : \mathrm{Edge}\,N \to \mathbb{R}$ with matrix $D_{\mathrm{ref}}$ and $G_{\mathrm{ref}} = -\frac{1}{2} J_N D_{\mathrm{ref}} J_N$ yields $\lVert G(Y) - G_{\mathrm{ref}} \rVert_F^2 \le \frac{1}{2}\operatorname{referenceError}(Y, \mathrm{ref})$, together with the double-centering formula for `gramReferenceError` and the triangle inequalities in $\ell^2(\mathrm{Edge}\,N)$ and Frobenius norm.
- **Lean anchors:** `LJ8RigidityUniqueness.projector_frobenius_contraction` ([LJ8RigidityUniqueness.lean#L83-L90](LJ8RigidityUniqueness.lean#L83-L90)), `LJ8RigidityUniqueness.gram_from_squared_distances` ([LJ8RigidityUniqueness.lean#L152-L156](LJ8RigidityUniqueness.lean#L152-L156)), `LJ8RigidityUniqueness.gram_frob_le_half_dist_sq` ([LJ8RigidityUniqueness.lean#L189-L202](LJ8RigidityUniqueness.lean#L189-L202)), `LJ8RigidityUniqueness.gram_ref_frob_le` ([LJ8RigidityUniqueness.lean#L827-L851](LJ8RigidityUniqueness.lean#L827-L851)), `LJ8RigidityUniqueness.gramReferenceError_eq_double_centering` ([LJ8RigidityUniqueness.lean#L979-L986](LJ8RigidityUniqueness.lean#L979-L986)), `LJ8RigidityUniqueness.distance_error_triangle` ([LJ8RigidityUniqueness.lean#L878-L890](LJ8RigidityUniqueness.lean#L878-L890)), `LJ8RigidityUniqueness.frobNorm_triangle` ([LJ8RigidityUniqueness.lean#L320-L323](LJ8RigidityUniqueness.lean#L320-L323)).

**Step 20 (Symmetrized midpoint identity and Frobenius coercivity).**
Set the midpoint $M = \frac{1}{2}(X + Y)$ and displacement $D = X - Y$. Then

$$G(X) - G(Y) = X X^\top - Y Y^\top = M D^\top + D M^\top.$$

Whenever $M^\top D$ is symmetric (which holds automatically when $X^\top Y$ is symmetric), expanding $\lVert M D^\top + D M^\top \rVert_F^2 = \operatorname{tr}\bigl((MD^\top + DM^\top)^2\bigr)$ gives the exact identity

$$\lVert M D^\top + D M^\top \rVert_F^2 = 2\operatorname{tr}\bigl((M^\top M)(D^\top D)\bigr) + 2\operatorname{tr}\bigl((M^\top D)^2\bigr).$$

Since $M^\top D$ is symmetric, $\operatorname{tr}((M^\top D)^2) = \lVert M^\top D \rVert_F^2 \ge 0$. If additionally $M^\top M \succeq \mu I_3$ (written `gramLower μ (Mᵀ * M)`), summing $\langle D_i, M^\top M D_i \rangle \ge \mu \lVert D_i \rVert^2$ over all rows $i$ yields

$$2\mu\,\lVert D \rVert_F^2 \le \lVert M D^\top + D M^\top \rVert_F^2.$$

- **Lean anchors:** `LJ8RigidityUniqueness.gram_diff_eq_sym_product` ([LJ8RigidityUniqueness.lean#L206-L213](LJ8RigidityUniqueness.lean#L206-L213)), `LJ8RigidityUniqueness.sym_product_frobenius_lower` ([LJ8RigidityUniqueness.lean#L271-L289](LJ8RigidityUniqueness.lean#L271-L289)).

**Step 21 (Polar decomposition and spectral chain for orthogonal Procrustes alignment).**
Suppose $Y^\top Y \succeq \lambda_0 I_3$, $\lVert G(X) - G(Y) \rVert_F \le \varepsilon$, and $\varepsilon < \lambda_0$. For any $v \in \mathbb{R}^3$, let $u = Yv$; by Cauchy-Schwarz on $v$ and $Y^\top u$, $\lVert Y^\top u \rVert^2 \ge \lambda_0 \lVert u \rVert^2$, while $\lvert u^\top (G(X) - G(Y)) u \rvert \le \varepsilon \lVert u \rVert^2$, so

$$\lVert (X^\top Y) v \rVert^2 = u^\top G(X) u \ge (\lambda_0 - \varepsilon)\lVert Yv \rVert^2 \ge \lambda_0(\lambda_0 - \varepsilon)\lVert v \rVert^2.$$

Hence $C = X^\top Y$ is invertible. Taking the matrix square root $S = (C^\top C)^{1/2} \succ 0$ via continuous functional calculus (`CFC.sqrt`) and setting $Q = C S^{-1}$ yields an orthogonal matrix $Q \in \mathrm{O}(3)$ ($QQ^\top = I_3$) such that

$$(XQ)^\top Y = Q^\top C = S \succeq 0.$$

Replacing $X$ by the Procrustes-aligned copy $Z = XQ$ preserves $G(Z) = G(X)$ and centering, and makes $Z^\top Y$ symmetric positive semidefinite. The spectral lower bounds then cascade cleanly:

1. **Configuration covariance bound:** $Z^\top Z \succeq (\lambda_0 - \varepsilon)I_3$;
2. **Squared cross-Gram bound:** $(Z^\top Y)^2 = Y^\top G(Z) Y \succeq \lambda_0(\lambda_0 - \varepsilon)I_3$;
3. **Cross-Gram spectral bound:** diagonalizing the symmetric PSD matrix $Z^\top Y$ forces every eigenvalue $\ge \sqrt{\lambda_0(\lambda_0 - \varepsilon)} \ge \lambda_0 - \varepsilon$, so $Z^\top Y \succeq \sqrt{\lambda_0(\lambda_0 - \varepsilon)}\,I_3$;
4. **Midpoint covariance bound:** $M^\top M = \frac{1}{4}\bigl(Z^\top Z + Y^\top Y + 2 Z^\top Y\bigr) \succeq (\lambda_0 - \varepsilon)I_3$;
5. **Frobenius displacement bound:** combining with Step 20 gives

   $$2(\lambda_0 - \varepsilon)\,\lVert Z - Y \rVert_F^2 \le \lVert G(Z) - G(Y) \rVert_F^2 \le \varepsilon^2.$$

   Therefore, whenever $R \ge 0$ satisfies $\varepsilon^2 \le 2 R^2 (\lambda_0 - \varepsilon)$, we obtain $\lVert Z - Y \rVert_F \le R$.

Moreover, symmetry of $Z^\top Y$ implies $\sum_i (Z_{ia} - Y_{ia}) Y_{ib} = \sum_i (Z_{ib} - Y_{ib}) Y_{ia}$ for all $a, b \in \{0, 1, 2\}$, which is componentwise equivalent to zero net angular momentum $\sum_i (Z_i - Y_i) \times Y_i = 0$. Together with $\sum_i (Z_i - Y_i) = 0$, the displacement $D = Z - Y$ lies strictly in the **rigid slice** `rigidSlice Y D` orthogonal to all six infinitesimal translations and rotations.
- **Lean anchors:** `LJ8RigidityUniqueness.exists_orthogonal_procrustes` ([LJ8RigidityUniqueness.lean#L908-L932](LJ8RigidityUniqueness.lean#L908-L932)), `LJ8RigidityUniqueness.procrustes_configuration_gram_lower` ([LJ8RigidityUniqueness.lean#L401-L423](LJ8RigidityUniqueness.lean#L401-L423)), `LJ8RigidityUniqueness.procrustes_cross_gram_square_lower` ([LJ8RigidityUniqueness.lean#L425-L443](LJ8RigidityUniqueness.lean#L425-L443)), `LJ8RigidityUniqueness.procrustes_cross_gram_lower` ([LJ8RigidityUniqueness.lean#L458-L508](LJ8RigidityUniqueness.lean#L458-L508)), `LJ8RigidityUniqueness.procrustes_midpoint_gram_lower` ([LJ8RigidityUniqueness.lean#L510-L522](LJ8RigidityUniqueness.lean#L510-L522)), `LJ8RigidityUniqueness.procrustes_displacement_bound` ([LJ8RigidityUniqueness.lean#L526-L547](LJ8RigidityUniqueness.lean#L526-L547)), `LJ8RigidityUniqueness.procrustes_orthogonal_to_rigid_motions` ([LJ8RigidityUniqueness.lean#L552-L569](LJ8RigidityUniqueness.lean#L552-L569)).

---

### 4.8 Sliced-Hessian Local Rigidity and Certified Constant Checks

**Step 22 (Second-order Taylor integral remainder and $K$-slice coercivity).**
For any $C^2$ scalar function $f : [0, 1] \to \mathbb{R}$, integration by parts on $(1 - t) f''(t)$ gives the exact remainder identity

$$\int_0^1 (1 - t)\,f''(t)\,dt = f(1) - f(0) - f'(0).$$

At a stationary point ($f'(0) = 0$), partition $[0, 1]$ into $K > 0$ uniform slices $[t_k, t_{k+1}] = [k/K, (k+1)/K]$ ($k = 0, \dots, K-1$). If $f''(t) \ge c_k$ on $[t_k, t_{k+1}]$, then since $1 - t \ge 0$ on $[0, 1]$,

$$f(1) - f(0) = \sum_{k=0}^{K-1} \int_{t_k}^{t_{k+1}} (1 - t)\,f''(t)\,dt \ge \sum_{k=0}^{K-1} w_k\,c_k, \qquad w_k := \int_{k/K}^{(k+1)/K} (1 - t)\,dt = \frac{2K - 2k - 1}{2K^2}.$$

At $K = 32$, the exact slice weights satisfy $\sum_{k=0}^{31} w_k = \frac{1}{2}$.
- **Lean anchors:** `LJ8RigidityUniqueness.taylor_second_order_integral_remainder` ([LJ8RigidityUniqueness.lean#L589-L607](LJ8RigidityUniqueness.lean#L589-L607)), `LJ8RigidityUniqueness.taylor_second_order_integral_coercivity` ([LJ8RigidityUniqueness.lean#L609-L650](LJ8RigidityUniqueness.lean#L609-L650)), `LJ8RigidityUniqueness.certificate_thirty_two_slice_weights` ([LJ8RigidityUniqueness.lean#L781-L783](LJ8RigidityUniqueness.lean#L781-L783)).

**Step 23 (Gershgorin positivity and the sliced-Hessian strict-minimum theorem).**
For any symmetric matrix $A = A^\top$ that is strictly diagonally dominant ($\sum_{j \ne i} \lvert A_{ij} \rvert < A_{ii}$ for every $i$), the elementary inequality $\lvert v_i v_j \rvert \le \frac{1}{2}(v_i^2 + v_j^2)$ implies

$$v^\top A v \ge \sum_i \left(A_{ii} - \sum_{j \ne i} \lvert A_{ij} \rvert\right) v_i^2 > 0 \qquad \forall v \ne 0,$$

so $A$ is positive definite.

A `SlicedHessianCertificate E Y R K κ` ([LJ8RigidityUniqueness.lean#L723-L737](LJ8RigidityUniqueness.lean#L723-L737)) packages:
- $K$ slice lower-bound matrices $H_0, \dots, H_{K-1}$ in $\mathbb{R}^{(3N)\times(3N)}$, with integrated Hessian $\bar{H} = \sum_{k=0}^{K-1} w_k H_k$,
- a basis matrix $P$ whose column space spans $\operatorname{flatten}(\operatorname{rigidSlice}(Y))$ (for $N = 8$, $\dim = 18$),
- symmetry and strict diagonal dominance of the projected integrated Hessian $P^\top \bar{H} P$, and
- directional $C^2$ path bounds along $f(t) = E(Y + tD)$ for every $D \in \operatorname{rigidSlice}(Y)$ with $\lVert D \rVert_F \le R$, satisfying $f'(0) = 0$ and $f''(t) \ge \operatorname{flatten}(D)^\top H_k \operatorname{flatten}(D)$ on slice $k$.

Combining Gershgorin positivity of $P^\top \bar{H} P$ with Step 22 yields, for every nonzero $D \in \operatorname{rigidSlice}(Y)$ with $\lVert D \rVert_F \le R$:

$$E(Y + D) - E(Y) \ge \sum_{k=0}^{K-1} w_k\,\operatorname{flatten}(D)^\top H_k\,\operatorname{flatten}(D) = v^\top (P^\top \bar{H} P)\,v > 0,$$

where $Pv = \operatorname{flatten}(D)$ ($v \ne 0$). Thus $E(Y) < E(Y + D)$ strictly throughout the rigidity ball.
- **Lean anchors:** `LJ8RigidityUniqueness.gershgorin_posDef` ([LJ8RigidityUniqueness.lean#L656-L703](LJ8RigidityUniqueness.lean#L656-L703)), `LJ8RigidityUniqueness.sliced_hessian_strict_minimum` ([LJ8RigidityUniqueness.lean#L739-L758](LJ8RigidityUniqueness.lean#L739-L758)).

**Step 24 (Exact verification of certificate constants and the two gluing branches).**
The Lean kernel symbolically verifies all three rational inequalities linking the 160-bit certificate parameters of Section 2.2:

1. **Procrustes radius inequality:** $0 < \varepsilon_{\max} < \lambda_0$, $0 < R_{\max}$, and $\varepsilon_{\max}^2 \le 2 R_{\max}^2 (\lambda_0 - \varepsilon_{\max})$.
2. **Distance-branch margin:** $\sqrt{D_{\max}} + \sqrt{\mathrm{referenceErrorSq}} \le \varepsilon_{\max} \sqrt{2}$.
   Whenever a centred configuration $T$ satisfies $\operatorname{referenceError}(T, \mathrm{ref}) \le D_{\max}$ and $\operatorname{referenceError}(Y, \mathrm{ref}) \le \mathrm{referenceErrorSq}$, Step 19 gives $\lVert G(T) - G(Y) \rVert_F \le \frac{1}{\sqrt{2}}\sqrt{\operatorname{distanceError}(T, Y)} \le \frac{1}{\sqrt{2}}(\sqrt{D_{\max}} + \sqrt{\mathrm{referenceErrorSq}}) \le \varepsilon_{\max}$.
3. **Centred-Gram-branch margin:** $\sqrt{\mathrm{gramMax}} + \sqrt{\mathrm{referenceErrorSq}/2} \le \varepsilon_{\max}$.
   Whenever $\lVert G(T) - G_{\mathrm{ref}} \rVert_F^2 \le \mathrm{gramMax}$, the Frobenius triangle inequality and Step 19 directly give $\lVert G(T) - G(Y) \rVert_F \le \sqrt{\mathrm{gramMax}} + \sqrt{\mathrm{referenceErrorSq}/2} \le \varepsilon_{\max}$.

- **Lean anchors:** `LJ8RigidityUniqueness.certificate_procrustes_constants` ([LJ8RigidityUniqueness.lean#L776-L779](LJ8RigidityUniqueness.lean#L776-L779)), `LJ8RigidityUniqueness.certificate_reference_error_margin` ([LJ8RigidityUniqueness.lean#L785-L804](LJ8RigidityUniqueness.lean#L785-L804)), `LJ8RigidityUniqueness.certificate_gram_error_margin` ([LJ8RigidityUniqueness.lean#L806-L814](LJ8RigidityUniqueness.lean#L806-L814)), `LJ8RigidityUniqueness.frobNorm_of_gram_bounds` ([LJ8RigidityUniqueness.lean#L853-L868](LJ8RigidityUniqueness.lean#L853-L868)).

In Layer (B), the $C_s$ localization tree evolves from v1 ($186$ open leaves) through v4 ($611$ open leaves) to v5 ([manifest/master_cs_localization_receipt.json](manifest/master_cs_localization_receipt.json)): $5\,927$ nodes, $2\,964$ terminal leaves, $0$ open leaves, partitioned into **$2\,685$ excluded leaves** ($1\,529$ energy, $1\,043$ distance, $56$ Gram, $27$ distance-Farkas, $25$ distance-nonnegativity, $4$ distance-box, $1$ stationarity) and **$279$ uniqueness-glued leaves** ($1$ Krawczyk leaf, $276$ distance-branch rigidity-ball leaves, and $2$ centred-Gram rigidity-ball leaves at nodes $3557$ and $5925$).

---

### 4.9 Global Uniqueness Assembly

**Step 25 (Closing the logical chain in `lj8_global_uniqueness_assembly`).**
Let $X$ be any collision-free global minimizer (`hmin`) and let $Y$ be the centred canonical reference configuration satisfying hypotheses `(ii)–(ix)` of Section 2.3. The kernel-verified assembly proof executes six deterministic deductions:

1. **Sublevel bound:** Applying global minimality of $X$ at the collision-free configuration $Y$ gives $E_8(X) \le E_8(Y) \le U_8$.
2. **Graph reduction to $G_{C_s}$:** `hsep` gives `separated X`; `lj8_at_most_ten_weak_edges` gives $\lvert \mathrm{weakEdges}(X) \rvert \le 10$; `hincident` gives `passesIncidentFilters X`. By `hexclude`, if no relabelling $\sigma \in S_8$ gave $\mathrm{weakEdges}(\operatorname{relabel} \sigma X) = \mathrm{csWeakEdges}$, we would have $U_8 < E_8(X)$, a contradiction. Thus there exists $\sigma \in S_8$ with $\mathrm{weakEdges}(\operatorname{relabel} \sigma X) = \mathrm{csWeakEdges}$.
3. **Leaf localization:** Since relabelling preserves global minimality, separation, and energy, applying `hleaves` to $\operatorname{relabel} \sigma X$ and ruling out $U_8 < E_8(X)$ yields $\tau \in S_8$ such that $\operatorname{relabel}(\tau \circ \sigma, X)$ satisfies either $\operatorname{referenceError} \le D_{\max}$ or $\operatorname{gramReferenceError} \le \mathrm{gramMax}$.
4. **Procrustes alignment into the rigid ball:** Centering $W = \operatorname{relabel}(\tau \circ \sigma, X)$ by $b = \mathrm{centerShift}(W)$ to obtain $T$ and applying Steps 19–24 produces $Q \in \mathrm{O}(3)$ and $Z = T Q$ such that $E_8(Z) = E_8(X)$, $Z - Y \in \operatorname{rigidSlice}(Y)$, and $\lVert Z - Y \rVert_F \le R_{\max} = 403/10000$.
5. **Rigidity contradiction:** If $Z \ne Y$, then `sliced_hessian_strict_minimum` yields $E_8(Y) < E_8(Y + (Z - Y)) = E_8(Z) = E_8(X)$, contradicting $E_8(X) \le E_8(Y)$. Therefore $Z = Y$.
6. **Conclusion:** From $Z = Y$ and $Z = \operatorname{translate}(b, \operatorname{relabel}(\tau \circ \sigma, X))\,Q$, we read off immediately

   $$E_8(X) = E_8(Y) \qquad \text{and} \qquad X \cong Y.$$

- **Lean anchor:** `LJ8RigidityUniqueness.lj8_global_uniqueness_assembly` ([LJ8RigidityUniqueness.lean#L1066-L1109](LJ8RigidityUniqueness.lean#L1066-L1109)).

---

## 5. Complete Verified Theorem Index

All **78 kernel-verified theorem declarations** registered under `Conjecture-LJ8-GlobalOptimality` in [formalization.yaml](../../formalization.yaml) (`axioms: standard_only`, zero `sorry`, zero `native_decide`) are indexed below by module.

### 5.1 `Conjectures.LJ8GlobalMin.LJ8SoundnessKernel` (28 Declarations)

| # | Lean FQN | Source | Mathematical Content |
|---:|---|---|---|
| 1 | `LJ8SoundnessKernel.ljPair_eq_square` | [LJ8SoundnessKernel.lean#L34](LJ8SoundnessKernel.lean#L34) | Exact square completion $v_{\mathrm{LJ}}(\sqrt{q}) = (q^{-3}-1)^2 - 1$ |
| 2 | `LJ8SoundnessKernel.ljPair_ge_neg_one` | [LJ8SoundnessKernel.lean#L39](LJ8SoundnessKernel.lean#L39) | Universal pair-energy floor $v_{\mathrm{LJ}}(\sqrt{q}) \ge -1$ |
| 3 | `LJ8SoundnessKernel.ljEnergy_dilate` | [LJ8SoundnessKernel.lean#L51](LJ8SoundnessKernel.lean#L51) | Exact dilation formula $E_N(\sigma X) = \sum (\sigma^{-12}q^{-6} - 2\sigma^{-6}q^{-3})$ |
| 4 | `LJ8SoundnessKernel.ljEnergy_hasDerivAt_dilate_one` | [LJ8SoundnessKernel.lean#L63](LJ8SoundnessKernel.lean#L63) | Derivative $\frac{d}{d\sigma}\lvert_{\sigma=1} E_N(\sigma X) = -12\sum (q^{-6} - q^{-3})$ |
| 5 | `LJ8SoundnessKernel.dilation_stationary_of_isLocalExtr` | [LJ8SoundnessKernel.lean#L81](LJ8SoundnessKernel.lean#L81) | Local extremum of $\sigma \mapsto E_N(\sigma X)$ at $1$ has zero derivative |
| 6 | `LJ8SoundnessKernel.stationary_virial_identity` | [LJ8SoundnessKernel.lean#L87](LJ8SoundnessKernel.lean#L87) | Virial identity $\sum (q^{-6} - q^{-3}) = 0$ at dilation-stationary points |
| 7 | `LJ8SoundnessKernel.ljEnergy_virial_shift` | [LJ8SoundnessKernel.lean#L94](LJ8SoundnessKernel.lean#L94) | Virial-shifted energy $E_N(X) = \sum ((1+s)q^{-6} - (2+s)q^{-3})$ |
| 8 | `LJ8SoundnessKernel.edge_inner_eq_sqDist` | [LJ8SoundnessKernel.lean#L121](LJ8SoundnessKernel.lean#L121) | Edge vector inner-product polarization in squared distances |
| 9 | `LJ8SoundnessKernel.traceless_tensor_gram_sum_squares` | [LJ8SoundnessKernel.lean#L158](LJ8SoundnessKernel.lean#L158) | Traceless $3 \times 3$ edge-tensor Gram quadratic form as a sum of squares |
| 10 | `LJ8SoundnessKernel.traceless_tensor_gram_psd` | [LJ8SoundnessKernel.lean#L165](LJ8SoundnessKernel.lean#L165) | Positive semidefiniteness of the traceless edge-tensor Gram matrix |
| 11 | `LJ8SoundnessKernel.collisionFree_iff_pair_positive` | [LJ8SoundnessKernel.lean#L211](LJ8SoundnessKernel.lean#L211) | Equivalence of `CollisionFree` and strict positivity on `unorderedPairs` |
| 12 | `LJ8SoundnessKernel.lifted_tensor_entry_eq` | [LJ8SoundnessKernel.lean#L222](LJ8SoundnessKernel.lean#L222) | Lifted tensor matrix entry agrees with exact contraction on $W_{gh}=q_g q_h$ |
| 13 | `LJ8SoundnessKernel.traceless_tensor_lifted_cut_nonneg` | [LJ8SoundnessKernel.lean#L228](LJ8SoundnessKernel.lean#L228) | Nonnegativity of every lifted traceless-tensor cut |
| 14 | `LJ8SoundnessKernel.centered_gram_psd` | [LJ8SoundnessKernel.lean#L238](LJ8SoundnessKernel.lean#L238) | Positive semidefiniteness of the centred Gram matrix $G(X)$ |
| 15 | `LJ8SoundnessKernel.centered_gram_sqDist` | [LJ8SoundnessKernel.lean#L244](LJ8SoundnessKernel.lean#L244) | Squared distance expansion $q_{ij} = G_{ii} + G_{jj} - 2G_{ij}$ |
| 16 | `LJ8SoundnessKernel.centered_gram_trace_sq_le` | [LJ8SoundnessKernel.lean#L328](LJ8SoundnessKernel.lean#L328) | Rank-3 bound $(\operatorname{tr} G)^2 \le 3 \lVert G \rVert_F^2$ |
| 17 | `LJ8SoundnessKernel.sum_sqDist` | [LJ8SoundnessKernel.lean#L342](LJ8SoundnessKernel.lean#L342) | First distance-moment identity $S_1 = N \operatorname{tr}(G)$ |
| 18 | `LJ8SoundnessKernel.sum_sqDist_sq` | [LJ8SoundnessKernel.lean#L353](LJ8SoundnessKernel.lean#L353) | Second distance-moment identity $S_2 = 2\lVert G \rVert_F^2 + N\sum G_{ii}^2 + (\operatorname{tr} G)^2$ |
| 19 | `LJ8SoundnessKernel.rank3_distance_moment_ineq` | [LJ8SoundnessKernel.lean#L384](LJ8SoundnessKernel.lean#L384) | General rank-3 distance-moment inequality $8 S_1^2 \le 3 N^2 S_2$ |
| 20 | `LJ8SoundnessKernel.rank3_distance_moment_ineq_eight` | [LJ8SoundnessKernel.lean#L397](LJ8SoundnessKernel.lean#L397) | Specialization at $N=8$: $S_1^2 \le 24 S_2$ |
| 21 | `LJ8SoundnessKernel.rank3_distance_moment_ineq_seven` | [LJ8SoundnessKernel.lean#L404](LJ8SoundnessKernel.lean#L404) | Specialization at $N=7$: $8 S_1^2 \le 147 S_2$ |
| 22 | `LJ8SoundnessKernel.lp_dual_certificate_sound` | [LJ8SoundnessKernel.lean#L411](LJ8SoundnessKernel.lean#L411) | Abstract soundness of box-constrained LP dual lower bounds |
| 23 | `LJ8SoundnessKernel.vertex_deletion_sound` | [LJ8SoundnessKernel.lean#L443](LJ8SoundnessKernel.lean#L443) | Energy partition into induced subcluster and incident pairs |
| 24 | `LJ8SoundnessKernel.ljPair_ge_neg_quarter` | [LJ8SoundnessKernel.lean#L460](LJ8SoundnessKernel.lean#L460) | Long-branch weak pair lower bound $q^3 \ge 4+2\sqrt{3} \implies v_{\mathrm{LJ}}(\sqrt{q}) \ge -1/4$ |
| 25 | `LJ8SoundnessKernel.vertex_deletion_lower_bound` | [LJ8SoundnessKernel.lean#L471](LJ8SoundnessKernel.lean#L471) | Subcluster lower bound lifted to full cluster energy with weak-edge correction |
| 26 | `LJ8SoundnessKernel.lj8_zero_long_pair_lower` | [LJ8SoundnessKernel.lean#L503](LJ8SoundnessKernel.lean#L503) | Quadratic lower support for shifted pair kernel $3q^{-6} - 4q^{-3}$ on $(0, 5329/2500]$ |
| 27 | `LJ8SoundnessKernel.lj8_zero_long_stationary_energy_gt` | [LJ8SoundnessKernel.lean#L520](LJ8SoundnessKernel.lean#L520) | Zero-long-pair stationary configurations satisfy $E_8(X) > -87/5$ |
| 28 | `LJ8SoundnessKernel.lj8_zero_long_stationary_excluded` | [LJ8SoundnessKernel.lean#L560](LJ8SoundnessKernel.lean#L560) | Zero-long-pair stationary configurations satisfy $E_8(X) > U_8$ |

### 5.2 `Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation` (14 Declarations)

| # | Lean FQN | Source | Mathematical Content |
|---:|---|---|---|
| 29 | `LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound` | [LJ8UpperAndSeparation.lean#L47](LJ8UpperAndSeparation.lean#L47) | `csConfig` is collision-free and satisfies $E_8(\mathrm{csConfig}) < U_8$ |
| 30 | `LJ8UpperAndSeparation.lj8_D2d_witness_upper_bound` | [LJ8UpperAndSeparation.lean#L60](LJ8UpperAndSeparation.lean#L60) | `d2dConfig` is collision-free and satisfies $E_8(\mathrm{d2dConfig}) < -19.76529785$ |
| 31 | `LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff` | [LJ8UpperAndSeparation.lean#L71](LJ8UpperAndSeparation.lean#L71) | Equivalence $v_{\mathrm{LJ}}(\sqrt{q}) \ge -1/4 \iff (q^3 - 4)^2 \ge 12$ |
| 32 | `LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff_branches` | [LJ8UpperAndSeparation.lean#L84](LJ8UpperAndSeparation.lean#L84) | Two-branch dichotomy $q^3 \le 4 - 2\sqrt{3} \lor q^3 \ge 4 + 2\sqrt{3}$ |
| 33 | `LJ8UpperAndSeparation.rmin_9013_eliminates_short_weak` | [LJ8UpperAndSeparation.lean#L107](LJ8UpperAndSeparation.lean#L107) | Separation $q \ge (9013/10000)^2$ eliminates the short weak branch |
| 34 | `LJ8UpperAndSeparation.rmin_9013_weak_sqDist_gt` | [LJ8UpperAndSeparation.lean#L122](LJ8UpperAndSeparation.lean#L122) | Separated weak pairs satisfy $q > 1954305 / 10^6$ |
| 35 | `LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_lt_weak_root` | [LJ8UpperAndSeparation.lean#L129](LJ8UpperAndSeparation.lean#L129) | Separated pairs with $q^3 < 4 + 2\sqrt{3}$ are strictly strong |
| 36 | `LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow` | [LJ8UpperAndSeparation.lean#L135](LJ8UpperAndSeparation.lean#L135) | Separated pairs with $q \le \mathrm{QLOW} = 2200352685077939/2^{50}$ are strictly strong |
| 37 | `LJ8UpperAndSeparation.ljPair_strictMonoOn` | [LJ8UpperAndSeparation.lean#L141](LJ8UpperAndSeparation.lean#L141) | Strict monotonicity of $q \mapsto v_{\mathrm{LJ}}(\sqrt{q})$ on $[1, \infty)$ |
| 38 | `LJ8UpperAndSeparation.lj8_sublevel_rmin_83647` | [LJ8UpperAndSeparation.lean#L241](LJ8UpperAndSeparation.lean#L241) | Energy-only sublevel separation $r_{\min} > 83647/100000$ given $L_7$ |
| 39 | `LJ8UpperAndSeparation.lj8_sublevel_rmin_8364` | [LJ8UpperAndSeparation.lean#L272](LJ8UpperAndSeparation.lean#L272) | Coarse corollary $r_{\min} > 8364/10000$ |
| 40 | `LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6` | [LJ8UpperAndSeparation.lean#L280](LJ8UpperAndSeparation.lean#L280) | Coarse corollary $r_{\min} > 5/6$ |
| 41 | `LJ8UpperAndSeparation.ljEnergy_hasDerivAt_translateParticle_zero` | [LJ8UpperAndSeparation.lean#L328](LJ8UpperAndSeparation.lean#L328) | Directional derivative under single-particle translation |
| 42 | `LJ8UpperAndSeparation.stationary_axial_force_balance` | [LJ8UpperAndSeparation.lean#L340](LJ8UpperAndSeparation.lean#L340) | Exact axial force-balance identity along a pair $(i, j)$ at a stationary point |

### 5.3 `Conjectures.LJ8GlobalMin.LJ8SparseGraphExclusion` (8 Declarations)

| # | Lean FQN | Source | Mathematical Content |
|---:|---|---|---|
| 43 | `LJ8SparseGraphExclusion.TracelessCut.sound` | [LJ8SparseGraphExclusion.lean#L31](LJ8SparseGraphExclusion.lean#L31) | Soundness of rational lifted traceless-tensor PSD cuts |
| 44 | `LJ8SparseGraphExclusion.GramCut.sound` | [LJ8SparseGraphExclusion.lean#L36](LJ8SparseGraphExclusion.lean#L36) | Soundness of rational centred-Gram PSD cuts |
| 45 | `LJ8SparseGraphExclusion.RLTCut.sound` | [LJ8SparseGraphExclusion.lean#L43](LJ8SparseGraphExclusion.lean#L43) | Soundness of Sherali-Adams box-slack product cuts |
| 46 | `LJ8SparseGraphExclusion.DualLowerCertificate.sound` | [LJ8SparseGraphExclusion.lean#L68](LJ8SparseGraphExclusion.lean#L68) | Soundness of rational dual lower-bound certificates |
| 47 | `LJ8SparseGraphExclusion.FarkasCertificate.sound` | [LJ8SparseGraphExclusion.lean#L88](LJ8SparseGraphExclusion.lean#L88) | Soundness of rational Farkas infeasibility certificates |
| 48 | `LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_energy_gt` | [LJ8SparseGraphExclusion.lean#L132](LJ8SparseGraphExclusion.lean#L132) | Zero-weak-edge strong-box configurations satisfy $E_8(X) > -89/5$ |
| 49 | `LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_excluded` | [LJ8SparseGraphExclusion.lean#L161](LJ8SparseGraphExclusion.lean#L161) | Zero-weak-edge strong-box configurations satisfy $E_8(X) > U_8$ |
| 50 | `LJ8SparseGraphExclusion.lj8_one_weak_a_minus_excluded` | [LJ8SparseGraphExclusion.lean#L1538](LJ8SparseGraphExclusion.lean#L1538) | One-weak-edge box configurations satisfy $E_8(X) > U_8$ via two-slab orbit duals |

### 5.4 `Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness` (28 Declarations)

| # | Lean FQN | Source | Mathematical Content |
|---:|---|---|---|
| 51 | `LJ8RigidityUniqueness.lj8_energy_ge_weak_edge_count` | [LJ8RigidityUniqueness.lean#L25](LJ8RigidityUniqueness.lean#L25) | Weak-edge energy counting bound $E_8(X) \ge -28 + \frac{3}{4} w$ |
| 52 | `LJ8RigidityUniqueness.lj8_at_most_ten_weak_edges` | [LJ8RigidityUniqueness.lean#L44](LJ8RigidityUniqueness.lean#L44) | Sublevel configurations ($E_8(X) \le U_8$) have at most $10$ weak edges |
| 53 | `LJ8RigidityUniqueness.projector_frobenius_contraction` | [LJ8RigidityUniqueness.lean#L83](LJ8RigidityUniqueness.lean#L83) | Two-sided orthogonal projector contraction $\lVert PAP \rVert_F^2 \le \lVert A \rVert_F^2$ |
| 54 | `LJ8RigidityUniqueness.gram_from_squared_distances` | [LJ8RigidityUniqueness.lean#L152](LJ8RigidityUniqueness.lean#L152) | Double-centering reconstruction $G(X) = -\frac{1}{2} J_N D(X) J_N$ |
| 55 | `LJ8RigidityUniqueness.gram_frob_le_half_dist_sq` | [LJ8RigidityUniqueness.lean#L189](LJ8RigidityUniqueness.lean#L189) | Contraction $\lVert G(X)-G(Y) \rVert_F^2 \le \frac{1}{4}\lVert D(X)-D(Y) \rVert_F^2 = \frac{1}{2}\operatorname{distanceError}(X,Y)$ |
| 56 | `LJ8RigidityUniqueness.gram_diff_eq_sym_product` | [LJ8RigidityUniqueness.lean#L206](LJ8RigidityUniqueness.lean#L206) | Midpoint identity $G(X) - G(Y) = MD^\top + DM^\top$ |
| 57 | `LJ8RigidityUniqueness.sym_product_frobenius_lower` | [LJ8RigidityUniqueness.lean#L271](LJ8RigidityUniqueness.lean#L271) | Frobenius identity and lower bound $2\mu \lVert D \rVert_F^2 \le \lVert MD^\top + DM^\top \rVert_F^2$ |
| 58 | `LJ8RigidityUniqueness.frobNorm_triangle` | [LJ8RigidityUniqueness.lean#L320](LJ8RigidityUniqueness.lean#L320) | Frobenius norm triangle inequality $\lVert A + B \rVert_F \le \lVert A \rVert_F + \lVert B \rVert_F$ |
| 59 | `LJ8RigidityUniqueness.procrustes_configuration_gram_lower` | [LJ8RigidityUniqueness.lean#L401](LJ8RigidityUniqueness.lean#L401) | Spectral lower bound $X^\top X \succeq (\lambda_0 - \varepsilon) I_3$ |
| 60 | `LJ8RigidityUniqueness.procrustes_cross_gram_square_lower` | [LJ8RigidityUniqueness.lean#L425](LJ8RigidityUniqueness.lean#L425) | Squared cross-Gram lower bound $(X^\top Y)^2 \succeq \lambda_0(\lambda_0 - \varepsilon) I_3$ |
| 61 | `LJ8RigidityUniqueness.procrustes_cross_gram_lower` | [LJ8RigidityUniqueness.lean#L458](LJ8RigidityUniqueness.lean#L458) | Cross-Gram spectral bound $X^\top Y \succeq \sqrt{\lambda_0(\lambda_0 - \varepsilon)}\,I_3$ |
| 62 | `LJ8RigidityUniqueness.procrustes_midpoint_gram_lower` | [LJ8RigidityUniqueness.lean#L510](LJ8RigidityUniqueness.lean#L510) | Midpoint covariance bound $M^\top M \succeq (\lambda_0 - \varepsilon) I_3$ |
| 63 | `LJ8RigidityUniqueness.procrustes_displacement_bound` | [LJ8RigidityUniqueness.lean#L526](LJ8RigidityUniqueness.lean#L526) | Displacement bound $2(\lambda_0-\varepsilon)\lVert X-Y \rVert_F^2 \le \lVert G(X)-G(Y) \rVert_F^2 \le \varepsilon^2 \implies \lVert X-Y \rVert_F \le R$ |
| 64 | `LJ8RigidityUniqueness.procrustes_orthogonal_to_rigid_motions` | [LJ8RigidityUniqueness.lean#L552](LJ8RigidityUniqueness.lean#L552) | Symmetry of $X^\top Y$ implies $X - Y \in \operatorname{rigidSlice}(Y)$ |
| 65 | `LJ8RigidityUniqueness.taylor_second_order_integral_remainder` | [LJ8RigidityUniqueness.lean#L589](LJ8RigidityUniqueness.lean#L589) | Second-order Taylor formula $\int_0^1 (1-t)f''(t)\,dt = f(1) - f(0) - f'(0)$ |
| 66 | `LJ8RigidityUniqueness.taylor_second_order_integral_coercivity` | [LJ8RigidityUniqueness.lean#L609](LJ8RigidityUniqueness.lean#L609) | $K$-slice weighted lower bound $\sum_{k=0}^{K-1} w_k c_k \le f(1) - f(0)$ |
| 67 | `LJ8RigidityUniqueness.gershgorin_posDef` | [LJ8RigidityUniqueness.lean#L656](LJ8RigidityUniqueness.lean#L656) | Symmetric strictly diagonally dominant matrices are positive definite |
| 68 | `LJ8RigidityUniqueness.sliced_hessian_strict_minimum` | [LJ8RigidityUniqueness.lean#L739](LJ8RigidityUniqueness.lean#L739) | Strict local minimum $E(Y) < E(Y+D)$ on the rigid slice ball $\lVert D \rVert_F \le R$ |
| 69 | `LJ8RigidityUniqueness.certificate_procrustes_constants` | [LJ8RigidityUniqueness.lean#L776](LJ8RigidityUniqueness.lean#L776) | Exact verification of $\varepsilon_{\max} < \lambda_0$ and $\varepsilon_{\max}^2 \le 2 R_{\max}^2(\lambda_0 - \varepsilon_{\max})$ |
| 70 | `LJ8RigidityUniqueness.certificate_thirty_two_slice_weights` | [LJ8RigidityUniqueness.lean#L781](LJ8RigidityUniqueness.lean#L781) | Exact sum $\sum_{k=0}^{31} w_k = 1/2$ for $K=32$ slices |
| 71 | `LJ8RigidityUniqueness.certificate_reference_error_margin` | [LJ8RigidityUniqueness.lean#L785](LJ8RigidityUniqueness.lean#L785) | Exact verification $\sqrt{D_{\max}} + \sqrt{\mathrm{referenceErrorSq}} \le \varepsilon_{\max}\sqrt{2}$ |
| 72 | `LJ8RigidityUniqueness.certificate_gram_error_margin` | [LJ8RigidityUniqueness.lean#L806](LJ8RigidityUniqueness.lean#L806) | Exact verification $\sqrt{\mathrm{gramMax}} + \sqrt{\mathrm{referenceErrorSq}/2} \le \varepsilon_{\max}$ |
| 73 | `LJ8RigidityUniqueness.gram_ref_frob_le` | [LJ8RigidityUniqueness.lean#L827](LJ8RigidityUniqueness.lean#L827) | Contraction $\lVert G(Y) - G_{\mathrm{ref}} \rVert_F^2 \le \frac{1}{2}\operatorname{referenceError}(Y, \mathrm{ref})$ |
| 74 | `LJ8RigidityUniqueness.frobNorm_of_gram_bounds` | [LJ8RigidityUniqueness.lean#L853](LJ8RigidityUniqueness.lean#L853) | Centred-Gram branch implies $\lVert G(X) - G(Y) \rVert_F \le \varepsilon_{\max}$ |
| 75 | `LJ8RigidityUniqueness.distance_error_triangle` | [LJ8RigidityUniqueness.lean#L878](LJ8RigidityUniqueness.lean#L878) | Triangle inequality for $\sqrt{\operatorname{distanceError}}$ via a reference vector |
| 76 | `LJ8RigidityUniqueness.exists_orthogonal_procrustes` | [LJ8RigidityUniqueness.lean#L908](LJ8RigidityUniqueness.lean#L908) | Polar-decomposition existence of $Q \in \mathrm{O}(3)$ with $(XQ)^\top Y \succeq 0$ |
| 77 | `LJ8RigidityUniqueness.gramReferenceError_eq_double_centering` | [LJ8RigidityUniqueness.lean#L979](LJ8RigidityUniqueness.lean#L979) | Double-centering form of `gramReferenceError` |
| 78 | `LJ8RigidityUniqueness.lj8_global_uniqueness_assembly` | [LJ8RigidityUniqueness.lean#L1066](LJ8RigidityUniqueness.lean#L1066) | Main conditional global-optimality and uniqueness assembly theorem |

---

## 6. Reproducibility

### 6.1 Lean 4.36.0 Build and Axiom Audit

From the repository root (with Lean toolchain `leanprover/lean4:v4.36.0` pinned in `lean-toolchain`):

```bash
# 1. Build all four modules of the LJ8GlobalMin suite
LEAN_NUM_THREADS=4 lake build Conjectures.LJ8GlobalMin.Main

# 2. Spot-check standard-only axioms on key assembly and certificate theorems
bash scripts/verify_axioms.sh --profile standard_only \
     Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness \
     LJ8RigidityUniqueness.lj8_global_uniqueness_assembly \
     LJ8RigidityUniqueness.certificate_gram_error_margin

# 3. Run the full repository metadata, hygiene, and declaration audit
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py
```

Running `scripts/verify_axioms.sh --profile standard_only` across all four modules with the full declaration lists from `Conjecture-LJ8-GlobalOptimality` in [formalization.yaml](../../formalization.yaml) verifies that every one of the 78 declarations depends only on `[propext, Classical.choice, Quot.sound]`.

### 6.2 Exact-Rational Certificate Replay (Layer B)

Given an unpacked copy of the companion certificate archive (`LJ8_ARCHIVE_ROOT`, to be archived on Zenodo; the SHA-256 digest binding of all 459 non-$C_s$ exclusion and benchmark files is committed in [manifest/master_non_cs_manifest.json](manifest/master_non_cs_manifest.json), with complete receipts in [manifest/master_full_lj8_report.json](manifest/master_full_lj8_report.json) and [manifest/master_cs_localization_receipt.json](manifest/master_cs_localization_receipt.json)), the end-to-end exact-rational replay requires Python $\ge 3.11$ with NumPy and SciPy and without Clarabel:

```bash
export LJ8_ARCHIVE_ROOT=/path/to/unpacked/archive
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
nice -n 10 python3 -B Conjectures/LJ8GlobalMin/scripts/verify_all_non_cs.py \
  --workers 8 --include-cs "$LJ8_ARCHIVE_ROOT/lj8_cs_localize_v5"
```

The replay verifies the combinatorial census, the 36-case separation cover, the row-family soundness gates, the 525-entry subcluster tables, all $1\,055$ non-$C_s$ exclusion certificates, and the $5\,927$-node $C_s$ localization tree, exiting with status `verified`, `total_failures = 0`, and `clarabel_imported = false`.
