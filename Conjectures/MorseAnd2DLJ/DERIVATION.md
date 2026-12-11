# Mathematical Derivation: Planar Lennard–Jones Global Optimality, Quantitative Rigidity, and Morse Cluster Structural Transitions

## Executive Summary

This document presents a self-contained mathematical derivation of the Lean 4 formalization suite [`Conjectures/MorseAnd2DLJ/`](./) in `FormalChem`, registered in [`formalization.yaml`](../../formalization.yaml) as `Conjecture-2DLJ5to7-GlobalOptimality`. The suite establishes a unified analytical, convex-relaxation, and differential-geometric framework for global energy minimization of *untruncated, unregularized* atomic clusters under two classical pair potentials:

1. **Planar Lennard–Jones clusters** ($\mathrm{LJ}_N$ in $\mathbb{R}^2$, $V_{\mathrm{LJ}}(q) = q^{-6} - 2q^{-3}$ with $q = \lVert x_i - x_j \rVert^2$): exact global optimality and uniqueness of the unit equilateral triangle at $N = 3$; rational kernel-verified witness upper bounds for $N = 4, 5, 6, 7, 8$ (including a second, geometric $C_{6v}$ centered-hexagon witness at $N = 7$); sublevel minimum-separation star budgets; first-order virial and axial force-balance identities; a planar four-point diameter separation theorem; and the conditional global-optimality and rigidity-uniqueness assembly theorems supporting the computer-assisted global-optimality proofs at $N = 5, 6, 7$ (with $N = 4$ serving as a benchmark against Luo's planar four-point theorem).
2. **Three-dimensional Morse clusters** ($\mathrm{M}_N(\rho)$ in $\mathbb{R}^3$, $V_\rho(r) = (e^{\rho(1-r)} - 1)^2 - 1$): strict convexity of $q \mapsto e^{\rho(1-\sqrt{q})}$ on $(0, \infty)$; exact unconditional global optimality and uniqueness of the unit regular tetrahedron at $N = 4$ for every $\rho > 0$; sublevel star budgets and stationary identities; and a certified structural competition at $N = 8$ between the $\mathrm{D}_{2d}$ and $\mathrm{C}_s$ isomers across $\rho \in [3, 6]$, proving strict energy reversal, existence of an energy crossover $\rho^* \in (3, 6)$, rigid non-congruence of the two isomers, and a conditional structural phase transition theorem for global minimizers within any squared-distance tolerance $\varepsilon < 1/2$.

**Formal Verification Baseline (`Lean 4.36.0` / `Mathlib v4.36.0`):**
- **106 kernel-verified declarations** across **4 verified Lean modules** ([`GeneralSoundnessKernel.lean`](GeneralSoundnessKernel.lean), [`GeneralRigidityUniqueness.lean`](GeneralRigidityUniqueness.lean), [`LJ2DSeparationAndWitness.lean`](LJ2DSeparationAndWitness.lean), [`MorseSeparationAndTransition.lean`](MorseSeparationAndTransition.lean)), aggregated by [`Main.lean`](Main.lean).
- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **`standard_only`** axiom profile $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.

---

## 1. Physical & Mathematical Problem Statement

### 1.1 Configuration Space and Symmetry Equivalence

Let $d, N \in \mathbb{N}$ denote the ambient Euclidean dimension and number of particles. A cluster configuration is represented as a point map $X \in (\mathbb{R}^d)^N$, encoded equivalently in the Lean sources as `GeneralSoundnessKernel.Config d N := Fin N → Fin d → ℝ` and `GeneralRigidityUniqueness.Points d N := Matrix (Fin N) (Fin d) ℝ`.

Let the set of unordered distinct particle pairs be
$$\mathcal{P}_N := \{(i, j) \in \{0, \dots, N-1\}^2 : i < j\}, \qquad \lvert \mathcal{P}_N \rvert = \binom{N}{2},$$
corresponding to `GeneralSoundnessKernel.unorderedPairs N`, with subtype `Edge N := {p : Fin N × Fin N // p.1 < p.2}`. For each pair $(i, j)$, the squared Euclidean distance and Euclidean distance are
$$q_{ij}(X) := \sum_{a=1}^d (X_{ia} - X_{ja})^2 = \lVert x_i - x_j \rVert_2^2, \qquad r_{ij}(X) := \sqrt{q_{ij}(X)}.$$
A configuration $X$ is **collision-free** (`GeneralSoundnessKernel.CollisionFree X`) if
$$\forall i, j \in \{0, \dots, N-1\}, \quad i \neq j \implies q_{ij}(X) > 0.$$

The physical energy is invariant under the semidirect product of the Euclidean isometry group $E(d) = O(d) \ltimes \mathbb{R}^d$ and the particle permutation group $S_N$. Formally, a rigid motion $g = (Q, b)$ with $Q \in O(d)$ ($Q Q^\top = I_d$) and $b \in \mathbb{R}^d$ (`GeneralRigidityUniqueness.RigidMotion d`) and a permutation $\sigma \in S_N$ (`relabel`) act on $X \in \mathbb{R}^{N \times d}$ by
$$(g \cdot (\sigma X))_{ia} = \sum_{c=1}^d X_{\sigma(i), c} Q_{ca} + b_a.$$
Two configurations $X, Y \in \mathbb{R}^{N \times d}$ are **congruent** (also aliased as `RigidPermEquiv` in the Morse module) if there exist $\sigma \in S_N$ and $g \in E(d)$ such that $g \cdot (\sigma X) = Y$:
$$X \cong Y \iff \exists \sigma \in S_N,\ \exists (Q, b) \in O(d) \times \mathbb{R}^d,\quad (\sigma X) Q + \mathbf{1}_N b^\top = Y.$$
An energy functional $E : \mathbb{R}^{N \times d} \to \mathbb{R}$ is **symmetry-invariant** (`SymmetryInvariant E`) if $X \cong Y \implies E(X) = E(Y)$. A configuration $Y$ is a **global minimizer** (`GlobalMinimizer E Y`) if $Y$ is collision-free and $E(Y) \le E(Z)$ for every collision-free $Z$.

### 1.2 Pair Potentials and Cluster Energies

Both pair potentials are formulated in their exact, untruncated, unregularized forms normalized to minimum depth $-1$ at unit separation ($r = 1$, $q = 1$).

**Planar Lennard–Jones potential (`LJ2DSeparationAndWitness.ljPair`, `ljEnergy`):**
Defined directly as a rational function of the squared distance $q > 0$,
$$V_{\mathrm{LJ}}(q) := q^{-6} - 2 q^{-3} = (q^{-3} - 1)^2 - 1, \qquad E_N^{\mathrm{LJ}}(X) := \sum_{(i,j) \in \mathcal{P}_N} V_{\mathrm{LJ}}\big(q_{ij}(X)\big).$$
Because $V_{\mathrm{LJ}}(q) \to +\infty$ as $q \to 0^+$, every Lennard–Jones global-optimality theorem is stated over the open set of collision-free configurations.

**Morse potential (`MorseSeparationAndTransition.morseU`, `morsePair`, `morseEnergy`):**
For range parameter $\rho > 0$ and Euclidean distance $r \ge 0$, define the exponential coordinate $u_\rho(r) := e^{\rho(1 - r)}$ and
$$V_\rho(r) := \big(u_\rho(r) - 1\big)^2 - 1 = e^{2\rho(1-r)} - 2 e^{\rho(1-r)}, \qquad E_{d,N}^{\mathrm{M}}(\rho; X) := \sum_{(i,j) \in \mathcal{P}_N} V_\rho\big(\sqrt{q_{ij}(X)}\big).$$
In contrast to the Lennard–Jones potential, $V_\rho$ remains finite at $r = 0$, taking the value $(e^\rho - 1)^2 - 1$.

### 1.3 Core Mathematical Problems Addressed

1. **Certificate Soundness for Global Lower Bounds:** Establish kernel-verified algebraic, geometric, and conic inequalities (traceless edge-tensor PSD, double-centered Gram PSD, rank-$d$ distance moments, Shor lift PSD, LP/SDP dual Lagrangian bounds, Farkas infeasibility, and weak-edge / vertex-deletion budgets) that convert rational dual certificates into rigorous lower bounds on $E(X)$ and infeasibility proofs for competing weak-bond graph classes.
2. **Quantitative Rigidity & Uniqueness:** Given a centered reference minimizer $Y$ with positive-definite Gram spectrum $Y^\top Y \succeq \lambda I_d$, prove that proximity in squared distances or centered Gram matrices forces proximity in Euclidean coordinates after optimal orthogonal Procrustes alignment onto the rigid-motion orthogonal slice, and combine this with a sliced-Hessian Taylor integral coercivity certificate to establish strict local minimality and global uniqueness up to congruence.
3. **Planar Lennard–Jones Separation & Global Optimality:** Characterize the exact $N = 3$ global minimum ($E_3^{\mathrm{LJ}} \ge -3$, uniquely attained by unit equilateral triangles), establish sublevel minimum-separation star budgets, stationary first-order conditions, planar four-point diameter separation ($\max q_{ij} \ge 2 \min q_{ij}$), and exact rational witness upper bounds for $N = 4, \dots, 8$.
4. **Morse Cluster Optimality & Structural Transition:** Prove exact unconditional global optimality of the unit regular tetrahedron for $N = 4$ in $\mathbb{R}^3$ for all $\rho > 0$ ($E_{3,4}^{\mathrm{M}} \ge -6$), and for $N = 8$ certify the $\mathrm{D}_{2d}$ vs. $\mathrm{C}_s$ energy reversal between $\rho = 3$ and $\rho = 6$, the existence of a crossing parameter $\rho^* \in (3, 6)$, geometric non-congruence of the two structures, and disjointness of the global-minimizer classes at $\rho = 3$ and $\rho = 6$ under any squared-distance localization tolerance $\varepsilon < 1/2$.

---

## 2. Model Assumptions & Certificate Verification Architecture

### 2.1 Explicit Assumptions and Hypothesis Bundles in Lean

Rather than hiding assumptions inside global axioms, the suite encodes every regularity, domain, and localization assumption explicitly as typed predicates, structures, or theorem hypotheses:

| Mathematical Concept | Lean Representation | Exact Requirement |
|---|---|---|
| Collision-freeness | `GeneralSoundnessKernel.CollisionFree X` | $\forall i \neq j,\ q_{ij}(X) > 0$ (required for LJ; not needed for Morse $N=4$). |
| Affine PSD cone | `GeneralSoundnessKernel.AffineCone ι` | Matrix family $P(z) = P_0 + \sum_i z_i P_i$ evaluated via quadratic forms $w^\top P(z) w \ge 0$. |
| Rigid-motion slice | `GeneralRigidityUniqueness.rigidSlice Y D` | $\sum_i D_{ia} = 0$ (zero translation) and $(D^\top Y)^\top = D^\top Y$ (orthogonal to infinitesimal rotations). |
| Stationarity | `GeneralRigidityUniqueness.Stationary E Y` | `DifferentiableAt ℝ E Y` and `fderiv ℝ E Y = 0`. |
| Sliced Hessian certificate | `GeneralRigidityUniqueness.SlicedHessianCertificate E Y R K basis` | A spanning basis $\{B_a\}_{a=1}^m$ of the rigid slice at $Y$, $K$ slice matrices $H_k \in \mathbb{R}^{m \times m}$, symmetry and positive Gershgorin margins of $\bar{H} = \sum_{k=0}^{K-1} w_k H_k$, $C^2$ smoothness along segments $Y + tD$ ($\lVert D \rVert_F \le R$, $t \in [0,1]$), and slice-wise directional Hessian lower bounds $c^\top H_k c \le D^2 E(Y + tD)[D, D]$. |
| Sublevel global assembly | Hypotheses of `global_optimality_and_uniqueness_assembly` and `..._of_stationary_gluing` | Explicit sublevel cap $E(Y) \le U$, weak-graph partition of $\{E \le U\}$ into `excluded` $\cup$ `{candidate}`, exclusion of all graphs in `excluded`, and Procrustes gluing into the rigid-slice ball of radius $R$ around $Y$ (for the stationary-gluing variant, also attainment $\exists X,\ \mathrm{GlobalMinimizer}\ E\ X$ and differentiability on $\{E \le U\}$). |
| Morse $N=8$ transition | Hypotheses of `morse8_structural_phase_transition` | Tolerance $\varepsilon < 1/2$ such that every global minimizer at $\rho = 3$ (resp. $\rho = 6$) matches all squared distances of `Y_D2d_3` (resp. `Y_Cs_6`) up to relabeling within $\varepsilon$. |

Crucially, **neither potential is truncated, cut off, or smoothed**: `ljPair` and `morsePair` are evaluated literally on all $\binom{N}{2}$ pairs. In `morse8_structural_phase_transition`, the tolerance $\varepsilon < 1/2$ is mathematically necessary because `Y_D2d_3` and `Y_Cs_6` are eight-decimal rational approximations rather than exact critical points; exact congruence to the rational approximations would be vacuous, whereas an $\varepsilon$-neighborhood of squared distances rigorously captures the true global minimizers.

### 2.2 Two-Layer Computer-Assisted Verification Architecture

The global-optimality claims for planar $\mathrm{LJ}_5$, $\mathrm{LJ}_6$, and $\mathrm{LJ}_7$ rely on an explicitly separated two-layer architecture:

1. **Layer 1 — Lean 4 Kernel-Verified Theory (106 Theorems, `standard_only`):**
   Everything in [`Conjectures/MorseAnd2DLJ/`](./) is verified directly by the Lean 4.36.0 kernel with zero `sorry` and zero `native_decide`. This layer proves:
   - the soundness of every geometric cone constraint, rank-$d$ moment inequality, LP/SDP dual lower bound, Farkas infeasibility certificate, and combinatorial weak-edge/deletion budget;
   - the quantitative Procrustes rigidity estimates, sliced-Hessian integral coercivity, and conditional global-optimality assembly theorems;
   - the unconditional exact minimizers for planar $\mathrm{LJ}_3$ and 3D Morse $\mathrm{M}_4$;
   - the exact rational witness upper bounds for $\mathrm{LJ}_4$–$\mathrm{LJ}_8$ and Morse $\mathrm{M}_8$ ($\mathrm{D}_{2d}$ and $\mathrm{C}_s$), the Morse energy crossover $\rho^* \in (3, 6)$, witness non-congruence, and the conditional $\mathrm{M}_8$ structural phase transition.

2. **Layer 2 — External Interval-Arithmetic & Rational Certificate Replay (198 Bodies, SHA-256 Pinned):**
   The concrete numerical exclusion trees, localization leaves, star-budget computations, and lifted LP/SDP dual rows instantiating the hypotheses of the Lean assembly theorems for planar $\mathrm{LJ}_4$–$\mathrm{LJ}_7$ are generated and replayed outside the Lean kernel. Their SHA-256 digests are pinned in [`certificates/manifest.json`](certificates/manifest.json) (198 entries: $N=4$: 3; $N=5$: 8; $N=6$: 43; $N=7$: 144), and the author-run replay summary is recorded in [`certificates/master_lj2d_4_7_report.json`](certificates/master_lj2d_4_7_report.json) (`status: verified`, `total_failures: 0`, `open_leaves: 0`, `uniqueness_proved: true` at every level, with minimum-separation radius $r_{\min} = 2237/2500$ and rigidity radius $R_{\max} = 1/32$):

| $N$ | Proved Lower Bound $L_N$ (Layer 2 Report) | Kernel-Verified Upper Bound (Layer 1 Lean) | Non-Candidate Graphs Excluded | Open Leaves |
|---:|---|---|---:|---:|
| $4$ | $-5073420859 / 10^9 \approx -5.073420859$ | $E_4^{\mathrm{LJ}}(\texttt{lj4Config}) < -5.0734208$ | $1$ of $1$ | $0$ |
| $5$ | $-1435604751 / (2 \times 10^8) = -7.178023755$ | $E_5^{\mathrm{LJ}}(\texttt{lj5Config}) < -7.1780237$ | $6$ of $6$ | $0$ |
| $6$ | $-187165487 / (2 \times 10^7) = -9.35827435$ | $E_6^{\mathrm{LJ}}(\texttt{lj6Config}) < -9.3582743$ | $41$ of $41$ | $0$ |
| $7$ | $-6267433259 / (5 \times 10^8) = -12.534866518$ | $E_7^{\mathrm{LJ}}(\texttt{lj7Config}) < -12.5348665$ | $142$ of $142$ | $0$ |

The trust boundary is strictly maintained: Lean certifies the complete deductive chain from the certificate contract and localization hypotheses to global optimality and uniqueness, while independent end-to-end verification of the concrete $N = 5, 6, 7$ numerical closures additionally requires replaying the external 198 certificate bodies against the pinned SHA-256 manifest.

---

## 3. Proof Architecture & Dependency Map

```mermaid
flowchart TD
    subgraph GSK["GeneralSoundnessKernel.lean (31 theorems)"]
        G1["Edge inner products and traceless tensor PSD (dim d, 2, 3, lifted cuts)"]
        G2["Centered Gram and Schoenberg double centering (G = -1/2 J D J, PSD)"]
        G3["Distance moments and rank-d inequalities (global and overlap-centered)"]
        G4["Shor lift PSD and LP/SDP dual / Farkas soundness"]
        G5["Weak-edge count and vertex-deletion energy budgets"]
        G2 --> G3
    end

    subgraph GRU["GeneralRigidityUniqueness.lean (33 theorems)"]
        R1["Projector contraction and Gram-distance stability"]
        R2["Orthogonal Procrustes existence and optimality (O(d) compact, rigidSlice)"]
        R3["Cross-Gram and midpoint spectral bounds (displacement and gluing)"]
        R4["Taylor integral remainder and Gershgorin positivity (SlicedHessianCertificate)"]
        R5["Global optimality and uniqueness assembly (direct and stationary gluing)"]
        R1 --> R3
        R2 --> R3
        R3 --> R5
        R4 --> R5
    end

    subgraph LJ["LJ2DSeparationAndWitness.lean (19 theorems)"]
        L1["LJ pair analysis and short-branch elimination (ljShortSq)"]
        L2["Exact N=3 equilateral global minimum (E_3 >= -3, unique)"]
        L3["Rational witness upper bounds N=4..8 and C6v centered hexagon N=7"]
        L4["Sublevel star budget, axial force, virial, and planar 4-point separation"]
        L1 --> L2
        L1 --> L4
    end

    subgraph MO["MorseSeparationAndTransition.lean (23 theorems)"]
        M1["Morse pair analysis, u_rho(sqrt(q)) strict convexity, exp Taylor bounds"]
        M2["Exact 3D N=4 regular tetrahedron minimum (E_4 >= -6 for all rho > 0)"]
        M3["Morse star budget, virial, and axial force balance"]
        M4["N=8 D2d vs Cs certified bounds, crossover in (3, 6), and phase transition"]
        M1 --> M2
        M1 --> M4
    end

    MAIN["Main.lean (Suite Entrypoint)"]

    GSK --> GRU
    GSK --> LJ
    GSK --> MO
    GRU --> LJ
    GRU --> MO
    G3 --> L4
    R5 --> MAIN
    L2 --> MAIN
    L3 --> MAIN
    L4 --> MAIN
    M2 --> MAIN
    M4 --> MAIN
```

---

## 4. Step-by-Step Mathematical Derivation

### 4.1 General Soundness Kernel ([`GeneralSoundnessKernel.lean`](GeneralSoundnessKernel.lean))

#### Step 4.1.1 Edge Algebra and the Traceless Edge-Tensor PSD Cone

For any configuration $X \in (\mathbb{R}^d)^N$ and unordered edges $e = (i_1, i_2)$, $f = (j_1, j_2) \in \mathcal{P}_N$, define the edge vector $v_e := x_{i_1} - x_{i_2} \in \mathbb{R}^d$ and squared length $q_e := \lVert v_e \rVert_2^2 = q_{i_1 i_2}(X)$.

**Proposition 4.1 (Polarization of Edge Inner Products).**
*Lean anchor:* `GeneralSoundnessKernel.edge_inner_eq_sqDist` ([`GeneralSoundnessKernel.lean#L39`](GeneralSoundnessKernel.lean#L39))

$$\langle v_e, v_f \rangle = \frac{1}{2}\Big(q_{i_1 j_2}(X) + q_{i_2 j_1}(X) - q_{i_1 j_1}(X) - q_{i_2 j_2}(X)\Big).$$

*Proof.* Expanding coordinatewise for each $a \in \{1, \dots, d\}$:
$$(x_{i_1,a} - x_{j_2,a})^2 + (x_{i_2,a} - x_{j_1,a})^2 - (x_{i_1,a} - x_{j_1,a})^2 - (x_{i_2,a} - x_{j_2,a})^2 = 2(x_{i_1,a} - x_{i_2,a})(x_{j_1,a} - x_{j_2,a}).$$
Summing over $a = 1, \dots, d$ and dividing by $2$ yields the identity. $\square$

For $d > 0$, associate to each edge $e$ the traceless symmetric $d \times d$ tensor
$$(T_e)_{ab} := (v_e)_a (v_e)_b - \frac{q_e}{d} \delta_{ab} \qquad (a, b \in \{1, \dots, d\}).$$
Its Frobenius inner product with $T_f$ contracts cleanly:
$$\sum_{a,b=1}^d (T_e)_{ab} (T_f)_{ab} = \sum_{a,b} (v_e)_a (v_e)_b (v_f)_a (v_f)_b - \frac{q_f}{d} \sum_a (v_e)_a^2 - \frac{q_e}{d} \sum_a (v_f)_a^2 + d \cdot \frac{q_e q_f}{d^2} = \langle v_e, v_f \rangle^2 - \frac{q_e q_f}{d}.$$

**Theorem 4.2 (Traceless Edge-Tensor Gram Sum-of-Squares & PSD Cone).**
*Lean anchors:* `GeneralSoundnessKernel.traceless_tensor_gram_sum_squares` ([`GeneralSoundnessKernel.lean#L113`](GeneralSoundnessKernel.lean#L113)), `GeneralSoundnessKernel.traceless_tensor_gram_psd` ([`GeneralSoundnessKernel.lean#L121`](GeneralSoundnessKernel.lean#L121)), `GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2` ([`GeneralSoundnessKernel.lean#L127`](GeneralSoundnessKernel.lean#L127)), `GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3` ([`GeneralSoundnessKernel.lean#L140`](GeneralSoundnessKernel.lean#L140))

For any $d > 0$ and any edge weights $\alpha : \mathcal{P}_N \to \mathbb{R}$,
$$\sum_{e, f \in \mathcal{P}_N} \alpha_e \alpha_f \left(\langle v_e, v_f \rangle^2 - \frac{q_e q_f}{d}\right) = \sum_{a=1}^d \sum_{b=1}^d \left(\sum_{e \in \mathcal{P}_N} \alpha_e (T_e)_{ab}\right)^2 \ge 0.$$
Multiplying by $4$ at $d = 2$ and by $12$ at $d = 3$ clears denominators and yields the integer-coefficient conic inequalities used in planar and three-dimensional relaxations:
$$\begin{aligned}
d = 2: &\qquad \sum_{e,f} \alpha_e \alpha_f \Big((2\langle v_e, v_f \rangle)^2 - 2 q_e q_f\Big) \ge 0, \\
d = 3: &\qquad \sum_{e,f} \alpha_e \alpha_f \Big(3(2\langle v_e, v_f \rangle)^2 - 4 q_e q_f\Big) \ge 0.
\end{aligned}$$

To lift this quadratic inequality into a linear constraint in the lifted edge-product matrix $W_{ef} = q_e q_f$, extend $W$ symmetrically to ordered pairs with zeros on the diagonal (`liftEntry W`), and define the four-term contrast $\Delta(F; e, f) := F(i_1, j_2) + F(i_2, j_1) - F(i_1, j_1) - F(i_2, j_2)$. Applying $\Delta$ in both arguments defines the linear map
$$L_d(W)_{ef} := \frac{1}{4}\Delta\big(p \mapsto \Delta(\mathrm{liftEntry}(W)(p, \cdot); e, f); e, f\big) - \frac{W_{ef}}{d}.$$

**Proposition 4.3 (Lifted Traceless-Tensor Cut Soundness).**
*Lean anchors:* `GeneralSoundnessKernel.lifted_tensor_entry_eq` ([`GeneralSoundnessKernel.lean#L193`](GeneralSoundnessKernel.lean#L193)), `GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg` ([`GeneralSoundnessKernel.lean#L199`](GeneralSoundnessKernel.lean#L199))

On the physical rank-1 lift $W_{gh} = q_g(X) q_h(X)$, we have $L_d(W)_{ef} = \langle v_e, v_f \rangle^2 - q_e q_f / d$, and hence for every $d > 0$ and $\alpha : \mathcal{P}_N \to \mathbb{R}$,
$$\sum_{e,f \in \mathcal{P}_N} \alpha_e \alpha_f L_d\big((g, h) \mapsto q_g(X) q_h(X)\big)_{ef} \ge 0.$$

*Proof.* By Proposition 4.1, $\Delta(q; e, f) = 2\langle v_e, v_f \rangle$. Since $\mathrm{liftEntry}(q \otimes q)(p, r) = q_p q_r$ for all ordered pairs $p, r$ (including diagonal pairs where $q_{ii} = 0$), applying $\Delta$ twice factors as $\frac{1}{4}(2\langle v_e, v_f \rangle)^2 = \langle v_e, v_f \rangle^2$, reducing directly to Theorem 4.2. $\square$

#### Step 4.1.2 Centered Gram Matrix and Double Centering

Define the centered coordinates $\tilde{x}_{ia} := X_{ia} - \frac{1}{N} \sum_{j=1}^N X_{ja}$ (`centered`), the centered Gram matrix $G_{ij} := \langle \tilde{x}_i, \tilde{x}_j \rangle$ (`centeredGram`), the squared-distance matrix $D_{ij} := q_{ij}(X)$ (`distanceMatrix`), and the orthogonal centering projector $J := I_N - \frac{1}{N}\mathbf{1}_N \mathbf{1}_N^\top$ (`centeringMatrix N`).

**Theorem 4.4 (Schoenberg Double-Centering Identity and PSD Cone).**
*Lean anchors:* `GeneralSoundnessKernel.centered_gram_psd` ([`GeneralSoundnessKernel.lean#L210`](GeneralSoundnessKernel.lean#L210)), `GeneralSoundnessKernel.centered_gram_sqDist` ([`GeneralSoundnessKernel.lean#L216`](GeneralSoundnessKernel.lean#L216)), `GeneralSoundnessKernel.centered_gram_eq_double_centered` ([`GeneralSoundnessKernel.lean#L255`](GeneralSoundnessKernel.lean#L255)), `GeneralSoundnessKernel.double_centered_distance_psd` ([`GeneralSoundnessKernel.lean#L292`](GeneralSoundnessKernel.lean#L292))

1. $G$ is positive semidefinite: for every $u \in \mathbb{R}^N$, $u^\top G u = \sum_{a=1}^d \big(\sum_{i=1}^N u_i \tilde{x}_{ia}\big)^2 \ge 0$.
2. Squared distances satisfy $q_{ij}(X) = G_{ii} + G_{jj} - 2G_{ij}$.
3. The centered Gram matrix equals the double-centered squared-distance matrix:
   $$G = -\frac{1}{2} J D J,$$
   and consequently $-\frac{1}{2} u^\top (J D J) u \ge 0$ for all $u \in \mathbb{R}^N$.

*Proof.* Since $\sum_{j=1}^N \tilde{x}_{ja} = 0$ for every coordinate $a$ when $N > 0$, every row sum of $G$ vanishes: $\sum_{j=1}^N G_{ij} = 0$. Summing $q_{ij} = G_{ii} + G_{jj} - 2G_{ij}$ over $j$ gives $\sum_{j=1}^N q_{ij} = N G_{ii} + \operatorname{tr}(G)$. Multiplying on the left by $J$ therefore yields $(JD)_{uv} = G_{uu} - \frac{1}{N}\operatorname{tr}(G) - 2G_{uv}$, whose row sum over $v$ is $N(G_{uu} - \frac{1}{N}\operatorname{tr}(G))$. Multiplying on the right by $J$ cancels $G_{uu} - \frac{1}{N}\operatorname{tr}(G)$ and leaves $(JDJ)_{ij} = -2G_{ij}$. $\square$

#### Step 4.1.3 Exact Distance Moments and Rank-$d$ Moment Inequalities

Let $C_{ab} := \sum_{i=1}^N \tilde{x}_{ia} \tilde{x}_{ib}$ be the $d \times d$ coordinate covariance matrix. Reordering finite sums gives the exact Frobenius identity
$$\sum_{i,j=1}^N G_{ij}^2 = \sum_{a,b=1}^d C_{ab}^2, \qquad \operatorname{tr}(G) = \sum_{i=1}^N G_{ii} = \sum_{a=1}^d C_{aa}.$$

**Lemma 4.5 (Rank-$d$ Trace-Frobenius Bound and Exact Distance Moments).**
*Lean anchors:* `GeneralSoundnessKernel.centered_gram_trace_sq_le` ([`GeneralSoundnessKernel.lean#L355`](GeneralSoundnessKernel.lean#L355)), `GeneralSoundnessKernel.sum_sqDist` ([`GeneralSoundnessKernel.lean#L369`](GeneralSoundnessKernel.lean#L369)), `GeneralSoundnessKernel.sum_sqDist_sq` ([`GeneralSoundnessKernel.lean#L421`](GeneralSoundnessKernel.lean#L421))

For any $X \in (\mathbb{R}^d)^N$:
1. $(\operatorname{tr} G)^2 \le d \sum_{i,j=1}^N G_{ij}^2 = d \operatorname{tr}(G^2)$.
2. If $N > 0$, the exact second and fourth pair-distance moments are
   $$\sum_{(i,j)\in\mathcal{P}_N} q_{ij}(X) = N \operatorname{tr}(G), \qquad \sum_{(i,j)\in\mathcal{P}_N} q_{ij}(X)^2 = N \sum_{i=1}^N G_{ii}^2 + (\operatorname{tr} G)^2 + 2 \operatorname{tr}(G^2).$$

*Proof.* By Cauchy–Schwarz over the $d$ diagonal entries of $C$, $(\operatorname{tr} G)^2 = (\sum_{a=1}^d C_{aa})^2 \le d \sum_{a=1}^d C_{aa}^2 \le d \sum_{a,b=1}^d C_{ab}^2 = d \sum_{i,j} G_{ij}^2$. For the moments, $2 \sum_{i<j} q_{ij} = \sum_{i,j} (G_{ii} + G_{jj} - 2G_{ij}) = 2N\operatorname{tr}(G)$ because row sums of $G$ vanish. Similarly, squaring $q_{ij} = G_{ii} + G_{jj} - 2G_{ij}$ and summing over all ordered pairs $(i,j)$ cancels all cross terms $\sum_{i,j} G_{ii} G_{ij} = \sum_{i,j} G_{jj} G_{ij} = 0$, leaving
$$2 \sum_{i<j} q_{ij}^2 = 2N \sum_{i=1}^N G_{ii}^2 + 2(\operatorname{tr} G)^2 + 4 \sum_{i,j} G_{ij}^2.$$
Dividing by $2$ and noting $\operatorname{tr}(G^2) = \sum_{i,j} G_{ij}^2$ (by symmetry of $G$) establishes the fourth-moment identity. $\square$

**Theorem 4.6 (Global and Edge-Overlap Rank-$d$ Distance Moment Inequalities).**
*Lean anchors:* `GeneralSoundnessKernel.rank_d_distance_moment_ineq` ([`GeneralSoundnessKernel.lean#L442`](GeneralSoundnessKernel.lean#L442)), `GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2` ([`GeneralSoundnessKernel.lean#L461`](GeneralSoundnessKernel.lean#L461)), `GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3` ([`GeneralSoundnessKernel.lean#L471`](GeneralSoundnessKernel.lean#L471)); `GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq` ([`GeneralSoundnessKernel.lean#L580`](GeneralSoundnessKernel.lean#L580)), `GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2` ([`GeneralSoundnessKernel.lean#L590`](GeneralSoundnessKernel.lean#L590)), `GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3` ([`GeneralSoundnessKernel.lean#L602`](GeneralSoundnessKernel.lean#L602))

For any $d > 0$, $N > 0$, and $X \in (\mathbb{R}^d)^N$:
1. **Global moment inequality:**
   $$\frac{2(d+1)}{d N^2} \left(\sum_{(i,j)\in\mathcal{P}_N} q_{ij}(X)\right)^2 \le \sum_{(i,j)\in\mathcal{P}_N} q_{ij}(X)^2.$$
   In particular, the coefficient is $\frac{3}{N^2}$ for $d = 2$ and $\frac{8}{3 N^2}$ for $d = 3$.
2. **Centered edge-overlap moment inequality:** Letting $\operatorname{ov}(e, f) := \lvert e \cap f \rvert \in \{0, 1, 2\}$ (`edgeOverlap e f`) be the number of shared endpoints of edges $e, f \in \mathcal{P}_N$,
   $$\sum_{e, f \in \mathcal{P}_N} \frac{d N \cdot \operatorname{ov}(e, f) - 2(d - 1)}{d N^2}\, q_e q_f \le \sum_{e \in \mathcal{P}_N} q_e^2.$$
   At $d = 2$ the weight simplifies to $\frac{N \cdot \operatorname{ov}(e, f) - 1}{N^2}$; at $d = 3$ it simplifies to $\frac{3 N \cdot \operatorname{ov}(e, f) - 4}{3 N^2}$.

*Proof.* Substituting $\operatorname{tr}(G^2) \ge \frac{1}{d}(\operatorname{tr} G)^2$ into Lemma 4.5 gives the intermediate bound
$$N \sum_{i=1}^N G_{ii}^2 + \left(1 + \frac{2}{d}\right)(\operatorname{tr} G)^2 \le \sum_{e \in \mathcal{P}_N} q_e^2.$$
For (1), Cauchy–Schwarz yields $N \sum_i G_{ii}^2 \ge (\operatorname{tr} G)^2$, so the left-hand side is at least $(2 + \frac{2}{d})(\operatorname{tr} G)^2 = \frac{2(d+1)}{d N^2} (N \operatorname{tr} G)^2 = \frac{2(d+1)}{d N^2} (\sum_e q_e)^2$.

For (2), express the overlap as an incidence Gram sum $\operatorname{ov}(e, f) = \sum_{i=1}^N \mathbf{1}_{i \in e}\mathbf{1}_{i \in f}$, so that
$$\sum_{e, f} \operatorname{ov}(e, f) q_e q_f = \sum_{i=1}^N \left(\sum_{e \ni i} q_e\right)^2 = \sum_{i=1}^N \left(\sum_{j=1}^N q_{ij}\right)^2 = \sum_{i=1}^N \big(N G_{ii} + \operatorname{tr} G\big)^2 = N^2 \sum_{i=1}^N G_{ii}^2 + 3 N (\operatorname{tr} G)^2.$$
Dividing by $N$ and subtracting $\frac{2(d-1)}{d N^2}(\sum_e q_e)^2 = \frac{2(d-1)}{d}(\operatorname{tr} G)^2$ reproduces $N \sum_i G_{ii}^2 + (1 + \frac{2}{d})(\operatorname{tr} G)^2$ identically, proving (2). $\square$

#### Step 4.1.4 Shor Lift Positivity and LP/SDP Dual / Farkas Soundness

**Proposition 4.7 (Shor Lift PSD).**
*Lean anchor:* `GeneralSoundnessKernel.shor_lift_psd` ([`GeneralSoundnessKernel.lean#L609`](GeneralSoundnessKernel.lean#L609))

For any $t \in \mathbb{R}$ and edge vector $\alpha : \mathcal{P}_N \to \mathbb{R}$,
$$0 \le \left(t + \sum_e \alpha_e q_e\right)^2 = t^2 + 2t \sum_e \alpha_e q_e + \sum_{e,f} \alpha_e \alpha_f (q_e q_f),$$
certifying that the lifted rank-1 block matrix $\begin{pmatrix} 1 & q^\top \\ q & q q^\top \end{pmatrix}$ is positive semidefinite.

Now consider a finite primal system in variables $z \in \mathbb{R}^\iota$ subject to linear inequalities $\sum_{i \in \iota} A_{ki} z_i \le b_k$ ($k \in \kappa$), affine PSD cone constraints $P_r(z) := P_{r,0} + \sum_{i \in \iota} z_i P_{r,i} \succeq 0$ ($r \in \gamma$, represented via `AffineCone`), and box bounds $\ell_i \le z_i \le u_i$ ($i \in \iota$). Given nonnegative linear multipliers $\mu_k \ge 0$ and outer-product dual factors $v_{r,f} \in \mathbb{R}^{\mathrm{size}(P_r)}$ ($f = 1, \dots, \mathrm{width}(r)$), define the dual residual and box-minimized Lagrangian dual value (`lpSdpDualValue`):
$$\mathrm{res}_i := c_i + \sum_{k \in \kappa} \mu_k A_{ki} - \sum_{r \in \gamma} \sum_{f=1}^{\mathrm{width}(r)} v_{r,f}^\top P_{r,i} v_{r,f},$$
$$\mathcal{D}(\mu, v; c) := -\sum_{k \in \kappa} \mu_k b_k - \sum_{r \in \gamma} \sum_{f=1}^{\mathrm{width}(r)} v_{r,f}^\top P_{r,0} v_{r,f} + \sum_{i \in \iota} \min\big(\mathrm{res}_i \ell_i,\ \mathrm{res}_i u_i\big).$$

**Theorem 4.8 (LP/SDP Dual Lower Bound and Farkas Infeasibility Soundness).**
*Lean anchors:* `GeneralSoundnessKernel.lp_sdp_dual_certificate_sound` ([`GeneralSoundnessKernel.lean#L670`](GeneralSoundnessKernel.lean#L670)), `GeneralSoundnessKernel.farkas_infeasibility_sound` ([`GeneralSoundnessKernel.lean#L714`](GeneralSoundnessKernel.lean#L714)), `GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual` ([`GeneralSoundnessKernel.lean#L726`](GeneralSoundnessKernel.lean#L726)), `GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual` ([`GeneralSoundnessKernel.lean#L740`](GeneralSoundnessKernel.lean#L740))

1. **Weak duality with box bounds:** If $\mu_k \ge 0$ and $z$ satisfies all linear, affine-cone, and box constraints, then
   $$\mathcal{D}(\mu, v; c) \le \sum_{i \in \iota} c_i z_i.$$
2. **Farkas infeasibility:** If $\mu_k \ge 0$ and $\mathcal{D}(\mu, v; 0) > 0$, then no feasible $z$ exists.
3. **Zero-residual specializations:** If $\mathrm{res}_i = 0$ for every $i \in \iota$, box bounds are unnecessary: $-\sum_k \mu_k b_k - \sum_{r,f} v_{r,f}^\top P_{r,0} v_{r,f} \le \sum_i c_i z_i$; and when $c \equiv 0$, strict positivity of this quantity refutes existence of any $z$ satisfying the linear and cone constraints.

*Proof.* For each $i$, if $\mathrm{res}_i \ge 0$ then $\mathrm{res}_i \ell_i \le \mathrm{res}_i z_i$, while if $\mathrm{res}_i \le 0$ then $\mathrm{res}_i u_i \le \mathrm{res}_i z_i$; hence $\min(\mathrm{res}_i \ell_i, \mathrm{res}_i u_i) \le \mathrm{res}_i z_i$. Summing over $i$ yields
$$\sum_i \min(\mathrm{res}_i \ell_i, \mathrm{res}_i u_i) \le \sum_i c_i z_i + \sum_k \mu_k \left(\sum_i A_{ki} z_i\right) - \sum_{r,f} v_{r,f}^\top \left(\sum_i z_i P_{r,i}\right) v_{r,f}.$$
By primal feasibility, $\sum_k \mu_k (\sum_i A_{ki} z_i) \le \sum_k \mu_k b_k$ and $\sum_{r,f} v_{r,f}^\top P_r(z) v_{r,f} = \sum_{r,f} v_{r,f}^\top P_{r,0} v_{r,f} + \sum_{r,f} v_{r,f}^\top (\sum_i z_i P_{r,i}) v_{r,f} \ge 0$. Combining these three inequalities gives $\mathcal{D}(\mu, v; c) \le \sum_i c_i z_i$. Setting $c \equiv 0$ immediately produces $0 < \mathcal{D}(\mu, v; 0) \le 0$, a contradiction; setting $\ell = u = z$ when $\mathrm{res}_i = 0$ removes box dependence. $\square$

#### Step 4.1.5 Combinatorial Weak-Edge and Vertex-Deletion Energy Budgets

For any pair potential $V : \mathbb{R} \to \mathbb{R}$ bounded below by $-1$ on $(0, \infty)$ and any threshold $\tau < 1$, define the set of **weak pairs** (`weakPairs V X τ`) by $\mathcal{W}(X, \tau) := \{p \in \mathcal{P}_N : V(r_p(X)) \ge -\tau\}$. For a deleted vertex subset $S \subseteq \{0, \dots, N-1\}$, partition $\mathcal{P}_N$ into **retained pairs** $\mathcal{R}(S) := \{p \in \mathcal{P}_N : p_1 \notin S \wedge p_2 \notin S\}$ and **incident pairs** $\mathcal{I}(S) := \mathcal{P}_N \setminus \mathcal{R}(S)$, with $\lvert \mathcal{R}(S) \rvert = \binom{N - \lvert S \rvert}{2}$ and $\lvert \mathcal{I}(S) \rvert = \binom{N}{2} - \binom{N - \lvert S \rvert}{2}$.

**Theorem 4.9 (Weak-Edge Count Bound and Vertex-Deletion Lower Bound).**
*Lean anchors:* `GeneralSoundnessKernel.unordered_pairs_card` ([`GeneralSoundnessKernel.lean#L766`](GeneralSoundnessKernel.lean#L766)), `GeneralSoundnessKernel.energy_ge_weak_edge_count` ([`GeneralSoundnessKernel.lean#L802`](GeneralSoundnessKernel.lean#L802)), `GeneralSoundnessKernel.weak_edge_count_le` ([`GeneralSoundnessKernel.lean#L809`](GeneralSoundnessKernel.lean#L809)), `GeneralSoundnessKernel.retained_pairs_card` ([`GeneralSoundnessKernel.lean#L830`](GeneralSoundnessKernel.lean#L830)), `GeneralSoundnessKernel.incident_pairs_card` ([`GeneralSoundnessKernel.lean#L839`](GeneralSoundnessKernel.lean#L839)), `GeneralSoundnessKernel.vertex_deletion_energy_lower_bound` ([`GeneralSoundnessKernel.lean#L847`](GeneralSoundnessKernel.lean#L847))

Suppose $V(r) \ge -1$ for all $r > 0$, $X$ is collision-free, and $\tau < 1$.
1. If $m \le \lvert \mathcal{W}(X, \tau) \rvert$, then
   $$-\frac{N(N-1)}{2} + m(1 - \tau) \le E(X).$$
   Consequently, whenever $E(X) \le U$, the number of weak pairs obeys $m(1 - \tau) \le \frac{N(N-1)}{2} + U$.
2. For any vertex subset $S$, if the retained energy satisfies $L \le \sum_{p \in \mathcal{R}(S)} V(r_p(X))$ and $m \le \lvert \{p \in \mathcal{I}(S) : V(r_p(X)) \ge -\tau\} \rvert$, then
   $$L - \big(\lvert \mathcal{I}(S) \rvert - m\big) - \tau m \le E(X).$$

*Proof.* On any finite index set $T$ with $f \ge -1$, split $T = W \sqcup R$ where $W = \{p \in T : f(p) \ge -\tau\}$. Then $\sum_{p \in T} f(p) \ge -\tau \lvert W \rvert - \lvert R \rvert = -\lvert T \rvert + \lvert W \rvert (1 - \tau) \ge -\lvert T \rvert + m(1 - \tau)$ since $1 - \tau > 0$ and $\lvert W \rvert \ge m$. Applying this to $T = \mathcal{P}_N$ gives (1); applying it to $T = \mathcal{I}(S)$ and adding $L \le \sum_{p \in \mathcal{R}(S)} V(r_p)$ gives (2). $\square$

---

### 4.2 Quantitative Rigidity, Sliced-Hessian Coercivity, and Uniqueness Assembly ([`GeneralRigidityUniqueness.lean`](GeneralRigidityUniqueness.lean))

Throughout this section, configurations are viewed as $N \times d$ matrices $X, Y \in \mathbb{R}^{N \times d}$ with Frobenius inner product and norm $\lVert A \rVert_F^2 := \sum_{i,j} A_{ij}^2 = \operatorname{tr}(A^\top A)$ (`frobSq`, `frobNorm`). A matrix $X$ is centered (`centered X`) if $\mathbf{1}_N^\top X = 0$; its $N \times N$ Gram matrix is $G(X) := X X^\top$ (`gram X`), and its squared-distance error against $Y$ is $\mathcal{E}_{\mathrm{dist}}(X, Y) := \sum_{(i,j)\in\mathcal{P}_N} (q_{ij}(X) - q_{ij}(Y))^2$ (`distanceError X Y`). We write $A \succeq a I$ (`gramLower a A`) to mean $v^\top A v \ge a \lVert v \rVert_2^2$ for all $v$.

#### Step 4.2.1 Projector Contraction and Gram–Distance Stability

**Lemma 4.10 (Orthogonal Projector Contraction and Gram Stability).**
*Lean anchors:* `GeneralRigidityUniqueness.projector_frobenius_contraction` ([`GeneralRigidityUniqueness.lean#L53`](GeneralRigidityUniqueness.lean#L53)), `GeneralRigidityUniqueness.gram_from_squared_distances` ([`GeneralRigidityUniqueness.lean#L122`](GeneralRigidityUniqueness.lean#L122)), `GeneralRigidityUniqueness.gram_frob_le_half_dist_sq` ([`GeneralRigidityUniqueness.lean#L159`](GeneralRigidityUniqueness.lean#L159)), `GeneralRigidityUniqueness.gram_diff_eq_sym_product` ([`GeneralRigidityUniqueness.lean#L176`](GeneralRigidityUniqueness.lean#L176))

1. For any symmetric idempotent matrix $P$ ($P^\top = P = P^2$) and any matrix $A$, $\lVert P A P \rVert_F^2 \le \lVert A \rVert_F^2$.
2. If $X$ and $Y$ are centered, then $G(X) = -\frac{1}{2} J D(X) J$ and
   $$\lVert G(X) - G(Y) \rVert_F^2 \le \frac{1}{4}\lVert D(X) - D(Y) \rVert_F^2 = \frac{1}{2}\,\mathcal{E}_{\mathrm{dist}}(X, Y).$$
3. With midpoint $M := \frac{1}{2}(X + Y)$, the Gram difference factors symmetrically as
   $$G(X) - G(Y) = M(X - Y)^\top + (X - Y)M^\top.$$

*Proof.* For (1), $\lVert P A \rVert_F^2 + \lVert (I - P) A \rVert_F^2 = \operatorname{tr}(A^\top P^2 A + A^\top (I-P)^2 A) = \operatorname{tr}(A^\top A) = \lVert A \rVert_F^2$, so left multiplication by $P$ contracts Frobenius norm; applying transpose and repeating gives $\lVert PAP \rVert_F^2 \le \lVert A \rVert_F^2$. For (2), $G(X) - G(Y) = -\frac{1}{2} J (D(X) - D(Y)) J$ and $J = I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^\top$ is symmetric idempotent, so (1) yields $\lVert G(X) - G(Y) \rVert_F^2 \le \frac{1}{4} \lVert D(X) - D(Y) \rVert_F^2 = \frac{1}{2}\mathcal{E}_{\mathrm{dist}}(X, Y)$ (the factor of $2$ accounts for each unordered pair appearing twice in $D$). Identity (3) is direct matrix algebra. $\square$

#### Step 4.2.2 Symmetrized Product Coercivity and Procrustes Spectral Bounds

**Lemma 4.11 (Symmetrized Outer-Product Lower Bound).**
*Lean anchor:* `GeneralRigidityUniqueness.sym_product_frobenius_lower` ([`GeneralRigidityUniqueness.lean#L241`](GeneralRigidityUniqueness.lean#L241))

If $M, D \in \mathbb{R}^{N \times d}$ satisfy $(M^\top D)^\top = M^\top D$ and $M^\top M \succeq \mu I_d$, then
$$\lVert M D^\top + D M^\top \rVert_F^2 = 2 \operatorname{tr}\big((M^\top M)(D^\top D)\big) + 2 \operatorname{tr}\big((M^\top D)^2\big) \ge 2\mu \lVert D \rVert_F^2.$$

*Proof.* Let $Z = M D^\top$. Using $(M^\top D)^\top = M^\top D$, cyclicity of the trace yields $\operatorname{tr}(Z^\top Z) = \operatorname{tr}((M^\top M)(D^\top D)) = \lVert M D^\top \rVert_F^2$ and $\operatorname{tr}(Z^2) = \operatorname{tr}((M^\top D)^2) = \lVert M^\top D \rVert_F^2 \ge 0$. Expanding $\lVert Z + Z^\top \rVert_F^2 = 2\operatorname{tr}(Z^\top Z) + 2\operatorname{tr}(Z^2)$ gives the exact identity. Finally, summing the quadratic bound $d_i^\top (M^\top M) d_i \ge \mu \lVert d_i \rVert_2^2$ over the rows $d_i$ of $D$ gives $\lVert D M^\top \rVert_F^2 = \lVert M D^\top \rVert_F^2 \ge \mu \lVert D \rVert_F^2$. $\square$

Next, suppose a centered reference $Y$ has full-rank covariance $Y^\top Y \succeq \lambda I_d$, and $X$ satisfies $\lVert G(X) - G(Y) \rVert_F \le \varepsilon < \lambda$.

**Theorem 4.12 (Quantitative Procrustes Spectral and Displacement Bounds).**
*Lean anchors:* `GeneralRigidityUniqueness.procrustes_configuration_gram_lower` ([`GeneralRigidityUniqueness.lean#L365`](GeneralRigidityUniqueness.lean#L365)), `GeneralRigidityUniqueness.procrustes_cross_gram_square_lower` ([`GeneralRigidityUniqueness.lean#L389`](GeneralRigidityUniqueness.lean#L389)), `GeneralRigidityUniqueness.procrustes_cross_gram_lower` ([`GeneralRigidityUniqueness.lean#L422`](GeneralRigidityUniqueness.lean#L422)), `GeneralRigidityUniqueness.procrustes_midpoint_gram_lower` ([`GeneralRigidityUniqueness.lean#L474`](GeneralRigidityUniqueness.lean#L474)), `GeneralRigidityUniqueness.procrustes_displacement_bound` ([`GeneralRigidityUniqueness.lean#L490`](GeneralRigidityUniqueness.lean#L490))

Assume $Y^\top Y \succeq \lambda I_d$ and $\lVert G(X) - G(Y) \rVert_F \le \varepsilon < \lambda$. Then:
1. **Configuration Gram lower bound:** $X^\top X \succeq (\lambda - \varepsilon) I_d$.
2. **Cross-Gram square bound:** If $C := X^\top Y$ is symmetric, then $C^2 = Y^\top G(X) Y \succeq \lambda(\lambda - \varepsilon) I_d$.
3. **Cross-Gram and midpoint bounds:** If additionally $C = X^\top Y \succeq 0$ (positive semidefinite), then
   $$X^\top Y \succeq \sqrt{\lambda(\lambda - \varepsilon)}\, I_d \succeq (\lambda - \varepsilon) I_d, \qquad M^\top M \succeq (\lambda - \varepsilon) I_d.$$
4. **Quantitative displacement bound:** Under $X^\top Y \succeq 0$,
   $$2(\lambda - \varepsilon)\lVert X - Y \rVert_F^2 \le \lVert G(X) - G(Y) \rVert_F^2 \le \varepsilon^2.$$
   Hence for any $R \ge 0$ satisfying $\varepsilon^2 \le 2 R^2 (\lambda - \varepsilon)$, we have $\lVert X - Y \rVert_F \le R$.

*Proof.* For any $v \in \mathbb{R}^d$, set $u = Yv$. From $\lambda \lVert v \rVert^2 \le \lVert u \rVert^2$ and Cauchy–Schwarz $\lVert u \rVert^4 = (v^\top Y^\top u)^2 \le \lVert v \rVert^2 \lVert Y^\top u \rVert^2$, we obtain $\lVert Y^\top u \rVert^2 \ge \lambda \lVert u \rVert^2$. Since $\lvert u^\top (G(X) - G(Y)) u \rvert \le \lVert G(X) - G(Y) \rVert_F \lVert u \rVert^2 \le \varepsilon \lVert u \rVert^2$ and $u^\top G(X) u = \lVert X^\top Y v \rVert^2$, it follows that
$$\lVert X^\top Y v \rVert^2 \ge (\lambda - \varepsilon) \lVert Y v \rVert^2 \ge \lambda(\lambda - \varepsilon) \lVert v \rVert^2.$$
Since $\varepsilon < \lambda$, $X^\top Y$ is injective and therefore invertible on $\mathbb{R}^d$. Writing an arbitrary $z \in \mathbb{R}^d$ as $z = X^\top Y v$, Cauchy–Schwarz on $\lVert z \rVert^2 = \langle Xz, Yv \rangle$ gives $\lVert z \rVert^4 \le \lVert Xz \rVert^2 \lVert Yv \rVert^2 \le \lVert Xz \rVert^2 \frac{\lVert z \rVert^2}{\lambda - \varepsilon}$, yielding (1). Symmetry of $C = X^\top Y$ gives $C^2 = C^\top C = Y^\top X X^\top Y = Y^\top G(X) Y$ and (2). When $C \succeq 0$, the spectral theorem diagonalizes $C = U \operatorname{diag}(\sigma_i) U^\top$ with $\sigma_i \ge 0$; each eigenvalue obeys $\sigma_i^2 \ge \lambda(\lambda - \varepsilon)$, so $\sigma_i \ge \sqrt{\lambda(\lambda - \varepsilon)} \ge \lambda - \varepsilon$. Since $M^\top M = \frac{1}{4}(X^\top X + Y^\top Y + 2 X^\top Y)$, averaging the lower bounds yields $M^\top M \succeq (\lambda - \varepsilon) I_d$. Finally, $(M^\top (X - Y))^\top = M^\top (X - Y)$ follows from symmetry of $X^\top Y$, so Lemma 4.10(3) and Lemma 4.11 yield (4). $\square$

#### Step 4.2.3 Existence and First-Order Optimality of Orthogonal Procrustes Alignment

Define the Procrustes score $s(Q) := \operatorname{tr}(Q^\top X^\top Y)$ (`procrustesScore X Y Q`) on $O(d)$.

**Theorem 4.13 (Procrustes Existence, PSD Cross-Gram, Rigid Slice, and Global Error Bound).**
*Lean anchors:* `GeneralRigidityUniqueness.orthogonal_group_isCompact` ([`GeneralRigidityUniqueness.lean#L556`](GeneralRigidityUniqueness.lean#L556)), `GeneralRigidityUniqueness.exists_orthogonal_procrustes` ([`GeneralRigidityUniqueness.lean#L576`](GeneralRigidityUniqueness.lean#L576)), `GeneralRigidityUniqueness.procrustes_cross_posSemidef` ([`GeneralRigidityUniqueness.lean#L672`](GeneralRigidityUniqueness.lean#L672)), `GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions` ([`GeneralRigidityUniqueness.lean#L701`](GeneralRigidityUniqueness.lean#L701)), `GeneralRigidityUniqueness.procrustes_gram_bound` ([`GeneralRigidityUniqueness.lean#L718`](GeneralRigidityUniqueness.lean#L718)), `GeneralRigidityUniqueness.procrustes_displacement_le_gram_error` ([`GeneralRigidityUniqueness.lean#L731`](GeneralRigidityUniqueness.lean#L731))

1. $O(d)$ is compact (a closed subset of $[-1, 1]^{d \times d}$), so there exists $Q \in O(d)$ maximizing $s(Q)$.
2. For any maximizer $Q \in O(d)$, the aligned cross-Gram matrix $C := (XQ)^\top Y$ is **symmetric positive semidefinite** ($C \succeq 0$).
3. If $X$ and $Y$ are centered, then $D := XQ - Y$ lies in the **rigid slice** at $Y$ ($\mathbf{1}_N^\top D = 0$ and $(D^\top Y)^\top = D^\top Y$) and minimizes $\lVert XR - Y \rVert_F^2$ over all $R \in O(d)$.
4. **Small-perturbation bound:** If $Y^\top Y \succeq \lambda I_d$, $\lVert G(X) - G(Y) \rVert_F \le D_{\max} < \lambda$, and $D_{\max}^2 \le 2\varepsilon^2(\lambda - D_{\max})$, then $\lVert XQ - Y \rVert_F \le \varepsilon$.
5. **Unconditional global bound:** For *every* $\lambda > 0$ (without assuming $D_{\max} < \lambda$),
   $$\lVert XQ - Y \rVert_F \le \frac{\lVert G(X) - G(Y) \rVert_F}{\sqrt{\lambda / 2}}.$$

*Proof.* To prove $C \succeq 0$ without invoking polar decomposition, note that maximality of $Q$ implies $\operatorname{tr}(R C) \le \operatorname{tr}(C)$ for all $R \in O(d)$ (substituting $Q R^\top \in O(d)$).
- *Symmetry:* For any $i \neq j$, consider the Givens rotation $R(t) = I_d + (\cos t - 1)P + \sin t\,S \in O(d)$, where $P = E_{ii} + E_{jj}$ and $S = E_{ij} - E_{ji}$. The smooth function $f(t) = \operatorname{tr}(R(t)C)$ achieves a local maximum at $t = 0$, so $0 = f'(0) = \operatorname{tr}(SC) = C_{ji} - C_{ij}$.
- *Positive semidefiniteness:* For any nonzero $v \in \mathbb{R}^d$, consider the Householder reflection $R_v = I_d - \frac{2}{\lVert v \rVert^2} v v^\top \in O(d)$. Maximality gives $\operatorname{tr}(C) - \frac{2}{\lVert v \rVert^2} v^\top C v = \operatorname{tr}(R_v C) \le \operatorname{tr}(C)$, hence $v^\top C v \ge 0$.

Part (3) follows because $\lVert XR - Y \rVert_F^2 = \lVert X \rVert_F^2 + \lVert Y \rVert_F^2 - 2 s(R)$ and $(D^\top Y)^\top = ((XQ)^\top Y - Y^\top Y)^\top = D^\top Y$. Part (4) applies Theorem 4.12(4) to $XQ$ (since $G(XQ) = G(X)$). For (5), because $(XQ)^\top (XQ) \succeq 0$ and $(XQ)^\top Y \succeq 0$ unconditionally, the midpoint $M = \frac{1}{2}(XQ + Y)$ always satisfies $M^\top M = \frac{1}{4}((XQ)^\top XQ + Y^\top Y + 2(XQ)^\top Y) \succeq \frac{\lambda}{4} I_d$, so Lemma 4.11 gives $\frac{\lambda}{2} \lVert XQ - Y \rVert_F^2 \le \lVert G(X) - G(Y) \rVert_F^2$. $\square$

Combining centering (`centered_center`, `gram_center`), Lemma 4.10(2), and Theorem 4.13 yields the gluing theorems:

**Corollary 4.14 (Procrustes Gluing from Gram or Distance Error).**
*Lean anchors:* `GeneralRigidityUniqueness.centered_center` ([`GeneralRigidityUniqueness.lean#L778`](GeneralRigidityUniqueness.lean#L778)), `GeneralRigidityUniqueness.gram_center` ([`GeneralRigidityUniqueness.lean#L780`](GeneralRigidityUniqueness.lean#L780)), `GeneralRigidityUniqueness.procrustes_glue_of_gram_bound` ([`GeneralRigidityUniqueness.lean#L789`](GeneralRigidityUniqueness.lean#L789)), `GeneralRigidityUniqueness.congruent_collisionFree` ([`GeneralRigidityUniqueness.lean#L820`](GeneralRigidityUniqueness.lean#L820)), `GeneralRigidityUniqueness.procrustes_glue_of_distance_bound` ([`GeneralRigidityUniqueness.lean#L831`](GeneralRigidityUniqueness.lean#L831)), `GeneralRigidityUniqueness.pairEnergy_symmetryInvariant` ([`GeneralRigidityUniqueness.lean#L852`](GeneralRigidityUniqueness.lean#L852))

Let $Y$ be centered with $Y^\top Y \succeq \lambda I_d$, and let $0 \le D_{\max} < \lambda$, $R \ge 0$ satisfy $D_{\max}^2 \le 2 R^2 (\lambda - D_{\max})$. If there exists $\sigma \in S_N$ such that either $\lVert G(\mathrm{center}(\sigma X)) - G(Y) \rVert_F \le D_{\max}$ or $\mathcal{E}_{\mathrm{dist}}(\sigma X, Y) \le 2 D_{\max}^2$, then there exists $Z \in \mathbb{R}^{N \times d}$ such that
$$X \cong Z, \qquad \mathrm{rigidSlice}(Y, Z - Y), \qquad \lVert Z - Y \rVert_F \le R.$$
Moreover, congruence preserves `CollisionFree` and any radial pair energy `pairEnergy` is `SymmetryInvariant`.

#### Step 4.2.4 Sliced-Hessian Integral Coercivity and Gershgorin Positivity

To prove strict local minimality of $Y$ on the rigid-slice ball of radius $R$, partition $[0, 1]$ into $K > 0$ uniform slices $[t_k, t_{k+1}]$ where $t_k := k/K$ (`sliceEndpoint K k`), with integrated Taylor weights (`sliceWeight K k`)
$$w_k := \int_{k/K}^{(k+1)/K} (1 - t)\,dt = \frac{2K - 2k - 1}{2 K^2} \qquad (0 \le k < K).$$
Given symmetric slice matrices $H_0, \dots, H_{K-1} \in \mathbb{R}^{m \times m}$, define the **integrated Hessian**
$$\bar{H} := \sum_{k=0}^{K-1} w_k H_k \qquad (\texttt{integratedHessian K H}),$$
and for any symmetric $A \in \mathbb{R}^{m \times m}$ define the row-wise **Gershgorin margin** (`gershgorinMargin A i`)
$$g_i(A) := A_{ii} - \sum_{j \neq i} \lvert A_{ij} \rvert.$$

**Theorem 4.15 (Taylor Integral Coercivity, Gershgorin Positivity, and Strict Local Minimality).**
*Lean anchors:* `GeneralRigidityUniqueness.taylor_second_order_integral_remainder` ([`GeneralRigidityUniqueness.lean#L883`](GeneralRigidityUniqueness.lean#L883)), `GeneralRigidityUniqueness.taylor_second_order_integral_coercivity` ([`GeneralRigidityUniqueness.lean#L940`](GeneralRigidityUniqueness.lean#L940)), `GeneralRigidityUniqueness.gershgorin_lower_bound` ([`GeneralRigidityUniqueness.lean#L965`](GeneralRigidityUniqueness.lean#L965)), `GeneralRigidityUniqueness.gershgorin_posDef` ([`GeneralRigidityUniqueness.lean#L1004`](GeneralRigidityUniqueness.lean#L1004)), `GeneralRigidityUniqueness.sliced_hessian_integral_coercivity` ([`GeneralRigidityUniqueness.lean#L1046`](GeneralRigidityUniqueness.lean#L1046)), `GeneralRigidityUniqueness.sliced_hessian_strict_minimum` ([`GeneralRigidityUniqueness.lean#L1074`](GeneralRigidityUniqueness.lean#L1074))

1. **One-dimensional Taylor integral remainder:** If $f$ is twice differentiable on $[0, 1]$ with $f''$ continuous on $[0, 1]$, then integration by parts yields $\int_0^1 (1 - t) f''(t)\,dt = f(1) - f(0) - f'(0)$. If $f'(0) = 0$ and $c_k \le f''(t)$ on $[t_k, t_{k+1}]$, then $\sum_{k=0}^{K-1} w_k c_k \le f(1) - f(0)$.
2. **Gershgorin quadratic lower bound:** For any symmetric $A \in \mathbb{R}^{m \times m}$ and $v \in \mathbb{R}^m$,
   $$\sum_{i=1}^m g_i(A) v_i^2 \le v^\top A v.$$
   Consequently, if $g_i(A) > 0$ for all $i$, then $A$ is strictly positive definite ($A \succ 0$).
3. **Sliced-Hessian strict local minimum:** Let `cert : SlicedHessianCertificate E Y R K basis` ($K > 0$) and assume $Y$ is stationary for $E$. Then for every $D$ in the rigid slice at $Y$ with $D = \sum_{a=1}^m c_a B_a$ and $\lVert D \rVert_F \le R$,
   $$c^\top \bar{H} c \le E(Y + D) - E(Y).$$
   In particular, whenever $0 < \lVert D \rVert_F \le R$, we have $c \neq 0$, hence $E(Y) < E(Y + D)$.

*Proof.* For (2), for every $i \neq j$, the AM–GM bound $\lvert v_i \rvert \lvert v_j \rvert \le \frac{1}{2}(v_i^2 + v_j^2)$ implies $-\lvert A_{ij} \rvert \frac{v_i^2 + v_j^2}{2} \le A_{ij} v_i v_j$; summing over all $(i, j)$ and using $\lvert A_{ij} \rvert = \lvert A_{ji} \rvert$ yields $\sum_i g_i(A) v_i^2 \le v^\top A v$. For (3), the Fréchet Taylor formula along $t \mapsto Y + tD$ together with $DE(Y)[D] = 0$ gives
$$E(Y + D) - E(Y) = \int_0^1 (1 - t)\, D^2 E(Y + tD)[D, D]\, dt = \sum_{k=0}^{K-1} \int_{t_k}^{t_{k+1}} (1 - t)\, D^2 E(Y + tD)[D, D]\, dt \ge \sum_{k=0}^{K-1} w_k (c^\top H_k c) = c^\top \bar{H} c.$$
Since $\bar{H}$ is symmetric with positive Gershgorin margins, (2) gives $c^\top \bar{H} c > 0$ whenever $D \neq 0$ (which forces $c \neq 0$). $\square$

#### Step 4.2.5 Global Optimality and Uniqueness Assembly

**Theorem 4.16 (Global Optimality and Uniqueness Assembly).**
*Lean anchors:* `GeneralRigidityUniqueness.isOpen_collisionFree` ([`GeneralRigidityUniqueness.lean#L1091`](GeneralRigidityUniqueness.lean#L1091)), `GeneralRigidityUniqueness.congruent_globalMinimizer` ([`GeneralRigidityUniqueness.lean#L1107`](GeneralRigidityUniqueness.lean#L1107)), `GeneralRigidityUniqueness.global_minimizer_stationary` ([`GeneralRigidityUniqueness.lean#L1112`](GeneralRigidityUniqueness.lean#L1112)), `GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly` ([`GeneralRigidityUniqueness.lean#L1135`](GeneralRigidityUniqueness.lean#L1135)), `GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing` ([`GeneralRigidityUniqueness.lean#L1158`](GeneralRigidityUniqueness.lean#L1158))

Let $Y$ be collision-free and stationary for a symmetry-invariant energy $E$, equipped with a `SlicedHessianCertificate E Y R K basis` ($K > 0$), a sublevel cap $E(Y) \le U$, and a weak-graph classifier $X \mapsto \mathcal{G}(X) \in \mathcal{E}_{\mathrm{excl}} \cup \{\mathcal{G}^*\}$ on $\{X \text{ collision-free} : E(X) \le U\}$.
1. **Direct sublevel gluing (`global_optimality_and_uniqueness_assembly`):** Suppose every collision-free $X$ with $E(X) \le U$ and $\mathcal{G}(X) \in \mathcal{E}_{\mathrm{excl}}$ satisfies $E(X) > U$ (contradiction), and every collision-free $X$ with $E(X) \le U$ and $\mathcal{G}(X) = \mathcal{G}^*$ glues to a congruent $Z$ with $\mathrm{rigidSlice}(Y, Z - Y)$ and $\lVert Z - Y \rVert_F \le R$. Then
   $$\mathrm{GlobalMinimizer}(E, Y) \;\wedge\; \Big(\forall X,\ \mathrm{GlobalMinimizer}(E, X) \iff X \cong Y\Big).$$
2. **Stationary gluing (`global_optimality_and_uniqueness_of_stationary_gluing`):** If exclusion and gluing are established only for *stationary* collision-free configurations in $\{E \le U\}$, and additionally a global minimizer exists ($\exists X_0,\ \mathrm{GlobalMinimizer}(E, X_0)$) and $E$ is differentiable on $\{X \text{ collision-free} : E(X) \le U\}$, then the same global optimality and uniqueness conclusion holds.

*Proof.* First, $\{X : \mathrm{CollisionFree}(X)\}$ is a finite intersection of open sets $\{q_{ij}(X) > 0\}$, hence open (`isOpen_collisionFree`); therefore every differentiable global minimizer is a local minimizer on an open set and satisfies $DE(X) = 0$ (`global_minimizer_stationary`). In (1), take any collision-free $X$ with $E(X) \le E(Y) \le U$. Exclusion rules out $\mathcal{G}(X) \in \mathcal{E}_{\mathrm{excl}}$, so $\mathcal{G}(X) = \mathcal{G}^*$ and gluing yields $Z \cong X$ in the rigid-slice ball of radius $R$ around $Y$. By symmetry invariance $E(Z) = E(X) \le E(Y)$; if $Z \neq Y$, Theorem 4.15(3) gives $E(Y) < E(Z)$, a contradiction. Hence $Z = Y$ and $X \cong Y$. In particular, no collision-free $X$ can have $E(X) < E(Y)$ (else $X \cong Y$ would imply $E(X) = E(Y)$), proving $Y$ is a global minimizer and every global minimizer is congruent to $Y$. In (2), apply the same argument to any global minimizer $X$ (which is stationary by `global_minimizer_stationary`) to get $X \cong Y$; instantiating at $X_0$ transfers global minimality from $X_0$ to $Y$ via `congruent_globalMinimizer`. $\square$

---

### 4.3 Morse Clusters: Tetrahedron Optimality and the $N=8$ Structural Phase Transition ([`MorseSeparationAndTransition.lean`](MorseSeparationAndTransition.lean))

#### Step 4.3.1 Pair-Potential Geometry, Squared-Distance Convexity, and Exponential Bounds

Recall $u_\rho(r) = e^{\rho(1 - r)}$ and $V_\rho(r) = (u_\rho(r) - 1)^2 - 1$.

**Proposition 4.17 (Morse Pair Analysis and Convexity in Squared Distance).**
*Lean anchors:* `MorseSeparationAndTransition.morsePair_ge_neg_one` ([`MorseSeparationAndTransition.lean#L31`](MorseSeparationAndTransition.lean#L31)), `MorseSeparationAndTransition.morsePair_eq_neg_one_iff` ([`MorseSeparationAndTransition.lean#L35`](MorseSeparationAndTransition.lean#L35)), `MorseSeparationAndTransition.morsePair_strictAntiOn` ([`MorseSeparationAndTransition.lean#L50`](MorseSeparationAndTransition.lean#L50)), `MorseSeparationAndTransition.morsePair_strictMonoOn` ([`MorseSeparationAndTransition.lean#L59`](MorseSeparationAndTransition.lean#L59)), `MorseSeparationAndTransition.morseU_sq_hasDerivAt` ([`MorseSeparationAndTransition.lean#L75`](MorseSeparationAndTransition.lean#L75)), `MorseSeparationAndTransition.morseU_sq_second_deriv` ([`MorseSeparationAndTransition.lean#L94`](MorseSeparationAndTransition.lean#L94)), `MorseSeparationAndTransition.morseU_sq_second_deriv_pos` ([`MorseSeparationAndTransition.lean#L102`](MorseSeparationAndTransition.lean#L102)), `MorseSeparationAndTransition.morseU_sq_strictConvexOn` ([`MorseSeparationAndTransition.lean#L108`](MorseSeparationAndTransition.lean#L108))

For all $\rho > 0$:
1. $V_\rho(r) \ge -1$ for all $r \in \mathbb{R}$, with equality if and only if $r = 1$.
2. $V_\rho$ is strictly decreasing on $(0, 1]$ and strictly increasing on $[1, \infty)$.
3. As a function of squared distance $q > 0$, $\phi_\rho(q) := u_\rho(\sqrt{q}) = e^{\rho(1 - \sqrt{q})}$ has exact first and second derivatives
   $$\phi_\rho'(q) = -\frac{\rho}{2\sqrt{q}}\, u_\rho(\sqrt{q}), \qquad \phi_\rho''(q) = \frac{\rho(\rho\sqrt{q} + 1)}{4 q^{3/2}}\, u_\rho(\sqrt{q}) > 0.$$
   Hence $q \mapsto u_\rho(\sqrt{q})$ is strictly convex on $(0, \infty)$.

**Lemma 4.18 (Exponential Taylor Sandwich Bounds).**
*Lean anchors:* `MorseSeparationAndTransition.exp_taylor_lower_bound` ([`MorseSeparationAndTransition.lean#L129`](MorseSeparationAndTransition.lean#L129)), `MorseSeparationAndTransition.exp_taylor_upper_bound` ([`MorseSeparationAndTransition.lean#L133`](MorseSeparationAndTransition.lean#L133))

For any $M \in \mathbb{N}$ and $y \ge 0$,
$$0 \le e^y - \sum_{j=0}^{M} \frac{y^j}{j!}; \qquad \text{if additionally } y \le \frac{1}{2}, \quad e^y - \sum_{j=0}^{M} \frac{y^j}{j!} \le \frac{2 y^{M+1}}{(M+1)!}.$$
More generally, for $\lvert y \rvert \le 1$ and $n > 0$, $\left\lvert e^y - \sum_{j=0}^{n-1} \frac{y^j}{j!} \right\rvert \le \frac{2 \lvert y \rvert^n}{n!}$ (used internally with $n = 7$ to certify the $N = 8$ witness energies).

#### Step 4.3.2 Exact Unconditional 3D Four-Particle Global Minimizer

**Theorem 4.19 (Exact Global Optimality and Uniqueness of the Unit Regular Tetrahedron).**
*Lean anchors:* `MorseSeparationAndTransition.morse4_global_min_and_unique` ([`MorseSeparationAndTransition.lean#L161`](MorseSeparationAndTransition.lean#L161)), `MorseSeparationAndTransition.morse4_tetrahedron_attains` ([`MorseSeparationAndTransition.lean#L204`](MorseSeparationAndTransition.lean#L204))

For every $\rho > 0$ and every configuration $X \in (\mathbb{R}^3)^4$ (no collision-freeness hypothesis required):
$$E_{3,4}^{\mathrm{M}}(\rho; X) \ge -6, \qquad E_{3,4}^{\mathrm{M}}(\rho; X) = -6 \iff \forall i \neq j,\ \sqrt{q_{ij}(X)} = 1.$$
Equality is attained by the collision-free alternating-cube regular tetrahedron (`morse4Tetrahedron`)
$$X_{\mathrm{tet}} = \frac{1}{\sqrt{2}}\Big\{(0,0,0),\ (0,1,1),\ (1,0,1),\ (1,1,0)\Big\} \subset \mathbb{R}^3.$$

*Proof.* Since $\lvert \mathcal{P}_4 \rvert = 6$, we have $E_{3,4}^{\mathrm{M}}(\rho; X) + 6 = \sum_{(i,j)\in\mathcal{P}_4} (V_\rho(r_{ij}) + 1)$. Each summand is nonnegative by Proposition 4.17(1), so the sum is nonnegative and vanishes if and only if every pair satisfies $V_\rho(r_{ij}) = -1$, i.e., $r_{ij} = 1$. For $X_{\mathrm{tet}}$, every distinct pair differs in exactly two coordinates by $\pm 1/\sqrt{2}$, giving $q_{ij}(X_{\mathrm{tet}}) = 2 \cdot (1/2) = 1 > 0$. $\square$

#### Step 4.3.3 Morse Sublevel Star Budget and First-Order Stationary Conditions

**Theorem 4.20 (Morse Star Budget, Virial Identity, and Axial Force Balance).**
*Lean anchors:* `MorseSeparationAndTransition.morse_sublevel_star_budget_rmin` ([`MorseSeparationAndTransition.lean#L254`](MorseSeparationAndTransition.lean#L254)), `MorseSeparationAndTransition.morse_stationary_virial_zero` ([`MorseSeparationAndTransition.lean#L341`](MorseSeparationAndTransition.lean#L341)), `MorseSeparationAndTransition.morse_stationary_axial_force_balance` ([`MorseSeparationAndTransition.lean#L352`](MorseSeparationAndTransition.lean#L352))

Define the Morse force factor $\gamma_\rho(r) := \frac{u_\rho(r)^2 - u_\rho(r)}{r}$ (`morseGamma`).
1. **Sublevel star budget:** If $E_{d,N}^{\mathrm{M}}(\rho; X) \le U$ and deleting particle $i$ leaves retained energy at least $L_{\mathrm{prev}}$, then for every $j \neq i$,
   $$V_\rho(r_{ij}(X)) \le (N - 1) + U - L_{\mathrm{prev}} - 1 = U - L_{\mathrm{prev}} + N - 2.$$
2. **Virial identity:** If $\rho > 0$ and $X$ is collision-free and stationary for $E_{d,N}^{\mathrm{M}}(\rho; \cdot)$, then
   $$\sum_{(i,j) \in \mathcal{P}_N} r_{ij}(X) \Big(u_\rho(r_{ij}(X))^2 - u_\rho(r_{ij}(X))\Big) = 0.$$
3. **Axial force balance:** Under the same hypotheses, for every $i \neq j$,
   $$\gamma_\rho(r_{ij}) r_{ij}^2 + \sum_{k \notin \{i, j\}} \gamma_\rho(r_{ik}) \langle x_j - x_i,\ x_k - x_i \rangle = 0.$$

*Proof.* For (1), split $E_{d,N}^{\mathrm{M}}(\rho; X) = E_{\mathrm{ret}}(\{i\}) + V_\rho(r_{ij}) + \sum_{k \notin \{i,j\}} V_\rho(r_{ik})$. The final sum contains $N - 2$ terms each $\ge -1$, so $U \ge L_{\mathrm{prev}} + V_\rho(r_{ij}) - (N - 2)$. For (2) and (3), differentiating $t \mapsto E_{d,N}^{\mathrm{M}}(\rho; X + tD)$ at $t = 0$ using $V_\rho'(r) = -2\rho(u_\rho(r)^2 - u_\rho(r))$ and $\left.\frac{d}{dt}\right|_{t=0} \sqrt{q_{ij}(X + tD)} = \frac{1}{r_{ij}}\langle x_j - x_i, d_j - d_i \rangle$ yields the general directional stationarity condition (for $\rho > 0$)
$$\sum_{(a,b) \in \mathcal{P}_N} \gamma_\rho(r_{ab}) \langle x_b - x_a,\ d_b - d_a \rangle = 0.$$
Setting $D = X$ (radial dilation) gives $\langle x_b - x_a, x_b - x_a \rangle = r_{ab}^2$ and hence the virial identity (2). Setting $D_k = \delta_{ki}(x_j - x_i)$ (translating particle $i$ along the bond axis $x_j - x_i$) annihilates all pairs in $\mathcal{R}(\{i\})$ and yields $-\sum_{k \neq i} \gamma_\rho(r_{ik}) \langle x_k - x_i, x_j - x_i \rangle = 0$; separating $k = j$ produces (3). $\square$

#### Step 4.3.4 Certified $N=8$ $\mathrm{D}_{2d}$ vs. $\mathrm{C}_s$ Competition, Crossover, and Structural Phase Transition

Define the two explicit eight-particle rational witnesses `Y_D2d_3` and `Y_Cs_6` in $(\mathbb{R}^3)^8$ on the coordinate grid $10^{-8}$, derived from the landscape survey coordinates of the $\mathrm{D}_{2d}$ isomer at $\rho = 3$ and the $\mathrm{C}_s$ isomer at $\rho = 6$.

To certify their exact Morse energies inside Lean's kernel without floating-point arithmetic, each squared distance is represented as an exact integer numerator $q_{\mathrm{num}} / 10^{16}$ (`sqNumerator`), bracketed by integer square roots
$$r_{ij} \in \left[\frac{\lfloor \sqrt{q_{\mathrm{num}}} \rfloor}{10^8},\ \frac{\lfloor \sqrt{q_{\mathrm{num}}} \rfloor + 1}{10^8}\right].$$
To keep Taylor arguments inside $[-1, 1]$, the exponent $\rho(1 - r)$ is reduced by a factor of $8$: $y = \rho(1 - r)/8$, evaluated via the degree-6 Taylor polynomial $\sum_{j=0}^6 y^j / j!$ with remainder bound $2\lvert y \rvert^7 / 5040$, raised to the 8th power via $e^{8y} = (e^y)^8$, mapped through $u \mapsto (u - 1)^2 - 1$, and outwardly rounded to the grid $10^{-6}$ before summing over all $\binom{8}{2} = 28$ pairs. Kernel evaluation (`decide +kernel`) certifies the four two-sided energy intervals:

| Configuration | Range $\rho = 3$ Certified Interval | Range $\rho = 6$ Certified Interval |
|---|---|---|
| `Y_D2d_3` ($\mathrm{D}_{2d}$ witness) | $[-22.042914,\ -22.042886]$ | $[-18.087146,\ -18.087106]$ |
| `Y_Cs_6` ($\mathrm{C}_s$ witness) | $[-21.301628,\ -21.301596]$ | $[-19.327456,\ -19.327400]$ |

**Theorem 4.21 (Morse $N=8$ Energy Reversal, Crossover, Non-Congruence, and Conditional Phase Transition).**
*Lean anchors:* `MorseSeparationAndTransition.morse8_witnesses_collisionFree` ([`MorseSeparationAndTransition.lean#L441`](MorseSeparationAndTransition.lean#L441)), `MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound` ([`MorseSeparationAndTransition.lean#L629`](MorseSeparationAndTransition.lean#L629)), `MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound` ([`MorseSeparationAndTransition.lean#L632`](MorseSeparationAndTransition.lean#L632)), `MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs` ([`MorseSeparationAndTransition.lean#L635`](MorseSeparationAndTransition.lean#L635)), `MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d` ([`MorseSeparationAndTransition.lean#L639`](MorseSeparationAndTransition.lean#L639)), `MorseSeparationAndTransition.exists_morse8_energy_crossover` ([`MorseSeparationAndTransition.lean#L648`](MorseSeparationAndTransition.lean#L648)), `MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs` ([`MorseSeparationAndTransition.lean#L705`](MorseSeparationAndTransition.lean#L705)), `MorseSeparationAndTransition.morse8_structural_phase_transition` ([`MorseSeparationAndTransition.lean#L720`](MorseSeparationAndTransition.lean#L720))

1. **Collision-freeness and upper bounds:** Both `Y_D2d_3` and `Y_Cs_6` are collision-free, with
   $$E_{3,8}^{\mathrm{M}}(3; Y_{\mathrm{D}_{2d}, 3}) < -22.0428, \qquad E_{3,8}^{\mathrm{M}}(6; Y_{\mathrm{C}_s, 6}) < -19.3273.$$
2. **Strict energy reversal and crossover:**
   $$E_{3,8}^{\mathrm{M}}(3; Y_{\mathrm{D}_{2d}, 3}) < E_{3,8}^{\mathrm{M}}(3; Y_{\mathrm{C}_s, 6}) \qquad \text{and} \qquad E_{3,8}^{\mathrm{M}}(6; Y_{\mathrm{C}_s, 6}) < E_{3,8}^{\mathrm{M}}(6; Y_{\mathrm{D}_{2d}, 3}).$$
   Since $\rho \mapsto E_{3,8}^{\mathrm{M}}(\rho; Y_{\mathrm{D}_{2d}, 3}) - E_{3,8}^{\mathrm{M}}(\rho; Y_{\mathrm{C}_s, 6})$ is continuous on $\mathbb{R}$, the Intermediate Value Theorem yields $\rho^* \in (3, 6)$ such that
   $$E_{3,8}^{\mathrm{M}}(\rho^*; Y_{\mathrm{D}_{2d}, 3}) = E_{3,8}^{\mathrm{M}}(\rho^*; Y_{\mathrm{C}_s, 6}).$$
3. **Geometric non-congruence:** Exact integer arithmetic on `sqNumerator` certifies the diameter separation
   $$\forall i, j,\quad q_{ij}(Y_{\mathrm{D}_{2d}, 3}) < 2.8, \qquad \text{whereas} \qquad q_{2,7}(Y_{\mathrm{C}_s, 6}) > 3.8.$$
   Because congruence preserves the multiset of all pairwise squared distances, $Y_{\mathrm{D}_{2d}, 3} \not\cong Y_{\mathrm{C}_s, 6}$.
4. **Conditional structural phase transition:** Let $\varepsilon < 1/2$. Suppose every global minimizer $X$ at $\rho = 3$ matches `Y_D2d_3` up to relabeling in all squared distances within $\varepsilon$, and every global minimizer $Y$ at $\rho = 6$ matches `Y_Cs_6` up to relabeling within $\varepsilon$. Then no global minimizer at $\rho = 3$ is congruent to any global minimizer at $\rho = 6$: $X \not\cong Y$.

*Proof of (4).* Suppose $X \cong Y$. By the $\rho = 3$ localization hypothesis, there exists $\sigma \in S_8$ with $\lvert q_{\sigma(a), \sigma(b)}(X) - q_{ab}(Y_{\mathrm{D}_{2d}, 3}) \rvert \le \varepsilon$ for all $a, b$, so every pair in $X$ satisfies $q_{ij}(X) < 2.8 + \varepsilon$. Since $X \cong Y$ preserves upper bounds on all pairwise squared distances, $q_{ij}(Y) < 2.8 + \varepsilon$ for all $i, j$. On the other hand, the $\rho = 6$ localization hypothesis yields $\tau \in S_8$ with $q_{\tau(2), \tau(7)}(Y) \ge q_{2,7}(Y_{\mathrm{C}_s, 6}) - \varepsilon > 3.8 - \varepsilon$. Therefore $3.8 - \varepsilon < 2.8 + \varepsilon$, contradicting $\varepsilon < 1/2$. $\square$

---

### 4.4 Planar Lennard–Jones Separation, Exact $N=3$ Optimality, and Witness Bounds ([`LJ2DSeparationAndWitness.lean`](LJ2DSeparationAndWitness.lean))

#### Step 4.4.1 Pair-Potential Structure and Short-Branch Elimination

Recall $V_{\mathrm{LJ}}(q) = q^{-6} - 2q^{-3} = (q^{-3} - 1)^2 - 1$.

**Proposition 4.22 (LJ Pair Monotonicity and Two-Branch Weak-Pair Separation).**
*Lean anchors:* `LJ2DSeparationAndWitness.ljPair_ge_neg_one` ([`LJ2DSeparationAndWitness.lean#L28`](LJ2DSeparationAndWitness.lean#L28)), `LJ2DSeparationAndWitness.ljPair_strictAntiOn` ([`LJ2DSeparationAndWitness.lean#L31`](LJ2DSeparationAndWitness.lean#L31)), `LJ2DSeparationAndWitness.ljPair_strictMonoOn` ([`LJ2DSeparationAndWitness.lean#L42`](LJ2DSeparationAndWitness.lean#L42)), `LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff` ([`LJ2DSeparationAndWitness.lean#L57`](LJ2DSeparationAndWitness.lean#L57)), `LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches` ([`LJ2DSeparationAndWitness.lean#L70`](LJ2DSeparationAndWitness.lean#L70)), `LJ2DSeparationAndWitness.ljPair_eliminates_short_weak` ([`LJ2DSeparationAndWitness.lean#L102`](LJ2DSeparationAndWitness.lean#L102))

1. $V_{\mathrm{LJ}}(q) \ge -1$ for all $q \in \mathbb{R}$, with strict anti-monotonicity on $(0, 1]$, strict monotonicity on $[1, \infty)$, and $V_{\mathrm{LJ}}(q) = -1 \iff q = 1$ for $q > 0$.
2. For any $\tau \le 1$ and $q \in \mathbb{R}$,
   $$V_{\mathrm{LJ}}(q) \ge -\tau \iff q^{-3} \ge 1 + \sqrt{1 - \tau} \quad \text{or} \quad q^{-3} \le 1 - \sqrt{1 - \tau}.$$
3. Define the squared short-branch threshold $q_{\mathrm{short}}(\tau) := (1 + \sqrt{1 - \tau})^{-1/3}$ (`ljShortSq τ`). If $\tau \le 1$, $q > q_{\mathrm{short}}(\tau)$, and $V_{\mathrm{LJ}}(q) \ge -\tau$, then the compressed branch is eliminated and
   $$q^{-3} \le 1 - \sqrt{1 - \tau}.$$

*Proof.* From $V_{\mathrm{LJ}}(q) + 1 = (q^{-3} - 1)^2$, the inequality $V_{\mathrm{LJ}}(q) \ge -\tau$ is equivalent to $(q^{-3} - 1)^2 \ge 1 - \tau$, i.e., $\lvert q^{-3} - 1 \rvert \ge \sqrt{1 - \tau}$, yielding the two branches in (2). Since $q_{\mathrm{short}}(\tau)^{-3} = 1 + \sqrt{1 - \tau}$ and $t \mapsto t^{-3}$ is strictly decreasing on $(0, \infty)$, the condition $q > q_{\mathrm{short}}(\tau)$ implies $q^{-3} < 1 + \sqrt{1 - \tau}$, eliminating the first branch and forcing (3). $\square$

#### Step 4.4.2 Exact Planar Three-Particle Global Minimizer

**Theorem 4.23 (Exact Global Optimality and Uniqueness of the Planar Unit Equilateral Triangle).**
*Lean anchors:* `LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique` ([`LJ2DSeparationAndWitness.lean#L138`](LJ2DSeparationAndWitness.lean#L138)), `LJ2DSeparationAndWitness.lj2d_3_equilateral_witness` ([`LJ2DSeparationAndWitness.lean#L169`](LJ2DSeparationAndWitness.lean#L169))

For every collision-free $X \in (\mathbb{R}^2)^3$,
$$E_3^{\mathrm{LJ}}(X) \ge -3, \qquad E_3^{\mathrm{LJ}}(X) = -3 \iff \forall i \neq j,\ q_{ij}(X) = 1.$$
Equality is attained by the collision-free unit equilateral triangle (`equilateralConfig`)
$$X_{\mathrm{eq}} = \left\{(0, 0),\ (1, 0),\ \left(\frac{1}{2}, \frac{\sqrt{3}}{2}\right)\right\} \subset \mathbb{R}^2.$$

*Proof.* By Proposition 4.22(1), each of the three pair terms in $E_3^{\mathrm{LJ}}(X) = V_{\mathrm{LJ}}(q_{01}) + V_{\mathrm{LJ}}(q_{02}) + V_{\mathrm{LJ}}(q_{12})$ is at least $-1$, with equality on a collision-free pair if and only if $q_{ij} = 1$. Direct arithmetic verifies $q_{ij}(X_{\mathrm{eq}}) = 1$ for all $i < j$. $\square$

#### Step 4.4.3 Kernel-Verified Rational Witness Upper Bounds ($N = 4, \dots, 8$)

Because $V_{\mathrm{LJ}}(q) = q^{-6} - 2q^{-3}$ is a pure rational function of the squared distance $q$, evaluating $E_N^{\mathrm{LJ}}$ on rational configurations requires no transcendental approximation: Lean's `norm_num` certifies both collision-freeness and exact strict energy upper bounds directly in rational arithmetic.

**Theorem 4.24 (Kernel-Verified Planar LJ Witness Upper Bounds).**
*Lean anchors:* `LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound` ([`LJ2DSeparationAndWitness.lean#L206`](LJ2DSeparationAndWitness.lean#L206)), `LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound` ([`LJ2DSeparationAndWitness.lean#L219`](LJ2DSeparationAndWitness.lean#L219)), `LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound` ([`LJ2DSeparationAndWitness.lean#L232`](LJ2DSeparationAndWitness.lean#L232)), `LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound` ([`LJ2DSeparationAndWitness.lean#L245`](LJ2DSeparationAndWitness.lean#L245)), `LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound` ([`LJ2DSeparationAndWitness.lean#L258`](LJ2DSeparationAndWitness.lean#L258)), `LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound` ([`LJ2DSeparationAndWitness.lean#L291`](LJ2DSeparationAndWitness.lean#L291))

| $N$ | Witness Definition | Construction | Kernel-Verified Result |
|---:|---|---|---|
| $4$ | `lj4Config` | Survey coordinates on $10^{-5}$ grid | $\mathrm{CollisionFree} \;\wedge\; E_4^{\mathrm{LJ}} < -5.0734208$ |
| $5$ | `lj5Config` | Survey coordinates on $10^{-5}$ grid | $\mathrm{CollisionFree} \;\wedge\; E_5^{\mathrm{LJ}} < -7.1780237$ |
| $6$ | `lj6Config` | Survey coordinates on $10^{-5}$ grid | $\mathrm{CollisionFree} \;\wedge\; E_6^{\mathrm{LJ}} < -9.3582743$ |
| $7$ | `lj7Config` | Survey coordinates on $10^{-5}$ grid | $\mathrm{CollisionFree} \;\wedge\; E_7^{\mathrm{LJ}} < -12.5348665$ |
| $7$ | `centeredHexagonConfig` | Center + regular hexagon, radius $0.996435$ | $\mathrm{CollisionFree} \;\wedge\; E_7^{\mathrm{LJ}} < -12.5348665$ |
| $8$ | `lj8Config` | Survey coordinates on $10^{-5}$ grid | $\mathrm{CollisionFree} \;\wedge\; E_8^{\mathrm{LJ}} < -14.6839901$ |

For `centeredHexagonConfig`, the exact squared distances take the form $(0.996435/2)^2 \big((a_i - a_j)^2 + 3(b_i - b_j)^2\big)$ with integer lattice vectors $(a_i, b_i) \in \{(0,0), (\pm 2, 0), (\pm 1, \pm 1)\}$, so $(\sqrt{3})^2 = 3$ eliminates all radicals before rational evaluation.

#### Step 4.4.4 Sublevel Star Budget, Stationary Identities, and Planar Four-Point Diameter Separation

**Theorem 4.25 (Planar LJ Sublevel Star Budget and First-Order Stationary Conditions).**
*Lean anchors:* `LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin` ([`LJ2DSeparationAndWitness.lean#L374`](LJ2DSeparationAndWitness.lean#L374)), `LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero` ([`LJ2DSeparationAndWitness.lean#L445`](LJ2DSeparationAndWitness.lean#L445)), `LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance` ([`LJ2DSeparationAndWitness.lean#L468`](LJ2DSeparationAndWitness.lean#L468)), `LJ2DSeparationAndWitness.lj2d_stationary_virial_zero` ([`LJ2DSeparationAndWitness.lean#L489`](LJ2DSeparationAndWitness.lean#L489))

1. **Sublevel star budget:** For $N \ge 2$, suppose $E_N^{\mathrm{LJ}}(X) \le U$ and every $(N - 1)$-particle subcluster of $X$ has energy at least $L_{\mathrm{prev}}$. Then for every $i \neq j$,
   $$V_{\mathrm{LJ}}\big(q_{ij}(X)\big) \le (N - 1) + U - L_{\mathrm{prev}} - 1 = U - L_{\mathrm{prev}} + N - 2.$$
2. **Single-particle translation derivative:** Translating particle $i$ along $u \in \mathbb{R}^2$ by $t \in \mathbb{R}$ (`translateParticle X i u t`) leaves all retained pairs in $\mathcal{R}(\{i\})$ invariant and has derivative at $t = 0$ equal to
   $$\left.\frac{d}{dt}\right|_{t=0} E_N^{\mathrm{LJ}}(X + t e_i u) = \sum_{j \neq i} \big(12 q_{ij}^{-4} - 12 q_{ij}^{-7}\big) \langle x_i - x_j,\ u \rangle.$$
3. **Axial force balance:** If $X$ is collision-free and stationary for $E_N^{\mathrm{LJ}}$, then for every $i \neq j$,
   $$12 \big(q_{ij}^{-7} - q_{ij}^{-4}\big) q_{ij} = \sum_{k \notin \{i, j\}} \big(12 q_{ik}^{-4} - 12 q_{ik}^{-7}\big) \langle x_i - x_k,\ x_i - x_j \rangle.$$
4. **Virial identity:** Under the same hypotheses,
   $$\sum_{(i,j) \in \mathcal{P}_N} \big(q_{ij}^{-6} - q_{ij}^{-3}\big) = 0.$$

*Proof.* Part (1) splits $E_N^{\mathrm{LJ}}(X) = E_{\mathrm{ret}}(\{i\}) + V_{\mathrm{LJ}}(q_{ij}) + \sum_{k \notin \{i,j\}} V_{\mathrm{LJ}}(q_{ik})$, applies the $(N-1)$-particle lower bound $L_{\mathrm{prev}}$ to $E_{\mathrm{ret}}(\{i\})$, and bounds each of the $N - 2$ remaining star terms from below by $-1$. Part (2) applies the chain rule to $V_{\mathrm{LJ}}'(q) = 6(q^{-4} - q^{-7})$ and $q_{ij}(t) = q_{ij} + 2t \langle x_i - x_j, u \rangle + t^2 \lVert u \rVert^2$. Setting $u = x_i - x_j$ at a stationary point gives (3). For (4), the radial scaling $t \mapsto X + tX = (1+t)X$ scales every squared distance as $q_{ij}(t) = (1+t)^2 q_{ij}$, with derivative $2 q_{ij}$ at $t = 0$; multiplying by $V_{\mathrm{LJ}}'(q_{ij})$ yields $-12(q_{ij}^{-6} - q_{ij}^{-3})$, whose sum over $\mathcal{P}_N$ must vanish. $\square$

**Theorem 4.26 (Planar Four-Point Minimum-to-Maximum Separation).**
*Lean anchor:* `LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq` ([`LJ2DSeparationAndWitness.lean#L525`](LJ2DSeparationAndWitness.lean#L525))

Let $X \in (\mathbb{R}^2)^4$ and $a > 0$ satisfy $q_{ij}(X) \ge a$ for all $i \neq j$. Then there exists a pair $i < j$ such that
$$q_{ij}(X) \ge 2a.$$

*Proof.* Assume for contradiction that $b := \max_{e \in \mathcal{P}_4} q_e < 2a$, while $a \le q_e \le b$ for all six edges $e \in \mathcal{P}_4$. Let $S := \sum_{e \in \mathcal{P}_4} q_e$.
1. Since $(q_e - a)(b - q_e) \ge 0$ for every edge $e$, summing over the $\lvert \mathcal{P}_4 \rvert = 6$ edges yields the secant upper bound
   $$\sum_{e \in \mathcal{P}_4} q_e^2 \le (a + b) S - 6 a b.$$
2. By the planar ($d = 2$, $N = 4$) rank-$d$ moment inequality (Theorem 4.6(1), `rank_d_distance_moment_ineq_dim2`),
   $$\frac{3}{16} S^2 \le \sum_{e \in \mathcal{P}_4} q_e^2.$$

Combining the two inequalities gives $3 S^2 - 16(a + b)S + 96 a b \le 0$. Multiplying by $3$ and completing the square yields the exact algebraic identity
$$3\big(3 S^2 - 16(a + b) S + 96 a b\big) = \big(3S - 8(a + b)\big)^2 + 64(2a - b)\left(b - \frac{a}{2}\right).$$
Since $0 < a \le b < 2a$, both factors $2a - b > 0$ and $b - a/2 > 0$ are strictly positive, making the right-hand side strictly positive—a contradiction. $\square$

---

## 5. Verified Theorem Index

All **106** declarations registered in [`formalization.yaml`](../../formalization.yaml) under `Conjecture-2DLJ5to7-GlobalOptimality` (`status: proved`, `axioms: standard_only`) are listed below with their exact Lean fully qualified names (FQNs) and source links.

### 5.1 `GeneralSoundnessKernel` (31 Declarations)

| # | Lean FQN | Mathematical Role | Source |
|---:|---|---|---|
| 1 | `GeneralSoundnessKernel.edge_inner_eq_sqDist` | Polarization of edge inner products in terms of squared distances | [`GeneralSoundnessKernel.lean#L39`](GeneralSoundnessKernel.lean#L39) |
| 2 | `GeneralSoundnessKernel.traceless_tensor_gram_sum_squares` | Sum-of-squares expansion of traceless edge-tensor Gram form | [`GeneralSoundnessKernel.lean#L113`](GeneralSoundnessKernel.lean#L113) |
| 3 | `GeneralSoundnessKernel.traceless_tensor_gram_psd` | PSD cone inequality for traceless edge tensors in dimension $d > 0$ | [`GeneralSoundnessKernel.lean#L121`](GeneralSoundnessKernel.lean#L121) |
| 4 | `GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2` | Integer-scaled traceless edge-tensor PSD inequality ($d = 2$) | [`GeneralSoundnessKernel.lean#L127`](GeneralSoundnessKernel.lean#L127) |
| 5 | `GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3` | Integer-scaled traceless edge-tensor PSD inequality ($d = 3$) | [`GeneralSoundnessKernel.lean#L140`](GeneralSoundnessKernel.lean#L140) |
| 6 | `GeneralSoundnessKernel.lifted_tensor_entry_eq` | Evaluation of lifted distance-contrast entry on physical rank-1 lift | [`GeneralSoundnessKernel.lean#L193`](GeneralSoundnessKernel.lean#L193) |
| 7 | `GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg` | Nonnegativity of lifted traceless-tensor cuts on physical configurations | [`GeneralSoundnessKernel.lean#L199`](GeneralSoundnessKernel.lean#L199) |
| 8 | `GeneralSoundnessKernel.centered_gram_psd` | Positive semidefiniteness of the centered Gram matrix | [`GeneralSoundnessKernel.lean#L210`](GeneralSoundnessKernel.lean#L210) |
| 9 | `GeneralSoundnessKernel.centered_gram_sqDist` | Relation $q_{ij} = G_{ii} + G_{jj} - 2G_{ij}$ | [`GeneralSoundnessKernel.lean#L216`](GeneralSoundnessKernel.lean#L216) |
| 10 | `GeneralSoundnessKernel.centered_gram_eq_double_centered` | Schoenberg identity $G = -\frac{1}{2} J D J$ | [`GeneralSoundnessKernel.lean#L255`](GeneralSoundnessKernel.lean#L255) |
| 11 | `GeneralSoundnessKernel.double_centered_distance_psd` | PSD property of $-\frac{1}{2} J D J$ | [`GeneralSoundnessKernel.lean#L292`](GeneralSoundnessKernel.lean#L292) |
| 12 | `GeneralSoundnessKernel.centered_gram_trace_sq_le` | Rank-$d$ Cauchy–Schwarz bound $(\operatorname{tr} G)^2 \le d \sum_{i,j} G_{ij}^2$ | [`GeneralSoundnessKernel.lean#L355`](GeneralSoundnessKernel.lean#L355) |
| 13 | `GeneralSoundnessKernel.sum_sqDist` | Exact second-moment identity $\sum_{i<j} q_{ij} = N \operatorname{tr} G$ | [`GeneralSoundnessKernel.lean#L369`](GeneralSoundnessKernel.lean#L369) |
| 14 | `GeneralSoundnessKernel.sum_sqDist_sq` | Exact fourth-moment identity in terms of $G$ | [`GeneralSoundnessKernel.lean#L421`](GeneralSoundnessKernel.lean#L421) |
| 15 | `GeneralSoundnessKernel.rank_d_distance_moment_ineq` | Global rank-$d$ moment inequality $\frac{2(d+1)}{d N^2}(\sum q_e)^2 \le \sum q_e^2$ | [`GeneralSoundnessKernel.lean#L442`](GeneralSoundnessKernel.lean#L442) |
| 16 | `GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2` | Planar ($d = 2$) specialization with factor $3 / N^2$ | [`GeneralSoundnessKernel.lean#L461`](GeneralSoundnessKernel.lean#L461) |
| 17 | `GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3` | Spatial ($d = 3$) specialization with factor $8 / (3 N^2)$ | [`GeneralSoundnessKernel.lean#L471`](GeneralSoundnessKernel.lean#L471) |
| 18 | `GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq` | Overlap-refined rank-$d$ moment inequality | [`GeneralSoundnessKernel.lean#L580`](GeneralSoundnessKernel.lean#L580) |
| 19 | `GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2` | Planar ($d = 2$) overlap-refined moment inequality | [`GeneralSoundnessKernel.lean#L590`](GeneralSoundnessKernel.lean#L590) |
| 20 | `GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3` | Spatial ($d = 3$) overlap-refined moment inequality | [`GeneralSoundnessKernel.lean#L602`](GeneralSoundnessKernel.lean#L602) |
| 21 | `GeneralSoundnessKernel.shor_lift_psd` | Positive semidefiniteness of the $(1, q)$ Shor lift block | [`GeneralSoundnessKernel.lean#L609`](GeneralSoundnessKernel.lean#L609) |
| 22 | `GeneralSoundnessKernel.lp_sdp_dual_certificate_sound` | Box-minimized LP/SDP dual lower bound soundness | [`GeneralSoundnessKernel.lean#L670`](GeneralSoundnessKernel.lean#L670) |
| 23 | `GeneralSoundnessKernel.farkas_infeasibility_sound` | Box-bounded conic Farkas infeasibility certificate soundness | [`GeneralSoundnessKernel.lean#L714`](GeneralSoundnessKernel.lean#L714) |
| 24 | `GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual` | Zero-residual LP/SDP dual lower bound without box constraints | [`GeneralSoundnessKernel.lean#L726`](GeneralSoundnessKernel.lean#L726) |
| 25 | `GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual` | Zero-residual conic Farkas infeasibility without box constraints | [`GeneralSoundnessKernel.lean#L740`](GeneralSoundnessKernel.lean#L740) |
| 26 | `GeneralSoundnessKernel.unordered_pairs_card` | Cardinality identity $\lvert \mathcal{P}_N \rvert = \binom{N}{2}$ | [`GeneralSoundnessKernel.lean#L766`](GeneralSoundnessKernel.lean#L766) |
| 27 | `GeneralSoundnessKernel.energy_ge_weak_edge_count` | Energy lower bound from weak-pair count $m$ at threshold $-\tau$ | [`GeneralSoundnessKernel.lean#L802`](GeneralSoundnessKernel.lean#L802) |
| 28 | `GeneralSoundnessKernel.weak_edge_count_le` | Upper bound on weak-pair count from sublevel cap $E(X) \le U$ | [`GeneralSoundnessKernel.lean#L809`](GeneralSoundnessKernel.lean#L809) |
| 29 | `GeneralSoundnessKernel.retained_pairs_card` | Cardinality of retained pairs after deleting vertex set $S$ | [`GeneralSoundnessKernel.lean#L830`](GeneralSoundnessKernel.lean#L830) |
| 30 | `GeneralSoundnessKernel.incident_pairs_card` | Cardinality of incident pairs touching deleted vertex set $S$ | [`GeneralSoundnessKernel.lean#L839`](GeneralSoundnessKernel.lean#L839) |
| 31 | `GeneralSoundnessKernel.vertex_deletion_energy_lower_bound` | Energy lower bound combining retained-cluster bound and weak incident pairs | [`GeneralSoundnessKernel.lean#L847`](GeneralSoundnessKernel.lean#L847) |

### 5.2 `GeneralRigidityUniqueness` (33 Declarations)

| # | Lean FQN | Mathematical Role | Source |
|---:|---|---|---|
| 32 | `GeneralRigidityUniqueness.projector_frobenius_contraction` | Frobenius contraction $\lVert P A P \rVert_F^2 \le \lVert A \rVert_F^2$ for symmetric projectors | [`GeneralRigidityUniqueness.lean#L53`](GeneralRigidityUniqueness.lean#L53) |
| 33 | `GeneralRigidityUniqueness.gram_from_squared_distances` | Matrix identity $G(X) = -\frac{1}{2} J D(X) J$ for centered points | [`GeneralRigidityUniqueness.lean#L122`](GeneralRigidityUniqueness.lean#L122) |
| 34 | `GeneralRigidityUniqueness.gram_frob_le_half_dist_sq` | Gram stability $\lVert G(X) - G(Y) \rVert_F^2 \le \frac{1}{4}\lVert D(X) - D(Y) \rVert_F^2 = \frac{1}{2}\mathcal{E}_{\mathrm{dist}}$ | [`GeneralRigidityUniqueness.lean#L159`](GeneralRigidityUniqueness.lean#L159) |
| 35 | `GeneralRigidityUniqueness.gram_diff_eq_sym_product` | Midpoint factorization $G(X) - G(Y) = M(X-Y)^\top + (X-Y)M^\top$ | [`GeneralRigidityUniqueness.lean#L176`](GeneralRigidityUniqueness.lean#L176) |
| 36 | `GeneralRigidityUniqueness.sym_product_frobenius_lower` | Identity and coercivity bound $2\mu \lVert D \rVert_F^2 \le \lVert MD^\top + DM^\top \rVert_F^2$ | [`GeneralRigidityUniqueness.lean#L241`](GeneralRigidityUniqueness.lean#L241) |
| 37 | `GeneralRigidityUniqueness.procrustes_configuration_gram_lower` | Lower spectral bound $X^\top X \succeq (\lambda - \varepsilon) I_d$ | [`GeneralRigidityUniqueness.lean#L365`](GeneralRigidityUniqueness.lean#L365) |
| 38 | `GeneralRigidityUniqueness.procrustes_cross_gram_square_lower` | Cross-Gram square bound $(X^\top Y)^2 \succeq \lambda(\lambda - \varepsilon) I_d$ | [`GeneralRigidityUniqueness.lean#L389`](GeneralRigidityUniqueness.lean#L389) |
| 39 | `GeneralRigidityUniqueness.procrustes_cross_gram_lower` | Spectral square-root bound $X^\top Y \succeq \sqrt{\lambda(\lambda - \varepsilon)} I_d$ | [`GeneralRigidityUniqueness.lean#L422`](GeneralRigidityUniqueness.lean#L422) |
| 40 | `GeneralRigidityUniqueness.procrustes_midpoint_gram_lower` | Midpoint Gram bound $M^\top M \succeq (\lambda - \varepsilon) I_d$ | [`GeneralRigidityUniqueness.lean#L474`](GeneralRigidityUniqueness.lean#L474) |
| 41 | `GeneralRigidityUniqueness.procrustes_displacement_bound` | Quantitative Frobenius displacement bound from Gram error | [`GeneralRigidityUniqueness.lean#L490`](GeneralRigidityUniqueness.lean#L490) |
| 42 | `GeneralRigidityUniqueness.orthogonal_group_isCompact` | Compactness of the orthogonal group $O(d)$ | [`GeneralRigidityUniqueness.lean#L556`](GeneralRigidityUniqueness.lean#L556) |
| 43 | `GeneralRigidityUniqueness.exists_orthogonal_procrustes` | Existence of an orthogonal Procrustes score maximizer $Q \in O(d)$ | [`GeneralRigidityUniqueness.lean#L576`](GeneralRigidityUniqueness.lean#L576) |
| 44 | `GeneralRigidityUniqueness.procrustes_cross_posSemidef` | Positive semidefiniteness of $(XQ)^\top Y$ at optimal $Q$ | [`GeneralRigidityUniqueness.lean#L672`](GeneralRigidityUniqueness.lean#L672) |
| 45 | `GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions` | Alignment onto `rigidSlice` and Frobenius optimality over $O(d)$ | [`GeneralRigidityUniqueness.lean#L701`](GeneralRigidityUniqueness.lean#L701) |
| 46 | `GeneralRigidityUniqueness.procrustes_gram_bound` | Displacement bound $\lVert XQ - Y \rVert_F \le \varepsilon$ from Gram error $D_{\max} < \lambda$ | [`GeneralRigidityUniqueness.lean#L718`](GeneralRigidityUniqueness.lean#L718) |
| 47 | `GeneralRigidityUniqueness.procrustes_displacement_le_gram_error` | Unconditional global bound $\lVert XQ - Y \rVert_F \le \lVert G(X) - G(Y) \rVert_F / \sqrt{\lambda/2}$ | [`GeneralRigidityUniqueness.lean#L731`](GeneralRigidityUniqueness.lean#L731) |
| 48 | `GeneralRigidityUniqueness.centered_center` | Centeredness of `center X` | [`GeneralRigidityUniqueness.lean#L778`](GeneralRigidityUniqueness.lean#L778) |
| 49 | `GeneralRigidityUniqueness.gram_center` | Agreement of `gram (center X)` with `GeneralSoundnessKernel.centeredGram X` | [`GeneralRigidityUniqueness.lean#L780`](GeneralRigidityUniqueness.lean#L780) |
| 50 | `GeneralRigidityUniqueness.procrustes_glue_of_gram_bound` | Gluing into rigid-slice ball of radius $R$ from centered Gram proximity | [`GeneralRigidityUniqueness.lean#L789`](GeneralRigidityUniqueness.lean#L789) |
| 51 | `GeneralRigidityUniqueness.congruent_collisionFree` | Invariance of `CollisionFree` under congruence | [`GeneralRigidityUniqueness.lean#L820`](GeneralRigidityUniqueness.lean#L820) |
| 52 | `GeneralRigidityUniqueness.procrustes_glue_of_distance_bound` | Gluing into rigid-slice ball of radius $R$ from squared-distance error | [`GeneralRigidityUniqueness.lean#L831`](GeneralRigidityUniqueness.lean#L831) |
| 53 | `GeneralRigidityUniqueness.pairEnergy_symmetryInvariant` | Symmetry invariance of radial pair energies | [`GeneralRigidityUniqueness.lean#L852`](GeneralRigidityUniqueness.lean#L852) |
| 54 | `GeneralRigidityUniqueness.taylor_second_order_integral_remainder` | Exact second-order integral Taylor remainder on $[0, 1]$ | [`GeneralRigidityUniqueness.lean#L883`](GeneralRigidityUniqueness.lean#L883) |
| 55 | `GeneralRigidityUniqueness.taylor_second_order_integral_coercivity` | Piecewise-constant weighted coercivity bound along $[0, 1]$ | [`GeneralRigidityUniqueness.lean#L940`](GeneralRigidityUniqueness.lean#L940) |
| 56 | `GeneralRigidityUniqueness.gershgorin_lower_bound` | Row-wise Gershgorin quadratic form lower bound for symmetric matrices | [`GeneralRigidityUniqueness.lean#L965`](GeneralRigidityUniqueness.lean#L965) |
| 57 | `GeneralRigidityUniqueness.gershgorin_posDef` | Strict positive definiteness from positive Gershgorin margins | [`GeneralRigidityUniqueness.lean#L1004`](GeneralRigidityUniqueness.lean#L1004) |
| 58 | `GeneralRigidityUniqueness.sliced_hessian_integral_coercivity` | Coercivity $c^\top \bar{H} c \le E(Y + D) - E(Y)$ from `SlicedHessianCertificate` | [`GeneralRigidityUniqueness.lean#L1046`](GeneralRigidityUniqueness.lean#L1046) |
| 59 | `GeneralRigidityUniqueness.sliced_hessian_strict_minimum` | Strict local minimum $E(Y) < E(Y + D)$ on rigid-slice ball $0 < \lVert D \rVert_F \le R$ | [`GeneralRigidityUniqueness.lean#L1074`](GeneralRigidityUniqueness.lean#L1074) |
| 60 | `GeneralRigidityUniqueness.isOpen_collisionFree` | Openness of the collision-free configuration set | [`GeneralRigidityUniqueness.lean#L1091`](GeneralRigidityUniqueness.lean#L1091) |
| 61 | `GeneralRigidityUniqueness.congruent_globalMinimizer` | Invariance of `GlobalMinimizer` under congruence | [`GeneralRigidityUniqueness.lean#L1107`](GeneralRigidityUniqueness.lean#L1107) |
| 62 | `GeneralRigidityUniqueness.global_minimizer_stationary` | First-order stationarity of differentiable global minimizers | [`GeneralRigidityUniqueness.lean#L1112`](GeneralRigidityUniqueness.lean#L1112) |
| 63 | `GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly` | Capstone global minimality & uniqueness assembly (direct gluing) | [`GeneralRigidityUniqueness.lean#L1135`](GeneralRigidityUniqueness.lean#L1135) |
| 64 | `GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing` | Capstone global minimality & uniqueness assembly (stationary gluing) | [`GeneralRigidityUniqueness.lean#L1158`](GeneralRigidityUniqueness.lean#L1158) |

### 5.3 `LJ2DSeparationAndWitness` (19 Declarations)

| # | Lean FQN | Mathematical Role | Source |
|---:|---|---|---|
| 65 | `LJ2DSeparationAndWitness.ljPair_ge_neg_one` | Global lower bound $V_{\mathrm{LJ}}(q) \ge -1$ | [`LJ2DSeparationAndWitness.lean#L28`](LJ2DSeparationAndWitness.lean#L28) |
| 66 | `LJ2DSeparationAndWitness.ljPair_strictAntiOn` | Strict anti-monotonicity of $V_{\mathrm{LJ}}$ on $(0, 1]$ | [`LJ2DSeparationAndWitness.lean#L31`](LJ2DSeparationAndWitness.lean#L31) |
| 67 | `LJ2DSeparationAndWitness.ljPair_strictMonoOn` | Strict monotonicity of $V_{\mathrm{LJ}}$ on $[1, \infty)$ | [`LJ2DSeparationAndWitness.lean#L42`](LJ2DSeparationAndWitness.lean#L42) |
| 68 | `LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff` | Unique minimum $V_{\mathrm{LJ}}(q) = -1 \iff q = 1$ ($q > 0$) | [`LJ2DSeparationAndWitness.lean#L57`](LJ2DSeparationAndWitness.lean#L57) |
| 69 | `LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches` | Exact two-branch characterization of $V_{\mathrm{LJ}}(q) \ge -\tau$ | [`LJ2DSeparationAndWitness.lean#L70`](LJ2DSeparationAndWitness.lean#L70) |
| 70 | `LJ2DSeparationAndWitness.ljPair_eliminates_short_weak` | Short-branch elimination yielding $q^{-3} \le 1 - \sqrt{1 - \tau}$ | [`LJ2DSeparationAndWitness.lean#L102`](LJ2DSeparationAndWitness.lean#L102) |
| 71 | `LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique` | Exact planar $\mathrm{LJ}_3$ global lower bound $-3$ and equilateral uniqueness | [`LJ2DSeparationAndWitness.lean#L138`](LJ2DSeparationAndWitness.lean#L138) |
| 72 | `LJ2DSeparationAndWitness.lj2d_3_equilateral_witness` | Collision-freeness and exact energy $-3$ of `equilateralConfig` | [`LJ2DSeparationAndWitness.lean#L169`](LJ2DSeparationAndWitness.lean#L169) |
| 73 | `LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound` | Certified $\mathrm{LJ}_4$ witness: `CollisionFree` and $E_4^{\mathrm{LJ}} < -5.0734208$ | [`LJ2DSeparationAndWitness.lean#L206`](LJ2DSeparationAndWitness.lean#L206) |
| 74 | `LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound` | Certified $\mathrm{LJ}_5$ witness: `CollisionFree` and $E_5^{\mathrm{LJ}} < -7.1780237$ | [`LJ2DSeparationAndWitness.lean#L219`](LJ2DSeparationAndWitness.lean#L219) |
| 75 | `LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound` | Certified $\mathrm{LJ}_6$ witness: `CollisionFree` and $E_6^{\mathrm{LJ}} < -9.3582743$ | [`LJ2DSeparationAndWitness.lean#L232`](LJ2DSeparationAndWitness.lean#L232) |
| 76 | `LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound` | Certified $\mathrm{LJ}_7$ survey witness: `CollisionFree` and $E_7^{\mathrm{LJ}} < -12.5348665$ | [`LJ2DSeparationAndWitness.lean#L245`](LJ2DSeparationAndWitness.lean#L245) |
| 77 | `LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound` | Certified $\mathrm{LJ}_8$ witness: `CollisionFree` and $E_8^{\mathrm{LJ}} < -14.6839901$ | [`LJ2DSeparationAndWitness.lean#L258`](LJ2DSeparationAndWitness.lean#L258) |
| 78 | `LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound` | Certified $\mathrm{LJ}_7$ $C_{6v}$ centered hexagon: `CollisionFree` and $E_7^{\mathrm{LJ}} < -12.5348665$ | [`LJ2DSeparationAndWitness.lean#L291`](LJ2DSeparationAndWitness.lean#L291) |
| 79 | `LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin` | Sublevel star budget $V_{\mathrm{LJ}}(q_{ij}) \le (N-1) + U - L_{\mathrm{prev}} - 1$ | [`LJ2DSeparationAndWitness.lean#L374`](LJ2DSeparationAndWitness.lean#L374) |
| 80 | `LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero` | Exact directional derivative under single-particle translation | [`LJ2DSeparationAndWitness.lean#L445`](LJ2DSeparationAndWitness.lean#L445) |
| 81 | `LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance` | Per-pair axial force-balance identity at planar LJ stationary points | [`LJ2DSeparationAndWitness.lean#L468`](LJ2DSeparationAndWitness.lean#L468) |
| 82 | `LJ2DSeparationAndWitness.lj2d_stationary_virial_zero` | Vanishing virial identity $\sum_{i<j}(q_{ij}^{-6} - q_{ij}^{-3}) = 0$ | [`LJ2DSeparationAndWitness.lean#L489`](LJ2DSeparationAndWitness.lean#L489) |
| 83 | `LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq` | Planar four-point separation: $\min_{i\neq j} q_{ij} \ge a > 0 \implies \max_{i<j} q_{ij} \ge 2a$ | [`LJ2DSeparationAndWitness.lean#L525`](LJ2DSeparationAndWitness.lean#L525) |

### 5.4 `MorseSeparationAndTransition` (23 Declarations)

| # | Lean FQN | Mathematical Role | Source |
|---:|---|---|---|
| 84 | `MorseSeparationAndTransition.morsePair_ge_neg_one` | Global lower bound $V_\rho(r) \ge -1$ | [`MorseSeparationAndTransition.lean#L31`](MorseSeparationAndTransition.lean#L31) |
| 85 | `MorseSeparationAndTransition.morsePair_eq_neg_one_iff` | Unique minimum $V_\rho(r) = -1 \iff r = 1$ ($\rho > 0$) | [`MorseSeparationAndTransition.lean#L35`](MorseSeparationAndTransition.lean#L35) |
| 86 | `MorseSeparationAndTransition.morsePair_strictAntiOn` | Strict anti-monotonicity of $V_\rho$ on $(0, 1]$ | [`MorseSeparationAndTransition.lean#L50`](MorseSeparationAndTransition.lean#L50) |
| 87 | `MorseSeparationAndTransition.morsePair_strictMonoOn` | Strict monotonicity of $V_\rho$ on $[1, \infty)$ | [`MorseSeparationAndTransition.lean#L59`](MorseSeparationAndTransition.lean#L59) |
| 88 | `MorseSeparationAndTransition.morseU_sq_hasDerivAt` | First derivative of $q \mapsto u_\rho(\sqrt{q})$ for $q > 0$ | [`MorseSeparationAndTransition.lean#L75`](MorseSeparationAndTransition.lean#L75) |
| 89 | `MorseSeparationAndTransition.morseU_sq_second_deriv` | Closed-form second derivative of $q \mapsto u_\rho(\sqrt{q})$ | [`MorseSeparationAndTransition.lean#L94`](MorseSeparationAndTransition.lean#L94) |
| 90 | `MorseSeparationAndTransition.morseU_sq_second_deriv_pos` | Strict positivity of the second derivative for $\rho, q > 0$ | [`MorseSeparationAndTransition.lean#L102`](MorseSeparationAndTransition.lean#L102) |
| 91 | `MorseSeparationAndTransition.morseU_sq_strictConvexOn` | Strict convexity of $q \mapsto u_\rho(\sqrt{q})$ on $(0, \infty)$ | [`MorseSeparationAndTransition.lean#L108`](MorseSeparationAndTransition.lean#L108) |
| 92 | `MorseSeparationAndTransition.exp_taylor_lower_bound` | Exponential Taylor series lower bound for $y \ge 0$ | [`MorseSeparationAndTransition.lean#L129`](MorseSeparationAndTransition.lean#L129) |
| 93 | `MorseSeparationAndTransition.exp_taylor_upper_bound` | Exponential Taylor remainder upper bound on $[0, 1/2]$ | [`MorseSeparationAndTransition.lean#L133`](MorseSeparationAndTransition.lean#L133) |
| 94 | `MorseSeparationAndTransition.morse4_global_min_and_unique` | Exact unconditional 3D $\mathrm{M}_4$ lower bound $-6$ and tetrahedron uniqueness | [`MorseSeparationAndTransition.lean#L161`](MorseSeparationAndTransition.lean#L161) |
| 95 | `MorseSeparationAndTransition.morse4_tetrahedron_attains` | Collision-freeness and exact energy $-6$ of `morse4Tetrahedron` | [`MorseSeparationAndTransition.lean#L204`](MorseSeparationAndTransition.lean#L204) |
| 96 | `MorseSeparationAndTransition.morse_sublevel_star_budget_rmin` | Sublevel star budget $V_\rho(r_{ij}) \le (N-1) + U - L_{\mathrm{prev}} - 1$ | [`MorseSeparationAndTransition.lean#L254`](MorseSeparationAndTransition.lean#L254) |
| 97 | `MorseSeparationAndTransition.morse_stationary_virial_zero` | Vanishing Morse virial identity at stationary configurations | [`MorseSeparationAndTransition.lean#L341`](MorseSeparationAndTransition.lean#L341) |
| 98 | `MorseSeparationAndTransition.morse_stationary_axial_force_balance` | Per-pair axial force-balance identity at Morse stationary points | [`MorseSeparationAndTransition.lean#L352`](MorseSeparationAndTransition.lean#L352) |
| 99 | `MorseSeparationAndTransition.morse8_witnesses_collisionFree` | Collision-freeness of `Y_D2d_3` and `Y_Cs_6` | [`MorseSeparationAndTransition.lean#L441`](MorseSeparationAndTransition.lean#L441) |
| 100 | `MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound` | Certified bound $E_{3,8}^{\mathrm{M}}(3; Y_{\mathrm{D}_{2d}, 3}) < -22.0428$ | [`MorseSeparationAndTransition.lean#L629`](MorseSeparationAndTransition.lean#L629) |
| 101 | `MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound` | Certified bound $E_{3,8}^{\mathrm{M}}(6; Y_{\mathrm{C}_s, 6}) < -19.3273$ | [`MorseSeparationAndTransition.lean#L632`](MorseSeparationAndTransition.lean#L632) |
| 102 | `MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs` | Strict ordering $E_{3,8}^{\mathrm{M}}(3; Y_{\mathrm{D}_{2d}, 3}) < E_{3,8}^{\mathrm{M}}(3; Y_{\mathrm{C}_s, 6})$ | [`MorseSeparationAndTransition.lean#L635`](MorseSeparationAndTransition.lean#L635) |
| 103 | `MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d` | Strict reversed ordering $E_{3,8}^{\mathrm{M}}(6; Y_{\mathrm{C}_s, 6}) < E_{3,8}^{\mathrm{M}}(6; Y_{\mathrm{D}_{2d}, 3})$ | [`MorseSeparationAndTransition.lean#L639`](MorseSeparationAndTransition.lean#L639) |
| 104 | `MorseSeparationAndTransition.exists_morse8_energy_crossover` | Existence of crossover parameter $\rho^* \in (3, 6)$ by IVT | [`MorseSeparationAndTransition.lean#L648`](MorseSeparationAndTransition.lean#L648) |
| 105 | `MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs` | Rigid non-congruence $Y_{\mathrm{D}_{2d}, 3} \not\cong Y_{\mathrm{C}_s, 6}$ via squared-diameter gap | [`MorseSeparationAndTransition.lean#L705`](MorseSeparationAndTransition.lean#L705) |
| 106 | `MorseSeparationAndTransition.morse8_structural_phase_transition` | Conditional disjointness of global minimizers at $\rho = 3$ and $\rho = 6$ for $\varepsilon < 1/2$ | [`MorseSeparationAndTransition.lean#L720`](MorseSeparationAndTransition.lean#L720) |

---

## 6. Reproducibility

Run the following commands from the root of the `FormalChem` repository with toolchain `leanprover/lean4:v4.36.0` (and Mathlib cache fetched via `lake exe cache get`):

```bash
# 1. Build all modules in the MorseAnd2DLJ suite
lake build Conjectures.MorseAnd2DLJ.Main

# 2. Verify repository metadata, hygiene, statement locks, and source policy
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms

# 3. Audit all 106 registered declarations against the standard_only axiom profile
PYTHONDONTWRITEBYTECODE=1 python3 -B - <<'PY'
import subprocess, yaml
entries = yaml.safe_load(open("formalization.yaml"))["entries"]
entry = next(e for e in entries if e["id"] == "Conjecture-2DLJ5to7-GlobalOptimality")
for group in entry["verified_declarations"]:
    subprocess.run(
        ["bash", "scripts/verify_axioms.sh", "--profile", "standard_only",
         group["module"], *group["declarations"]],
        check=True,
    )
PY
```

To audit a single module directly, for example [`MorseSeparationAndTransition.lean`](MorseSeparationAndTransition.lean):

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition \
  MorseSeparationAndTransition.morse4_global_min_and_unique \
  MorseSeparationAndTransition.exists_morse8_energy_crossover \
  MorseSeparationAndTransition.morse8_structural_phase_transition
```

For the external computer-assisted certificate layer (198 bodies supporting planar $\mathrm{LJ}_4$–$\mathrm{LJ}_7$), file-integrity digests are pinned in [`certificates/manifest.json`](certificates/manifest.json) and the recorded replay summary is in [`certificates/master_lj2d_4_7_report.json`](certificates/master_lj2d_4_7_report.json). Once the external archive is fetched, digest integrity can be verified with:

```bash
sha256sum -c <(PYTHONDONTWRITEBYTECODE=1 python3 -B - <<'PY'
import json
for path, digest in json.load(open("Conjectures/MorseAnd2DLJ/certificates/manifest.json"))["archives"].items():
    print(f"{digest}  {path}")
PY
)
```
