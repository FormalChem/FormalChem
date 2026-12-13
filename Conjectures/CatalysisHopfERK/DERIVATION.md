# Catalytic Reverse-Step Deletion and the Steady States of the Full ERK Network — A Complete Derivation

## Executive Summary

This note reconstructs, in full, the mathematics behind the two kernel-verified Lean 4 suites in this directory. In one sentence: **deleting a catalytic reverse step from a reaction network does not, in general, preserve the presence or absence of a Hopf bifurcation — it fails already at three species and stoichiometric rank two, with three structurally distinct counterexample families — yet the deletion is provably sound on the two-species boundary; and for the full ERK network of dual-site phosphorylation/dephosphorylation the number of positive equilibria is at most five (three of them Hurwitz-stable), a bound attained at an explicit rate vector that refutes Conjecture 5.10 of the model's source.**

Two independent mathematical objects are studied.

- **`FeliuKaihnsa/`** refutes the conjecture of E. Feliu and N. Kaihnsa ([arXiv:2405.16179](https://arxiv.org/abs/2405.16179)): three positive-rate networks for which a transverse Hopf crossing (or at least a purely imaginary eigenvalue pair) is present on one side of the deletion and provably excluded on the other, a structural minimality theorem showing four channels are necessary, a matching soundness theorem for two species, and two first-Lyapunov-coefficient computations certifying supercriticality.
- **`ERK/`** proves sharp counts of positive and of Hurwitz-stable positive equilibria for the full ERK network of N. Obatake, A. Shiu, X. Tang and A. Torres ([arXiv:1903.02617](https://arxiv.org/abs/1903.02617)), and exhibits a five-equilibrium, three-stable witness refuting their Conjecture 5.10.

**Verification baseline.** `Lean 4.36.0` / `Mathlib v4.36.0`; **102 kernel-verified declarations** across **53 Lean modules** (**3 registered entry modules** in [`formalization.yaml`](../../formalization.yaml)); **zero `sorry`**, **zero `native_decide`**, axiom profile **`standard_only`** $= \{\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}\}$. No floating-point arithmetic and no external solver enters either suite: every number is a closed rational or an algebraic root bracketed by rational endpoints, and every stability certificate is checked by the kernel through `decide`.

The umbrella entry point is [`Main.lean`](Main.lean), which imports [`ERK/Statement.lean`](ERK/Statement.lean), [`FeliuKaihnsa/Statement.lean`](FeliuKaihnsa/Statement.lean) and the helper re-export under `scripts/`.

---

## 1. Chemical and Mathematical Problem Statement

### 1.1 Mass-action reaction networks

Both suites are built on `ChemPaperLib.Kinetics.ReactionNetwork`. A network over a finite species set $S$, complex set $C$ and reaction set $R$ records for each complex $c$ its stoichiometric vector $\mathrm{complexVec}(c)\in\mathbb{N}^S$ and for each reaction $r$ a source and target complex. The reaction vector is

$$\mathrm{rxnVec}(r)_i \;=\; \mathrm{complexVec}(\mathrm{target}\,r)_i - \mathrm{complexVec}(\mathrm{source}\,r)_i .$$

With a rate vector $k\in\mathbb{R}^R_{>0}$ and a concentration state $x\in\mathbb{R}^S$, the mass-action monomial of complex $c$ is $x^{\,c}=\prod_i x_i^{\,\mathrm{complexVec}(c)_i}$ and the mass-action vector field is

$$\big(\mathrm{massActionVF}\,k\,x\big)_i \;=\; \sum_{r\in R} k_r\, x^{\,\mathrm{source}\,r}\, \mathrm{rxnVec}(r)_i .$$

A state $x$ is a **positive equilibrium** (`IsPosEquilibrium`) when $x_i>0$ for all $i$ and $\mathrm{massActionVF}\,k\,x=0$. The **stoichiometric subspace** is $\operatorname{span}_{\mathbb{R}}\{\mathrm{rxnVec}(r)\}$, and two positive states lie in the same **compatibility class** (`PosCompatClass`) when their difference lies in that subspace.

### 1.2 The Jacobian and its spectral quantities

The Jacobian of the field at $x$ is its Fréchet derivative, proved to exist and to equal the flux-weighted stoichiometric matrix (`CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF`, [`FeliuKaihnsa/Defs.lean`](FeliuKaihnsa/Defs.lean)). Writing the flux $v_r = k_r\,x^{\,\mathrm{source}\,r}>0$, the closed-form entries are (`CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux`):

$$J_{ij}(k,x) \;=\; \sum_{r\in R} \mathrm{rxnVec}(r)_i\, v_r\, \frac{\mathrm{complexVec}(\mathrm{source}\,r)_j}{x_j}.$$

A complex number $z$ is a **stoichiometric eigenvalue** (`IsStoichEigenvalue`) when it is an eigenvalue of $J$ whose eigenvector lies in the complexified stoichiometric subspace; `CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly` and `CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich` identify these two-sidedly with the roots of the Jacobian characteristic polynomial. A **purely imaginary stoichiometric eigenvalue** is one of the form $w\,i$ with $w>0$.

### 1.3 The Feliu–Kaihnsa deletion problem

Let $Y$ be an intermediate species reached by a forward channel $f: X\to Y$, returned by a reverse channel $r: Y\to X$, and consumed by an outgoing channel $o: Y\to Z$. The predicate `IsIsolatedIntermediateMotif N Y f r o` ([`FeliuKaihnsa/Defs.lean`](FeliuKaihnsa/Defs.lean)) records that the target complex of $f$ is exactly the singleton $Y$, that $r$ and $o$ start there and $r$ returns to the source of $f$, and that $Y$ appears in no other complex; `OnlyIntermediateChannels N f r o` adds that no channel other than $f,r,o$ touches that complex. The object deleted by the conjecture is $\mathrm{removeReaction}\,N\,r$, which discards the reverse channel and keeps every other.

The conjecture of Feliu and Kaihnsa asserts that this deletion preserves the presence or absence of a Hopf bifurcation. Three comparison predicates make the claim precise.

- `HasSimpleHopfCrossing N` ([`FeliuKaihnsa/Spectral.lean`](FeliuKaihnsa/Spectral.lean)): a differentiable one-parameter family of positive equilibria, all in one compatibility class, along which a non-real eigenvalue $l(m)$ sits at $w\,i$ ($w>0$) at the base point, the characteristic polynomial's derivative does not vanish there (the eigenvalue is simple), every other stoichiometric eigenvalue is off the imaginary axis, and $\dfrac{d}{dm}\operatorname{Re} l(m)\neq 0$ (transversal crossing at nonzero speed).
- `AdmitsImaginaryPair N` ([`FeliuKaihnsa/Counterexamples.lean`](FeliuKaihnsa/Counterexamples.lean)): a positive-rate positive equilibrium with a purely imaginary stoichiometric eigenvalue. This is strictly weaker — a spectral statement with no transversality.
- `RealizesReduced N p`: some positive-rate positive equilibrium realizes the reduced characteristic polynomial $p$, i.e. $\chi_J = X^{\,\lvert S\rvert-\operatorname{rank}}\,p$ after the trivial kernel factor is stripped.

### 1.4 The ERK network

The full ERK network for dual-site phosphorylation and dephosphorylation ([`ERK/Defs.lean`](ERK/Defs.lean)) has **12 species** — four substrate forms $S_{00},S_{01},S_{10},S_{11}$, the kinase $E$, the phosphatase $F$, and six enzyme–substrate intermediates — **14 complexes** and **18 channels** with rate constants $k_1,k_2,k_3,k_{\mathrm{cat}},k_{\mathrm{on}},k_{\mathrm{off}},l_1,l_2,l_3,l_{\mathrm{cat}},l_{\mathrm{on}},l_{\mathrm{off}},m_1,m_2,m_3,n_1,n_2,n_3$. It contains both the distributive routes (substrate released between modifications) and the processive routes (substrate kept bound). The explicit twelve-dimensional right-hand side is `paperODE` in [`ERK/Defs.lean`](ERK/Defs.lean). The subnetwork `erkKonZeroNet` deletes exactly the one re-binding channel $S_{01}+E\to S_{01}E$ carrying $k_{\mathrm{on}}$, leaving 17 channels; all other binding steps remain. The main problem is to bound, sharply, the number of positive equilibria and of Hurwitz-stable positive equilibria in each compatibility class, for all strictly positive rate constants (and with $k_{\mathrm{on}}$ allowed to vanish for the subnetwork).

A positive equilibrium $x$ is **Hurwitz stable** (`IsHurwitzStable`, [`ERK/Jacobian.lean`](ERK/Jacobian.lean)) when every eigenvalue of the reduced $9\times 9$ Jacobian — the field's derivative expressed in coordinates on the three-codimensional stoichiometric subspace — has strictly negative real part.

---

## 2. Model Assumptions and Scope Boundaries

The theorems are stated under explicit, non-negotiable hypotheses. They are listed here honestly, including what is *not* claimed.

**Positivity.** All rate vectors are strictly positive (`PosRates`) and all states strictly positive (`IsPos`), except that for the ERK subnetwork the single rate $k_{\mathrm{on}}$ is permitted to vanish. In `ERK/Reduction.lean` this is the structure `Admissible k` ($k_4\ge 0$, every other $k_i>0$) and its derived `Parameters.Valid` (the effective constants $a_1,\dots,a_7,a_9,\dots,a_{13}>0$ and $a_8\ge 0$).

**Motif hypotheses.** Every Feliu–Kaihnsa statement about a deletion carries `IsIsolatedIntermediateMotif` and, where the characteristic polynomial is compared, `OnlyIntermediateChannels`. The counterexamples are concrete networks for which these predicates are discharged by `decide`.

**What `HasSimpleHopfCrossing` does and does not assert.** It is a statement about a local family of equilibria and one eigenvalue branch: existence, differentiability, a simple purely imaginary eigenvalue at the base point, all other stoichiometric eigenvalues off the axis, and transversality at nonzero speed. It does *not* assert the existence of a periodic orbit; that is the content of the classical Hopf theorem, invoked only as interpretation.

**What the Lyapunov results assert.** `FirstLyapunovAtOne F l` ([`FeliuKaihnsa/Lyapunov.lean`](FeliuKaihnsa/Lyapunov.lean)) formalizes Kuznetsov's first Lyapunov coefficient at unit frequency as a specific real number built from a cubic radial jet, biorthonormal left/right eigenvectors, and the two polar corrections $h_{11},h_{20}$. The two suites prove the **sign** of that coefficient (negative, hence supercritical in the classical sense). Existence and stability of the limit cycle itself are consequences of the classical theorem, not claims proved here.

**The `netLV'` boundary case.** For the bimolecular family, the deleted network `netLV'` is shown to `AdmitsImaginaryPair` — a purely imaginary eigenvalue pair at one equilibrium — but **no** transverse Hopf crossing is claimed for it. The full network `netLV`, conversely, admits no purely imaginary stoichiometric eigenvalue at any positive data. So the reverse implication of the conjecture fails already at the level of the imaginary pair; this is stated at exactly that strength and no stronger.

**ERK witnesses are not closed-form.** The five (resp. three) witness equilibria are real roots of an explicit integer-coefficient eliminant, located by a strict sign change at two rational endpoints and the intermediate value theorem (`roots_in_intervals`, [`ERK/RootIntervals.lean`](ERK/RootIntervals.lean)). Hurwitz stability of the certified-stable witnesses is proved by kernel-checked interval-matrix certificates (integer similarity data plus rational enclosures), never by numerics.

---

## 3. Proof Architecture and Dependency Map

```mermaid
flowchart TD
  subgraph Shared["Shared mass-action calculus (ChemPaperLib.Kinetics)"]
    MA["massActionVF, IsPosEquilibrium, stoichSubspace"]
  end

  subgraph FK["FeliuKaihnsa suite"]
    FKDefs["Defs.lean (Jacobian = flux-weighted stoichiometry)"]
    Excl["Exclusions.lean (rational imaginary-pair certificates)"]
    Spec["Spectral.lean (root_isStoich, HasSimpleHopfCrossing)"]
    Cross["Crossing.lean (local inverse, crossing_from_factorization)"]
    Min["Minimality.lean (four_channels_needed)"]
    Net5["Net5*.lean (3 species, 5 channels)"]
    Net4["Net4*.lean (minimal rank-two)"]
    LV["NetLVReverseBimolecular.lean"]
    Planar["PlanarNetworks / TwoSpeciesBoundary (soundness)"]
    Lyap["Lyapunov.lean + Net4/Net5 Lyapunov"]
    CE["Counterexamples.lean (combined statements)"]
    FKStmt["Statement.lean (24 registered aliases)"]
  end

  subgraph ERKsuite["ERK suite"]
    ERKDefs["Defs.lean (paperODE, totals)"]
    ODE["ODE.lean (massActionVF = paperODE)"]
    Stoich["Stoichiometry.lean (stoich = ker conservation)"]
    Red["Reduction.lean (effective params, KineticRelations)"]
    Elim["Elimination.lean (eliminant, lift_root)"]
    Deg["Degree.lean (degree 7 / 5)"]
    Neg["NegativeBranch + Nonphysical (extra roots)"]
    UB["UpperBound.lean (equilibrium_count)"]
    Stab["StabilitySign / Slope / StableCount"]
    Wit["Witness* + *Stability (interval certificates)"]
    ERKStmt["Statement.lean (8 registered theorems)"]
  end

  MA --> FKDefs
  MA --> ERKDefs
  FKDefs --> Spec
  Excl --> Spec
  Spec --> Cross
  FKDefs --> Net5 & Net4 & LV
  Cross --> Net5 & Net4
  Net5 & Net4 & LV & Min & Planar & Lyap --> CE
  CE --> FKStmt
  ERKDefs --> ODE --> Red --> Elim --> Deg --> UB
  Stoich --> UB
  Elim --> Neg --> UB
  UB --> Stab --> Wit
  Wit --> ERKStmt
  UB --> ERKStmt
```

---

## 4. Step-by-Step Mathematical Derivation

### 4.1 Shared spectral calculus (`FeliuKaihnsa/Defs.lean`, `Spectral.lean`, `Crossing.lean`, `Exclusions.lean`)

**Jacobian as flux-weighted stoichiometry.** Differentiating the monomial $x^{\,c}$ term by term gives the Fréchet derivative of the field, and collecting terms yields the entry formula of §1.2 (`CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux`, [`FeliuKaihnsa/Defs.lean`](FeliuKaihnsa/Defs.lean)). At an equilibrium the flux balance $\sum_r v_r\,\mathrm{rxnVec}(r)_i = 0$ holds for each $i$ (`equilibrium_balance`); this is the single algebraic fact that drives every flux-ratio computation below.

**Roots are stoichiometric eigenvalues.** For a positive state and nonzero $z$, $z$ is a root of $\chi_J$ (over $\mathbb{C}$) if and only if it is a stoichiometric eigenvalue (`CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich` and `CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly`, [`FeliuKaihnsa/Spectral.lean`](FeliuKaihnsa/Spectral.lean)). The forward direction uses that $J$ maps every vector into the stoichiometric subspace; the nonzero hypothesis lets one divide the eigenvector back into the subspace.

**Rational exclusion certificates** ([`FeliuKaihnsa/Exclusions.lean`](FeliuKaihnsa/Exclusions.lean), namespace `CatalysisHopfCertificates`). Substituting $z=w\,i$ ($w>0$) into a monic cubic $z^3+az^2+bz+c$ and separating real and imaginary parts gives $c = a b$ at any purely imaginary root (`cubic_imaginary`); for a monic quadratic $z^2+az+b$ it gives $a=0$ and $b>0$ (`quadratic_imaginary`). Each deleted network reduces to one closed-form positivity inequality: for the rank-three deletions $(b+y)(3xb)-2xby = xb(3b+y)>0$ (`rank_three_deleted`), contradicting $c=ab$; for the rank-two deletion, vanishing trace forces $y=x+b$ and then the constant term is $-(x^2+3xb+3b^2)<0$ (`rank_two_deleted`); for the Lotka–Volterra deletion $tx b^2>0$ (`lv_full`). These are collected as the non-existence lemmas `rank_three_no_pair`, `rank_two_no_pair`, `lv_no_pair`.

**From a factorized family to a crossing** (`crossing_from_factorization`, [`FeliuKaihnsa/Crossing.lean`](FeliuKaihnsa/Crossing.lean)). If along a smooth family the characteristic polynomial factors as $\big(X-d(m)\big)\big(X^2-2a(m)X+b(m)\big)$ with $a(u)=0$, $b(u)=1$, the eigenvalue branch $\lambda(m)=a(m)+\sqrt{b(m)-a(m)^2}\,i$ is differentiable near $u$, equals $i$ at $u$, is a simple root, and has crossing speed $\tfrac{d}{dm}\operatorname{Re}\lambda = a'(u)$. Supplying $a'(u)\neq 0$ (and that $d(u)=0$ does not make $0$ a stoichiometric eigenvalue, excluding a spurious collision) produces `UnitCrossingInFamily`, hence `HasSimpleHopfCrossing`. The local inverse giving the parameter $m\mapsto$ root is `localParameter`. Absence of any imaginary pair excludes a crossing outright (`no_crossing_of_no_pair`).

**Deletion bookkeeping.** `CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich` ([`FeliuKaihnsa/Minimality.lean`](FeliuKaihnsa/Minimality.lean)) proves that removing the reverse step does not change the stoichiometric subspace, because $\mathrm{rxnVec}(r)=-\mathrm{rxnVec}(f)$ on the motif. The surviving-channel reindexing is handled by `surviving`/`sum_surviving` ([`FeliuKaihnsa/Spectral.lean`](FeliuKaihnsa/Spectral.lean)).

### 4.2 Three species, five channels (`FeliuKaihnsa/Net5Simultaneous.lean`, `Net5Hopf.lean`)

The network `net5` has 3 species, 7 complexes and 5 channels. Its motif is isolated with only-intermediate channels (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels`), the stoichiometric subspace is all of $\mathbb{R}^3$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich`), and every complex has molecularity at most three (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity`).

**Base point.** At rates $(2,1,\tfrac53,3,\tfrac{10}{3})$ and equilibrium $(1,1,\tfrac35)$ the Jacobian and characteristic polynomial are (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly`):

$$J=\begin{pmatrix} -2 & -1 & 10/3 \\ -5 & -3 & 5 \\ 3 & 3 & -5 \end{pmatrix}, \qquad \chi_J=(X+10)(X^2+1).$$

So $\pm i$ is a purely imaginary stoichiometric eigenvalue (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair`) and $-10$ is the third, real, eigenvalue (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue`).

**Crossing family.** The positive family $\mathrm{rates5}(m)=(2,m,\tfrac53,3,\tfrac{10}{3})$, $\mathrm{state5}(m)=(\tfrac1m,\tfrac1m,\tfrac{3}{5m^2})$ (equal to the base data at $m=1$, `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch`) has characteristic polynomial (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly`)

$$\chi(m) \;=\; X^3+\frac{5(m+1)}{m}X^2+\frac{1}{m^2}X+\frac{10}{m^2}.$$

Tracking the real root through `localParameter` and factoring out the quadratic yields `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data` and then a unit-frequency crossing with transversal slope $\tfrac{5}{202}\neq 0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing`).

**After deletion.** Set $\mathrm{net5}'=\mathrm{removeReaction}\,\mathrm{net5}\,(\mathrm{Fin.last}\,4)$. At any positive equilibrium the four surviving fluxes are forced by flux balance into the ratio $(2v,v,v,v)$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux`): the first surviving channel carries twice the common flux $v$, so the fluxes are *not* all equal. Writing $A=v/x_0$, $B=v/x_1$, $Y=v/x_2$, the reduced Jacobian and characteristic polynomial are (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly`)

$$J'=\begin{pmatrix} 0 & B & 0 \\ -3A & -B & Y \\ A & B & -Y \end{pmatrix}, \qquad \chi_{J'}=X^3+(B+Y)X^2+3AB\,X+2ABY.$$

By `cubic_imaginary` a purely imaginary root would need $2ABY=(B+Y)\cdot 3AB$, i.e. $xb(3b+y)=0$, impossible for positive data (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair`); hence no crossing (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing`) and $(X+10)(X^2+1)$ is not realizable (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct`). The second Hurwitz determinant is strictly positive, $\Delta_2 = \tfrac{1}{x_0 x_1}v^3\big(\tfrac{3}{x_1}+\tfrac{1}{x_2}\big)>0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz`, [`FeliuKaihnsa/Hurwitz.lean`](FeliuKaihnsa/Hurwitz.lean)). The combined statement `CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples` ([`FeliuKaihnsa/Counterexamples.lean`](FeliuKaihnsa/Counterexamples.lean)) packages crossing, imaginary pair and reduced-polynomial realization as holding for `net5` and failing for `net5'`.

### 4.3 The minimal rank-two example and why four channels are needed (`FeliuKaihnsa/Net4MinimalRank2.lean`, `Net4Hopf.lean`, `Minimality.lean`)

**Minimality.** `CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed` ([`FeliuKaihnsa/Minimality.lean`](FeliuKaihnsa/Minimality.lean)) proves that for an isolated intermediate motif over a network with a positive equilibrium and stoichiometric rank at least two, at least four channels are necessary. The argument: on the motif $\mathrm{rxnVec}(r)=-\mathrm{rxnVec}(f)$, and if only $f,r,o$ existed, flux balance would force $\mathrm{rxnVec}(o)$ into the line $\mathbb{R}\cdot\mathrm{rxnVec}(f)$, making the stoichiometric subspace one-dimensional — contradicting rank $\ge 2$. Hence a rank-two refutation cannot be smaller than the four-channel `net4`.

**Base point.** `net4` has 3 species, 5 complexes, 4 channels, stoichiometric rank two with the single conservation law $v_0-v_1-v_2=0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation`). At rates $(1,\tfrac{2}{29},\tfrac{29}{21},\tfrac{16}{609})$ and equilibrium $(1,1,\tfrac{29}{2})$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly`):

$$J=\begin{pmatrix} 13/21 & 47/21 & 16/609 \\ -16/21 & -11/21 & 74/609 \\ 29/21 & 58/21 & -2/21 \end{pmatrix}, \qquad \chi_J=X(X^2+1).$$

Projecting onto the two-dimensional stoichiometric leaf via `onLeaf` gives the reduced matrix $\big(\begin{smallmatrix}131/203 & 449/203\\ -130/203 & -131/203\end{smallmatrix}\big)$ with reduced characteristic polynomial exactly $X^2+1$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly`), so $\pm i$ is a stoichiometric eigenvalue (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair`) and $0$ is not (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich`).

**Crossing family and deletion.** The family $\mathrm{rates4}(m)=(m,\tfrac{2}{29},\tfrac{29}{21},\tfrac{16}{609})$ with the leaf-adapted state produces a unit-frequency crossing of slope $-\tfrac{355}{294}\neq 0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing`). Deleting the reverse step, with $A=v/x_0$, $B=v/x_1$, $Y=v/x_2$, the reduced characteristic polynomial is (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced`)

$$X^2+(Y-A-B)X+(AB-AY-3BY).$$

Whenever the reduced trace vanishes ($Y=A+B$) the determinant equals $-(A^2+3AB+3B^2)<0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero`), so no purely imaginary pair exists (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair`), $X^2+1$ is not realizable (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct`, `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct`), and no crossing survives (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing`). Combined: `CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples`.

### 4.4 The bimolecular reverse implication (`FeliuKaihnsa/NetLVReverseBimolecular.lean`)

`netLV` is a Lotka–Volterra-type network, 3 species, 5 channels, all complexes of molecularity at most two (`CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular`), full stoichiometric rank (`CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich`). At rates $(1,1,1,2,1)$ and equilibrium $(1,1,1)$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian`, `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly`):

$$J=\begin{pmatrix} 0 & -1 & 0 \\ 1 & -1 & 1 \\ 0 & 2 & -2 \end{pmatrix}, \qquad \chi_J=X^3+3X^2+X+2.$$

With $A=v/x_0$, $B=v/x_1$, $Y=v/x_2$ and the backward-to-forward flux ratio $q=t/v$, the full-network characteristic polynomial is $X^3+(qB+(1+q)Y)X^2+AB\,X+(1+q)Y\!AB$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly`); `lv_no_pair` (via $txb^2>0$) excludes any purely imaginary pair, so the full network has no imaginary pair and no crossing (`CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair`, `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing`), with $\Delta_2 = \tfrac{1}{x_0 x_1^2}\,t\,v^2>0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz`).

Deleting the bimolecular reverse step gives `netLV'`. At the all-unit rates `lvUnitRates` and equilibrium $(1,1,1)$ its characteristic polynomial is $(X+1)(X^2+1)$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly`), so `netLV'` **does** admit a purely imaginary pair $\pm i$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair`), with $\Delta_2=0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz`). This is a spectral statement, not a bifurcation: `AdmitsImaginaryPair netLV'` holds while `AdmitsImaginaryPair netLV` fails, and the reduced polynomial $X^3+3X^2+X+2$ realized by `netLV` is not realizable by `netLV'` (`CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct`). Combined: `CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples`. The witness rate vectors on the two sides are genuinely different and not interchangeable.

### 4.5 The two-species boundary: the deletion is sound (`FeliuKaihnsa/PlanarNetworks.lean`, `TwoSpeciesBoundary.lean`)

For two species the deletion provably preserves what the counterexamples break. Parameterizing any isolated-intermediate two-species motif, the full and deleted Jacobians take the normal forms

$$M=\begin{pmatrix}(d-a^2 t)u & (at+bv)w\\ a(t+v)u & -(t+v)w\end{pmatrix}, \qquad P=\begin{pmatrix} du & bvw \\ avu & -vw\end{pmatrix}$$

([`FeliuKaihnsa/TwoSpeciesBoundary.lean`](FeliuKaihnsa/TwoSpeciesBoundary.lean), with $a,b\in\mathbb{N}$ off-diagonal multiplicities and $u,w,v,t>0$). Both discriminants are nonnegative, $\operatorname{tr}^2-4\det\ge 0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants`), so neither matrix can carry a nonzero purely imaginary eigenvalue. The cooperative sign structure ($J_{ij}\ge 0$ for $i\ne j$) makes this hold at every positive state (`planar_full_spectrum`, `planar_deleted_spectrum`), giving `CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full` and `CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted` ([`FeliuKaihnsa/PlanarNetworks.lean`](FeliuKaihnsa/PlanarNetworks.lean)).

Moreover the deletion realizes the *same* characteristic polynomial: by an intermediate-value argument on a quadratic in the rescaling factor one finds fresh positive rates $u',w'$ (not inherited from the original) matching both trace and determinant (`CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment`), and lifting through the motif presentation yields `CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment` and `CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment`: every reduced polynomial realized by such a planar full network is realized by its deletion. So within two-species isolated-intermediate motifs the deletion preserves the characteristic polynomial and the exclusion of nonzero imaginary eigenvalues; the counterexamples cannot be pushed below three species and rank two.

### 4.6 Supercriticality: first Lyapunov coefficients (`FeliuKaihnsa/Lyapunov.lean`, `Net4Lyapunov.lean`, `Net5Lyapunov.lean`)

At a translated equilibrium the complexified field is expanded as a cubic radial jet $F(z u)_i = z(Au)_i+z^2 Q(u)_i+z^3 T(u)_i+z^4 p(z)$ with polynomial remainder $p$ (`CubicJet`), and `complexVF_real` confirms the complexified field restricts to the real mass-action field. `FirstLyapunovAtOne F l` fixes a right eigenvector $q$ ($Aq=iq$, $q_0=1$), a biorthonormal left eigenvector ($\mathrm{row}\cdot A=i\,\mathrm{row}$, $\mathrm{row}\cdot q=1$), the polar corrections $A h_{11}=\mathrm{polarTwo}\,Q\,q\,\bar q$ and $(2i)h_{20}-Ah_{20}=\mathrm{polarTwo}\,Q\,q\,q$, and sets $l$ to the real part of the assembled third-order term, halved.

The two families are supercritical in the classical sense: the rank-two family has $l=-\tfrac{448865}{132006}<0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov`, [`FeliuKaihnsa/Net4Lyapunov.lean`](FeliuKaihnsa/Net4Lyapunov.lean)) and the five-channel family has $l=-\tfrac{6985}{34138}<0$ (`CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov`, [`FeliuKaihnsa/Net5Lyapunov.lean`](FeliuKaihnsa/Net5Lyapunov.lean)). The jets and eigenvectors are explicit Gaussian rationals, verified by `norm_num` over the complex field; `CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real` and `CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real` tie the translated fields back to the real networks. The signatures stop at the sign of $l$; the periodic orbit is the classical consequence.

### 4.7 ERK: the mass-action field is the published ODE, and conservation (`ERK/ODE.lean`, `Stoichiometry.lean`)

`CatalysisHopfERK.ERK.erkFull_massActionVF` and `erkKonZero_massActionVF` ([`ERK/ODE.lean`](ERK/ODE.lean)) prove, entry by entry, that the general `massActionVF` of `erkFullNet` and `erkKonZeroNet` equals the explicit twelve-dimensional `paperODE`. Every later statement is therefore about the network itself, not a hand transcription.

The conservation map sends a state to its three totals $\big(\text{substrate},\ \text{kinase},\ \text{phosphatase}\big)$. `erkFull_stoich` and `erkKonZero_stoich` ([`ERK/Stoichiometry.lean`](ERK/Stoichiometry.lean)) prove the stoichiometric subspace is exactly $\ker$ of this map, by exhibiting an explicit $9$-column lift (`liftColumn`/`liftCoords`) with left inverse `tailCoords`. Consequently two positive states are compatible iff they share all three totals (`erkFull_compat`, `erkKonZero_compat`, and the `PosCompatClass` forms). This collapses a twelve-dimensional equilibrium problem to a one-dimensional one on a leaf.

### 4.8 Reduction, elimination and the degree bound (`ERK/Reduction.lean`, `Elimination.lean`, `Degree.lean`)

**Effective parameters and kinetic relations.** Each admissible rate vector defines thirteen positive effective constants $a_1,\dots,a_{13}$ (`effective`, `Parameters.Valid`, [`ERK/Reduction.lean`](ERK/Reduction.lean)). Any zero of `paperODE` satisfies nine algebraic `KineticRelations` (e.g. $a_{12}x_2 x_{11}=x_3$, $x_6=a_1 x_4$), proved by clearing denominators from the ODE rows (`kineticRelations_of_ODE`).

**Reconstruction from one free coordinate.** Introduce $u = x_1/x_2$ (kinase-to-free-phosphatase ratio on the leaf). The relations let every concentration be written through rational functions $r_4,r_6,r_8,r_{11}$ of $u$ times the bound concentration $y$, recovering the full state as $x = \mathrm{lift}(u,x_2,x_4)$ (`Parameters.reconstruct`). The map $(u,z,y)\mapsto\mathrm{lift}(u,z,y)$ is positive (`lift_pos`, [`ERK/PhysicalBranch.lean`](ERK/PhysicalBranch.lean)) and, on a fixed compatibility class, injective: the substrate total is strictly monotone in $y$ once $z$ is eliminated by phosphatase conservation (`bound_unique`, `lift_injective_fixed_totals`, [`ERK/Elimination.lean`](ERK/Elimination.lean)).

**The eliminant.** Clearing the totals to polynomials in $u$ produces (`alpha`, `beta`, `eta`, `d`, `n`, `clearing`) a single real polynomial

$$\mathrm{eliminant}(s,r,c) \;=\; c\,X(\alpha+\beta)(X-r)\,n_r \;+\; \eta(X-r)\,d \;-\; s\,X\,d\,n_r,$$

where $s,c$ are the substrate and phosphatase totals and $r=\text{totalKinase}/\text{totalPhosphatase}$. `lift_root` ([`ERK/Elimination.lean`](ERK/Elimination.lean)) proves the forward implication: every positive equilibrium of the class gives a root $u$ of the eliminant. (The converse needs extra physical-feasibility data, supplied separately by `curve`, `curve_spec`, `lift_relations`.)

**Degree.** `degree_full` ([`ERK/Degree.lean`](ERK/Degree.lean)) shows the eliminant has degree $7$ with positive leading coefficient when the rebinding rate $a_8/a_{13}>0$, and `degree_zero` shows degree $5$ with positive leading coefficient when it vanishes. These two numbers are the source of the equilibrium counts $5$ and $3$.

**Extra roots.** The eliminant always has a negative root (`negative_root`), because an odd-degree polynomial with positive leading coefficient and positive value at $0$ (`eval_zero_pos`) must cross zero on the negative axis. It also has a positive root that belongs to a *non-physical* branch — negative kinase — located by a continuity/IVT argument on `negativeKinase` (`nonphysical_root`, `exists_negativeKinase`, `negativeBranch_totals`, [`ERK/Nonphysical.lean`](ERK/Nonphysical.lean), [`ERK/NegativeBranch.lean`](ERK/NegativeBranch.lean)). These two non-physical roots are what lower the count from the raw degree.

### 4.9 The equilibrium-count upper bound (`ERK/UpperBound.lean`)

`CatalysisHopfERK.ERK.equilibrium_count` ([`ERK/UpperBound.lean`](ERK/UpperBound.lean)) assembles the pieces. For a finite set $S$ of positive equilibria in one class, the map $x\mapsto u(x)=x_1/x_2$ is injective (by `lift_injective_fixed_totals`), each image is a positive root of the eliminant (`lift_root`), and the eliminant additionally has one negative root $b<0$ and one positive non-physical root $g$. The counting lemma `root_count` then gives $\lvert S\rvert+2 \le \deg(\mathrm{eliminant})$: the physical roots, the negative root, and (when the non-physical positive root is a genuine double root of the eliminant, handled by `double_factor` and `branch_sign`) a second unit of multiplicity, all fit inside the degree. With $\deg=7$ this yields $\lvert S\rvert\le 5$ (`CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria`, [`ERK/Statement.lean`](ERK/Statement.lean)); with $\deg=5$, $\lvert S\rvert\le 3$ (`CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria`). The sign lemma `branch_sign` proves $0\le d(u)\,n_r(u)$ at every physical-branch equilibrium — a polynomial inequality in the two eliminant factors, with no derivative and no Hurwitz hypothesis.

### 4.10 The stable-count bound (`ERK/StabilitySign.lean`, `Slope.lean`, `StableCount.lean`)

The stable count is *not* obtained by differentiating the eliminant. Three facts combine in `CatalysisHopfERK.ERK.stable_count` ([`ERK/StableCount.lean`](ERK/StableCount.lean)).

1. **A stable equilibrium has negative reduced determinant.** If every eigenvalue of the real $9\times 9$ reduced Jacobian has negative real part, then its determinant is negative, because the characteristic polynomial is monic of odd degree $9$ with all roots in the left half-plane, forcing $\det = -\chi(0)<0$ (`det_neg_of_hurwitz`, [`ERK/StabilitySign.lean`](ERK/StabilitySign.lean)).
2. **The determinant is a negative multiple of the kinase-curve slope.** Along the physical branch parameterized by $u$, `determinant_slope` ([`ERK/Slope.lean`](ERK/Slope.lean)) identifies $\det\big(\text{reducedJac}\big) = -C\,E'(u)$ with an explicit constant $C>0$, where $E(u)=\text{totalKinase}$ along the branch (`kinaseCurve`). Hence Hurwitz stability forces $E'(u)>0$: stable equilibria sit where the kinase-total curve is strictly increasing.
3. **Increasing roots interlace.** For a continuous $E$ on $(0,\infty)$, any two points of a level set $E=\text{const}$ at which $E$ is increasing leave a third level-set point strictly between them (`between_increasing_roots`); iterating gives a set $T$ with $2\lvert S\rvert\le\lvert T\rvert+1$ (`increasing_roots_count`).

Since the points of $T$ are themselves positive equilibria of the class, the equilibrium bound $\lvert T\rvert\le n$ gives $2\lvert S\rvert\le n+1$. With $n=5$ this yields at most $3$ stable (`CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria`); with $n=3$, at most $2$ (`CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria`). The fine Jacobian structure feeding step 1–2 — monomial entries (`ERK/JacobianEntries.lean`), kinetic-minor signs ([`ERK/KineticMinor.lean`](ERK/KineticMinor.lean)) and the tangent-column computation (`ERK/Tangents.lean`, `ERK/CurveDifferentiation.lean`) — is kept exact throughout.

### 4.11 Sharpness: witnesses and the refutation of Conjecture 5.10 (`ERK/WitnessFull.lean`, `WitnessKonZero.lean`, `*Stability.lean`, `Sharpness.lean`)

**Full network.** At the explicit rate vector `FullWitness.rates` $=(400,1,1,1,100,200,2,1,1,1,\tfrac{27}{4},18,1,46,45,201,1,200)$ the eliminant specializes (after clearing) to the degree-seven integer polynomial

$$\mathrm{poly}(u)=152000000\,u^7-1744768000\,u^6+7113505720\,u^5-12010303978\,u^4+7164741031\,u^3-753107032\,u^2-249929634\,u+27040932,$$

which has six positive roots (five corresponding to positive equilibria and one in $(3.69, 3.70)$ yielding a non-physical state, plus one negative root); the five physical positive roots lie in five disjoint rational brackets (`FullWitness.roots` via `roots_in_intervals`). Each root $u$ reconstructs a positive state `state u` in the class of totals $(\tfrac{107}{25},\tfrac{37}{10},1)$: positivity on the physical domain is `physical`, the equilibrium identity is `kinetic`, and the totals are `conserved`. The five states are distinct because $u=x_1/x_2$ separates them. This gives `CatalysisHopfERK.ERK.erkFull_five_posEquilibria` ([`ERK/Statement.lean`](ERK/Statement.lean)): five distinct positive equilibria, matching the upper bound of five.

Hurwitz stability of the equilibria at the three even root-indices $0,2,4$ is certified by `interval_stable` ([`ERK/IntervalMatrix.lean`](ERK/IntervalMatrix.lean)): a scaled $9\times 9$ Jacobian is placed inside rational entrywise enclosures, an integer similarity pair $(B,T)$ with $TB=d\,\mathbf 1$ ($d>0$) diagonalizes the sign structure, and a Gershgorin-style row bound (`Gershgorin.lean`, `FullPolynomialMatrix.lean`) proves every eigenvalue has negative real part, evaluated by `decide` (`stable0`, `stable2`, `stable4` in [`ERK/FullStability.lean`](ERK/FullStability.lean)). The combined `CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10` exhibits the five equilibria with three simultaneously Hurwitz-stable — refuting the bound recorded as Conjecture 5.10 of the model's source, which the three-stable count violates.

**Subnetwork $k_{\mathrm{on}}=0$.** At `KonZeroWitness.rates` the eliminant is the degree-five integer polynomial $464350\,u^5-702105\,u^4-1094184\,u^3+1060363\,u^2-188832\,u+4452$, with three bracketed positive roots in the class of totals $(5,\tfrac{7}{5},1)$, giving `CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria`, and exactly indices $0,2$ stable. The exhaustiveness lemma `exhaustive_family` ([`ERK/Sharpness.lean`](ERK/Sharpness.lean)) upgrades the attained maxima to an exact description: `CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable` states the positive equilibria in that class are precisely the three exhibited, and precisely the first and third are Hurwitz stable.

---

## 5. Complete Verified Theorem Index

All **102** declarations registered in [`formalization.yaml`](../../formalization.yaml) are listed below, grouped by theme. The three registered entry modules are `Conjectures.CatalysisHopfERK.ERK.Statement` (8 theorems), `Conjectures.CatalysisHopfERK.FeliuKaihnsa.Certificates` (70 re-exported theorems) and `Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement` (24 re-exported theorems). Each re-exported Feliu–Kaihnsa name is an `alias` under the namespace `CatalysisHopfERK.FeliuKaihnsa.Statement`; the "Source" column links the file where the underlying theorem is proved. The "Entry" column records the registering module: **C** = `...FeliuKaihnsa.Certificates`, **S** = `...FeliuKaihnsa.Statement`.

### 5.1 ERK network — module `Conjectures.CatalysisHopfERK.ERK.Statement`

All 8 declarations below are listed by their registered fully qualified Lean names under `CatalysisHopfERK.ERK`.

| Fully qualified Lean name | Meaning | Source |
|---|---|---|
| `CatalysisHopfERK.ERK.erkFull_five_posEquilibria` | Five distinct positive equilibria in one class (bound attained) | [ERK/Statement.lean](ERK/Statement.lean) |
| `CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria` | At most five positive equilibria per class, all 18 rates positive | [ERK/Statement.lean](ERK/Statement.lean) |
| `CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria` | At most three Hurwitz-stable positive equilibria | [ERK/Statement.lean](ERK/Statement.lean) |
| `CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10` | Five equilibria with three stable; refutes Conjecture 5.10 | [ERK/Statement.lean](ERK/Statement.lean) |
| `CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria` | Three positive equilibria when the re-binding rate vanishes | [ERK/Statement.lean](ERK/Statement.lean) |
| `CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria` | At most three positive equilibria for the 17-channel subnetwork | [ERK/Statement.lean](ERK/Statement.lean) |
| `CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria` | At most two Hurwitz-stable positive equilibria | [ERK/Statement.lean](ERK/Statement.lean) |
| `CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable` | Exact description: precisely three equilibria, precisely two stable | [ERK/Statement.lean](ERK/Statement.lean) |

### 5.2 General spectral calculus and minimality

All 94 declarations in Sections 5.2–5.6 are listed by their registered fully qualified Lean names under `CatalysisHopfERK.FeliuKaihnsa.Statement`.

| Fully qualified Lean name | Meaning | Entry | Source |
|---|---|---|---|
| `CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF` | Jacobian is the Fréchet derivative of the field | S | [FeliuKaihnsa/Defs.lean](FeliuKaihnsa/Defs.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply` | Closed-form Jacobian entries | C | [FeliuKaihnsa/Defs.lean](FeliuKaihnsa/Defs.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux` | Jacobian as flux-weighted stoichiometry | C | [FeliuKaihnsa/Defs.lean](FeliuKaihnsa/Defs.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly` | Stoichiometric eigenvalue is a charpoly root | C | [FeliuKaihnsa/Defs.lean](FeliuKaihnsa/Defs.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich` | Nonzero charpoly root is a stoichiometric eigenvalue | C | [FeliuKaihnsa/Spectral.lean](FeliuKaihnsa/Spectral.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed` | Rank-two motif needs at least four channels | S | [FeliuKaihnsa/Minimality.lean](FeliuKaihnsa/Minimality.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich` | Deleting the reverse step preserves the stoichiometric subspace | S | [FeliuKaihnsa/Minimality.lean](FeliuKaihnsa/Minimality.lean) |

### 5.3 Three species, five channels (`net5`)

| Lean name | Meaning | Entry | Source |
|---|---|---|---|
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif` | Isolated intermediate motif | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels` | Only-intermediate channels | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity` | Every complex has molecularity at most three | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich` | Full stoichiometric rank | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive` | Witness rates strictly positive | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium` | Witness state is a positive equilibrium | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian` | Explicit Jacobian matrix | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly` | Characteristic polynomial equals $(X+10)(X^2+1)$ | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair` | Purely imaginary eigenvalue pair present | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue` | The third eigenvalue is the negative real $-10$ | C | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch` | Base data lies on the parameter family at $m=1$ | C | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq` | Family positive equilibrium for $m>0$ | C | [FeliuKaihnsa/Net5Hopf.lean](FeliuKaihnsa/Net5Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly` | Family characteristic polynomial in $m$ | C | [FeliuKaihnsa/Net5Hopf.lean](FeliuKaihnsa/Net5Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data` | Real-root tracking and slope data | C | [FeliuKaihnsa/Net5Hopf.lean](FeliuKaihnsa/Net5Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family` | Unit-frequency crossing, slope $5/202$ | C | [FeliuKaihnsa/Net5Hopf.lean](FeliuKaihnsa/Net5Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing` | Simple Hopf crossing present | S | [FeliuKaihnsa/Net5Hopf.lean](FeliuKaihnsa/Net5Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov` | First Lyapunov coefficient $-6985/34138<0$ | S | [FeliuKaihnsa/Net5Lyapunov.lean](FeliuKaihnsa/Net5Lyapunov.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real` | Complexified field restricts to the real field | C | [FeliuKaihnsa/Net5Lyapunov.lean](FeliuKaihnsa/Net5Lyapunov.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux` | Surviving fluxes in ratio $(2v,v,v,v)$ | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac` | Deleted-network Jacobian | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly` | Deleted characteristic polynomial | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair` | No purely imaginary eigenvalue after deletion | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing` | No Hopf crossing after deletion | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct` | $(X+10)(X^2+1)$ not realizable after deletion | C | [FeliuKaihnsa/Net5Simultaneous.lean](FeliuKaihnsa/Net5Simultaneous.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz` | Second Hurwitz determinant strictly positive | S | [FeliuKaihnsa/Hurwitz.lean](FeliuKaihnsa/Hurwitz.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples` | Combined five-channel counterexample | S | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |

### 5.4 Minimal rank-two example (`net4`)

| Lean name | Meaning | Entry | Source |
|---|---|---|---|
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif` | Isolated intermediate motif | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels` | Only-intermediate channels | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive` | Witness rates strictly positive | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium` | Witness state is a positive equilibrium | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian` | Explicit Jacobian matrix | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly` | Characteristic polynomial equals $X(X^2+1)$ | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair` | Purely imaginary eigenvalue pair present | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply` | Leaf-projection action on the Jacobian | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich` | Stoichiometric subspace is the conservation kernel | S | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank` | Stoichiometric rank equals two | S | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly` | Reduced characteristic polynomial equals $X^2+1$ | S | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux` | Surviving fluxes all equal | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac` | Deleted-network Jacobian | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly` | Deleted characteristic polynomial | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced` | Deleted reduced characteristic polynomial | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair` | No purely imaginary eigenvalue after deletion | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing` | No Hopf crossing after deletion | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct` | $X(X^2+1)$ not realizable after deletion | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct` | $X^2+1$ not realizable on the leaf after deletion | C | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero` | Vanishing reduced trace forces negative determinant | S | [FeliuKaihnsa/Net4MinimalRank2.lean](FeliuKaihnsa/Net4MinimalRank2.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation` | Linear conservation law of the network | C | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian` | Explicit reduced Jacobian on the leaf | C | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate` | Base rates lie on the parameter family at $m=1$ | C | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich` | Zero is not a stoichiometric eigenvalue | C | [FeliuKaihnsa/Net4Hopf.lean](FeliuKaihnsa/Net4Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch` | Family positive equilibrium and factored charpoly | C | [FeliuKaihnsa/Net4Hopf.lean](FeliuKaihnsa/Net4Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data` | Real-root tracking and slope data | C | [FeliuKaihnsa/Net4Hopf.lean](FeliuKaihnsa/Net4Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing` | Simple Hopf crossing present | C | [FeliuKaihnsa/Net4Hopf.lean](FeliuKaihnsa/Net4Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family` | Unit-frequency crossing, slope $-355/294$ | S | [FeliuKaihnsa/Net4Hopf.lean](FeliuKaihnsa/Net4Hopf.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov` | First Lyapunov coefficient $-448865/132006<0$ | S | [FeliuKaihnsa/Net4Lyapunov.lean](FeliuKaihnsa/Net4Lyapunov.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real` | Complexified field restricts to the real field | C | [FeliuKaihnsa/Net4Lyapunov.lean](FeliuKaihnsa/Net4Lyapunov.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples` | Combined four-channel counterexample | S | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |

### 5.5 Bimolecular reverse implication (`netLV`)

| Lean name | Meaning | Entry | Source |
|---|---|---|---|
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif` | Isolated intermediate motif | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels` | Only-intermediate channels | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich` | Full stoichiometric rank | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive` | Full-network witness rates positive | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium` | Full-network witness equilibrium | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian` | Full-network Jacobian matrix | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly` | Full charpoly equals $X^3+3X^2+X+2$ | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular` | Every complex has molecularity at most two | S | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux` | Full-network flux balance $(v,v,v,v+t,t)$ | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac` | Full-network Jacobian in flux parameters | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly` | Full-network charpoly in flux parameters | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair` | Full network admits no purely imaginary eigenvalue | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing` | Full network admits no Hopf crossing | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz` | Full-network second Hurwitz determinant positive | S | [FeliuKaihnsa/Hurwitz.lean](FeliuKaihnsa/Hurwitz.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive` | Deleted-network unit rates positive | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium` | Deleted-network unit-rate equilibrium | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair` | Deleted network admits a purely imaginary pair | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly` | Deleted charpoly equals $(X+1)(X^2+1)$ | S | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux` | Deleted-network flux balance all equal | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac` | Deleted-network Jacobian | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly` | Deleted-network charpoly in flux parameters | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct` | $X^3+3X^2+X+2$ not realizable after deletion | C | [FeliuKaihnsa/NetLVReverseBimolecular.lean](FeliuKaihnsa/NetLVReverseBimolecular.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz` | Deleted second Hurwitz determinant vanishes | S | [FeliuKaihnsa/Hurwitz.lean](FeliuKaihnsa/Hurwitz.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples` | Combined bimolecular counterexample | S | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |

### 5.6 Two-species boundary (soundness)

| Lean name | Meaning | Entry | Source |
|---|---|---|---|
| `CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants` | Both planar discriminants are nonnegative | C | [FeliuKaihnsa/TwoSpeciesBoundary.lean](FeliuKaihnsa/TwoSpeciesBoundary.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full` | Full planar network: nonnegative discriminant, no imaginary pair | S | [FeliuKaihnsa/PlanarNetworks.lean](FeliuKaihnsa/PlanarNetworks.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted` | Deleted planar network: same spectral exclusion | S | [FeliuKaihnsa/PlanarNetworks.lean](FeliuKaihnsa/PlanarNetworks.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment` | Deletion realizes the same characteristic polynomial | S | [FeliuKaihnsa/TwoSpeciesBoundary.lean](FeliuKaihnsa/TwoSpeciesBoundary.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment` | Containment of the characteristic polynomial under deletion | S | [FeliuKaihnsa/PlanarNetworks.lean](FeliuKaihnsa/PlanarNetworks.lean) |
| `CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment` | Every reduced polynomial of the full network is realized by the deletion | S | [FeliuKaihnsa/Counterexamples.lean](FeliuKaihnsa/Counterexamples.lean) |

---

## 6. Reproducibility

From the repository root, with `elan` selecting `leanprover/lean4:v4.36.0` and the precompiled Mathlib `v4.36.0` oleans fetched via `lake exe cache get`:

```bash
# Build both suites through the umbrella module
lake build Conjectures.CatalysisHopfERK.Main

# Kernel axiom audit of a registered entry module (every declaration must be a
# theorem whose axioms lie in {propext, Classical.choice, Quot.sound})
scripts/verify_axioms.sh --profile standard_only \
  Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10

# Full repository metadata, hygiene and axiom audit
bash scripts/build_all.sh
python3 -B scripts/check_repo.py

# Static-only pass (no kernel replay), used as the regression gate here
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

The static gate validates the registry, statement hashes, public hygiene and the Lean source scan without rebuilding; the full `check_repo.py` additionally replays the kernel axiom audit for every registered entry module.

---

## References

- E. Feliu and N. Kaihnsa, *Network reduction and absence of Hopf bifurcations in dual phosphorylation networks with three intermediates*, [arXiv:2405.16179](https://arxiv.org/abs/2405.16179) (2024) — the conjecture and the three-species setting refuted in [`FeliuKaihnsa/`](FeliuKaihnsa/).
- N. Obatake, A. Shiu, X. Tang, and A. Torres, *Oscillations and bistability in a model of ERK regulation*, [arXiv:1903.02617](https://arxiv.org/abs/1903.02617) (2019) — the full ERK network of [`ERK/Defs.lean`](ERK/Defs.lean) and the source of Conjecture 5.10.
- Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Springer (2004) — normalization of the first Lyapunov coefficient used in [`FeliuKaihnsa/Lyapunov.lean`](FeliuKaihnsa/Lyapunov.lean).
- M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer (2019) — stoichiometric subspaces, compatibility classes and the deficiency-zero background.
- C. Conradi, D. Flockerzi, J. Raisch, and J. Stelling, *Subnetwork analysis reveals dynamic features of complex (bio)chemical networks*, PNAS **104** (2007) — elimination of conserved quantities in phosphorylation cascades.

See also the suite overview in [`README.md`](README.md) and the registered statement surface in [`formalization.yaml`](../../formalization.yaml) and [`PROOFS.md`](../../docs/PROOFS.md).

