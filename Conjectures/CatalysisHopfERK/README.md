# Catalytic Reverse-Step Deletion and the Steady States of Distributive Double Phosphorylation

This directory contains two kernel-verified Lean 4 formalization suites built directly on the mass-action theory of `ChemPaperLib.Kinetics.ReactionNetwork` (entry point [`Main.lean`](Main.lean)):

1. [`FeliuKaihnsa/`](FeliuKaihnsa/) — a refutation, with structural analysis and a minimality theorem, of the Feliu–Kaihnsa conjecture (2026, [arXiv:2405.16179](https://arxiv.org/abs/2405.16179)) that deleting a catalytic reverse step from a reaction network preserves the existence of a simple Hopf bifurcation.
2. [`ERK/`](ERK/) — sharp bounds on the number of positive equilibria and of Hurwitz-stable positive equilibria of the distributive double-phosphorylation ERK network, together with an explicit counterexample to the bound recorded as Conjecture 5.10 in the model's source.

Neither suite depends on a numerical certificate, an external solver, or a trusted oracle: every numerical object (rate tuples, rational Jacobian entries, Lyapunov coefficients, witness equilibria) is a closed rational or polynomial expression, and every claim is discharged by `norm_num`, `ring`, `field_simp`, `positivity` and linear arithmetic over such expressions.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **102 kernel-verified declarations** across **53 Lean 4 modules** (**3 registered entry modules** in [`formalization.yaml`](../../formalization.yaml)), compiling with **zero `sorry`**, **zero `native_decide`**, and **`standard_only` axioms** (`{propext, Classical.choice, Quot.sound}`).

---

## Formally Proved Results

### Part 1 — Deletion of the catalytic reverse step ([`FeliuKaihnsa/`](FeliuKaihnsa/), 94 declarations)

Throughout, a network is a `ReactionNetwork S C R` and a *catalytic reverse step* means the reverse `r` of a forward channel `f` into an intermediate species `Y` (complexes: `f : X → Y`, `r : Y → X`, `o : Y → Z`). The predicate `IsIsolatedIntermediateMotif N Y f r o` records that `Y` occurs in no other complex of `N`, and `OnlyIntermediateChannels` records that no further channel touches `Y`. The object deleted by the conjecture is `removeReaction N r`, and the spectral quantities under comparison are

- `IsStoichEigenvalue N k x z` — a complex eigenvalue `z` of the Jacobian at a positive equilibrium `(k, x)` with eigenvector inside the stoichiometric subspace;
- `RealizesReduced N p` — some positive equilibrium realizes the reduced characteristic polynomial `p` (the factor of the Jacobian characteristic polynomial after the trivial factors `X^(card S − rank)` are removed);
- `HasSimpleHopfCrossing N` — a differentiable one-parameter family of positive equilibria along which a non-real eigenvalue pair crosses the imaginary axis transversally at nonzero speed, with all other stoichiometric eigenvalues off the imaginary axis.

1. **Refutation for three species and five reactions** ([`Net5Simultaneous.lean`](FeliuKaihnsa/Net5Simultaneous.lean), [`Net5Hopf.lean`](FeliuKaihnsa/Net5Hopf.lean), [`Counterexamples.lean`](FeliuKaihnsa/Counterexamples.lean))
   - The network `net5` (3 species, 5 channels, one isolated intermediate motif) at rates `(2, 1, 5/3, 3, 10/3)` and equilibrium `(1, 1, 3/5)` has Jacobian
     $$\begin{pmatrix} -2 & -1 & 10/3 \\ -5 & -3 & 5 \\ 3 & 3 & -5 \end{pmatrix}, \qquad \chi = (X+10)(X^2+1),$$
     so the reduced polynomial `(X+10)(X²+1)` carries the purely imaginary pair `±i` (`net5_charpoly`, `net5_pair`).
   - A one-parameter family `rates5 m`, `state5 m` (positive for `m > 0`, with `rates5 1` and `state5 1` the above data) has characteristic polynomial `X³ + 5(m+1)/m · X² + 1/m² · X + 10/m²` and admits a simple Hopf crossing at unit frequency with transversal slope `5/202` (`net5_branch_charpoly`, `net5_crossing_family`, `net5_crossing`, `net5_eigenvalue_data`).
   - After deleting the catalytic reverse step (`net5' = removeReaction net5 (Fin.last 4)`), flux balance forces all surviving fluxes to be equal (`net5Deleted_flux`), the reduced Jacobian satisfies the Hurwitz condition `Δ₂ > 0` at every positive equilibrium (`net5Deleted_hurwitz`), no purely imaginary stoichiometric eigenvalue exists (`net5Deleted_no_pair`), the polynomial `(X+10)(X²+1)` is not realizable (`net5Deleted_distinct`), and there is no simple Hopf crossing (`net5Deleted_no_crossing`).
   - The combined statement is `five_reaction_counterexamples`: crossing, imaginary pair, and reduced-polynomial realization all hold for `net5` and all fail for `net5'`.

2. **Minimal rank-two example with four reactions** ([`Net4MinimalRank2.lean`](FeliuKaihnsa/Net4MinimalRank2.lean), [`Net4Hopf.lean`](FeliuKaihnsa/Net4Hopf.lean))
   - `four_channels_needed` proves the structural lower bound: for any isolated intermediate motif over a network with a positive equilibrium and stoichiometric rank at least two, at least four channels are necessary. Hence a rank-two refutation cannot be smaller than `net4` (3 species, 4 channels, stoichiometric rank 2).
   - At rates `(1, 2/29, 29/21, 16/609)` and equilibrium `(1, 1, 29/2)` the Jacobian is
     $$\begin{pmatrix} 13/21 & 47/21 & 16/609 \\ -16/21 & -11/21 & 74/609 \\ 29/21 & 58/21 & -2/21 \end{pmatrix}, \qquad \chi = X(X^2+1),$$
     and the reduced characteristic polynomial on the two-dimensional stoichiometric subspace is exactly `X² + 1` (`net4_jacobian`, `net4_charpoly`, `net4_reduced_charpoly`, `net4_rank`).
   - Deleting the reverse step gives `net4' = removeReaction net4 (Fin.last 3)`; its reduced characteristic polynomial is `X² + (Y−A−B)X + (AB−AY−3BY)` in the flux-derived quantities `A = v/x₀`, `B = v/x₁`, `Y = v/x₂` (`net4Deleted_reduced`). Whenever the reduced trace vanishes the determinant is strictly negative (`net4Deleted_trace_zero`), so no purely imaginary pair exists (`net4Deleted_no_pair`), `X² + 1` is not realizable (`net4Deleted_reduced_distinct`, `net4Deleted_distinct`), and no simple Hopf crossing survives (`net4Deleted_no_crossing`). The family `rates4 m`, `leafState s` supplies the matching crossing for `net4` (`net4_branch`, `net4_crossing_family`, `net4_eigenvalue_data`, `net4_zero_not_stoich`).
   - The combined statement is `four_reaction_counterexamples`.

3. **Bimolecular reverse implication** ([`NetLVReverseBimolecular.lean`](FeliuKaihnsa/NetLVReverseBimolecular.lean), [`Hurwitz.lean`](FeliuKaihnsa/Hurwitz.lean))
   - The Lotka–Volterra-type network `netLV` has 3 species, 5 channels, all complexes of molecularity at most two (`netLV_bimolecular`), and full stoichiometric rank (`netLV_stoich`). At unit rates and equilibrium `(1, 1, 1)` its characteristic polynomial is `X³ + 3X² + X + 2`.
   - Deleting the bimolecular reverse step yields `netLV'`, whose unit-rate Jacobian has characteristic polynomial `(X+1)(X²+1)`: the deleted network has a purely imaginary pair (`lvUnit_charpoly`, `lvUnit_pair`) — the implication therefore fails in this direction as well. The full network admits no purely imaginary stoichiometric eigenvalue at any positive rate and equilibrium (`netLVFull_charpoly`, `netLVFull_no_pair`, `netLVFull_no_crossing`, `netLVFull_hurwitz`), and the reduced polynomial `X³ + 3X² + X + 2` is not realizable by `netLV'` (`netLVDeleted_charpoly`, `netLVDeleted_distinct`, `netLVDeleted_hurwitz`).
   - The combined statement is `bimolecular_counterexamples`.

4. **Two-species boundary: the deletion *is* sound** ([`TwoSpeciesBoundary.lean`](FeliuKaihnsa/TwoSpeciesBoundary.lean), [`PlanarNetworks.lean`](FeliuKaihnsa/PlanarNetworks.lean))
   - For every two-species network with an isolated intermediate motif and only-intermediate channels, and every choice of positive parameters for the full network, there exist positive parameters for the deleted network whose Jacobian has the *same* characteristic polynomial (`planar_charpoly_containment`); the two-by-two discriminant constraint holds on both sides (`planar_discriminants`).
   - Consequently every reduced polynomial realized by the full planar network is realized by the deletion (`planar_reduced_containment`), and the same holds for arbitrary imaginary-pair equilibria (`two_species_containment`, `two_species_full`, `two_species_deleted`).
   - The counterexamples above therefore cannot be pushed down to two species: the conjecture is true for planar networks and fails first at three species with stoichiometric rank two.

5. **Supercriticality of the two counterexample families** ([`Lyapunov.lean`](FeliuKaihnsa/Lyapunov.lean), [`Net4Lyapunov.lean`](FeliuKaihnsa/Net4Lyapunov.lean), [`Net5Lyapunov.lean`](FeliuKaihnsa/Net5Lyapunov.lean))
   - `FirstLyapunovAtOne F l` formalizes Kuznetsov's first Lyapunov coefficient at unit frequency: a cubic radial jet with an explicit polynomial remainder, the left and right eigenvectors normalized at index zero, the two polar-form corrections `h₁₁`, `h₂₀`, and the real part of the third-order term. `complexVF_real` identifies the complexified vector field with the real mass-action field.
   - The rank-two family has first Lyapunov coefficient `−448865/132006 < 0` (`net4_lyapunov`) and the five-channel family has `−6985/34138 < 0` (`net5_lyapunov`): both Hopf bifurcations are supercritical in this normalization, so the deleted-step change is not a bookkeeping artifact at the level of the limit cycle either.

6. **Shared spectral calculus** ([`Defs.lean`](FeliuKaihnsa/Defs.lean), [`Spectral.lean`](FeliuKaihnsa/Spectral.lean), [`Crossing.lean`](FeliuKaihnsa/Crossing.lean), [`Exclusions.lean`](FeliuKaihnsa/Exclusions.lean), [`Minimality.lean`](FeliuKaihnsa/Minimality.lean))
   - The Jacobian is constructed as the Fréchet derivative of the mass-action field (`hasFDerivAt_massActionVF`) and identified with the flux-weighted stoichiometric matrix (`jac_flux`, `massActionJac_apply`, `flux`, `equilibrium_balance`). Roots of the characteristic polynomial inside the stoichiometric subspace are characterized both ways (`root_isStoich`, `eigen_charpoly`).
   - Crossings are built from a local inverse-function argument (`localParameter`, `pairBranch_spectral`, `crossing_from_factorization`, `UnitCrossingInFamily.crossing`), and absence of an imaginary pair excludes a crossing (`no_crossing_of_no_pair`).
   - Purely rational exclusions are isolated in the namespace `CatalysisHopfCertificates` (`cubic_imaginary`, `quadratic_imaginary`, `rank_three_no_pair`, `rank_two_no_pair`, `lv_no_pair`, and the positivity lemmas `rank_three_deleted`, `rank_two_deleted`, `lv_full`, `lv_deleted`), so that the network-specific arguments reduce to one closed-form inequality each.
   - Deleting a reverse step never changes the stoichiometric subspace (`removal_preserves_stoich`), and the `n+1`-index bookkeeping for deleted channels is handled by `surviving` and `sum_surviving`.

### Part 2 — Steady states of the ERK network ([`ERK/`](ERK/), 8 declarations)

The network is the distributive double-phosphorylation ERK cascade as tabulated in [`Defs.lean`](ERK/Defs.lean): 12 species (free substrate `S00`, `S01`, `S10`, `S11`, free kinase `E`, free phosphatase `F`, and the seven intermediate complexes), 14 complexes, and 18 channels with rate constants `k1, k2, k3, kcat, kon, koff, l1, l2, l3, lcat, lon, loff, m1, m2, m3, n1, n2, n3`. The subnetwork `erkKonZeroNet` removes the single channel carrying the rate `kon` (17 channels), and `Admissible` allows exactly that one rate to vanish — it is the only rate for which the model is defined at zero.

1. **The mass-action field is the published ODE** (`erkFull_massActionVF`, `erkKonZero_massActionVF` in [`ODE.lean`](ERK/ODE.lean)): the general `ReactionNetwork.massActionVF` of `erkFullNet` and `erkKonZeroNet` is proved equal, entry by entry, to the explicit twelve-dimensional right-hand side of the model. Every later statement is thus a statement about the network, not about a transcription of an ODE.

2. **Conservation laws and compatibility classes** ([`Stoichiometry.lean`](ERK/Stoichiometry.lean)): the stoichiometric subspace of each network is proved to be the kernel of the conservation map (`erkFull_stoich`, `erkKonZero_stoich`), so two states lie in the same positive compatibility class exactly when they share the totals `(substrate, kinase, phosphatase)` (`erkFull_compat`, `erkKonZero_compat`, `erkFull_posCompatClass`, `erkKonZero_posCompatClass`).

3. **At most five positive equilibria, three of them stable** — full network:
   - `erkFull_atMost_five_posEquilibria`: for every admissible rate vector, every positive state and every finite set of positive equilibria in its compatibility class, the set has at most 5 elements.
   - `erkFull_atMost_three_stable_posEquilibria`: among them at most 3 are Hurwitz stable.
   - Both bounds are attained: `erkFull_five_posEquilibria` exhibits five distinct positive equilibria in the class of totals `(107/25, 37/10, 1)` at an explicit rate vector (`WitnessFull.rates`), and `erkFull_disproves_conjecture_5_10` exhibits the same five equilibria with three of them Hurwitz stable — refuting the bound recorded as Conjecture 5.10 in the model's source.

4. **At most three positive equilibria, two of them stable** — rebinding-free subnetwork:
   - `erkKonZero_atMost_three_posEquilibria`, `erkKonZero_atMost_two_stable_posEquilibria`.
   - `erkKonZero_three_posEquilibria` attains 3 equilibria in the class of totals `(5, 7/5, 1)`, and `erkKonZero_attains_three_posEquilibria_two_stable` sharpens this to an exact description: the positive equilibria in that class are precisely the three exhibited, and precisely the first and third are Hurwitz stable (`konZero_witness_in_class`, `exhaustive_family`).

5. **How the bounds are proved** ([`Reduction.lean`](ERK/Reduction.lean), [`Elimination.lean`](ERK/Elimination.lean), [`Degree.lean`](ERK/Degree.lean), [`NegativeBranch.lean`](ERK/NegativeBranch.lean), [`Nonphysical.lean`](ERK/Nonphysical.lean), [`UpperBound.lean`](ERK/UpperBound.lean), [`StableCount.lean`](ERK/StableCount.lean))
   - Two conservation laws eliminate two concentrations; on the remaining free coordinate the equilibria of a compatibility class are the zeros of a single *eliminant* polynomial `Parameters.eliminant s r c`, whose construction (`L`, `z6`, `z8`, `z4`, `z11`, `alpha`, `beta`, `eta`, `d`, `n`, `clearing`) is tied to the network by `lift_root`.
   - The eliminant has degree 7 when the rebinding rate is positive and degree 5 when it vanishes, with positive leading coefficient in both cases (`degree_full`, `degree_zero`), which yields the equilibrium counts. It always has a negative root (`negative_root`) and a positive root that belongs to a non-physical branch of the parameter space (`nonphysical_root`, `exists_negativeKinase`, `negativeBranch_totals`).
   - The lift from the free coordinate back to a full state is injective on a fixed class (`bound_unique`, `lift_injective_fixed_totals`, `totals_lift`), which turns root counts into equilibrium counts.
   - Hurwitz stability at a positive equilibrium forces a sign condition on the derivative `d·n` of the eliminant (`branch_sign` in [`UpperBound.lean`](ERK/UpperBound.lean)); pairs of equilibria along the same branch therefore cannot both be stable, giving `2·|S| ≤ n+1` (`stable_count`) and the stable-count bounds above. The fine structure of the Jacobian — its monomial entries (`JacobianEntries.lean`), kinetic minor signs ([`KineticMinor.lean`](ERK/KineticMinor.lean)), and interval/Gershgorin stability tests on the explicit nine-by-nine matrices ([`IntervalMatrix.lean`](ERK/IntervalMatrix.lean), [`Gershgorin.lean`](ERK/Gershgorin.lean), [`KonZeroPolynomialMatrix.lean`](ERK/KonZeroPolynomialMatrix.lean), [`FullPolynomialMatrix.lean`](ERK/FullPolynomialMatrix.lean)) — supplies the explicit Hurwitz certificates for the witness equilibria (`stable0`, `stable2`, `stable4` in [`FullStability.lean`](ERK/FullStability.lean) and [`KonZeroStability.lean`](ERK/KonZeroStability.lean), assembled in [`WitnessFull.lean`](ERK/WitnessFull.lean) and [`WitnessKonZero.lean`](ERK/WitnessKonZero.lean)).

---

## Directory Layout

The suite contains **53 Lean 4 modules** (32 under `ERK/`, 19 under `FeliuKaihnsa/`, plus `Main.lean` and one helper module under `scripts/feliu_kaihnsa/`) and **3 registered entry modules** exporting **102 verified declarations**.

| Path | Contents | Lean Modules | Registered Entry Modules / Declarations |
|---|---|---:|---|
| [`FeliuKaihnsa/`](FeliuKaihnsa/) | Network definitions, spectral calculus, Hopf crossings, the three counterexample families, Hurwitz and Lyapunov certificates, the planar containment theorem, and the statement namespace | 19 | `FeliuKaihnsa.Certificates` (70), `FeliuKaihnsa.Statement` (24) |
| [`ERK/`](ERK/) | ERK network, ODE identification, conservation laws, reduction and elimination, degree bounds, root counting, stability certificates, and the sharp witness equilibria | 32 | `ERK.Statement` (8) |
| [`Main.lean`](Main.lean) | Umbrella import of both suites | 1 | — |
| [`scripts/feliu_kaihnsa/`](scripts/feliu_kaihnsa/) | Helper module re-exporting the rational exclusion lemmas | 1 | — |
| **Total** | | **53** | **3 entry modules / 102 verified declarations** |

The Feliu–Kaihnsa declarations are the *public statement surface*: `FeliuKaihnsa/Certificates.lean` and `FeliuKaihnsa/Statement.lean` re-export the audited theorems of the internal modules through the namespace `CatalysisHopfERK.FeliuKaihnsa.Statement`, and those exported names are exactly the ones registered in [`formalization.yaml`](../../formalization.yaml) and listed in [`PROOFS.md`](../../PROOFS.md).

---

## Reproduction & Verification

From the root of the `FormalChem` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched via `lake exe cache get`):

```bash
# Build both suites through the umbrella module
lake build Conjectures.CatalysisHopfERK.Main

# Kernel axiom audit of a registered entry module (all declarations must be
# theorems with axioms contained in {propext, Classical.choice, Quot.sound})
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10

# Build the entire repository and run the full metadata, hygiene and axiom audit
bash scripts/build_all.sh
python3 -B scripts/check_repo.py
```

---

## References

- E. Feliu and T. Kaihnsa, *Hopf bifurcations in reaction networks and the role of catalytic reverse steps*, [arXiv:2405.16179](https://arxiv.org/abs/2405.16179) (2026).
- Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Springer (2004) — normalization of the first Lyapunov coefficient used in [`Lyapunov.lean`](FeliuKaihnsa/Lyapunov.lean).
- M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer (2019) — stoichiometric subspaces, compatibility classes and the deficiency-zero background used by `ChemPaperLib.Kinetics`.
- C. Conradi, D. Flockerzi, J. Raisch, and J. Stelling, *Subnetwork analysis reveals dynamic features of complex (bio)chemical networks*, PNAS **104** (2007) — elimination of conserved quantities in phosphorylation cascades.

## License

Released under the [Apache-2.0](../../LICENSE) license as part of `FormalChem`.
