module

public import Mathlib.Analysis.ODE.Gronwall
public import FormalChem.Dynamics.GlobalAttractor.Semiflows
public import Chemlib.Dynamics.CaratheodoryFlow
public import Chemlib.Kinetics.RelaxationStability

/-!
# Global attractors for continuous semiflows and persistence of mass-action trajectories

A compact set absorbing all bounded sets supplies compactness at late times.
Backward invariance uses convergent subsequences of delayed states, without
assuming that the time maps are invertible.

Nonemptiness requires a nonempty state space. Independence
of the absorbing set holds for bounded absorbing sets. The unstable set uses
complete trajectories with bounded past and alpha-limit contained in the equilibria.

## Physical Scope for trajectory persistence

* **Premises.** A finite reaction network specifies the source and target multiplicities.
  A global forward solution satisfies the mass-action equation on the nonnegative half-line.
* **Physical idealizations.** Concentrations evolve deterministically with constant rate
  coefficients. A P-semiflow defines a conserved, nonnegative weighted sum of concentrations.
* **Validity regime.** The siphon criterion uses positive rates, positive initial concentrations
  and a bounded forward orbit. It gives an eventual lower bound for each species along that orbit.
* **Failure modes.** An unbounded orbit can lack cluster points. A zero rate can suppress
  production even when every reactant is present. For example, removing the reverse flux
  in A ⇌ B allows A to decay to zero.
* **Rate-independent conclusions.** Siphon faces have zero normal velocity, and conservation
  laws take the same value throughout a stoichiometric compatibility class.

The proof follows the siphon criterion of Angeli, De Leenheer and Sontag (2007, 2011).
It applies to the reversible pair for every choice of positive rates. General weakly reversible
persistence and uniform permanence across initial conditions remain outside its scope.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Dynamics.GlobalAttractor

open Set Filter Topology
open scoped NNReal

namespace Persistence

open Chemlib.Kinetics Chemlib.Dynamics Chemlib.Kinetics.RelaxationStability

noncomputable section

variable {S C R : Type*}

/-- Each species eventually stays above a positive, trajectory-dependent threshold. -/
def persistent (x : ℝ → S → ℝ) : Prop :=
  ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℝ, ∀ t ≥ T, ε ≤ x t i

/-- A constant positive state is persistent. -/
theorem persistent_const (a : S → ℝ) (ha : IsPos a) :
    persistent (fun _ => a) :=
  fun i => ⟨a i, ha i, 0, fun _ _ => le_rfl⟩

/-- Convergence to any strictly positive state suffices for trajectory persistence. -/
theorem persistent_of_tendsto_pos {x : ℝ → S → ℝ} {a : S → ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (ha : IsPos a) : persistent x := by
  intro i
  obtain ⟨ε, hε, hlt⟩ := exists_between (ha i)
  exact ⟨ε, hε, eventually_atTop.mp
    (((tendsto_pi_nhds.mp hx i).eventually_const_lt hlt).mono fun _ h => h.le)⟩

variable [Fintype S]

/-- A bounded forward orbit is persistent if every forward cluster point is positive. -/
theorem persistent_of_limit_pos {x : ℝ → S → ℝ} (hb : Bornology.IsBounded (x '' Ici 0))
    (hp : ∀ y ∈ trajectoryLimit atTop x, IsPos y) : persistent x := by
  intro i
  by_contra! h
  choose t ht hsmall using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity) n
  obtain ⟨y, _, φ, hφ, hy⟩ := hb.isCompact_closure.tendsto_subseq
    (x := x ∘ t) (fun n => subset_closure ⟨t n, (Nat.cast_nonneg n).trans (ht n), rfl⟩)
  have htop : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hy' := hp y (MapClusterPt.of_comp (htop.comp hφ.tendsto_atTop)
    (show Tendsto (x ∘ (t ∘ φ)) atTop (𝓝 y) from hy).mapClusterPt) i
  exact hy'.not_ge (le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hy i)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun n => (hsmall (φ n)).le))

variable [Fintype C] [Fintype R] [DecidableEq S] [DecidableEq C] [DecidableEq R]
  {N : ReactionNetwork S C R} {k : Rates R} {a y c : S → ℝ} {x : ℝ → S → ℝ} {Z : Finset S}

/-- Each reaction producing a species in `Z` consumes a species in `Z`. -/
abbrev IsSiphon (N : ReactionNetwork S C R) (Z : Finset S) := N.IsSiphon Z

private theorem flux_zero_of_reactant {r : R} {i : S} (hi : y i = 0)
    (hs : 0 < N.complexVec (N.source r) i) :
    k r * monomial (N.complexVec (N.source r)) y = 0 := by
  have hm : monomial (N.complexVec (N.source r)) y = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_pow hs.ne'])
  rw [hm, mul_zero]

/-- A reaction producing any absent siphon species has zero flux on the face. -/
theorem siphon_flux_zero (hZ : IsSiphon N Z) (hy : ∀ i ∈ Z, y i = 0)
    (k : Rates R) (r : R) (hr : ∃ i ∈ Z, 0 < N.complexVec (N.target r) i) :
    k r * monomial (N.complexVec (N.source r)) y = 0 := by
  obtain ⟨j, hj, hs⟩ := hZ r hr
  exact flux_zero_of_reactant (hy j hj) hs

/-- The mass-action field is tangent to the coordinate face of a siphon. -/
theorem siphon_face_tangent (hZ : IsSiphon N Z) (hy : ∀ i ∈ Z, y i = 0)
    (k : Rates R) (i : S) (hi : i ∈ Z) : N.massActionVF k y i = 0 := by
  rw [ReactionNetwork.massActionVF_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases ht : 0 < N.complexVec (N.target r) i
  · rw [siphon_flux_zero hZ hy k r ⟨i, hi, ht⟩, zero_mul]
  by_cases hs : 0 < N.complexVec (N.source r) i
  · rw [flux_zero_of_reactant (k := k) (hy i hi) hs, zero_mul]
  simp [ReactionNetwork.rxnVec, Nat.eq_zero_of_not_pos ht, Nat.eq_zero_of_not_pos hs]

private theorem massAction_smooth (N : ReactionNetwork S C R) (k : Rates R) :
    ContDiff ℝ 1 (N.massActionVF k) := by
  apply contDiff_pi.mpr
  intro i
  simp only [ReactionNetwork.massActionVF_apply, monomial]
  fun_prop

/-- Projecting the solution to the quotient by the stoichiometric subspace gives
a curve with zero derivative, hence a constant curve. -/
theorem trajectory_mem_stoich (hx : IsGlobalForwardSolution (N.massActionVF k) a x)
    (t : ℝ) (ht : 0 ≤ t) : x t - a ∈ N.stoichSubspace := by
  have : IsClosed (N.stoichSubspace : Set (S → ℝ)) :=
    N.stoichSubspace.isClosed_of_finiteDimensional
  let q := N.stoichSubspace.mkQL
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt (q ∘ x) 0 (Ici 0) s := by
    have hv : q (N.massActionVF k (x s)) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero N.stoichSubspace).mpr
      rw [ReactionNetwork.massActionVF_eq_sum]
      exact Submodule.sum_mem _ fun r _ => N.stoichSubspace.smul_mem _
        (Submodule.subset_span ⟨r, rfl⟩)
    exact hv ▸ q.hasFDerivAt.comp_hasDerivWithinAt s (hx.1.2 s hs)
  have he := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun _ _ => by simp) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, Function.comp_apply, Function.comp_apply,
    hx.1.1] at he
  exact (Submodule.Quotient.eq N.stoichSubspace).mp he

/-- The weights annihilate each reaction vector, with no sign restriction. -/
def IsConservationLaw (N : ReactionNetwork S C R) (c : S → ℝ) : Prop :=
  ∀ r, ∑ i, c i * N.rxnVec r i = 0

/-- A P-semiflow is a nonzero nonnegative conservation law. -/
def IsPSemiflow (N : ReactionNetwork S C R) (c : S → ℝ) : Prop :=
  IsConservationLaw N c ∧ (∀ i, 0 ≤ c i) ∧ c ≠ 0

/-- Every nonempty siphon contains the support of a P-semiflow. -/
def NoCriticalSiphons (N : ReactionNetwork S C R) : Prop :=
  ∀ Z : Finset S, Z.Nonempty → IsSiphon N Z → ∃ c, IsPSemiflow N c ∧ ∀ i ∉ Z, c i = 0

/-- A conservation law is constant throughout an affine stoichiometric class. -/
theorem conservation_on_class (hc : IsConservationLaw N c) (hy : y - a ∈ N.stoichSubspace) :
    ∑ i, c i * y i = ∑ i, c i * a i := by
  have hle : N.stoichSubspace ≤ LinearMap.ker (dotProductEquiv ℝ S c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact hc r
  have he : dotProduct c (y - a) = 0 := hle hy
  rw [dotProduct_sub, sub_eq_zero] at he
  exact he

/-- Conservation along any forward mass-action solution, including the initial time. -/
theorem conservation_invariant (hc : IsConservationLaw N c)
    (hx : IsGlobalForwardSolution (N.massActionVF k) a x) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i, c i * x t i = ∑ i, c i * a i :=
  conservation_on_class hc (trajectory_mem_stoich hx t ht)

/-- On a compact subset of the positive orthant, the energy may be singular at the
boundary. The attracting forward limit set has zero dissipation and retains every
conserved total of the integral mass-action trajectory. -/
theorem lasalle_forward_positive_domain {rates : TimeVaryingRates R}
    {V D : (S → ℝ) → ℝ}
    (hx : IsCaratheodoryForwardSolution (fun t => N.massActionVF (rates t)) a x)
    (h : BoundedSpeedDescent x V D) (hK : h.compactSet ⊆ {z | IsPos z})
    (φ : ℝ → (S → ℝ) → S → ℝ) (hc : ∀ t ≥ 0, ContinuousOn (φ t) {z | IsPos z})
    (hshift : ∀ s ≥ 0, ∀ t ≥ 0, φ t (x s) = x (s + t)) :
    let W := trajectoryLimit atTop x
    W.Nonempty ∧ W ⊆ {z | IsPos z ∧ D z = 0 ∧
      ∀ w, IsConservationLaw N w → dotProduct w z = dotProduct w a} ∧
      (∀ t ≥ 0, MapsTo (φ t) W W) ∧
      Tendsto (fun t => Metric.infDist (x t) W) atTop (𝓝 0) := by
  have hopen : IsOpen {z : S → ℝ | IsPos z} := by
    change IsOpen {z : S → ℝ | ∀ i, 0 < z i}
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨hne, hzero, hinv, hattr⟩ :=
    LaSalle.lasalle_forward_open_domain h hopen hK φ hc hshift
  refine ⟨hne, fun z hz => ⟨(hzero hz).1, (hzero hz).2, ?_⟩, hinv, hattr⟩
  intro w hw
  have hclosed : IsClosed {u | dotProduct w u = dotProduct w a} :=
    isClosed_eq (continuous_const.dotProduct continuous_id) continuous_const
  apply hclosed.mem_of_mapClusterPt (show MapClusterPt z atTop x from hz)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (hx.massAction_conservation w hw ht).trans (congrArg (dotProduct w) hx.initial)

omit [DecidableEq S] in
private theorem supported_sum (hs : ∀ i ∉ Z, c i = 0) (y : S → ℝ) :
    ∑ i ∈ Z, c i * y i = ∑ i, c i * y i :=
  Finset.sum_subset (Finset.subset_univ Z) fun i _ hi => by rw [hs i hi, zero_mul]

/-- A P-semiflow supported in `Z` has strictly positive total at a positive state. -/
theorem IsPSemiflow.total_pos (hc : IsPSemiflow N c) (hs : ∀ i ∉ Z, c i = 0)
    (ha : IsPos a) : 0 < ∑ i ∈ Z, c i * a i := by
  rw [supported_sum hs]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc.2.2
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hc.2.1 j) (ha j).le)
    ⟨i, Finset.mem_univ i, mul_pos ((hc.2.1 i).lt_of_ne (Ne.symm hi)) (ha i)⟩

/-- The conserved total on the support stays positive at every forward time. -/
theorem supported_conservation_invariant (hc : IsPSemiflow N c) (hs : ∀ i ∉ Z, c i = 0)
    (ha : IsPos a) (hx : IsGlobalForwardSolution (N.massActionVF k) a x) (t : ℝ) (ht : 0 ≤ t) :
    (∑ i ∈ Z, c i * x t i) = ∑ i ∈ Z, c i * a i ∧ 0 < ∑ i ∈ Z, c i * a i := by
  refine ⟨?_, hc.total_pos hs ha⟩
  rw [supported_sum hs, supported_sum hs, conservation_invariant hc.1 hx t ht]

/-- Positive conserved mass supported in `Z` excludes the face where all of `Z` is absent.
The argument applies to any set of species, including every siphon. -/
theorem conservation_excludes_face (hc : IsConservationLaw N c) (hs : ∀ i ∉ Z, c i = 0)
    (hp : 0 < ∑ i ∈ Z, c i * a i) (hy : N.ClosedCompatClass a y) :
    ¬ ∀ i ∈ Z, y i = 0 := by
  intro hz
  rw [supported_sum hs, ← conservation_on_class hc hy.2, ← supported_sum hs] at hp
  exact hp.ne' (Finset.sum_eq_zero fun i hi => by rw [hz i hi, mul_zero])

/-- In the absence of critical siphons, no compatible state can lose a nonempty siphon. -/
theorem siphon_exclusion (hN : NoCriticalSiphons N) (ha : IsPos a)
    (hne : Z.Nonempty) (hZ : IsSiphon N Z) (hy : N.ClosedCompatClass a y) :
    ¬ ∀ i ∈ Z, y i = 0 := by
  obtain ⟨c, hc, hs⟩ := hN Z hne hZ
  exact conservation_excludes_face hc.1 hs (hc.total_pos hs ha) hy

private def eraseSpecies (Z : Finset S) (y : S → ℝ) : S → ℝ :=
  fun i => if i ∈ Z then 0 else y i

/-- A single Lipschitz bound suffices along the trajectory and its projection onto
a coordinate face over any compact time interval. -/
private theorem face_bound (hx : IsGlobalForwardSolution (N.massActionVF k) a x)
    (Z : Finset S) (T : ℝ) : ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ i,
    ‖N.massActionVF k (x t) i - N.massActionVF k (eraseSpecies Z (x t)) i‖ ≤
      K * ‖x t - eraseSpecies Z (x t)‖ := by
  have hc : ContinuousOn x (Icc 0 T) := fun t ht =>
    ((hx.1.2 t ht.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hp : Continuous (eraseSpecies Z) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ Z
    · simpa [eraseSpecies, hi] using
        (continuous_const : Continuous fun _ : S → ℝ => (0 : ℝ))
    · simpa [eraseSpecies, hi] using (continuous_apply i : Continuous fun z : S → ℝ => z i)
  have hK := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨K, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.union (hK.image hp)) (massAction_smooth N k).locallyLipschitz.locallyLipschitzOn
  refine ⟨K, fun t ht i => ?_⟩
  have ht' := mem_image_of_mem x ht
  exact (norm_le_pi_norm _ i).trans
    (hL.norm_sub_le (Or.inl ht') (Or.inr (mem_image_of_mem _ ht')))

/-- Once every species of a siphon is absent, none can reappear. The estimate
uses Grönwall's inequality for the restriction of the trajectory to the siphon. -/
theorem siphon_face_invariant (hZ : IsSiphon N Z)
    (hx : IsGlobalForwardSolution (N.massActionVF k) a x)
    {s : ℝ} (hs : 0 ≤ s) (hz : ∀ i ∈ Z, x s i = 0) (t : ℝ) (ht : s ≤ t) :
    ∀ i ∈ Z, x t i = 0 := by
  obtain ⟨K, hK⟩ := face_bound hx Z t
  let u (v : ℝ) (i : Z) := x v i
  let du (v : ℝ) (i : Z) := N.massActionVF k (x v) i
  have hd (v : ℝ) (hv : 0 ≤ v) : HasDerivWithinAt u (du v) (Ici 0) v :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mp (hx.1.2 v hv) i.val
  have he : u t = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := s) (b := t)
      (K := K) (f' := du) _ _ (funext fun i => hz i i.property) _ t ⟨ht, le_rfl⟩
    · intro v hv
      exact ((hd v (hs.trans hv.1)).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))).continuousWithinAt
    · exact fun v hv => (hd v (hs.trans hv.1)).mono (Ici_subset_Ici.mpr (hs.trans hv.1))
    · intro v hv
      have hb : ‖x v - eraseSpecies Z (x v)‖ ≤ ‖u v‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro i
        by_cases hi : i ∈ Z
        · simpa [eraseSpecies, hi, u] using
            norm_le_pi_norm (u v) ⟨i, hi⟩
        · simp [eraseSpecies, hi]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      have he := siphon_face_tangent hZ (y := eraseSpecies Z (x v))
        (fun j hj => by simp [eraseSpecies, hj]) k i i.property
      have hh := hK v ⟨hs.trans hv.1, hv.2.le⟩ i
      rw [he, sub_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hb K.coe_nonneg)
  exact fun i hi => congrFun he ⟨i, hi⟩

private theorem production_at_zero {i : S} (hi : y i = 0) (N : ReactionNetwork S C R)
    (k : Rates R) : N.massActionVF k y i =
      ∑ r, k r * monomial (N.complexVec (N.source r)) y * (N.complexVec (N.target r) i : ℝ) := by
  rw [ReactionNetwork.massActionVF_apply]
  apply Finset.sum_congr rfl
  intro r _
  rcases (Nat.zero_le (N.complexVec (N.source r) i)).eq_or_lt with hs | hs
  · simp [ReactionNetwork.rxnVec, ← hs]
  · rw [flux_zero_of_reactant (k := k) hi hs, zero_mul, zero_mul]

private theorem production_nonneg (hk : PosRates k) (hy : ∀ i, 0 ≤ y i) (i : S) (r : R) :
    0 ≤ k r * monomial (N.complexVec (N.source r)) y * (N.complexVec (N.target r) i : ℝ) :=
  mul_nonneg (mul_nonneg (hk r).le (Finset.prod_nonneg fun j _ => pow_nonneg (hy j) _))
    (Nat.cast_nonneg _)

/-- Before a first contact with the boundary, consumption of species `i` is bounded
by a constant times its concentration. An integrating factor then rules out contact. -/
theorem massAction_pos (hk : PosRates k) (ha : IsPos a)
    (hx : IsGlobalForwardSolution (N.massActionVF k) a x) (T : ℝ) (hT : 0 ≤ T) :
    IsPos (x T) := by
  intro j
  by_contra! hbad
  let B := ⋃ i, {t ∈ Icc (0 : ℝ) T | x t i ≤ 0}
  have hmem (t : ℝ) : t ∈ B ↔ ∃ i, t ∈ Icc 0 T ∧ x t i ≤ 0 := mem_iUnion
  have hc (i : S) : ContinuousOn (fun t => x t i) (Ici 0) :=
    fun t ht => (hasDerivWithinAt_pi.mp (hx.1.2 t ht) i).continuousWithinAt
  have hb : IsClosed B := isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.isClosed_le ((hc i).mono Icc_subset_Ici_self) continuousOn_const
  have hsub : B ⊆ Icc 0 T := fun t ht => ((hmem t).mp ht).choose_spec.1
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc.of_isClosed_subset hb hsub).exists_isLeast
    ⟨T, (hmem T).mpr ⟨j, ⟨hT, le_rfl⟩, hbad⟩⟩
  obtain ⟨i, hsT, hi⟩ := (hmem s).mp hs
  have hi₀ : 0 < x 0 i := hx.1.1.symm ▸ ha i
  have hs₀ : 0 < s := hsT.1.lt_of_ne fun he => hi₀.not_ge (he.symm ▸ hi)
  obtain ⟨K, hK⟩ := face_bound hx {i} s
  let w (t : ℝ) := Real.exp (K * t) * x t i
  let dw (t : ℝ) := Real.exp (K * t) * (K * x t i + N.massActionVF k (x t) i)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt w (dw t) t := by
    apply ((((hasDerivAt_id' t).const_mul (K : ℝ)).exp).fun_mul
      (hasDerivAt_pi.mp (hx.2 t ht.1) i)).congr_deriv
    simp [dw, mul_add, mul_assoc]
  have hw : ContinuousOn w (Icc 0 s) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (K * t)).continuousOn.mul
      ((hc i).mono Icc_subset_Ici_self)
  obtain ⟨t, ht, hmean⟩ := exists_hasDerivAt_eq_slope w dw hs₀ hw hd
  have ht' : IsPos (x t) := by
    intro l
    by_contra! hn
    exact ht.2.not_ge (hmin ((hmem t).mpr ⟨l, ⟨ht.1.le, ht.2.le.trans hsT.2⟩, hn⟩))
  let z := eraseSpecies {i} (x t)
  have hz : ∀ l, 0 ≤ z l := by
    intro l
    by_cases hl : l = i <;> simp [z, eraseSpecies, hl, (ht' l).le]
  have hprod : 0 ≤ N.massActionVF k z i := by
    rw [production_at_zero (show z i = 0 by simp [z, eraseSpecies])]
    exact Finset.sum_nonneg fun r _ => production_nonneg hk hz i r
  have hdist : ‖x t - z‖ ≤ x t i := by
    apply (pi_norm_le_iff_of_nonneg (ht' i).le).mpr
    intro l
    by_cases hl : l = i
    · simp [z, eraseSpecies, hl, Real.norm_eq_abs, abs_of_pos (ht' i)]
    · simp [z, eraseSpecies, hl, (ht' i).le]
  have hbound := (hK t ⟨ht.1.le, ht.2.le⟩ i).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
  rw [Real.norm_eq_abs] at hbound
  have hlow : 0 ≤ K * x t i + N.massActionVF k (x t) i := by
    linarith only [(abs_le.mp hbound).1, hprod]
  have hder : 0 ≤ dw t := mul_nonneg (Real.exp_pos _).le hlow
  rw [hmean, le_div_iff₀ (sub_pos.mpr hs₀), zero_mul, sub_nonneg] at hder
  exact (mul_pos (Real.exp_pos _) hi₀).not_ge
    (hder.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hi))

/-- Forward limit points lie in the closed compatibility class of the initial state. -/
theorem limit_mem_closedCompatClass (hk : PosRates k) (ha : IsPos a)
    (hx : IsGlobalForwardSolution (N.massActionVF k) a x) (hy : y ∈ trajectoryLimit atTop x) :
    N.ClosedCompatClass a y := by
  constructor
  · intro i
    apply (isClosed_le continuous_const (continuous_apply i)).mem_of_mapClusterPt
      (show MapClusterPt y atTop x from hy)
    filter_upwards [eventually_ge_atTop 0] with t ht using (massAction_pos hk ha hx t ht i).le
  · have hc : IsClosed {z | z - a ∈ N.stoichSubspace} :=
      N.stoichSubspace.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
    apply hc.mem_of_mapClusterPt (show MapClusterPt y atTop x from hy)
    filter_upwards [eventually_ge_atTop 0] with t ht using trajectory_mem_stoich hx t ht

/-- A bounded orbit has bounded speed. At a cluster point where a coordinate vanishes,
strictly positive velocity would force that coordinate to be negative a short time
before a sufficiently close visit. -/
private theorem velocity_nonpos_at_limit (hk : PosRates k) (ha : IsPos a)
    (hx : IsGlobalForwardSolution (N.massActionVF k) a x) (hb : Bornology.IsBounded (x '' Ici 0))
    (hy : MapClusterPt y atTop x) {i : S} (hi : y i = 0) : N.massActionVF k y i ≤ 0 := by
  by_contra! hpos
  obtain ⟨b, hb₀, hbv⟩ := exists_between hpos
  have hF := (massAction_smooth N k).continuous
  obtain ⟨M, hM⟩ := hb.isCompact_closure.bddAbove_image hF.nnNorm.continuousOn
  have hu : UniformContinuousOn x (Ici 0) := by
    apply LipschitzOnWith.uniformContinuousOn (K := M)
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hx.1.2
    exact fun t ht => hM (mem_image_of_mem _ (subset_closure (mem_image_of_mem x ht)))
  have hopen : {z | b < N.massActionVF k z i} ∈ 𝓝 y :=
    (isOpen_lt continuous_const ((continuous_apply i).comp hF)).mem_nhds hbv
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhds_iff.mp hopen
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  have hvisit : ∀ᶠ z in 𝓝 y, dist z y < ε / 2 ∧ z i < b * d :=
    Eventually.and (Metric.ball_mem_nhds y (half_pos hε))
      (((continuous_apply i).tendsto y).eventually_lt_const (hi.trans_lt (mul_pos hb₀ hd)))
  obtain ⟨t, ⟨hty, hti⟩, ht⟩ :=
    ((hy.frequently hvisit).and_eventually (eventually_ge_atTop d)).exists
  have htd := sub_nonneg.mpr ht
  have hcont : ContinuousOn (fun s => x s i) (Icc (t - d) t) := by
    intro s hs
    exact ((hasDerivWithinAt_pi.mp (hx.1.2 s (htd.trans hs.1)) i).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htd))).continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun u => x u i)
    (fun u => N.massActionVF k (x u) i) (sub_lt_self t hd) hcont
    (fun u hu => hasDerivAt_pi.mp (hx.2 u (htd.trans_lt hu.1)) i)
  have hst : dist s t < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
    dsimp [d] at hs
    linarith [hs.1]
  have hs' : dist (x s) (x t) < ε / 2 :=
    hclose s (htd.trans hs.1.le) t (hd.le.trans ht) hst
  have hvel : b < N.massActionVF k (x s) i :=
    hnear (Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      (by linarith only [hs', hty])))
  rw [he, sub_sub_cancel, lt_div_iff₀ hd] at hvel
  linarith only [hti, hvel, massAction_pos hk ha hx (t - d) htd i]

/-- The exact set of missing species at a forward cluster point is a siphon.
A reaction with every reactant present would otherwise give strictly positive
production of a missing species. -/
theorem limit_isSiphon (hk : PosRates k) (ha : IsPos a)
    (hx : IsGlobalForwardSolution (N.massActionVF k) a x) (hb : Bornology.IsBounded (x '' Ici 0))
    (hy : y ∈ trajectoryLimit atTop x) (hz : ∀ i, y i = 0 ↔ i ∈ Z) : IsSiphon N Z := by
  have hnonneg := (limit_mem_closedCompatClass hk ha hx hy).1
  apply (N.isSiphon_iff Z).mpr
  intro r hsource i hi
  have hi₀ := (hz i).mpr hi
  have hv := velocity_nonpos_at_limit hk ha hx hb hy hi₀
  rw [production_at_zero hi₀] at hv
  by_contra htarget
  have hm : 0 < monomial (N.complexVec (N.source r)) y := by
    apply Finset.prod_pos
    intro j _
    rcases (hnonneg j).eq_or_lt with hj | hj
    · rw [hsource j ((hz j).mp hj.symm), pow_zero]
      exact zero_lt_one
    · exact pow_pos hj _
  have ht : 0 < (N.complexVec (N.target r) i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero htarget)
  exact hv.not_gt (Finset.sum_pos' (fun r _ => production_nonneg hk hnonneg i r)
    ⟨r, Finset.mem_univ r, mul_pos (mul_pos (hk r) hm) ht⟩)

/-- The Angeli–De Leenheer–Sontag criterion for a bounded mass-action trajectory.
Weak reversibility is unnecessary when every nonempty siphon contains the support
of a P-semiflow. -/
theorem persistent_of_noCriticalSiphons (hN : NoCriticalSiphons N) (hk : PosRates k)
    (ha : IsPos a) (hx : IsGlobalForwardSolution (N.massActionVF k) a x)
    (hb : Bornology.IsBounded (x '' Ici 0)) : persistent x := by
  classical
  apply persistent_of_limit_pos hb
  intro y hy i
  have hc := limit_mem_closedCompatClass hk ha hx hy
  apply (hc.1 i).lt_of_ne
  intro hi
  let Z := Finset.univ.filter fun j => y j = 0
  have hz : ∀ j, y j = 0 ↔ j ∈ Z := by simp [Z]
  exact siphon_exclusion hN ha ⟨i, (hz i).mp hi.symm⟩ (limit_isSiphon hk ha hx hb hy hz) hc
    (fun j hj => (hz j).mpr hj)

/-- A strictly positive conservation law bounds each concentration by the conserved
total divided by the weight of that species. -/
theorem bounded_of_positive_conservation (hc : IsConservationLaw N c) (hp : IsPos c)
    (hk : PosRates k) (ha : IsPos a) (hx : IsGlobalForwardSolution (N.massActionVF k) a x) :
    Bornology.IsBounded (x '' Ici 0) := by
  let upper (i : S) := (∑ j, c j * a j) / c i
  apply (isCompact_Icc (a := (0 : S → ℝ)) (b := upper)).isBounded.subset
  rintro _ ⟨t, ht, rfl⟩
  have ht' := massAction_pos hk ha hx t ht
  refine ⟨fun i => (ht' i).le, fun i => (le_div_iff₀ (hp i)).mpr ?_⟩
  rw [mul_comm, ← conservation_invariant hc hx t ht]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (ht' j).le) (Finset.mem_univ i)

/-- For a conservative network, strict positivity of the conserved weights supplies
the boundedness hypothesis of the siphon criterion. -/
theorem persistent_of_conservative (hN : NoCriticalSiphons N)
    (hc : IsConservationLaw N c) (hp : IsPos c) (hk : PosRates k) (ha : IsPos a)
    (hx : IsGlobalForwardSolution (N.massActionVF k) a x) : persistent x :=
  persistent_of_noCriticalSiphons hN hk ha hx (bounded_of_positive_conservation hc hp hk ha hx)

section ReversiblePair

/-- Unit rates and unit concentrations give a stationary A ⇌ B trajectory. -/
theorem pair_witness :
    reversiblePair.IsWeaklyReversible ∧ reversiblePair.IsSingleLinkageClass ∧
    PosRates (fun _ : Fin 2 => 1) ∧
    IsPos (fun _ : Fin 2 => 1) ∧
    IsGlobalForwardSolution (reversiblePair.massActionVF (fun _ => 1))
      (fun _ => 1) (fun _ _ => 1) := by
  refine ⟨?_, ?_, fun _ => zero_lt_one, fun _ => zero_lt_one, ?_⟩
  · intro r
    fin_cases r
    · exact .single ⟨1, rfl, rfl⟩
    · exact .single ⟨0, rfl, rfl⟩
  · apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨reversiblePair.linkageClassOf 0, ?_⟩
    intro c
    induction c using Quotient.inductionOn with
    | _ i =>
      fin_cases i
      · rfl
      · apply Quotient.sound
        exact Relation.EqvGen.rel _ _ ⟨1, rfl, rfl⟩
  · have h : reversiblePair.massActionVF (fun _ => 1) (fun _ => 1) = 0 := by
      funext i
      fin_cases i <;> simp [ReactionNetwork.massActionVF_apply, reversiblePair,
        ReactionNetwork.rxnVec, monomial, Fin.sum_univ_two]
    exact ⟨⟨rfl, fun t _ => h.symm ▸ (hasDerivAt_const t (fun _ : Fin 2 =>
        (1 : ℝ))).hasDerivWithinAt⟩,
      fun t _ => h.symm ▸ hasDerivAt_const t (fun _ : Fin 2 => (1 : ℝ))⟩

/-- Unimolecular interconversion conserves the sum of the two concentrations. -/
theorem reversiblePair_conservation : IsConservationLaw reversiblePair (fun _ => 1) := by
  intro r
  fin_cases r <;> simp [Fin.sum_univ_two, ReactionNetwork.rxnVec, reversiblePair]

/-- Each nonempty siphon of A ⇌ B contains both species and supports the total. -/
theorem reversiblePair_noCriticalSiphons : NoCriticalSiphons reversiblePair := by
  rintro Z ⟨i, hi⟩ hZ
  have h₀ (h : 1 ∈ Z) : 0 ∈ Z := by
    obtain ⟨j, hj, hs⟩ := hZ 0 ⟨1, h, by decide⟩
    fin_cases j
    · exact hj
    · simp [reversiblePair] at hs
  have h₁ (h : 0 ∈ Z) : 1 ∈ Z := by
    obtain ⟨j, hj, hs⟩ := hZ 1 ⟨0, h, by decide⟩
    fin_cases j
    · simp [reversiblePair] at hs
    · exact hj
  have hall : ∀ j, j ∈ Z := by
    fin_cases i
    · exact Fin.forall_fin_two.mpr ⟨hi, h₁ hi⟩
    · exact Fin.forall_fin_two.mpr ⟨h₀ hi, hi⟩
  exact ⟨fun _ => 1, ⟨reversiblePair_conservation, fun _ => zero_le_one,
    fun he => one_ne_zero (congrFun he 0)⟩, fun j hj => (hj (hall j)).elim⟩

/-- The linear system supplies a global forward solution for every positive rate pair. -/
theorem reversiblePair_exists (k : Rates (Fin 2)) (hk : PosRates k) (a : Fin 2 → ℝ) :
    ∃ x, IsGlobalForwardSolution (reversiblePair.massActionVF k) a x := by
  let M : ReversibleFirstOrder.ReversibleFirstOrderModel := ⟨k 0, k 1, hk 0, hk 1⟩
  have he : k = pairRates M := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [he, funext (pair_production M)]
  exact ⟨_, LinearSystems.trajectory_globalForward (pairJacobian M) a⟩

/-- Every forward solution of A ⇌ B from a positive state is persistent, for arbitrary
positive forward and reverse rate coefficients. -/
theorem reversiblePair_persistent (k : Rates (Fin 2)) (hk : PosRates k) (a : Fin 2 → ℝ)
    (ha : IsPos a) (x : ℝ → Fin 2 → ℝ)
    (hx : IsGlobalForwardSolution (reversiblePair.massActionVF k) a x) : persistent x :=
  persistent_of_conservative reversiblePair_noCriticalSiphons reversiblePair_conservation
    (fun _ => zero_lt_one) hk ha hx

end ReversiblePair

end
end Persistence
end FormalChem.Dynamics.GlobalAttractor
