module

public import FormalChem.QuantumChemistry.CoordinateScaling.Dilation

/-!
# Uniform coordinate scaling of density functionals

## Physical Scope

Atomic units, positive compression parameters and Lebesgue volume are used throughout.
Physical densities are nonnegative with fixed finite mass and finite energy. The
integral identities also hold with Mathlib's total integral and division conventions.
The smooth kinetic formulas use classical derivatives almost everywhere. The exchange kernel uses
a single same-spin block. Unrestricted exchange sums these blocks. The constrained search uses a
common admissible density fiber transported by dilation. Existence, attainment, and
differentiability, where needed, appear as separate hypotheses. Degenerate kinetic
minimizers need not give strict correlation inequalities.

Parr and Yang, *Density-Functional Theory of Atoms and Molecules* (1989).
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.CoordinateScaling

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open VirialTheorem (Space)

/-- One density fiber at unit scale, with correlation measured relative to a chosen
kinetic minimizer. Degenerate minimizers can have different Coulomb expectations.
Physical DFT additionally requires a reference with Coulomb expectation `J[ρ] + Eₓ[ρ]`,
for example a Kohn–Sham determinant selected to realize this value. -/
structure Search (State : Type*) where
  /-- Kinetic energy on the constrained states. -/
  kinetic : State → ℝ
  /-- Electron repulsion on the constrained states. -/
  repulsion : State → ℝ
  /-- Reference minimizing state. -/
  reference : State
  /-- The reference minimizes kinetic energy. -/
  kinetic_min : ∀ u, kinetic reference ≤ kinetic u
  /-- Electron repulsion is nonnegative. -/
  repulsion_nonneg : ∀ u, 0 ≤ repulsion u

namespace Search

variable {State : Type*} (S : Search State)

/-- Trial energy at compression `a` minus the scaled energy of the chosen kinetic
minimizer. In a degenerate fiber its repulsion can depend on the choice. The physical
exchange subtraction requires `repulsion reference = J[ρ] + Eₓ[ρ]`. -/
def trial (a : ℝ) (u : State) : ℝ :=
  a ^ 2 * (S.kinetic u - S.kinetic S.reference) +
    a * (S.repulsion u - S.repulsion S.reference)

/-- Constrained infimum of the correlation trials at a fixed scale. -/
def correlation (a : ℝ) : ℝ := sInf (range (S.trial a))

private theorem bounded {a : ℝ} (ha : 0 ≤ a) : BddBelow (range (S.trial a)) := by
  refine ⟨-a * S.repulsion S.reference, ?_⟩
  rintro _ ⟨u, rfl⟩
  unfold trial
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (S.kinetic_min u)),
    mul_nonneg ha (S.repulsion_nonneg u)]

private theorem lower {a : ℝ} (ha : 0 ≤ a) (u : State) :
    S.correlation a ≤ S.trial a u := csInf_le (S.bounded ha) (mem_range_self u)

private theorem greatest {a z : ℝ} (h : ∀ u, z ≤ S.trial a u) : z ≤ S.correlation a :=
  le_csInf ⟨_, mem_range_self S.reference⟩ (by rintro _ ⟨u, rfl⟩; exact h u)

/-- Pulling the interacting constrained search back to the unit density fiber
and subtracting the chosen reference energy commutes with the infimum. -/
theorem correlation_eq_search {a : ℝ} (ha : 0 < a) :
    S.correlation a =
      sInf (range (fun u => a ^ 2 * S.kinetic u + a * S.repulsion u)) -
        (a ^ 2 * S.kinetic S.reference + a * S.repulsion S.reference) := by
  let k := a ^ 2 * S.kinetic S.reference + a * S.repulsion S.reference
  let f := fun u => a ^ 2 * S.kinetic u + a * S.repulsion u
  have eqn (u : State) : S.trial a u = f u - k := by dsimp [trial, f, k]; ring
  have hb : BddBelow (range f) := by
    refine ⟨S.correlation a + k, ?_⟩
    rintro _ ⟨u, rfl⟩
    linarith [S.lower ha.le u, eqn u]
  change S.correlation a = sInf (range f) - k
  apply le_antisymm
  · apply le_sub_iff_add_le.mpr
    apply le_csInf ⟨_, mem_range_self S.reference⟩
    rintro _ ⟨u, rfl⟩
    linarith [S.lower ha.le u, eqn u]
  · apply S.greatest
    intro u
    rw [eqn]
    exact sub_le_sub_right (csInf_le hb (mem_range_self u)) _

/-- The quotient increases because every trial quotient has nonnegative slope
T[u] - Ts. The minimizing state may change with the scale. -/
theorem correlation_ratio_monotone :
    MonotoneOn (fun a => S.correlation a / a) (Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  apply (le_div_iff₀ hb).2
  apply S.greatest
  intro u
  have hlo := div_le_div_of_nonneg_right (S.lower ha.le u) ha.le
  have step : S.trial a u / a ≤ S.trial b u / b := by
    unfold trial
    field_simp [ha.ne', hb.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (S.kinetic_min u))]
  exact (le_div_iff₀ hb).mp (hlo.trans step)

/-- Linear lower bound on correlation under compression. -/
theorem correlation_compression {a : ℝ} (ha : 1 ≤ a) :
    a * S.correlation 1 ≤ S.correlation a := by
  have hp : 0 < a := by linarith
  have h := S.correlation_ratio_monotone (mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) hp ha
  simpa [mul_comm] using (le_div_iff₀ hp).mp h

/-- Linear upper bound on correlation under expansion. -/
theorem correlation_expansion {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    S.correlation a ≤ a * S.correlation 1 := by
  have h := S.correlation_ratio_monotone ha (mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) ha1
  simpa [mul_comm] using (div_le_iff₀ ha).mp h

/-- The derivative of correlation per unit scale is nonnegative. -/
theorem correlation_ratio_deriv {a : ℝ} (ha : 0 < a) :
    0 ≤ deriv (fun b => S.correlation b / b) a := by
  rw [← derivWithin_of_isOpen isOpen_Ioi (show a ∈ Ioi 0 from ha)]
  exact S.correlation_ratio_monotone.derivWithin_nonneg

/-- Strictness for an attained compressed minimum with positive excess kinetic energy. -/
theorem correlation_compression_strict {a : ℝ} (ha : 1 < a) (u : State)
    (hm : S.trial a u = S.correlation a) (hk : S.kinetic S.reference < S.kinetic u) :
    a * S.correlation 1 < S.correlation a := by
  have hlo := S.lower (a := 1) zero_le_one u
  rw [← hm]
  calc
    a * S.correlation 1 ≤ a * S.trial 1 u := by gcongr
    _ < S.trial a u := by
      unfold trial
      nlinarith [mul_pos (mul_pos (by linarith : 0 < a) (sub_pos.mpr ha)) (sub_pos.mpr hk)]

/-- Strict compression when no unit interacting minimizer is also a kinetic
minimizer, assuming attainment at the compressed scale. -/
theorem strict_of_disjoint_minimizers {a : ℝ}
    (ha : 1 < a) (u : State) (hm : S.trial a u = S.correlation a)
    (disjoint : ∀ w, S.trial 1 w = S.correlation 1 → S.kinetic S.reference < S.kinetic w) :
    a * S.correlation 1 < S.correlation a := by
  by_cases hit : S.trial 1 u = S.correlation 1
  · exact S.correlation_compression_strict ha u hm (disjoint u hit)
  · have hp : 0 < a := by linarith
    have hlo := lt_of_le_of_ne (S.lower (a := 1) zero_le_one u) (Ne.symm hit)
    rw [← hm]
    calc
      a * S.correlation 1 < a * S.trial 1 u := mul_lt_mul_of_pos_left hlo hp
      _ ≤ S.trial a u := by
        unfold Search.trial
        nlinarith [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr ha.le))
          (sub_nonneg.mpr (S.kinetic_min u))]

/-- Envelope derivative from a touching minimizing trial and differentiability
of the infimum; differentiation of a minimizer is unnecessary. -/
theorem correlation_virial (u : State) (hm : S.trial 1 u = S.correlation 1)
    (hd : DifferentiableAt ℝ S.correlation 1) :
    deriv S.correlation 1 = S.correlation 1 + (S.kinetic u - S.kinetic S.reference) := by
  have hmin : IsLocalMin (fun a => S.trial a u - S.correlation a) 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    change S.trial 1 u - S.correlation 1 ≤ S.trial a u - S.correlation a
    rw [hm, sub_self]
    exact sub_nonneg.mpr (S.lower ha.le u)
  have htrial := (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const
    (S.kinetic u - S.kinetic S.reference)).add ((hasDerivAt_id (1 : ℝ)).mul_const
      (S.repulsion u - S.repulsion S.reference))
  have h := hmin.hasDerivAt_eq_zero (htrial.sub hd.hasDerivAt)
  simp [trial] at hm
  simp at h
  linarith

/-- Correlation cannot obey exact linear scaling at every scale. -/
theorem correlation_not_linear (u : State) (hm : S.trial 1 u = S.correlation 1)
    (hk : S.kinetic S.reference < S.kinetic u) :
    ¬ ∀ a > 0, S.correlation a = a * S.correlation 1 := by
  intro h
  have heq : S.correlation =ᶠ[𝓝 1] (fun a => a * S.correlation 1) :=
    (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)).mono h
  have hd := ((hasDerivAt_id (1 : ℝ)).mul_const (S.correlation 1)).congr_of_eventuallyEq heq
  have he := hd.deriv
  simp at he
  linarith [S.correlation_virial u hm hd.differentiableAt]

/-- If exchange is homogeneous of degree one, its contribution to the exact
exchange-correlation derivative is Ex; correlation supplies Ec + Tc. -/
theorem xc_derivative (rho : Space → ℝ) (X C : (Space → ℝ) → ℝ)
    (hX : ∀ a > 0, X (scale a rho) = a * X rho)
    (hC : ∀ a > 0, C (scale a rho) = S.correlation a)
    (u : State) (hm : S.trial 1 u = S.correlation 1)
    (hd : DifferentiableAt ℝ S.correlation 1) :
    HasDerivAt (fun a => X (scale a rho) + C (scale a rho))
      (X rho + C rho + (S.kinetic u - S.kinetic S.reference)) 1 := by
  have hc : C rho = S.correlation 1 := by simpa [scale_one] using hC 1 one_pos
  have he := ((hasDerivAt_id (1 : ℝ)).mul_const (X rho)).add hd.hasDerivAt
  rw [S.correlation_virial u hm hd, ← hc] at he
  simp only [one_mul, ← add_assoc] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
  exact congrArg₂ (· + ·) (hX a ha) (hC a ha)

end Search

/-- Constrained search relative to the chosen kinetic minimizer in the density fiber.
Degenerate choices can give different reference repulsions. For physical correlation
one must select a minimizer whose Coulomb expectation equals Hartree plus exact exchange. -/
def densitySearch {n : ℕ} {A : Set (Configuration n → ℂ)} {rho : Space → ℝ}
    (ks : fiber A rho) (hks : ∀ u : fiber A rho, stateKinetic ks.val ≤ stateKinetic u.val) :
    Search (fiber A rho) where
  kinetic u := stateKinetic u.val
  repulsion u := statePotential electronRepulsion u.val
  reference := ks
  kinetic_min := hks
  repulsion_nonneg u := by
    apply integral_nonneg
    intro x
    unfold electronRepulsion
    positivity

/-- The variational correlation curve used above for an actual marginal fiber. -/
theorem densitySearch_correlation {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) {rho : Space → ℝ}
    (ks : fiber A rho) (hks : ∀ u : fiber A rho, stateKinetic ks.val ≤ stateKinetic u.val)
    {a : ℝ} (ha : 0 < a) :
    (densitySearch ks hks).correlation a = levyLieb A (scale a rho) -
      (a ^ 2 * stateKinetic ks.val + a * statePotential electronRepulsion ks.val) := by
  rw [Search.correlation_eq_search _ ha, levyLieb_scale hA ha]
  congr 2
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- Correlation energy along the density dilation, with exact exchange at unit scale. -/
def scaledCorrelation {n : ℕ} (A : Set (Configuration n → ℂ)) (rho : Space → ℝ)
    (exchange a : ℝ) : ℝ :=
  levyLieb A (scale a rho) - (a ^ 2 * constrainedKinetic A rho + a * (hartree rho + exchange))

section

variable {n : ℕ} {A : Set (Configuration n → ℂ)} {rho : Space → ℝ}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (ks : fiber A rho)
    (hkin : ∀ u : fiber A rho, stateKinetic ks.val ≤ stateKinetic u.val)
    {exchange : ℝ} (hks : statePotential electronRepulsion ks.val = hartree rho + exchange)

include hkin in
private theorem reference_kinetic_eq : stateKinetic ks.val = constrainedKinetic A rho := by
  apply Eq.symm
  apply IsLeast.csInf_eq
  exact ⟨⟨ks.val, ks.property, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hkin ⟨u, hu⟩⟩

include hA hkin hks

/-- Selecting a kinetic minimizer with Coulomb expectation `J[ρ] + Eₓ[ρ]` identifies
the reference-relative search with the physical correlation energy at every positive scale. -/
theorem densitySearch_correlation_ks {a : ℝ} (ha : 0 < a) :
    (densitySearch ks hkin).correlation a = scaledCorrelation A rho exchange a := by
  rw [densitySearch_correlation hA ks hkin ha, reference_kinetic_eq ks hkin, hks,
    scaledCorrelation]

/-- Levy–Perdew compression and expansion inequalities for the physical correlation energy. -/
theorem scaledCorrelation_scaling {a : ℝ} (ha : 0 < a) :
    (1 ≤ a → a * scaledCorrelation A rho exchange 1 ≤ scaledCorrelation A rho exchange a) ∧
    (a ≤ 1 → scaledCorrelation A rho exchange a ≤ a * scaledCorrelation A rho exchange 1) := by
  rw [← densitySearch_correlation_ks hA ks hkin hks ha,
    ← densitySearch_correlation_ks hA ks hkin hks one_pos]
  exact ⟨(densitySearch ks hkin).correlation_compression,
    (densitySearch ks hkin).correlation_expansion ha⟩

/-- At an interacting minimizer, the physical correlation derivative at unit scale is
the correlation energy plus the excess kinetic energy, assuming differentiability. -/
theorem scaledCorrelation_virial (u : fiber A rho)
    (hm : stateKinetic u.val + statePotential electronRepulsion u.val = levyLieb A rho)
    (hd : DifferentiableAt ℝ (scaledCorrelation A rho exchange) 1) :
    HasDerivAt (scaledCorrelation A rho exchange)
      (scaledCorrelation A rho exchange 1 + (stateKinetic u.val - constrainedKinetic A rho)) 1 := by
  let S := densitySearch ks hkin
  have he : S.correlation =ᶠ[𝓝 1] scaledCorrelation A rho exchange :=
    (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)).mono fun _ ha =>
      densitySearch_correlation_ks hA ks hkin hks ha
  have ht : S.trial 1 u = S.correlation 1 := by
    rw [he.eq_of_nhds]
    simp only [S, Search.trial, densitySearch, scaledCorrelation, scale_one, one_pow, one_mul,
      ← reference_kinetic_eq ks hkin, ← hks, ← hm]
    ring
  have hs := hd.congr_of_eventuallyEq he
  have hder := hs.hasDerivAt.congr_of_eventuallyEq he.symm
  rw [S.correlation_virial u ht hs, he.eq_of_nhds] at hder
  simpa only [S, densitySearch, reference_kinetic_eq ks hkin] using hder

end

/-- Stationarity on a fixed optimizing wavefunction orbit. The interacting
kinetic and repulsion values here are those of that same wavefunction. -/
theorem density_virial (T U : ℝ) (v rho : Space → ℝ) (reg : ExternalRegular v rho)
    (h : HasDerivAt (fun a => a ^ 2 * T + a * U + external v (scale a rho)) 0 1) :
    2 * T + U - externalMoment v rho = 0 := by
  have hd := ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const T).add
    ((hasDerivAt_id (1 : ℝ)).mul_const U)).add (external_derivative v rho reg)
  simpa [sub_eq_add_neg] using hd.unique h

/-- Kohn-Sham decomposition retaining the full exchange-correlation derivative. -/
theorem xc_virial (Ts J : ℝ) (xc : (Space → ℝ) → ℝ) (v rho : Space → ℝ)
    (reg : ExternalRegular v rho) (hd : DifferentiableAt ℝ (fun a => xc (scale a rho)) 1)
    (h : HasDerivAt (fun a => a ^ 2 * Ts + a * J + xc (scale a rho) +
      external v (scale a rho)) 0 1) :
    2 * Ts + J + deriv (fun a => xc (scale a rho)) 1 - externalMoment v rho = 0 := by
  have he := (((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const Ts).add
    ((hasDerivAt_id (1 : ℝ)).mul_const J)).add hd.hasDerivAt).add (external_derivative v rho reg)
  simpa [sub_eq_add_neg] using he.unique h

/-- Atomic virial identity from stationary density scaling. -/
theorem atomic_virial (T U Z : ℝ) (rho : Space → ℝ)
    (h : HasDerivAt (fun a => a ^ 2 * T + a * U + nuclear Z (scale a rho)) 0 1) :
    let V := U + nuclear Z rho
    2 * T + V = 0 ∧ T + V = -T ∧ T + V = V / 2 := by
  apply VirialTheorem.coulomb_identities
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
  simp [VirialTheorem.scaledEnergy, nuclear_scale ha, mul_add, add_assoc]

/-- Stationarity of the optimized density energy transfers to a minimizing
wavefunction at unit scale. The scaled trial is an upper bound which touches
the optimized curve there. -/
private theorem minimizing_trial_stationary {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (rho : Space → ℝ)
    (ext : ℝ → ℝ) (u : fiber A rho)
    (hmin : stateKinetic u.val + statePotential electronRepulsion u.val = levyLieb A rho)
    (hstat : HasDerivAt (fun a => levyLieb A (scale a rho) + ext a) 0 1)
    {d : ℝ} (hd : HasDerivAt (fun a => a ^ 2 * stateKinetic u.val +
      a * statePotential electronRepulsion u.val + ext a) d 1) : d = 0 := by
  let T := stateKinetic u.val
  let U := statePotential electronRepulsion u.val
  let E := fun a => levyLieb A (scale a rho) + ext a
  let trialEnergy := fun a => a ^ 2 * T + a * U + ext a
  have touch : trialEnergy 1 = E 1 := by simpa [trialEnergy, E, T, U, scale_one] using hmin
  have upper (a : ℝ) (ha : 0 < a) : E a ≤ trialEnergy a := by
    dsimp only [E, trialEnergy]
    apply add_le_add_left
    rw [levyLieb_scale hA ha]
    apply csInf_le
    swap
    · exact ⟨u.val, u.property, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    unfold stateKinetic statePotential electronRepulsion
    positivity
  have hloc : IsLocalMin (fun a => trialEnergy a - E a) 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    change trialEnergy 1 - E 1 ≤ trialEnergy a - E a
    rw [touch, sub_self]
    exact sub_nonneg.mpr (upper a ha)
  simpa using hloc.hasDerivAt_eq_zero (hd.sub hstat)

/-- Virial relation for a stationary Levy–Lieb state. -/
theorem levyLieb_stationary_virial {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (rho v : Space → ℝ)
    (reg : ExternalRegular v rho) (u : fiber A rho)
    (hmin : stateKinetic u.val + statePotential electronRepulsion u.val = levyLieb A rho)
    (hstat : HasDerivAt (fun a => levyLieb A (scale a rho) + external v (scale a rho)) 0 1) :
    2 * stateKinetic u.val + statePotential electronRepulsion u.val - externalMoment v rho = 0 := by
  apply minimizing_trial_stationary hA rho _ u hmin hstat
  have hd := ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (stateKinetic u.val)).add
    ((hasDerivAt_id (1 : ℝ)).mul_const (statePotential electronRepulsion u.val))).add
      (external_derivative v rho reg)
  convert! hd using 1
  simp [sub_eq_add_neg]

/-- Atomic Coulomb specialization of the optimized density functional. -/
theorem levyLieb_atomic_virial {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (rho : Space → ℝ)
    (Z : ℝ) (u : fiber A rho)
    (hmin : stateKinetic u.val + statePotential electronRepulsion u.val = levyLieb A rho)
    (hstat : HasDerivAt (fun a => levyLieb A (scale a rho) + nuclear Z (scale a rho)) 0 1) :
    let T := stateKinetic u.val
    let V := statePotential electronRepulsion u.val + nuclear Z rho
    2 * T + V = 0 ∧ levyLieb A rho + nuclear Z rho = -T ∧ levyLieb A rho +
      nuclear Z rho = V / 2 := by
  let T := stateKinetic u.val
  let U := statePotential electronRepulsion u.val
  have hd : HasDerivAt (fun a => a ^ 2 * T + a * U + nuclear Z (scale a rho))
      (2 * T + (U + nuclear Z rho)) 1 := by
    have hf := VirialTheorem.scaledEnergy_hasDerivAt (-1) T (U + nuclear Z rho)
    simp only [neg_one_mul, sub_neg_eq_add] at hf
    apply hf.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    simp [VirialTheorem.scaledEnergy, nuclear_scale ha, mul_add, add_assoc]
  have hz := minimizing_trial_stationary hA rho _ u hmin hstat hd
  rw [hz] at hd
  obtain ⟨hv, hT, hV⟩ := atomic_virial T U Z rho hd
  dsimp only
  rw [← hmin, add_assoc]
  exact ⟨hv, hT, hV⟩

/-- Stationarity for the KS kinetic constrained search, Hartree integral,
and a differentiable exchange-correlation density functional. -/
theorem kohnSham_stationary_virial {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (rho v : Space → ℝ)
    (hne : (fiber A rho).Nonempty) (reg : ExternalRegular v rho) (xc : (Space → ℝ) → ℝ)
    (hd : DifferentiableAt ℝ (fun a => xc (scale a rho)) 1)
    (h : HasDerivAt (fun a => let r := scale a rho
      constrainedKinetic A r + hartree r + xc r + external v r) 0 1) :
    2 * constrainedKinetic A rho + hartree rho + deriv (fun a => xc (scale a rho)) 1 -
      externalMoment v rho = 0 := by
  apply xc_virial _ _ xc v rho reg hd
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
  dsimp only
  rw [constrainedKinetic_scale hA ha rho hne, hartree_scale ha]

/-- Density of a normalized hydrogenic orbital. -/
def hydrogenDensity (z : ℝ) (x : Space) : ℝ := VirialTheorem.orbital z x ^ 2

/-- Radial exponential formula for hydrogenic density. -/
theorem hydrogenDensity_formula {z : ℝ} (hz : 0 < z) (x : Space) :
    hydrogenDensity z x = z ^ 3 / Real.pi * Real.exp (-(2 * z * ‖x‖)) := by
  rw [hydrogenDensity, VirialTheorem.orbital, mul_pow, Real.sq_sqrt (by positivity),
    sq, ← Real.exp_add]
  congr 2
  ring

/-- The hydrogenic density integrates to one. -/
theorem hydrogen_mass {z : ℝ} (hz : 0 < z) : (∫ x, hydrogenDensity z x) = 1 :=
  VirialTheorem.orbital_normalized hz

/-- Weizsäcker energy of a hydrogenic density. -/
theorem hydrogen_weizsaecker {z : ℝ} (hz : 0 < z) :
    weizsaecker (hydrogenDensity z) = z ^ 2 / 2 := by
  let u := VirialTheorem.orbital z
  have he : (∫ x, ‖fderiv ℝ (hydrogenDensity z) x‖ ^ 2 / hydrogenDensity z x) =
      ∫ x, 4 * ‖fderiv ℝ u x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : Space)] with x hx
    have hn := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx
    have hd : DifferentiableAt ℝ u x :=
      (((hn.const_mul (-z)).exp).const_mul _)
    have hu : 0 < u x := by dsimp [u, VirialTheorem.orbital]; positivity
    change ‖fderiv ℝ (fun y => u y ^ 2) x‖ ^ 2 / u x ^ 2 = _
    rw [fderiv_fun_pow 2 hd, norm_smul, Real.norm_eq_abs]
    norm_num [abs_of_pos hu, abs_mul]
    field_simp
    ring
  unfold weizsaecker
  rw [he, integral_const_mul, ← VirialTheorem.orbital_kinetic hz]
  unfold VirialTheorem.kinetic
  dsimp [u]
  ring

/-- Nuclear attraction energy of a hydrogenic density. -/
theorem hydrogen_nuclear {z : ℝ} (hz : 0 < z) (Z : ℝ) :
    nuclear Z (hydrogenDensity z) = -Z * z := VirialTheorem.orbital_potential Z hz

/-- Stationarity condition for hydrogenic scaling. -/
theorem hydrogen_stationary {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt (fun z => weizsaecker (hydrogenDensity z) + nuclear Z (hydrogenDensity z)) 0 Z ∧
      2 * weizsaecker (hydrogenDensity Z) + nuclear Z (hydrogenDensity Z) = 0 := by
  constructor
  · have hd := (((hasDerivAt_id Z).pow 2).div_const 2).add ((hasDerivAt_id Z).const_mul (-Z))
    have h : HasDerivAt (fun z : ℝ => z ^ 2 / 2 + -Z * z) 0 Z := by
      convert hd using 1
      · rfl
      · simp
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hZ] with z hz
    rw [hydrogen_weizsaecker hz, hydrogen_nuclear hz]
  · rw [hydrogen_weizsaecker hZ, hydrogen_nuclear hZ]
    ring

end
end FormalChem.QuantumChemistry.CoordinateScaling
