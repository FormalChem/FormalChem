module

public import Chemlib.QuantumChemistry.VariationalPrinciple
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Basis-set superposition error and the Boys-Bernardi counterpoise correction

Orbital labels are shared by the two fragments and the dimer. Each calculation
has its own fixed Hermitian Hamiltonian and variational ansatz. Enlarging the
orbital basis embeds its trial states, including for nonlinear ansatz families.
A ghost center supplies orbital labels only. All energies use nonzero states.

Interaction energies use the signed convention (dimer minus fragments) at one
geometry. A reference for splitting the observed shift chooses intermediate
fragment bases. The exact comparison uses ground energies in the ambient model.

## BasisSetSuperpositionErrorModel

1. Each `Calculation` has a Hermitian Hamiltonian and nested state sets. A `Dimer` pairs two
   fragment calculations and bases with a complex calculation.
  `BasisSetSuperpositionErrorModel` requires
   trials in both native fragment bases and the combined basis for the complex.
2. Adding partner functions enlarges the fragment trial space at fixed Hamiltonian.
3. Trial states have dimensionless norm one. The comparison imposes no small relative error
   cutoff.
4. Changing the Hamiltonian with the basis can invalidate the variational energy ordering.
5. `basisEnergy_antitone` needs only a single calculation, basis inclusion and a nonempty
   smaller trial set. It requires no dimer assumptions.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.ComputationalChemistry.BasisSetSuperpositionError

open Chemlib.QuantumChemistry.VariationalPrinciple

variable {ι : Type*} {n a b d : ℕ}

/-- State space for the variational calculation. -/
abbrev State (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- The orbital basis is the variable input to a fixed variational calculation. -/
structure Calculation (ι : Type*) (n : ℕ) where
  /-- Hamiltonian of the calculation. -/
  hamiltonian : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  hermitian : hamiltonian.IsHermitian
  /-- Admissible trial states. -/
  states : Finset ι → Set (State n)
  nested : Monotone states

variable (C : Calculation ι n)

/-- Trial states supported by a basis. -/
def Calculation.trials (B : Finset ι) : Set (State n) := {ψ | ψ ∈ C.states B ∧ ψ ≠ 0}

/-- Energy values attainable in a basis. -/
def Calculation.values (B : Finset ι) : Set ℝ := rayleigh C.hamiltonian '' C.trials B

/-- Variational energy in a basis. -/
def Calculation.energy (B : Finset ι) : ℝ := sInf (C.values B)

/-- Unrestricted ground energy. -/
def Calculation.ground : ℝ := groundEnergy C.hamiltonian C.hermitian

private theorem trials_mono {B D : Finset ι} (h : B ⊆ D) : C.trials B ⊆ C.trials D :=
  fun _ hψ => ⟨C.nested h hψ.1, hψ.2⟩

private theorem values_bddBelow (B : Finset ι) : BddBelow (C.values B) :=
  ⟨C.ground, fun _ ⟨ψ, hψ, he⟩ => he ▸ rayleigh_ge_groundEnergy _ C.hermitian ψ hψ.2⟩

/-- A restricted basis gives an upper bound on ground energy. -/
theorem basisEnergy_ge_groundEnergy {B : Finset ι} (hB : (C.trials B).Nonempty) :
    C.ground ≤ C.energy B :=
  le_csInf (hB.image _) fun _ ⟨ψ, hψ, he⟩ => he ▸ rayleigh_ge_groundEnergy _ C.hermitian ψ hψ.2

/-- Enlarging the basis cannot increase the variational energy. -/
theorem basisEnergy_antitone {B D : Finset ι} (hB : (C.trials B).Nonempty) (h : B ⊆ D) :
    C.energy D ≤ C.energy B :=
  csInf_le_csInf (values_bddBelow C D) (hB.image _) (Set.image_mono (trials_mono C h))

/-- Strict lowering requires and is implied by a better trial, even without attainment. -/
theorem basisEnergy_lt_iff_trial {B D : Finset ι} (hD : (C.trials D).Nonempty) :
    C.energy D < C.energy B ↔ ∃ ψ ∈ C.trials D, rayleigh C.hamiltonian ψ < C.energy B := by
  change sInf (C.values D) < _ ↔ _
  rw [csInf_lt_iff (values_bddBelow C D) (hD.image _)]
  exact ⟨fun ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ => ⟨ψ, hψ, hlt⟩,
    fun ⟨ψ, hψ, hlt⟩ => ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩⟩

/-- A represented ground eigenstate yields the exact energy. -/
theorem basisEnergy_eq_groundEnergy_of_eigenstate {B : Finset ι} {ψ : State n}
    (hψ : ψ ∈ C.trials B) (he : hermOp C.hamiltonian ψ = (C.ground : ℂ) • ψ) :
    C.energy B = C.ground := by
  have h := (rayleigh_eq_groundEnergy_iff _ C.hermitian ψ hψ.2).2 he
  exact le_antisymm (csInf_le (values_bddBelow C B) ⟨ψ, hψ, h⟩)
    (basisEnergy_ge_groundEnergy C ⟨ψ, hψ⟩)

/-- Fragment and complex calculations with their respective bases. -/
structure Dimer (ι : Type*) (a b d : ℕ) where
  /-- First fragment calculation. -/
  fragA : Calculation ι a
  /-- Second fragment calculation. -/
  fragB : Calculation ι b
  /-- Combined dimer calculation. -/
  complexAB : Calculation ι d
  /-- Basis on the first fragment. -/
  basisA : Finset ι
  /-- Basis on the second fragment. -/
  basisB : Finset ι

variable [DecidableEq ι] (M : Dimer ι a b d)

/-- Union of the fragment bases. -/
def Dimer.full := M.basisA ∪ M.basisB

/-- Hold the complex calculation fixed and choose the two fragment bases. -/
def Dimer.interaction (A B : Finset ι) : ℝ :=
  M.complexAB.energy M.full - M.fragA.energy A - M.fragB.energy B

/-- Interaction energy using separate fragment bases. -/
abbrev Dimer.raw := M.interaction M.basisA M.basisB
/-- Interaction energy with both fragments in the full basis. -/
abbrev Dimer.counterpoise := M.interaction M.full M.full

/-- Interaction energy from unrestricted ground energies. -/
def Dimer.exactInteraction := M.complexAB.ground - M.fragA.ground - M.fragB.ground

/-- Nonemptiness is required only in the three independently optimized calculations. -/
structure BasisSetSuperpositionErrorModel (M : Dimer ι a b d) : Prop where
  ownA : (M.fragA.trials M.basisA).Nonempty
  ownB : (M.fragB.trials M.basisB).Nonempty
  complexFull : (M.complexAB.trials M.full).Nonempty

private theorem left_full : M.basisA ⊆ M.full := Finset.subset_union_left
private theorem right_full : M.basisB ⊆ M.full := Finset.subset_union_right

/-- Subtracting the two independently evaluated interactions cancels the complex. -/
theorem counterpoise_shift :
    M.counterpoise - M.raw = (M.fragA.energy M.basisA - M.fragA.energy M.full) +
      (M.fragB.energy M.basisB - M.fragB.energy M.full) := by
  unfold Dimer.counterpoise Dimer.raw Dimer.interaction
  ring

/-- Raw interaction is bounded above by the counterpoise value. -/
theorem rawInteraction_le_counterpoise (h : BasisSetSuperpositionErrorModel M) : M.raw ≤
  M.counterpoise := by
  linarith [counterpoise_shift M, basisEnergy_antitone _ h.ownA (left_full M),
    basisEnergy_antitone _ h.ownB (right_full M)]

/-- Equality criterion for raw and counterpoise interactions. -/
theorem counterpoise_eq_raw_iff (h : BasisSetSuperpositionErrorModel M) :
    M.counterpoise = M.raw ↔ M.fragA.energy M.full = M.fragA.energy M.basisA ∧
      M.fragB.energy M.full = M.fragB.energy M.basisB := by
  have ha := basisEnergy_antitone _ h.ownA (left_full M)
  have hb := basisEnergy_antitone _ h.ownB (right_full M)
  have hs := counterpoise_shift M
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨_, _⟩
    linarith

/-- The residual relative to the exact interaction has three finite-basis defects. -/
theorem counterpoise_residual :
    M.counterpoise - M.exactInteraction = (M.complexAB.energy M.full - M.complexAB.ground) -
      ((M.fragA.energy M.full - M.fragA.ground) + (M.fragB.energy M.full - M.fragB.ground)) := by
  unfold Dimer.counterpoise Dimer.exactInteraction Dimer.interaction
  ring

/-- Cancellation of residual variational errors characterizes exact correction. -/
theorem counterpoise_exact_iff :
    M.counterpoise = M.exactInteraction ↔ M.complexAB.energy M.full - M.complexAB.ground =
      (M.fragA.energy M.full - M.fragA.ground) + (M.fragB.energy M.full - M.fragB.ground) := by
  have h := counterpoise_residual M
  constructor <;> intro he <;> linarith

/-- Relative to a chosen balanced reference, the first sum measures borrowing
and the second measures the additional improvement of the fragments. -/
theorem reference_error_decomposition (A B : Finset ι) :
    M.interaction A B - M.raw =
      (M.fragA.energy M.basisA - M.fragA.energy A) + (M.fragB.energy M.basisB - M.fragB.energy B) ∧
    M.counterpoise - M.interaction A B =
      (M.fragA.energy A - M.fragA.energy M.full) + (M.fragB.energy B - M.fragB.energy M.full) := by
  unfold Dimer.counterpoise Dimer.raw Dimer.interaction
  constructor <;> ring

/-- Partial basis extensions interpolate between raw and corrected interactions. -/
theorem referenceInteraction_bounds (h : BasisSetSuperpositionErrorModel M) {A B : Finset ι}
    (ha : M.basisA ⊆ A) (hA : A ⊆ M.full) (hb : M.basisB ⊆ B) (hB : B ⊆ M.full) :
    M.raw ≤ M.interaction A B ∧ M.interaction A B ≤ M.counterpoise := by
  obtain ⟨hs, ht⟩ := reference_error_decomposition M A B
  constructor
  · linarith [basisEnergy_antitone _ h.ownA ha, basisEnergy_antitone _ h.ownB hb]
  · linarith [basisEnergy_antitone _ (h.ownA.mono (trials_mono _ ha)) hA,
      basisEnergy_antitone _ (h.ownB.mono (trials_mono _ hb)) hB]

/-- Criterion for a strictly positive correction error. -/
theorem correctionError_pos_iff {A B : Finset ι}
    (ha : (M.fragA.trials A).Nonempty) (hA : A ⊆ M.full)
    (hb : (M.fragB.trials B).Nonempty) (hB : B ⊆ M.full) :
    0 < M.counterpoise - M.interaction A B ↔
      (∃ ψ ∈ M.fragA.trials M.full, rayleigh M.fragA.hamiltonian ψ < M.fragA.energy A) ∨
      (∃ ψ ∈ M.fragB.trials M.full, rayleigh M.fragB.hamiltonian ψ < M.fragB.energy B) := by
  rw [← basisEnergy_lt_iff_trial _ (ha.mono (trials_mono _ hA)),
    ← basisEnergy_lt_iff_trial _ (hb.mono (trials_mono _ hB))]
  have he := (reference_error_decomposition M A B).2
  have h₁ := basisEnergy_antitone _ ha hA
  have h₂ := basisEnergy_antitone _ hb hB
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨_, _⟩ := hn
    linarith
  · rintro (hp | hp) <;> linarith

/-- At the two admissible endpoint references the entire shift changes attribution. -/
theorem reference_split_nonunique (h : M.raw < M.counterpoise) :
    let split := fun A B => (M.interaction A B - M.raw, M.counterpoise - M.interaction A B)
    split M.basisA M.basisB = (0, M.counterpoise - M.raw) ∧
    split M.full M.full = (M.counterpoise - M.raw, 0) ∧
    split M.basisA M.basisB ≠ split M.full M.full := by
  dsimp only
  change (_, _) = _ ∧ (_, _) = _ ∧
    (M.raw - M.raw, M.counterpoise - M.raw) ≠ (M.counterpoise - M.raw,
      M.counterpoise - M.counterpoise)
  simp [sub_ne_zero.mpr h.ne', Ne.symm (sub_ne_zero.mpr h.ne')]

/-- Variational bounds for the dimer and its fragments. -/
theorem BasisSetSuperpositionErrorModel_bridge (h : BasisSetSuperpositionErrorModel M) :
    M.raw ≤ M.counterpoise ∧ M.complexAB.ground ≤ M.complexAB.energy M.full ∧
      M.fragA.ground ≤ M.fragA.energy M.full ∧ M.fragB.ground ≤ M.fragB.energy M.full :=
  ⟨rawInteraction_le_counterpoise M h, basisEnergy_ge_groundEnergy _ h.complexFull,
    basisEnergy_ge_groundEnergy _ (h.ownA.mono (trials_mono _ (left_full M))),
    basisEnergy_ge_groundEnergy _ (h.ownB.mono (trials_mono _ (right_full M)))⟩

/- A three-orbital example. The Hamiltonian is the coordinate projector onto
the raised orbitals, and the trial space is the whole indicated coordinate span. -/
private def coordinateCalc (raised : Finset (Fin 3)) : Calculation (Fin 3) 2 where
  hamiltonian := Matrix.diagonal (fun i => if i ∈ raised then 1 else 0)
  hermitian := Matrix.isHermitian_diagonal_iff.mpr fun i => by
    by_cases hi : i ∈ raised <;> simp [hi, IsSelfAdjoint]
  states B := {ψ | ∀ i, i ∉ B → ψ i = 0}
  nested := fun _ _ h _ hψ i hi => hψ i (fun hin => hi (h hin))

private def orbital (i : Fin 3) : State 2 := PiLp.single 2 i 1

private theorem orbital_mem (R B : Finset (Fin 3)) {i : Fin 3} (hi : i ∈ B) :
    orbital i ∈ (coordinateCalc R).trials B := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have hji : j ≠ i := fun e => hj (e ▸ hi)
    simp [orbital, hji]
  · simp [orbital, PiLp.single_eq_zero_iff]

private theorem coordinate_action (R : Finset (Fin 3)) (ψ : State 2) (i : Fin 3) :
    hermOp (coordinateCalc R).hamiltonian ψ i = if i ∈ R then ψ i else 0 := by
  change ((Matrix.diagonal (fun j => if j ∈ R then (1 : ℂ) else 0)).mulVec (⇑ψ)) i = _
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]

private theorem orbital_action_zero (R : Finset (Fin 3)) {i : Fin 3} (hi : i ∉ R) :
    hermOp (coordinateCalc R).hamiltonian (orbital i) = 0 := by
  ext j
  rw [coordinate_action]
  by_cases hj : j ∈ R
  · have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [hj, orbital, hji]
  · simp [hj]

open scoped ComplexOrder in
private theorem coordinate_ground_zero (R : Finset (Fin 3)) {i : Fin 3} (hi : i ∉ R) :
    (coordinateCalc R).ground = 0 := by
  have hpsd : (coordinateCalc R).hamiltonian.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro j
    by_cases hj : j ∈ R <;> simp [hj]
  have hn : orbital i ≠ 0 := (orbital_mem R {i} (Finset.mem_singleton_self i)).2
  have hu := rayleigh_ge_groundEnergy _ (coordinateCalc R).hermitian (orbital i) hn
  rw [rayleigh, orbital_action_zero R hi] at hu
  refine le_antisymm (by simpa [Calculation.ground] using hu) ?_
  unfold Calculation.ground groundEnergy
  apply Finset.le_inf'
  intro j _
  exact hpsd.eigenvalues_nonneg j

private theorem coordinate_energy_zero (R B : Finset (Fin 3)) {i : Fin 3}
    (hi : i ∈ B) (hr : i ∉ R) : (coordinateCalc R).energy B = 0 := by
  have hg := coordinate_ground_zero R hr
  rw [← hg]
  apply basisEnergy_eq_groundEnergy_of_eigenstate _ (orbital_mem R B hi)
  simp [hg, orbital_action_zero R hr]

private theorem coordinate_energy_one (R B : Finset (Fin 3)) {i : Fin 3}
    (hi : i ∈ B) (hB : B ⊆ R) : (coordinateCalc R).energy B = 1 := by
  have hval (ψ : State 2) (hψ : ψ ∈ (coordinateCalc R).trials B) :
      rayleigh (coordinateCalc R).hamiltonian ψ = 1 := by
    have he : hermOp (coordinateCalc R).hamiltonian ψ = ψ := by
      ext j
      rw [coordinate_action]
      split_ifs with hj
      · rfl
      · exact (hψ.1 j (fun h => hj (hB h))).symm
    rw [rayleigh, he, inner_self_eq_norm_sq_to_K]
    change ((‖ψ‖ : ℂ) ^ 2).re / ‖ψ‖ ^ 2 = 1
    rw [← Complex.ofReal_pow, Complex.ofReal_re, div_self (pow_ne_zero _
      (norm_ne_zero_iff.mpr hψ.2))]
  have hm := orbital_mem R B hi
  exact le_antisymm (csInf_le (values_bddBelow _ B) ⟨_, hm, hval _ hm⟩)
    (le_csInf ((show ((coordinateCalc R).trials B).Nonempty from ⟨_, hm⟩).image _)
      fun _ ⟨ψ, hψ, he⟩ => he ▸ (hval ψ hψ).ge)

private def exampleDimer : Dimer (Fin 3) 2 2 2 where
  fragA := coordinateCalc {0}
  fragB := coordinateCalc ∅
  complexAB := coordinateCalc {0, 1}
  basisA := {0}
  basisB := {1}

private theorem example_assumptions : BasisSetSuperpositionErrorModel exampleDimer :=
  ⟨⟨orbital 0, orbital_mem _ _ (by decide : (0 : Fin 3) ∈ exampleDimer.basisA)⟩,
   ⟨orbital 1, orbital_mem _ _ (by decide : (1 : Fin 3) ∈ exampleDimer.basisB)⟩,
   ⟨orbital 0, orbital_mem _ _ (by decide : (0 : Fin 3) ∈ exampleDimer.full)⟩⟩

/-- Even a strictly larger trial space can leave a fragment energy unchanged. -/
theorem strict_enlargement_equal_energy :
    ∃ M : Dimer (Fin 3) 2 2 2, BasisSetSuperpositionErrorModel M ∧
      M.fragB.trials M.basisB ⊂ M.fragB.trials M.full ∧
      M.fragB.energy M.basisB = M.fragB.energy M.full := by
  refine ⟨exampleDimer, example_assumptions, ⟨trials_mono _ (right_full _), ?_⟩, ?_⟩
  · intro h
    have hm := orbital_mem (∅ : Finset (Fin 3)) exampleDimer.full
      (by decide : (0 : Fin 3) ∈ exampleDimer.full)
    have he := (h hm).1 0 (by decide)
    simp [orbital] at he
  · exact (coordinate_energy_zero ∅ _ (i := 1) (by decide) (by decide)).trans
      (coordinate_energy_zero ∅ _ (i := 1) (by decide) (by decide)).symm

/-- In this model the raw energy is exact, while counterpoise overcorrects by one. -/
theorem counterpoise_inexact_example :
    ∃ M : Dimer (Fin 3) 2 2 2, BasisSetSuperpositionErrorModel M ∧
      M.raw = 0 ∧ M.exactInteraction = 0 ∧ M.counterpoise = 1 := by
  let M := exampleDimer
  have hd : M.complexAB.energy M.full = 1 :=
    coordinate_energy_one {0, 1} _ (i := 0) (by decide) (by decide)
  have ha : M.fragA.energy M.basisA = 1 :=
    coordinate_energy_one {0} _ (i := 0) (by decide) (by decide)
  have hfa : M.fragA.energy M.full = 0 :=
    coordinate_energy_zero {0} _ (i := 1) (by decide) (by decide)
  have hb : M.fragB.energy M.basisB = 0 :=
    coordinate_energy_zero ∅ _ (i := 1) (by decide) (by decide)
  have hfb : M.fragB.energy M.full = 0 :=
    coordinate_energy_zero ∅ _ (i := 1) (by decide) (by decide)
  have gd : M.complexAB.ground = 0 := coordinate_ground_zero {0, 1} (i := 2) (by decide)
  have ga : M.fragA.ground = 0 := coordinate_ground_zero {0} (i := 2) (by decide)
  have gb : M.fragB.ground = 0 := coordinate_ground_zero ∅ (i := 2) (by decide)
  exact ⟨M, example_assumptions, by simp [Dimer.raw, Dimer.interaction, hd, ha, hb],
    by simp [Dimer.exactInteraction, gd, ga, gb],
    by simp [Dimer.counterpoise, Dimer.interaction, hd, hfa, hfb]⟩

end FormalChem.ComputationalChemistry.BasisSetSuperpositionError
