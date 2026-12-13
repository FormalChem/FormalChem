import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# The first law for closed-system processes

Heat absorbed and work done by the system are integrated transfers along processes
between equilibrium states. On a mutually accessible region, two processes can be
closed with the same return leg, which need not physically reverse either process.
Cycle balance then gives a potential normalized at a chosen reference state.
In finite-dimensional coordinates its differential is the heat form minus the
work form wherever the path transfers have the specified endpoint derivatives.

Reference: H. B. Callen, Thermodynamics and an Introduction to Thermostatistics,
2nd ed. (1985), Chapters 1-2.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions (P : ProcessData State) : Prop` (no parent; 4 local fields: mutual reachability `accessible : ∀ a b, Nonempty (P.Path a b)`, concatenation additivity of absorbed heat `heat_append` [`J`] and work done by the system `workBy_append` [`J`], and cyclic balance `cycle_balance : ∀ {a} (p : P.Path a a), P.heat p = P.workBy p`, layered over the 4-field carrier `ProcessData State` providing `Path`, `append`, `heat`, and `workBy`).
- **Physical idealizations**: Formulates the macroscopic first law for closed-system processes between equilibrium states with integrated net heat absorbed (`P.heat`) and work delivered (`P.workBy`, with `workOn = -P.workBy`), requiring mutual accessibility (closing cycles via any admissible return leg, without assuming physical reversibility), additive transfers, and zero cyclic energy balance (`cycle_balance`), while excluding open-system mass transfer and non-additive memory effects.
- **Validity regime**: Completely constitutive-law-independent with no temperature, entropy, quasistaticity, or dimensionless cutoff; applies to any mutually accessible state space `State` obeying the four axioms of `ModelAssumptions`, while `internalEnergy_hasFDerivAt` additionally applies at any coordinate point `x : Fin n → ℝ` where a path family `paths : ∀ y, D.Path x y` has Fréchet-differentiable heat and work transfers.
- **Failure modes**: Violating `cycle_balance` breaks `cycle_heat_add_workOn`, `balance_return`, `balance_path_independent`, `internalEnergy_self`, `internalEnergy_difference`, `adiabatic_cycle_work_zero`, and `modelAssumptions_bridge`; violating `heat_append` or `workBy_append` breaks `balance_append`, `balance_return`, `balance_path_independent`, and `internalEnergy_difference`; violating `accessible` prevents defining `internalEnergy` globally and breaks `balance_path_independent`, `heat_difference_eq_work_difference`, and `modelAssumptions_bridge`; and dropping `P.heat p = 0` or `hQ`/`hW` removes the hypotheses of the adiabatic-work theorems (`adiabatic_work_eq_energy_decrease`, `adiabatic_work_unique`, `adiabatic_cycle_work_zero`, `adiabatic_work_from_other_path`) and `internalEnergy_hasFDerivAt`, respectively.
- **Regime-independent results**: No theorem in the module requires reversibility, and none of `balance_path_independent`, `internalEnergy_self`, `internalEnergy_difference`, `internalEnergy_change_reference`, `balance_zero_iff_energy_eq`, `internalEnergy_unique_up_to_constant`, `heat_difference_eq_work_difference`, `adiabatic_work_eq_energy_decrease`, `adiabatic_work_unique`, `adiabatic_work_from_other_path`, or `modelAssumptions_bridge` requires finite-dimensional coordinates or differentiability (`internalEnergy_hasFDerivAt` introduces finite-dimensional coordinates `Fin n → ℝ` and Fréchet differentiability of heat and work, still without a reversibility hypothesis); moreover, while bundled under `M : ModelAssumptions P`, `balance_append` uses only `heat_append` and `workBy_append`, `cycle_heat_add_workOn` and `adiabatic_cycle_work_zero` use only `cycle_balance`, and `balance_return` does not use `accessible`.
-/

namespace ChemPaperLib.Thermodynamics.FirstLawCycle

/-- Endpoint-indexed processes and their measured net transfers. -/
structure ProcessData (State : Type*) where
  Path : State → State → Type*
  append : {a b c : State} → Path a b → Path b c → Path a c
  heat : {a b : State} → Path a b → ℝ
  workBy : {a b : State} → Path a b → ℝ

variable {State : Type*} (P : ProcessData State)

/-- Connectedness, additivity of measured transfers, and the cyclic first law. -/
structure ModelAssumptions : Prop where
  accessible : ∀ a b, Nonempty (P.Path a b)
  heat_append : ∀ {a b c} (p : P.Path a b) (q : P.Path b c),
    P.heat (P.append p q) = P.heat p + P.heat q
  workBy_append : ∀ {a b c} (p : P.Path a b) (q : P.Path b c),
    P.workBy (P.append p q) = P.workBy p + P.workBy q
  cycle_balance : ∀ {a} (p : P.Path a a), P.heat p = P.workBy p

/-- A real-valued process records work in addition to the endpoint energy change. -/
noncomputable def energyChangeProcess : ProcessData ℝ where
  Path _ _ := ℝ
  append p q := p + q
  heat {a b} p := (b - a) + p
  workBy p := p

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions energyChangeProcess) := by
  refine ⟨⟨fun _ _ => ⟨(0 : ℝ)⟩, ?_, fun _ _ => rfl, ?_⟩⟩
  · intro a b c p q
    change ℝ at p q
    change (c - a) + (p + q) = ((b - a) + p) + ((c - b) + q)
    ring
  · intro a p
    change ℝ at p
    change a - a + p = p
    simp

variable {a b c : State}

/-- Heat absorbed less work delivered to the surroundings on this path. -/
noncomputable def balance (p : P.Path a b) : ℝ := P.heat p - P.workBy p

/-- Signed work supplied by the surroundings. -/
noncomputable def workOn (p : P.Path a b) : ℝ := -P.workBy p

variable (M : ModelAssumptions P)
include M

theorem balance_append (p : P.Path a b) (q : P.Path b c) :
    balance P (P.append p q) = balance P p + balance P q := by
  unfold balance
  rw [M.heat_append, M.workBy_append]
  linarith

theorem cycle_heat_add_workOn (p : P.Path a a) : P.heat p + workOn P p = 0 := by
  simp [workOn, M.cycle_balance p]

/-- Any admissible return leg cancels the balance of the outward leg. -/
theorem balance_return (p : P.Path a b) (r : P.Path b a) : balance P r = -balance P p := by
  have h : balance P (P.append p r) = 0 := sub_eq_zero.mpr (M.cycle_balance _)
  rw [balance_append P M] at h
  linarith only [h]

theorem balance_path_independent (p q : P.Path a b) : balance P p = balance P q := by
  obtain ⟨r⟩ := M.accessible b a
  exact neg_injective ((balance_return P M p r).symm.trans (balance_return P M q r))

/-- The measured balance on a chosen path from the reference state. -/
noncomputable def internalEnergy (ref x : State) : ℝ :=
  balance P (Classical.choice (M.accessible ref x))

theorem internalEnergy_self (ref : State) : internalEnergy P M ref ref = 0 :=
  sub_eq_zero.mpr (M.cycle_balance _)

/-- The potential difference recovers the measured balance on every process. -/
theorem internalEnergy_difference (ref : State) (p : P.Path a b) :
    internalEnergy P M ref b - internalEnergy P M ref a = balance P p := by
  let r := Classical.choice (M.accessible ref a)
  have h := balance_path_independent P M
    (Classical.choice (M.accessible ref b)) (P.append r p)
  rw [balance_append P M] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

theorem internalEnergy_change_reference (ref ref' x : State) :
    internalEnergy P M ref' x = internalEnergy P M ref x - internalEnergy P M ref ref' := by
  let p := Classical.choice (M.accessible ref' x)
  exact (internalEnergy_difference P M ref p).symm

theorem balance_zero_iff_energy_eq (ref : State) (p : P.Path a b) :
    balance P p = 0 ↔ internalEnergy P M ref b = internalEnergy P M ref a := by
  rw [← internalEnergy_difference P M ref p, sub_eq_zero]

theorem internalEnergy_unique_up_to_constant (ref : State) (U : State → ℝ)
    (hU : ∀ {x y} (p : P.Path x y), U y - U x = balance P p) (x : State) :
    U x = internalEnergy P M ref x + U ref :=
  sub_eq_iff_eq_add.mp (hU (Classical.choice (M.accessible ref x)))

/-- Between the same endpoints, extra heat absorbed equals extra work delivered. -/
theorem heat_difference_eq_work_difference (p q : P.Path a b) :
    P.heat p - P.heat q = P.workBy p - P.workBy q := by
  have h := balance_path_independent P M p q
  unfold balance at h
  linarith only [h]

theorem adiabatic_work_eq_energy_decrease (ref : State) (p : P.Path a b) (hp : P.heat p = 0) :
    P.workBy p = internalEnergy P M ref a - internalEnergy P M ref b := by
  have h := internalEnergy_difference P M ref p
  simp only [balance, hp, zero_sub] at h
  linarith only [h]

theorem adiabatic_work_unique (p q : P.Path a b) (hp : P.heat p = 0) (hq : P.heat q = 0) :
    P.workBy p = P.workBy q := by
  rw [adiabatic_work_eq_energy_decrease P M a p hp, adiabatic_work_eq_energy_decrease P M a q hq]

theorem adiabatic_cycle_work_zero (p : P.Path a a) (hp : P.heat p = 0) : P.workBy p = 0 :=
  (M.cycle_balance p).symm.trans hp

/-- A second, possibly nonadiabatic, path also determines the adiabatic work. -/
theorem adiabatic_work_from_other_path (p q : P.Path a b) (hp : P.heat p = 0) :
    P.workBy p = P.workBy q - P.heat q := by
  have h := heat_difference_eq_work_difference P M p q
  linarith only [h, hp]

omit M in
/-- Endpoint derivatives of heat and work on a family of paths give the exact
energy differential in equilibrium coordinates. -/
theorem internalEnergy_hasFDerivAt {n : ℕ} (D : ProcessData (Fin n → ℝ))
    (H : ModelAssumptions D) (ref x : Fin n → ℝ) (paths : ∀ y, D.Path x y)
    (dQ dW : (Fin n → ℝ) →L[ℝ] ℝ)
    (hQ : HasFDerivAt (fun y => D.heat (paths y)) dQ x)
    (hW : HasFDerivAt (fun y => D.workBy (paths y)) dW x) :
    HasFDerivAt (internalEnergy D H ref) (dQ - dW) x := by
  have h : internalEnergy D H ref =
      fun y => (D.heat (paths y) - D.workBy (paths y)) + internalEnergy D H ref x := by
    funext y
    exact sub_eq_iff_eq_add.mp (internalEnergy_difference D H ref (paths y))
  rw [h]
  exact (hQ.sub hW).add_const _

/-- A reference value fixes a unique state function fitting every measured transfer. -/
theorem modelAssumptions_bridge (ref : State) :
    ∃! U : State → ℝ, U ref = 0 ∧ ∀ {x y} (p : P.Path x y), U y - U x = balance P p := by
  refine ⟨internalEnergy P M ref, ⟨internalEnergy_self P M ref, fun p =>
    internalEnergy_difference P M ref p⟩, ?_⟩
  intro U hU
  funext x
  simpa only [hU.1, add_zero] using internalEnergy_unique_up_to_constant P M ref U hU.2 x

end ChemPaperLib.Thermodynamics.FirstLawCycle
