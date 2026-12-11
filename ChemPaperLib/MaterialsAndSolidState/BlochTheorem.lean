import ChemPaperLib.QuantumChemistry.VariationalPrinciple
import ChemPaperLib.MaterialsAndSolidState.BandTheory
import Mathlib.Analysis.Fourier.ZMod

/-!
# Bloch reduction on a finite periodic chain

## ModelAssumptions

There are N > 0 cells with Born–von Karman boundary conditions. Position is
measured in primitive-cell units, so the physical phase is k·a and the
reciprocal period in these units is 2π. A cell amplitude may itself be a
vector of orbital amplitudes. The spectral reduction applies to any linear
Hamiltonian commuting with cell translations. A fixed intracell operator
(including a repeated on-site potential) and real nearest-neighbor hopping
provide an explicit realization. The scalar cosine band uses one orbital.
-/

noncomputable section

namespace ChemPaperLib.MaterialsAndSolidState.BlochTheorem

open scoped BigOperators
open Module Complex
open ChemPaperLib.MaterialsAndSolidState.BandTheory

variable {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]

abbrev State (N : ℕ) (E : Type*) := ZMod N → E

def shift (a : ZMod N) : End ℂ (State N E) where
  toFun f x := f (x + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero N] in
theorem translation_group (a b : ZMod N) (f : State N E) :
    shift 0 f = f ∧ shift a (shift b f) = shift (a + b) f ∧
      shift a (shift b f) = shift b (shift a f) := by
  simp [shift, add_assoc, add_comm a b]

/-- Inverse and preservation of the cell-summed Hermitian form. -/
theorem translation_unitary {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : ZMod N) (f g : State N F) :
    shift (-a) (shift a f) = f ∧
    ∑ x, inner ℂ (shift a f x) (shift a g x) = ∑ x, inner ℂ (f x) (g x) := by
  constructor
  · funext x
    simp [shift]
  · exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

def phase (q x : ZMod N) : ℂ := ZMod.stdAddChar (x * q)

theorem phase_character (q a b : ZMod N) :
    phase q 0 = 1 ∧ phase q (a + b) = phase q a * phase q b ∧ ‖phase q a‖ = 1 := by
  simp [phase, add_mul, AddChar.map_add_eq_mul, ZMod.stdAddChar_apply]

/-- Allowed momenta in units of inverse cell spacing. -/
def momentum (q : ZMod N) : ℝ := 2 * Real.pi * q.val / N

theorem quantized_phase (q : ZMod N) (j : ℤ) :
    phase q (j : ZMod N) = Complex.exp (((momentum q * j : ℝ) : ℂ) * I) := by
  unfold phase momentum
  have h : (j : ZMod N) * q = ((j * (q.val : ℤ) : ℤ) : ZMod N) := by simp
  rw [h, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

def blochLift (q : ZMod N) : E →ₗ[ℂ] State N E where
  toFun u x := phase q x • u
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

private theorem lift_zero_cell (q : ZMod N) (u : E) : blochLift q u 0 = u := by
  simp [blochLift, phase]

/-- The periodic envelope is the intracell vector repeated in every cell. -/
private theorem shift_iff_lift (q : ZMod N) (f : State N E) :
    (∀ a, shift a f = phase q a • f) ↔ f = blochLift q (f 0) := by
  constructor
  · intro h
    funext x
    simpa [shift, blochLift] using congrFun (h x) 0
  · intro h a
    conv_lhs => rw [h]
    conv_rhs => rw [h]
    funext x
    change phase q (x + a) • f 0 = phase q a • phase q x • f 0
    rw [(phase_character q x a).2.1, mul_comm, mul_smul]

/-- At every lattice position the simultaneous eigenfunction is an exponential
times a period-one envelope, with values in the full intracell space. -/
theorem bloch_decomposition (q : ZMod N) (f : State N E)
    (h : ∀ a, shift a f = phase q a • f) :
    ∃ u : ℤ → E, Function.Periodic u 1 ∧ ∀ j : ℤ,
      f (j : ZMod N) = Complex.exp (((momentum q * j : ℝ) : ℂ) * I) • u j := by
  refine ⟨fun _ => f 0, fun _ => rfl, fun j => ?_⟩
  rw [← quantized_phase]
  exact congrFun ((shift_iff_lift q f).1 h) (j : ZMod N)

def PeriodicOperator (H : End ℂ (State N E)) : Prop :=
  ∀ a f, shift a (H f) = H (shift a f)

/-- A cell-independent local operator V can include a different potential
on every orbital. Hopping couples like orbitals in adjacent cells. -/
def chain (V : End ℂ E) (t : ℝ) : End ℂ (State N E) where
  toFun f x := V (f x) - (t : ℂ) • (f (x + 1) + f (x - 1))
  map_add' f g := by ext1 x; simp [Pi.add_apply, smul_add]; abel
  map_smul' c f := by ext1 x; simp [Pi.smul_apply, smul_sub, ← smul_add, smul_comm (t : ℂ) c]

omit [NeZero N] in
theorem periodic_hamiltonian_commutes (V : End ℂ E) (t : ℝ) :
    PeriodicOperator (chain (N := N) V t) := by
  intro a f
  funext x
  simp [chain, shift, sub_eq_add_neg, add_right_comm x a]

def fiber (H : End ℂ (State N E)) (q : ZMod N) : End ℂ E :=
  (LinearMap.proj 0) ∘ₗ H ∘ₗ blochLift q

private theorem shift_lift (q a : ZMod N) (u : E) :
    shift a (blochLift q u) = phase q a • blochLift q u :=
  ((shift_iff_lift q _).2 (by rw [lift_zero_cell])) a

theorem hamiltonian_bloch_fiber (H : End ℂ (State N E)) (h : PeriodicOperator H)
    (q : ZMod N) (u : E) : H (blochLift q u) = blochLift q (fiber H q u) := by
  apply (shift_iff_lift q _).1
  intro a
  rw [h, shift_lift, map_smul]

private theorem synthesis (g : State N E) :
    ZMod.dft.symm g = (N : ℂ)⁻¹ • ∑ q, blochLift q (g q) := by
  funext x
  simp [ZMod.invDFT_apply, Finset.sum_apply, blochLift, phase, mul_comm x]

private theorem fourier_action (H : End ℂ (State N E)) (B : ZMod N → End ℂ E)
    (h : ∀ q u, H (blochLift q u) = blochLift q (B q u)) (f : State N E) :
    ZMod.dft (H f) = fun q => B q (ZMod.dft f q) := by
  apply ZMod.dft.symm.injective
  rw [LinearEquiv.symm_apply_apply, synthesis]
  conv_lhs => rw [← ZMod.dft.symm_apply_apply f, synthesis]
  simp only [map_smul, map_sum, h]

private theorem nonzero_mode {f : State N E} (hf : f ≠ 0) :
    ∃ q, ZMod.dft f q ≠ 0 := by
  by_contra! h
  apply hf
  apply ZMod.dft.injective
  rw [map_zero]
  exact funext h

/-- One occupied Fourier coefficient determines the entire character of a
simultaneous translation eigenstate, even at a degenerate energy. -/
theorem translation_eigencharacter (f : State N E) (hf : f ≠ 0) (c : ℂ)
    (hc : shift 1 f = c • f) :
    ∃ q : ZMod N, c = phase q 1 ∧ ∀ a, shift a f = phase q a • f := by
  obtain ⟨q, hq⟩ := nonzero_mode hf
  have h := congrFun (fourier_action (shift (1 : ZMod N))
    (fun j => phase j 1 • LinearMap.id) (fun j u => by rw [shift_lift]; simp) f) q
  rw [hc, map_smul] at h
  have he : c = phase q 1 := (smul_left_injective ℂ hq) h
  refine ⟨q, he, fun a => ?_⟩
  have iter (n : ℕ) : shift (n : ZMod N) f = phase q n • f := by
    induction n with
    | zero => simp [shift, phase]
    | succ n ih =>
      rw [Nat.cast_succ, ← (translation_group (n : ZMod N) 1 f).2.1, hc, map_smul, ih,
        (phase_character q n 1).2.1, smul_smul, he, mul_comm]
  simpa using iter a.val

/-- The finite-dimensional spectrum consists exactly of the fiber eigenvalues.
Each q is a residue class, so each allowed momentum occurs once. -/
theorem spectrum_eq_union [FiniteDimensional ℂ E] (H : End ℂ (State N E))
    (h : PeriodicOperator H) :
    spectrum ℂ H = ⋃ q, {e | (fiber H q).HasEigenvalue e} := by
  ext e
  rw [Set.mem_iUnion, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro he
    obtain ⟨f, hf, hn⟩ := he.exists_hasEigenvector
    obtain ⟨q, hq⟩ := nonzero_mode hn
    refine ⟨q, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hq⟩⟩
    apply Module.End.mem_eigenspace_iff.mpr
    have hh := congrFun (fourier_action H (fiber H) (hamiltonian_bloch_fiber H h) f) q
    rw [Module.End.mem_eigenspace_iff.mp hf, map_smul] at hh
    exact hh.symm
  · rintro ⟨q, he⟩
    obtain ⟨u, hu, hn⟩ := Module.End.HasEigenvalue.exists_hasEigenvector he
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := blochLift q u)
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      rw [hamiltonian_bloch_fiber H h, Module.End.mem_eigenspace_iff.mp hu, map_smul]
    · intro hz
      exact hn (by simpa [lift_zero_cell] using congrFun hz 0)

theorem reciprocal_equivalence (k l : ℝ) :
    Circle.exp k = Circle.exp l ↔ ∃ m : ℤ, k = l + m * (2 * Real.pi) :=
  Circle.exp_eq_exp

theorem first_brillouin_reduction (k : ℝ) :
    ∃ l ∈ Set.Ioc (-Real.pi) Real.pi, ∃ m : ℤ, k = l + m * (2 * Real.pi) :=
  ⟨_, ⟨neg_pi_lt_arg _, arg_le_pi _⟩, (reciprocal_equivalence _ _).1
    (Circle.exp_arg (Circle.exp k)).symm⟩

theorem tight_binding_dispersion (ε t : ℝ) (q : ZMod N) :
    chain ((ε : ℂ) • LinearMap.id) t (blochLift q (1 : ℂ)) =
      (disp ε t 1 (momentum q) : ℂ) • blochLift q 1 := by
  rw [hamiltonian_bloch_fiber _ (periodic_hamiltonian_commutes _ _)]
  rw [← map_smul]
  congr 1
  change (ε : ℂ) * blochLift q 1 0 - (t : ℂ) *
    (blochLift q 1 (0 + 1) + blochLift q 1 (0 - 1)) = _
  rw [lift_zero_cell]
  simp only [blochLift, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_one, zero_add, zero_sub]
  have hp := quantized_phase q 1
  have hm := quantized_phase q (-1)
  simp at hp hm
  rw [hp, hm, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp [disp]
  ring

theorem band_reciprocal_period (ε t k : ℝ) (m : ℤ) :
    disp ε t 1 (k + m * (2 * Real.pi)) = disp ε t 1 k := by
  simp [disp]

theorem time_reversal_energy (ε t k : ℝ) : disp ε t 1 (-k) = disp ε t 1 k :=
  disp_even ..

theorem model_exists : ∃ f : State 4 ℂ, f ≠ 0 ∧
    chain (0 : End ℂ ℂ) 1 f = (-2 : ℂ) • f ∧ disp 0 1 1 0 ≠ disp 0 1 1 Real.pi := by
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_, ?_⟩
  · funext x
    norm_num [chain]
  · norm_num [disp]

theorem modelAssumptions_bridge [FiniteDimensional ℂ E] (V : End ℂ E) (t : ℝ) :
    spectrum ℂ (chain (N := N) V t) =
      {e | ∃ k ∈ Set.Ioc (-Real.pi) Real.pi, ∃ q : ZMod N,
        Circle.exp (momentum q) = Circle.exp k ∧ (fiber (chain V t) q).HasEigenvalue e} := by
  rw [spectrum_eq_union _ (periodic_hamiltonian_commutes V t)]
  ext e
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, he⟩
    obtain ⟨k, hk, hm⟩ := first_brillouin_reduction (momentum q)
    exact ⟨k, hk, q, (reciprocal_equivalence _ _).2 hm, he⟩
  · rintro ⟨_, _, q, _, he⟩
    exact ⟨q, he⟩

end ChemPaperLib.MaterialsAndSolidState.BlochTheorem
