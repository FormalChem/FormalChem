module

public import Chemlib.QuantumChemistry.VariationalPrinciple
public import FormalChem.MaterialsAndSolidState.BandTheory
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Bloch reduction on a finite Bravais lattice

## Physical Scope

The primitive lattice directions have positive, possibly different periods.
Born–von Karman boundary conditions identify cells modulo these periods.
Cell amplitudes belong to a complex vector space and may include several
orbitals. The lattice Fourier transform decomposes all states into simultaneous
translation eigenspaces. Orthogonality uses the sum of the intracell inner
products. The spectral statements assume a finite-dimensional intracell space
and a linear operator commuting with all lattice translations.

Momentum components are phase increments along the primitive vectors.
Each reciprocal class has a unique representative in the half-open coordinate
cell (−π, π] in every direction. For an arbitrary reciprocal basis, a
least-norm representative lies in the closed Wigner–Seitz cell. These cells
can differ for oblique lattices. Both reductions preserve the spectrum.

The one-dimensional specialization includes a repeated intracell operator
and real nearest-neighbor hopping. Its scalar dispersion uses one orbital.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.MaterialsAndSolidState.BlochTheorem

open scoped BigOperators
open Module Complex
open FormalChem.MaterialsAndSolidState.BandTheory

variable {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Cell amplitudes on a cyclic chain. -/
abbrev State (N : ℕ) (E : Type*) := ZMod N → E

/-- Linear translation by a lattice displacement. -/
def shift (a : ZMod N) : End ℂ (State N E) where
  toFun f x := f (x + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bloch phase for momentum and position on the chain. -/
def phase (q x : ZMod N) : ℂ := ZMod.stdAddChar (x * q)

/-- Allowed momenta in units of inverse cell spacing. -/
def momentum (q : ZMod N) : ℝ := 2 * Real.pi * q.val / N

/-- Extend one cell amplitude by its Bloch phases. -/
def blochLift (q : ZMod N) : E →ₗ[ℂ] State N E where
  toFun u x := phase q x • u
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

/-- Commutation with every chain translation. -/
def PeriodicOperator (H : End ℂ (State N E)) : Prop :=
  ∀ a f, shift a (H f) = H (shift a f)

/-- Cell operator at a fixed chain momentum. -/
def fiber (H : End ℂ (State N E)) (q : ZMod N) : End ℂ E :=
  (LinearMap.proj 0) ∘ₗ H ∘ₗ blochLift q

/-! ## Lattice translations and their characters -/

namespace Bravais

variable {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]

/-- Both cell coordinates and momentum labels are residues in each direction. -/
abbrev Torus (n : Fin d → ℕ) := ∀ i, ZMod (n i)

/-- Cell amplitudes on the discrete torus. -/
abbrev State (n : Fin d → ℕ) (E : Type*) := Torus n → E

/-- Translation by a lattice vector, acting by pullback. -/
def shift (a : Torus n) : End ℂ (State n E) where
  toFun f x := f (x + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ i, NeZero (n i)] in
/-- Translations compose by addition and commute. -/
theorem translation_group (a b : Torus n) (f : State n E) :
    shift 0 f = f ∧ shift a (shift b f) = shift (a + b) f ∧
      shift a (shift b f) = shift b (shift a f) := by
  simp [shift, add_assoc, add_comm a b]

/-- Inverse translation undoes a shift and the inner product is invariant. -/
theorem translation_unitary {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : Torus n) (f g : State n F) :
    shift (-a) (shift a f) = f ∧
    ∑ x, inner ℂ (shift a f x) (shift a g x) = ∑ x, inner ℂ (f x) (g x) := by
  constructor
  · funext x
    simp [shift]
  · exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

/-- Product of the cyclic characters in primitive lattice coordinates. -/
def phase (q : Torus n) : AddChar (Torus n) ℂ where
  toFun x := ∏ i, ZMod.stdAddChar (x i * q i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Pi.add_apply, add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- Bloch phases form a unitary character. -/
theorem phase_character (q a b : Torus n) :
    phase q 0 = 1 ∧ phase q (a + b) = phase q a * phase q b ∧ ‖phase q a‖ = 1 := by
  refine ⟨(phase q).map_zero_eq_one, (phase q).map_add_eq_mul a b, ?_⟩
  simp [phase, norm_prod, ZMod.stdAddChar_apply]

private theorem phase_swap (q x : Torus n) : phase q x = phase x q := by
  simp only [phase, AddChar.coe_mk, mul_comm]

/-- The phase on a primitive translation determines the corresponding label. -/
theorem phase_single (q : Torus n) (i : Fin d) :
    phase q (Pi.single i 1) = ZMod.stdAddChar (q i) := by
  simp only [phase, AddChar.coe_mk]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem phase_ext {q r : Torus n}
    (h : ∀ i, phase q (Pi.single i 1) = phase r (Pi.single i 1)) : q = r := by
  funext i
  apply ZMod.injective_stdAddChar
  simpa only [phase_single] using h i

/-- The phase character determines the momentum. -/
theorem phase_injective : Function.Injective (phase (n := n)) := by
  intro q r h
  exact phase_ext fun i => by rw [h]

/-- The allowed phase increments are 2π times the coordinate residues divided
by their respective periods. -/
def momentum (q : Torus n) (i : Fin d) : ℝ := BlochTheorem.momentum (q i)

/-- Exponential formula for the quantized torus phase. -/
theorem quantized_phase (q : Torus n) (j : Fin d → ℤ) :
    phase q (fun i => (j i : ZMod (n i))) =
      Complex.exp (((∑ i, momentum q i * j i : ℝ) : ℂ) * I) := by
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp only [phase, AddChar.coe_mk]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (j i : ZMod (n i)) * q i = ((j i * ((q i).val : ℤ) : ℤ) : ZMod (n i)) := by
    simp
  rw [h, ZMod.stdAddChar_coe]
  unfold momentum BlochTheorem.momentum
  push_cast
  ring_nf

/-! ## Simultaneous translation eigenspaces -/

/-- Extend a cell amplitude to the torus at fixed momentum. -/
def blochLift (q : Torus n) : E →ₗ[ℂ] State n E where
  toFun u x := phase q x • u
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

private theorem lift_zero_cell (q : Torus n) (u : E) : blochLift q u 0 = u := by
  simp [blochLift]

/-- Translation multiplies the lift by its character. -/
theorem shift_lift (q a : Torus n) (u : E) :
    shift a (blochLift q u) = phase q a • blochLift q u := by
  funext x
  change phase q (x + a) • u = phase q a • phase q x • u
  rw [AddChar.map_add_eq_mul, mul_comm, mul_smul]

/-- Joint eigenspace for the full translation group, including repeated or
degenerate intracell states. -/
def blochSpace (q : Torus n) : Submodule ℂ (State n E) :=
  ⨅ a, Module.End.eigenspace (shift a) (phase q a)

/-- Membership in a Bloch space means the prescribed translation law. -/
theorem mem_blochSpace (q : Torus n) (f : State n E) :
    f ∈ blochSpace q ↔ ∀ a, shift a f = phase q a • f := by
  simp only [blochSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- The lift parametrizes the entire Bloch space. -/
theorem blochSpace_eq_range (q : Torus n) :
    blochSpace (E := E) q = LinearMap.range (blochLift q) := by
  ext f
  rw [mem_blochSpace]
  constructor
  · intro h
    refine ⟨f 0, ?_⟩
    funext x
    simpa [shift, blochLift] using (congrFun (h x) 0).symm
  · rintro ⟨u, rfl⟩ a
    exact shift_lift q a u

/-- In primitive coordinates the periodic envelope is invariant under every
unit cell translation. -/
theorem bloch_decomposition (q : Torus n) (f : State n E)
    (h : ∀ a, shift a f = phase q a • f) :
    ∃ u : (Fin d → ℤ) → E, (∀ i, Function.Periodic u (Pi.single i 1)) ∧
      ∀ j : Fin d → ℤ, f (fun i => (j i : ZMod (n i))) =
        Complex.exp (((∑ i, momentum q i * j i : ℝ) : ℂ) * I) • u j := by
  refine ⟨fun _ => f 0, fun _ _ => rfl, fun j => ?_⟩
  rw [← quantized_phase]
  simpa [shift] using congrFun (h (fun i => (j i : ZMod (n i)))) 0

/-- The character sum is diagonal in the multi-index labels. -/
private theorem phase_sum (q r : Torus n) :
    ∑ x, phase q x * phase r (-x) =
      if q = r then (Fintype.card (Torus n) : ℂ) else 0 := by
  simpa only [AddChar.sub_apply, sub_eq_zero, phase_injective.eq_iff] using
    (phase q - phase r).sum_eq_ite

private theorem phase_conj (q x : Torus n) :
    (starRingEnd ℂ) (phase q x) = phase q (-x) := by
  apply mul_left_cancel₀ ((phase q).val_isUnit x).ne_zero
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (phase_character q x x).2.2,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  simp

/-- Distinct momentum spaces are orthogonal for the cell-summed inner product. -/
theorem blochSpace_orthogonal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {q r : Torus n} (hqr : q ≠ r) {f g : State n F}
    (hf : f ∈ blochSpace q) (hg : g ∈ blochSpace r) :
    ∑ x, inner ℂ (f x) (g x) = 0 := by
  rw [blochSpace_eq_range] at hf hg
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hg
  simp only [blochLift, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right, inner_smul_left,
    phase_conj, ← mul_assoc, ← Finset.sum_mul, phase_sum, ite_eq_right hqr.symm, zero_mul]

/-! ## Fourier inversion and the internal direct sum -/

private theorem card_ne_zero (n : Fin d → ℕ) [∀ i, NeZero (n i)] :
    (Fintype.card (Torus n) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private def coefficient (q : Torus n) : State n E →ₗ[ℂ] E where
  toFun f := (Fintype.card (Torus n) : ℂ)⁻¹ • ∑ x, phase q (-x) • f x
  map_add' f g := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, smul_comm c]

private theorem coefficient_lift (q r : Torus n) (u : E) :
    coefficient q (blochLift r u) = if r = q then u else 0 := by
  change (Fintype.card (Torus n) : ℂ)⁻¹ • ∑ x, phase q (-x) • phase r x • u = _
  simp only [smul_smul, mul_comm (phase q (-_)), ← Finset.sum_smul, phase_sum]
  split
  · rw [inv_mul_cancel₀ (card_ne_zero n), one_smul]
  · rw [mul_zero, zero_smul]

private theorem reconstruct (f : State n E) :
    ∑ q, blochLift q (coefficient q f) = f := by
  funext x
  rw [Finset.sum_apply]
  let c := (Fintype.card (Torus n) : ℂ)⁻¹
  change ∑ q, phase q x • (c • ∑ y, phase q (-y) • f y) = f x
  simp only [smul_comm (phase _ _) c, ← Finset.smul_sum]
  have swap (q y : Torus n) : phase q (-y) = phase y (-q) := by
    rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, phase_swap]
  calc
    _ = c • ∑ y, (∑ q, phase x q * phase y (-q)) • f y := by
      congr 1
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [phase_swap _ x, swap _ _]
    _ = f x := by
      simp only [phase_sum, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact inv_smul_smul₀ (card_ne_zero n) (f x)

/-- The Fourier coefficients are cell averages, so the inverse transform is a
sum of unscaled Bloch waves. The intracell vector space may be infinite-dimensional. -/
@[no_expose] def fourier : State n E ≃ₗ[ℂ] State n E where
  toFun f q := coefficient q f
  invFun g := ∑ q, blochLift q (g q)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _
  left_inv := reconstruct
  right_inv g := by
    funext q
    simp only [map_sum, coefficient_lift, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Fourier coefficient as a normalized character sum. -/
theorem fourier_apply (f : State n E) (q : Torus n) :
    fourier f q = (Fintype.card (Torus n) : ℂ)⁻¹ • ∑ x, phase q (-x) • f x := by
  unfold fourier
  rfl

/-- Reconstruct a state from the lifts of its Fourier coefficients. -/
theorem synthesis (g : State n E) :
    fourier.symm g = ∑ q, blochLift q (g q) := by
  unfold fourier
  rfl

/-- The joint translation eigenspaces form an internal direct sum. -/
theorem blochSpace_directSum : DirectSum.IsInternal (blochSpace (n := n) (E := E)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hs q hq
    have hc := congrArg (coefficient q) hs
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem q hq] at hc
    · have h := hv q hq
      rw [blochSpace_eq_range] at h
      obtain ⟨u, hu⟩ := h
      rw [← hu, coefficient_lift, ite_eq_left rfl] at hc
      rw [← hu, hc, map_zero]
    · intro r hr hrq
      have h := hv r hr
      rw [blochSpace_eq_range] at h
      obtain ⟨u, hu⟩ := h
      rw [← hu, coefficient_lift, ite_eq_right hrq]
  · rw [Submodule.eq_top_iff']
    intro f
    rw [← reconstruct f]
    refine Submodule.sum_mem _ fun q _ => Submodule.mem_iSup_of_mem q ?_
    rw [blochSpace_eq_range]
    exact ⟨_, rfl⟩

/-! ## Periodic operators and the spectrum -/

/-- Commutation with every torus translation. -/
def PeriodicOperator (H : End ℂ (State n E)) : Prop :=
  ∀ a f, shift a (H f) = H (shift a f)

/-- The operator on the intracell amplitude is obtained by evaluating the
image of the Bloch wave at the origin. -/
def fiber (H : End ℂ (State n E)) (q : Torus n) : End ℂ E :=
  (LinearMap.proj 0) ∘ₗ H ∘ₗ blochLift q

/-- A periodic operator acts on lifted states through its fiber. -/
theorem hamiltonian_bloch_fiber (H : End ℂ (State n E)) (h : PeriodicOperator H)
    (q : Torus n) (u : E) : H (blochLift q u) = blochLift q (fiber H q u) := by
  have hm : H (blochLift q u) ∈ blochSpace q := by
    rw [mem_blochSpace]
    intro a
    rw [h, shift_lift, map_smul]
  rw [blochSpace_eq_range] at hm
  obtain ⟨v, hv⟩ := hm
  change H (blochLift q u) = blochLift q (H (blochLift q u) 0)
  rw [← hv, lift_zero_cell]

/-- In Fourier coordinates a periodic operator acts independently on each
momentum component of an arbitrary state. -/
theorem fourier_action (H : End ℂ (State n E)) (h : PeriodicOperator H) (f : State n E) :
    fourier (H f) = fun q => fiber H q (fourier f q) := by
  apply fourier.symm.injective
  rw [LinearEquiv.symm_apply_apply, synthesis]
  conv_lhs => rw [← fourier.symm_apply_apply f, synthesis]
  simp only [map_sum, hamiltonian_bloch_fiber H h]

private theorem nonzero_mode {f : State n E} (hf : f ≠ 0) :
    ∃ q, fourier f q ≠ 0 := by
  by_contra! h
  apply hf
  apply fourier.injective
  rw [map_zero]
  exact funext h

private theorem fourier_shift (a : Torus n) (f : State n E) (q : Torus n) :
    fourier (shift a f) q = phase q a • fourier f q := by
  have h : PeriodicOperator (shift (E := E) a) := fun b g => (translation_group b a g).2.2
  rw [fourier_action _ h]
  change shift a (blochLift q (fourier f q)) 0 = _
  rw [shift_lift, Pi.smul_apply, lift_zero_cell]

/-- Eigenvalues for the primitive translations determine a unique multi-index
and hence the eigenvalue of every lattice translation. -/
theorem translation_eigencharacter (f : State n E) (hf : f ≠ 0) (c : Fin d → ℂ)
    (hc : ∀ i, shift (Pi.single i 1) f = c i • f) :
    ∃! q : Torus n, (∀ i, c i = phase q (Pi.single i 1)) ∧
      ∀ a, shift a f = phase q a • f := by
  have eigen (r : Torus n) (hr : fourier f r ≠ 0) (i : Fin d) :
      c i = phase r (Pi.single i 1) := by
    have h := fourier_shift (Pi.single i 1) f r
    rw [hc, map_smul, Pi.smul_apply] at h
    exact (smul_left_injective ℂ hr) h
  obtain ⟨q, hq⟩ := nonzero_mode hf
  refine ⟨q, ⟨eigen q hq, fun a => ?_⟩, fun r hr => ?_⟩
  · apply fourier.injective
    funext r
    rw [fourier_shift, map_smul, Pi.smul_apply]
    by_cases hr : fourier f r = 0
    · rw [hr, smul_zero, smul_zero]
    · rw [phase_ext (fun i => (eigen r hr i).symm.trans (eigen q hq i))]
  · exact phase_ext fun i => (hr.1 i).symm.trans (eigen q hq i)

/-- For finite-dimensional cells the spectrum is the union of all fiber
eigenvalues, without any assumption of simple eigenvalues. -/
theorem spectrum_eq_union [FiniteDimensional ℂ E] (H : End ℂ (State n E))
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
    have hh := congrFun (fourier_action H h f) q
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

/-! ## Reduction modulo the reciprocal lattice -/

/-- Equal phases characterize momenta differing by reciprocal periods. -/
theorem reciprocal_equivalence (k l : Fin d → ℝ) :
    (∀ i, Circle.exp (k i) = Circle.exp (l i)) ↔
      ∃ m : Fin d → ℤ, ∀ i, k i = l i + m i * (2 * Real.pi) := by
  simp only [Circle.exp_eq_exp]
  exact Classical.skolem

/-- Each reciprocal class has a unique representative in the half-open
fundamental cell of the chosen reciprocal basis. -/
theorem first_brillouin_reduction (k : Fin d → ℝ) :
    ∃! l : Fin d → ℝ, (∀ i, l i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      ∃ m : Fin d → ℤ, ∀ i, k i = l i + m i * (2 * Real.pi) := by
  let l : Fin d → ℝ := fun i => arg (Circle.exp (k i))
  have hl (i : Fin d) : l i ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  have he (i : Fin d) : Circle.exp (k i) = Circle.exp (l i) :=
    (Circle.exp_arg (Circle.exp (k i))).symm
  refine ⟨l, ⟨hl, (reciprocal_equivalence k l).mp he⟩, ?_⟩
  rintro r ⟨hr, hm⟩
  funext i
  exact Circle.exp_injOn_Ioc (by linarith) (hr i) (hl i)
    (((reciprocal_equivalence k r).mpr hm i).symm.trans (he i))

/-- The closed first Brillouin zone in phase coordinates. The linear map B
converts phase increments to physical wave vectors. Integer multiples of 2π
in the coordinates therefore map to reciprocal lattice vectors. -/
def firstBrillouinZone (B : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Set (Fin d → ℝ) :=
  {l | ∀ m : Fin d → ℤ, ‖B l‖ ≤ ‖B (fun i => l i + m i * (2 * Real.pi))‖}

/-- A shortest wave vector in a reciprocal class belongs to the Wigner–Seitz
cell about the origin. Boundary points may give several minimizers. -/
theorem wigner_seitz_reduction (B : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℝ) :
    ∃ l ∈ firstBrillouinZone B, ∃ m : Fin d → ℤ, ∀ i, k i = l i + m i * (2 * Real.pi) := by
  let s := {p : EuclideanSpace ℝ (Fin d) | ∀ i, Circle.exp (k i) = Circle.exp (B.symm p i)}
  have hs : IsClosed s := by
    unfold s
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq continuous_const
      (Circle.exp.continuous.comp ((continuous_apply i).comp B.symm.continuous))
  have hne : s.Nonempty := ⟨B k, by simp [s]⟩
  obtain ⟨p, hp, hmin⟩ := hs.exists_infDist_eq_dist hne 0
  refine ⟨B.symm p, ?_, (reciprocal_equivalence _ _).mp hp⟩
  intro m
  let r := fun i => B.symm p i + m i * (2 * Real.pi)
  have hr : B r ∈ s := by
    intro i
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (hp i).trans (Circle.exp_eq_exp.mpr ⟨m i, rfl⟩).symm
  have h := Metric.infDist_le_dist_of_mem (x := 0) hr
  rw [hmin, dist_zero_left, dist_zero_left] at h
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact h

private theorem spectrum_representatives [FiniteDimensional ℂ E] (H : End ℂ (State n E))
    (h : PeriodicOperator H) (zone : Set (Fin d → ℝ))
    (hzone : ∀ k : Fin d → ℝ, ∃ l ∈ zone, ∀ i, Circle.exp (k i) = Circle.exp (l i)) :
    spectrum ℂ H = {e | ∃ k ∈ zone, ∃ q : Torus n,
      (∀ i, Circle.exp (momentum q i) = Circle.exp (k i)) ∧ (fiber H q).HasEigenvalue e} := by
  rw [spectrum_eq_union H h]
  ext e
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, he⟩
    obtain ⟨k, hk, hm⟩ := hzone (momentum q)
    exact ⟨k, hk, q, hm, he⟩
  · rintro ⟨_, _, q, _, he⟩
    exact ⟨q, he⟩

/-- Spectral reduction to the unique half-open coordinate representatives. -/
theorem spectrum_reciprocal_cell [FiniteDimensional ℂ E] (H : End ℂ (State n E))
    (h : PeriodicOperator H) :
    spectrum ℂ H = {e | ∃ k : Fin d → ℝ, (∀ i, k i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      ∃ q : Torus n, (∀ i, Circle.exp (momentum q i) = Circle.exp (k i)) ∧
        (fiber H q).HasEigenvalue e} := by
  refine spectrum_representatives H h {k | ∀ i, k i ∈ Set.Ioc (-Real.pi) Real.pi} fun k => ?_
  obtain ⟨l, ⟨hl, hm⟩, _⟩ := first_brillouin_reduction k
  exact ⟨l, hl, (reciprocal_equivalence _ _).mpr hm⟩

/-- Spectral reduction to the geometric first Brillouin zone, including for
nonorthogonal primitive vectors. -/
theorem spectrum_first_brillouin [FiniteDimensional ℂ E] (H : End ℂ (State n E))
    (h : PeriodicOperator H) (B : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    spectrum ℂ H = {e | ∃ k ∈ firstBrillouinZone B, ∃ q : Torus n,
      (∀ i, Circle.exp (momentum q i) = Circle.exp (k i)) ∧ (fiber H q).HasEigenvalue e} := by
  refine spectrum_representatives H h _ fun k => ?_
  obtain ⟨l, hl, hm⟩ := wigner_seitz_reduction B k
  exact ⟨l, hl, (reciprocal_equivalence _ _).mpr hm⟩

/-! ## Specialization to one primitive direction -/

/-- Evaluating the sole coordinate identifies the one-dimensional torus with
the cyclic chain, and transports the full state space linearly. -/
def lineState : BlochTheorem.State N E ≃ₗ[ℂ] State (fun _ : Fin 1 => N) E :=
  LinearEquiv.funCongrLeft ℂ E (Equiv.funUnique (Fin 1) (ZMod N))

omit [NeZero N] in
/-- One-dimensional translation agrees with chain translation. -/
theorem shift_one (a : Torus (fun _ : Fin 1 => N)) (f : BlochTheorem.State N E) :
    shift a (lineState f) = lineState (BlochTheorem.shift (a 0) f) := rfl

/-- The one-dimensional character agrees with the chain phase. -/
theorem phase_one (q x : Torus (fun _ : Fin 1 => N)) :
    phase q x = BlochTheorem.phase (q 0) (x 0) := by
  simp only [phase, AddChar.coe_mk, Fintype.prod_unique]
  rfl

/-- The torus lift specializes to the chain lift. -/
theorem blochLift_one (q : Torus (fun _ : Fin 1 => N)) (u : E) :
    blochLift q u = lineState (BlochTheorem.blochLift (q 0) u) := by
  funext x
  change phase q x • u = BlochTheorem.phase (q 0) (x 0) • u
  rw [phase_one]

omit [NeZero N] in
/-- Chain periodicity transfers to the one-dimensional torus. -/
theorem periodic_one (H : End ℂ (BlochTheorem.State N E)) (h : BlochTheorem.PeriodicOperator H) :
    PeriodicOperator (lineState.conjAlgEquiv ℂ H) := by
  intro a f
  obtain ⟨g, rfl⟩ := lineState.surjective f
  simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, shift_one, h (a 0) g]

/-- The one-dimensional fiber agrees with the chain fiber. -/
theorem fiber_one (H : End ℂ (BlochTheorem.State N E)) (q : Torus (fun _ : Fin 1 => N)) :
    fiber (lineState.conjAlgEquiv ℂ H) q = BlochTheorem.fiber H (q 0) := by
  ext1 u
  change H (lineState.symm (blochLift q u)) 0 = H (BlochTheorem.blochLift (q 0) u) 0
  rw [blochLift_one, LinearEquiv.symm_apply_apply]

end Bravais

omit [NeZero N] in
/-- Chain shifts compose by addition and commute. -/
theorem translation_group (a b : ZMod N) (f : State N E) :
    shift 0 f = f ∧ shift a (shift b f) = shift (a + b) f ∧
      shift a (shift b f) = shift b (shift a f) := by
  have ht := Bravais.translation_group (fun _ : Fin 1 => a) (fun _ => b) (Bravais.lineState f)
  exact ⟨Bravais.lineState.injective ht.1, Bravais.lineState.injective ht.2.1,
    Bravais.lineState.injective ht.2.2⟩

/-- Inverse and preservation of the cell-summed Hermitian form. -/
theorem translation_unitary {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : ZMod N) (f g : State N F) :
    shift (-a) (shift a f) = f ∧
    ∑ x, inner ℂ (shift a f x) (shift a g x) = ∑ x, inner ℂ (f x) (g x) := by
  have ht := Bravais.translation_unitary (fun _ : Fin 1 => a)
    (Bravais.lineState f) (Bravais.lineState g)
  have hsum (u v : State N F) :
      ∑ x, inner ℂ (Bravais.lineState u x) (Bravais.lineState v x) =
        ∑ x, inner ℂ (u x) (v x) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod N)) _ _ (fun _ => rfl)
  exact ⟨Bravais.lineState.injective ht.1,
    (hsum (shift a f) (shift a g)).symm.trans (ht.2.trans (hsum f g))⟩

/-- Chain phases form a unitary character. -/
theorem phase_character (q a b : ZMod N) :
    phase q 0 = 1 ∧ phase q (a + b) = phase q a * phase q b ∧ ‖phase q a‖ = 1 := by
  simpa only [Bravais.phase_one, Pi.zero_apply, Pi.add_apply] using
    Bravais.phase_character (n := fun _ : Fin 1 => N) (fun _ => q) (fun _ => a) (fun _ => b)

/-- Exponential form of the discrete chain character. -/
theorem quantized_phase (q : ZMod N) (j : ℤ) :
    phase q (j : ZMod N) = Complex.exp (((momentum q * j : ℝ) : ℂ) * I) := by
  simpa only [Bravais.phase_one, Fintype.sum_unique, Bravais.momentum] using
    Bravais.quantized_phase (n := fun _ : Fin 1 => N) (fun _ => q) (fun _ => j)

private theorem lift_zero_cell (q : ZMod N) (u : E) : blochLift q u 0 = u := by
  simp [blochLift, phase]

/-- At every lattice position the simultaneous eigenfunction is an exponential
times a period-one envelope, with values in the full intracell space. -/
theorem bloch_decomposition (q : ZMod N) (f : State N E)
    (h : ∀ a, shift a f = phase q a • f) :
    ∃ u : ℤ → E, Function.Periodic u 1 ∧ ∀ j : ℤ,
      f (j : ZMod N) = Complex.exp (((momentum q * j : ℝ) : ℂ) * I) • u j := by
  have hh (a : Bravais.Torus (fun _ : Fin 1 => N)) :
      Bravais.shift a (Bravais.lineState f) =
        Bravais.phase (fun _ => q) a • Bravais.lineState f := by
    rw [Bravais.shift_one, h, map_smul, Bravais.phase_one]
  obtain ⟨u, hu, he⟩ := Bravais.bloch_decomposition _ _ hh
  refine ⟨fun j => u (fun _ => j), ?_, fun j => ?_⟩
  · intro j
    have hp := hu 0 (fun _ => j)
    have hone : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = fun _ => 1 := by
      funext i
      rw [Subsingleton.elim i 0, Pi.single_eq_same]
    rw [hone] at hp
    exact hp
  · simpa only [Fintype.sum_unique, Bravais.momentum] using! he (fun _ => j)

/-- A cell-independent local operator V can include a different potential
on every orbital. Hopping couples like orbitals in adjacent cells. -/
def chain (V : End ℂ E) (t : ℝ) : End ℂ (State N E) where
  toFun f x := V (f x) - (t : ℂ) • (f (x + 1) + f (x - 1))
  map_add' f g := by ext1 x; simp [Pi.add_apply, smul_add]; abel
  map_smul' c f := by ext1 x; simp [Pi.smul_apply, smul_sub, ← smul_add, smul_comm (t : ℂ) c]

omit [NeZero N] in
/-- The chain Hamiltonian commutes with translations. -/
theorem periodic_hamiltonian_commutes (V : End ℂ E) (t : ℝ) :
    PeriodicOperator (chain (N := N) V t) := by
  intro a f
  funext x
  simp [chain, shift, sub_eq_add_neg, add_right_comm x a]

/-- The fiber intertwines the chain operator with the lift. -/
theorem hamiltonian_bloch_fiber (H : End ℂ (State N E)) (h : PeriodicOperator H)
    (q : ZMod N) (u : E) : H (blochLift q u) = blochLift q (fiber H q u) := by
  have hh := Bravais.hamiltonian_bloch_fiber _ (Bravais.periodic_one H h) (fun _ => q) u
  rw [Bravais.fiber_one] at hh
  apply Bravais.lineState.injective
  simpa only [Bravais.blochLift_one, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using hh

/-- One occupied Fourier coefficient determines the entire character of a
simultaneous translation eigenstate, even at a degenerate energy. -/
theorem translation_eigencharacter (f : State N E) (hf : f ≠ 0) (c : ℂ)
    (hc : shift 1 f = c • f) :
    ∃ q : ZMod N, c = phase q 1 ∧ ∀ a, shift a f = phase q a • f := by
  have hn : Bravais.lineState f ≠ 0 := by simpa using hf
  have he (i : Fin 1) :
      Bravais.shift (Pi.single i 1) (Bravais.lineState f) = c • Bravais.lineState f := by
    rw [Subsingleton.elim i 0, Bravais.shift_one, Pi.single_eq_same, hc, map_smul]
  obtain ⟨q, ⟨h1, ha⟩, _⟩ := Bravais.translation_eigencharacter _ hn (fun _ => c) he
  refine ⟨q 0, ?_, fun a => ?_⟩
  · simpa only [Bravais.phase_one, Pi.single_eq_same] using h1 0
  · have hh := ha (fun _ => a)
    rw [Bravais.shift_one, Bravais.phase_one, ← map_smul] at hh
    exact Bravais.lineState.injective hh

/-- The finite-dimensional spectrum consists exactly of the fiber eigenvalues.
Each q is a residue class, so each allowed momentum occurs once. -/
theorem spectrum_eq_union [FiniteDimensional ℂ E] (H : End ℂ (State N E))
    (h : PeriodicOperator H) :
    spectrum ℂ H = ⋃ q, {e | (fiber H q).HasEigenvalue e} := by
  rw [← AlgEquiv.spectrum_eq (Bravais.lineState.conjAlgEquiv ℂ) H,
    Bravais.spectrum_eq_union _ (Bravais.periodic_one H h)]
  refine Set.iUnion_congr_of_surjective (fun q => q 0) (fun q => ⟨fun _ => q, rfl⟩) ?_
  intro q
  rw [Bravais.fiber_one]

/-- Chain momenta agree in phase exactly modulo a reciprocal period. -/
theorem reciprocal_equivalence (k l : ℝ) :
    Circle.exp k = Circle.exp l ↔ ∃ m : ℤ, k = l + m * (2 * Real.pi) := by
  have he := Bravais.reciprocal_equivalence (fun _ : Fin 1 => k) (fun _ => l)
  constructor
  · intro h
    obtain ⟨m, hm⟩ := he.mp fun _ => h
    exact ⟨m 0, hm 0⟩
  · rintro ⟨m, hm⟩
    exact he.mpr ⟨fun _ => m, fun _ => hm⟩ 0

/-- Every momentum has a representative in the first Brillouin zone. -/
theorem first_brillouin_reduction (k : ℝ) :
    ∃ l ∈ Set.Ioc (-Real.pi) Real.pi, ∃ m : ℤ, k = l + m * (2 * Real.pi) := by
  obtain ⟨l, ⟨hl, m, hm⟩, _⟩ := Bravais.first_brillouin_reduction (fun _ : Fin 1 => k)
  exact ⟨l 0, hl 0, m 0, hm 0⟩

/-- Bloch eigenvalue of the scalar tight-binding chain. -/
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
  simp only [Int.cast_one, mul_one, Int.reduceNeg, Int.cast_neg, mul_neg,
    ofReal_neg, neg_mul] at hp hm
  rw [hp, hm, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp [disp]
  ring

/-- Integer reciprocal shifts preserve the band energy. -/
theorem band_reciprocal_period (ε t k : ℝ) (m : ℤ) :
    disp ε t 1 (k + m * (2 * Real.pi)) = disp ε t 1 k := by
  simp [disp]

/-- Opposite momenta have equal energies. -/
theorem time_reversal_energy (ε t k : ℝ) : disp ε t 1 (-k) = disp ε t 1 k :=
  disp_even ..

/-- A four-cell chain has a nonzero eigenstate and a dispersive band. -/
theorem model_exists : ∃ f : State 4 ℂ, f ≠ 0 ∧
    chain (0 : End ℂ ℂ) 1 f = (-2 : ℂ) • f ∧ disp 0 1 1 0 ≠ disp 0 1 1 Real.pi := by
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_, ?_⟩
  · funext x
    norm_num [chain]
  · norm_num [disp]

/-- The chain spectrum is the union of fibers in the first Brillouin zone. -/
theorem blochTheoremModel_bridge [FiniteDimensional ℂ E] (V : End ℂ E) (t : ℝ) :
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

end FormalChem.MaterialsAndSolidState.BlochTheorem
