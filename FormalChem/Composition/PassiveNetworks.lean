import FormalChem.Composition.GraphicalLinearAlgebra
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Passive linear networks, Dirichlet forms and black-boxing

## ModelAssumptions

Finite real port banks carry potentials and currents. A weighted incidence row
is the oriented potential drop times the square root of the conductance.
Zero conductances, parallel edges and floating internal components are allowed.
The quadratic power is the sum of conductance times squared drop, and the
variational Dirichlet energy is half this power. Internal potentials can be
nonunique while boundary currents are unique. Purely resistive graphs satisfy
the minimum-power principle and the real 1-Lipschitz Dirichlet contraction law.

At a common angular frequency, `RLGraph.behavior` retains full complex RMS
voltages and inward currents, including reactive currents in ideal inductors.
Complex bilinear reciprocity makes the terminal relation Lagrangian even when
the internal block is singular. The real part of the conjugated terminal work
is the positive semidefinite active power. It adds when shared port voltages
match and inward currents cancel. For the star with impedances i, i and 1,
taking absolute values of the boundary voltages increases active power.
When all reactances vanish, the real and imaginary KCL equations decouple.
Strictly positive edge resistances give a unique extension when each component
meets the boundary.

The real-resistive symmetric monoidal functor `CircuitCat.blackBoxFunctor`
uses inward currents at the input and outward currents at the output.
Morphisms identify circuits with the same feasible terminal states and power.
Serial connection and disjoint tensor descend to this quotient. Each circuit
in its image is passive. The real example `Examples.rlBranch` uses the active
conductance of a single isolated branch at a prescribed voltage drop.

Reference: J. C. Baez and B. Fong, *A compositional framework for passive
linear networks*, Theory and Applications of Categories 33 (2018), 1158–1222.
-/

namespace FormalChem.Composition.PassiveNetworks

noncomputable section

open Matrix Chemlib.Composition
open scoped Matrix
open SignalFlowGraphs (Signal)

abbrev Vec (n : ℕ) := Signal ℝ n
abbrev Rel (m n : ℕ) := GraphicalLinearAlgebra.LinRel ℝ m n

variable {b k e : ℕ}

/-- Column blocks of a weighted incidence operator, or of a general real
Gram factor for positive semidefinite dissipation. -/
structure Network (b k e : ℕ) where
  boundary : Matrix (Fin e) (Fin b) ℝ
  interior : Matrix (Fin e) (Fin k) ℝ

namespace Network

variable (N : Network b k e)

def drop (v : Vec b) (u : Vec k) : Vec e := N.boundary *ᵥ v + N.interior *ᵥ u

def power (v : Vec b) (u : Vec k) : ℝ := N.drop v u ⬝ᵥ N.drop v u

def energy (v : Vec b) (u : Vec k) : ℝ := N.power v u / 2

def boundaryCurrent (v : Vec b) (u : Vec k) : Vec b := N.boundaryᵀ *ᵥ N.drop v u

def internalCurrent (v : Vec b) (u : Vec k) : Vec k := N.interiorᵀ *ᵥ N.drop v u

theorem power_nonneg (v : Vec b) (u : Vec k) : 0 ≤ N.power v u := by
  unfold power
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Discrete Green identity with independent trial and test potentials. -/
theorem green (v w : Vec b) (u t : Vec k) :
    v ⬝ᵥ N.boundaryCurrent w t + u ⬝ᵥ N.internalCurrent w t =
      N.drop w t ⬝ᵥ N.drop v u := by
  simp only [boundaryCurrent, internalCurrent, dotProduct_transpose_mulVec, drop, dotProduct_add]

private theorem normal_range :
    LinearMap.range (N.interiorᵀ * N.interior).mulVecLin =
      LinearMap.range N.interiorᵀ.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · change (N.interiorᵀ * N.interior).rank = N.interiorᵀ.rank
    rw [rank_transpose_mul_self, rank_transpose]

private theorem exists_extension_map :
    ∃ f : Vec b →ₗ[ℝ] Vec k, ∀ v, N.internalCurrent v (f v) = 0 := by
  let gram := (N.interiorᵀ * N.interior).mulVecLin
  let rhs := -(N.interiorᵀ.mulVecLin.comp N.boundary.mulVecLin)
  have hr (v : Vec b) : rhs v ∈ LinearMap.range gram := by
    rw [show LinearMap.range gram = _ from N.normal_range]
    exact ⟨-(N.boundary *ᵥ v), by simp [rhs]⟩
  obtain ⟨s, hs⟩ := gram.rangeRestrict.exists_rightInverse_of_surjective gram.range_rangeRestrict
  refine ⟨s.comp (rhs.codRestrict _ hr), fun v => ?_⟩
  have h := congrArg Subtype.val (LinearMap.congr_fun hs (⟨rhs v, hr v⟩ : gram.range))
  change (N.interiorᵀ * N.interior) *ᵥ s ⟨rhs v, hr v⟩ = -(N.interiorᵀ *ᵥ (N.boundary *ᵥ v)) at h
  change N.interiorᵀ *ᵥ (N.boundary *ᵥ v + N.interior *ᵥ s ⟨rhs v, hr v⟩) = 0
  rw [← mulVec_mulVec] at h
  rw [mulVec_add, h, add_neg_cancel]

/-- A linear choice of harmonic extension, also for singular internal blocks. -/
def extension : Vec b →ₗ[ℝ] Vec k := N.exists_extension_map.choose

theorem extension_kcl (v : Vec b) : N.internalCurrent v (N.extension v) = 0 :=
  N.exists_extension_map.choose_spec v

/-- Pythagorean energy difference for a harmonic potential and any competitor. -/
theorem power_difference (v : Vec b) (u t : Vec k) (h : N.internalCurrent v u = 0) :
    N.power v t = N.power v u + (N.interior *ᵥ (t - u)) ⬝ᵥ (N.interior *ᵥ (t - u)) := by
  have cross : N.drop v u ⬝ᵥ (N.interior *ᵥ (t - u)) = 0 := by
    rw [← dotProduct_transpose_mulVec]
    change (t - u) ⬝ᵥ N.internalCurrent v u = 0
    rw [h, dotProduct_zero]
  have shift : N.drop v t = N.drop v u + N.interior *ᵥ (t - u) := by
    simp only [drop, mulVec_sub]
    abel
  rw [power, shift, add_dotProduct, dotProduct_add, dotProduct_add, cross,
    dotProduct_comm (N.interior *ᵥ (t - u)), cross]
  simp [power]

theorem kcl_iff_minimizes (v : Vec b) (u : Vec k) :
    N.internalCurrent v u = 0 ↔ ∀ t, N.energy v u ≤ N.energy v t := by
  constructor
  · intro h t
    dsimp only [energy]
    rw [N.power_difference v u t h]
    have : 0 ≤ (N.interior *ᵥ (t - u)) ⬝ᵥ (N.interior *ᵥ (t - u)) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  · intro h
    let s := N.extension v
    have hs : N.internalCurrent v s = 0 := N.extension_kcl v
    have hd := N.power_difference v s u hs
    have hm := h s
    dsimp only [energy] at hm
    have hp : 0 ≤ (N.interior *ᵥ (u - s)) ⬝ᵥ (N.interior *ᵥ (u - s)) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hz : N.interior *ᵥ (u - s) = 0 := dotProduct_self_eq_zero.mp (by linarith)
    rw [mulVec_sub, sub_eq_zero] at hz
    simpa only [internalCurrent, drop, hz] using hs

/-- Effective Dirichlet-to-Neumann operator obtained by eliminating internal nodes. -/
def response : Vec b →ₗ[ℝ] Vec b :=
  N.boundaryᵀ.mulVecLin.comp (N.boundary.mulVecLin + N.interior.mulVecLin.comp N.extension)

private theorem reciprocity (v w : Vec b) (u t : Vec k)
    (h : N.internalCurrent v u = 0) (j : N.internalCurrent w t = 0) :
    v ⬝ᵥ N.boundaryCurrent w t = N.boundaryCurrent v u ⬝ᵥ w := by
  have a := N.green v w u t
  have c := N.green w v t u
  rw [h, dotProduct_zero, add_zero] at c
  rw [j, dotProduct_zero, add_zero, dotProduct_comm (N.drop w t)] at a
  exact a.trans (c.symm.trans (dotProduct_comm ..))

theorem response_symmetric (v w : Vec b) : v ⬝ᵥ N.response w = N.response v ⬝ᵥ w :=
  N.reciprocity v w _ _ (N.extension_kcl v) (N.extension_kcl w)

theorem boundary_current_unique (v : Vec b) (u : Vec k) (h : N.internalCurrent v u = 0) :
    N.boundaryCurrent v u = N.response v := by
  funext i
  have a := N.reciprocity v (Pi.single i 1) u _ h (N.extension_kcl _)
  have c := N.response_symmetric v (Pi.single i 1)
  exact (by simpa only [dotProduct_single_one] using a.symm.trans c)

theorem boundary_power (v : Vec b) (u : Vec k) (h : N.internalCurrent v u = 0) :
    v ⬝ᵥ N.boundaryCurrent v u = N.power v u := by
  simpa only [h, dotProduct_zero, add_zero, power] using N.green v v u u

theorem response_psd (v : Vec b) : 0 ≤ v ⬝ᵥ N.response v := by
  change 0 ≤ v ⬝ᵥ N.boundaryCurrent v (N.extension v)
  rw [N.boundary_power v _ (N.extension_kcl v)]
  exact N.power_nonneg ..

/-- The minimum variational energy is one half of the boundary quadratic power. -/
theorem dirichlet_minimum (v : Vec b) :
    N.energy v (N.extension v) = (v ⬝ᵥ N.response v) / 2 ∧
      ∀ t, N.energy v (N.extension v) ≤ N.energy v t := by
  exact ⟨congrArg (· / 2) (N.boundary_power v _ (N.extension_kcl v)).symm,
    (N.kcl_iff_minimizes ..).mp (N.extension_kcl v)⟩

def behavior : Rel b b := N.response.graph

theorem mem_behavior (v j : Vec b) : (v, j) ∈ N.behavior ↔
    ∃ u, N.internalCurrent v u = 0 ∧ N.boundaryCurrent v u = j := by
  change j = N.response v ↔ _
  exact ⟨fun h => ⟨N.extension v, N.extension_kcl v, h.symm⟩,
    fun ⟨u, h, hj⟩ => hj.symm.trans (N.boundary_current_unique v u h)⟩

theorem behavior_passive {v j : Vec b} (h : (v, j) ∈ N.behavior) : 0 ≤ v ⬝ᵥ j :=
  (show j = N.response v from h) ▸ N.response_psd v

end Network

def symplectic (p q : Vec b × Vec b) : ℝ := p.1 ⬝ᵥ q.2 - p.2 ⬝ᵥ q.1

def IsIsotropic (R : Rel b b) : Prop := ∀ p ∈ R, ∀ q ∈ R, symplectic p q = 0

def IsLagrangian (R : Rel b b) : Prop :=
  (∀ p, p ∈ R ↔ ∀ q ∈ R, symplectic p q = 0) ∧ Module.finrank ℝ R = b

theorem Network.behavior_isotropic (N : Network b k e) : IsIsotropic N.behavior := by
  rintro ⟨v, i⟩ hi ⟨w, j⟩ hj
  change i = N.response v at hi
  change j = N.response w at hj
  subst i j
  exact sub_eq_zero.mpr (N.response_symmetric v w)

theorem Network.behavior_lagrangian (N : Network b k e) : IsLagrangian N.behavior := by
  constructor
  · rintro ⟨v, j⟩
    refine ⟨N.behavior_isotropic _, fun h => ?_⟩
    change j = N.response v
    funext i
    have hi := h (Pi.single i 1, N.response (Pi.single i 1)) rfl
    change v ⬝ᵥ N.response (Pi.single i 1) - j ⬝ᵥ Pi.single i 1 = 0 at hi
    simpa only [N.response_symmetric, dotProduct_single_one] using (sub_eq_zero.mp hi).symm
  · let f := (LinearMap.fst ℝ (Vec b) (Vec b)).comp N.behavior.subtype
    have inj : Function.Injective f := by
      rintro ⟨⟨v,i⟩, hi⟩ ⟨⟨w,j⟩, hj⟩ eq
      change v = w at eq
      subst w
      exact Subtype.ext (Prod.ext rfl ((show i = N.response v from hi).trans
        (show j = N.response v from hj).symm))
    have surj : Function.Surjective f := fun v => ⟨⟨(v, N.response v), rfl⟩, rfl⟩
    simpa [Vec, Signal] using (LinearEquiv.ofBijective f ⟨inj, surj⟩).finrank_eq

/-- Ordinary Schur complement when the internal Dirichlet block is invertible. -/
theorem Network.response_schur (N : Network b k e)
    (h : IsUnit (N.interiorᵀ * N.interior).det) (v : Vec b) :
    N.response v = ((N.boundaryᵀ * N.boundary) -
      (N.boundaryᵀ * N.interior) * (N.interiorᵀ * N.interior)⁻¹ *
      (N.interiorᵀ * N.boundary)) *ᵥ v := by
  let G := N.interiorᵀ * N.interior
  let t := G⁻¹ *ᵥ ((N.interiorᵀ * N.boundary) *ᵥ v)
  have ht : N.internalCurrent v (-t) = 0 := by
    simp only [Network.internalCurrent, Network.drop, mulVec_add, mulVec_neg, t,
      mulVec_mulVec, ← Matrix.mul_assoc, G, Matrix.mul_nonsing_inv _ h, Matrix.one_mul,
      add_neg_cancel]
  rw [← N.boundary_current_unique v _ ht]
  rw [sub_mulVec]
  simp only [Network.boundaryCurrent, Network.drop, mulVec_add, mulVec_neg, t, G,
    ← mulVec_mulVec, sub_eq_add_neg]

/-- Oriented finite multigraph. Vertices are partitioned into ports and
internal nodes. The two occurrences of a loop cancel in its incidence row. -/
structure ResistorGraph (b k e : ℕ) where
  src : Fin e → Fin b ⊕ Fin k
  dst : Fin e → Fin b ⊕ Fin k
  conductance : Fin e → ℝ
  nonneg : ∀ a, 0 ≤ conductance a

namespace ResistorGraph

variable (G : ResistorGraph b k e)

def incidence : Matrix (Fin e) (Fin b ⊕ Fin k) ℝ :=
  fun a => Pi.single (G.src a) 1 - Pi.single (G.dst a) 1

def weightedIncidence : Matrix (Fin e) (Fin b ⊕ Fin k) ℝ :=
  fun a => Real.sqrt (G.conductance a) • G.incidence a

def laplacian := G.weightedIncidenceᵀ * G.weightedIncidence

def network : Network b k e where
  boundary a i := G.weightedIncidence a (.inl i)
  interior a i := G.weightedIncidence a (.inr i)

theorem weighted_drop (p : (Fin b ⊕ Fin k) → ℝ) (a : Fin e) :
    (G.weightedIncidence *ᵥ p) a = Real.sqrt (G.conductance a) * (p (G.src a) - p (G.dst a)) := by
  change (Real.sqrt _ • (Pi.single (G.src a) (1 : ℝ) - Pi.single (G.dst a) 1)) ⬝ᵥ p = _
  rw [smul_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct]
  simp

theorem laplacian_entry (i j : Fin b ⊕ Fin k) :
    G.laplacian i j = ∑ a, G.conductance a * G.incidence a i * G.incidence a j := by
  rw [laplacian, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  change (Real.sqrt (G.conductance a) * G.incidence a i) *
    (Real.sqrt (G.conductance a) * G.incidence a j) = _
  calc
    _ = Real.sqrt (G.conductance a) ^ 2 * G.incidence a i * G.incidence a j := by ring
    _ = _ := by rw [Real.sq_sqrt (G.nonneg a)]

theorem laplacian_diag (i : Fin b ⊕ Fin k) :
    G.laplacian i i = ∑ a, if (G.src a = i ∧ G.dst a ≠ i) ∨
      (G.dst a = i ∧ G.src a ≠ i) then G.conductance a else 0 := by
  rw [G.laplacian_entry]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : G.src a = i <;> by_cases ht : G.dst a = i <;>
    simp [incidence, hs, ht]

theorem laplacian_offdiag {i j : Fin b ⊕ Fin k} (h : i ≠ j) :
    G.laplacian i j = -∑ a, if (G.src a = i ∧ G.dst a = j) ∨
      (G.dst a = i ∧ G.src a = j) then G.conductance a else 0 := by
  rw [G.laplacian_entry, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : G.src a = i <;> by_cases ht : G.dst a = i <;>
    by_cases hu : G.src a = j <;> by_cases hw : G.dst a = j <;>
    simp_all [incidence]

theorem drop_split (v : Vec b) (u : Vec k) :
    G.network.drop v u = G.weightedIncidence *ᵥ Sum.elim v u := by
  funext a
  simp [network, Network.drop, mulVec, dotProduct, Fintype.sum_sum_type]

theorem dissipation (v : Vec b) (u : Vec k) :
    G.network.power v u =
      ∑ a, G.conductance a * (Sum.elim v u (G.src a) - Sum.elim v u (G.dst a)) ^ 2 := by
  simp only [Network.power, G.drop_split, dotProduct, G.weighted_drop]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Real.sq_sqrt (G.nonneg a)]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

theorem laplacian_power (v : Vec b) (u : Vec k) :
    (Sum.elim v u) ⬝ᵥ (G.laplacian *ᵥ Sum.elim v u) = G.network.power v u := by
  rw [laplacian, ← mulVec_mulVec, dotProduct_transpose_mulVec, Network.power, G.drop_split]

theorem laplacian_currents (v : Vec b) (u : Vec k) :
    G.laplacian *ᵥ Sum.elim v u =
      Sum.elim (G.network.boundaryCurrent v u) (G.network.internalCurrent v u) := by
  rw [laplacian, ← mulVec_mulVec, ← G.drop_split]
  funext i
  cases i <;> rfl

/-- Contracting all boundary voltages by a real 1-Lipschitz scalar function
decreases the effective dissipated power (the Dirichlet contraction property). -/
theorem response_contraction (v : Vec b) (f : ℝ → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ |x - y|) :
    (f ∘ v) ⬝ᵥ G.network.response (f ∘ v) ≤ v ⬝ᵥ G.network.response v := by
  let u := G.network.extension v
  have trial := (G.network.dirichlet_minimum (f ∘ v)).2 (f ∘ u)
  rw [(G.network.dirichlet_minimum _).1] at trial
  have energy_le : G.network.power (f ∘ v) (f ∘ u) ≤ G.network.power v u := by
    rw [G.dissipation, G.dissipation]
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (G.nonneg a)
    have comm (i : Fin b ⊕ Fin k) : Sum.elim (f ∘ v) (f ∘ u) i = f (Sum.elim v u i) := by
      cases i <;> rfl
    rw [comm, comm]
    exact sq_le_sq.mpr (hf _ _)
  have eq := (G.network.dirichlet_minimum v).1
  dsimp only [Network.energy] at trial eq
  change G.network.power v u / 2 = _ at eq
  linarith

end ResistorGraph

/-- Series RL impedance at angular frequency w. -/
def rlImpedance (r l w : ℝ) : ℂ := ⟨r, w * l⟩

theorem rl_admittance_real (r l w : ℝ) :
    (rlImpedance r l w)⁻¹.re = r / (r ^ 2 + (w * l) ^ 2) := by
  simp [rlImpedance, Complex.inv_re, Complex.normSq_apply, pow_two, div_eq_mul_inv]

theorem rl_passive {r : ℝ} (hr : 0 ≤ r) (l w : ℝ) : 0 ≤ (rlImpedance r l w)⁻¹.re := by
  rw [rl_admittance_real]
  positivity

/-- With RMS phasors, real terminal power uses the complex current of the RL
branch, including its reactive component. -/
theorem rl_phasor_power {r : ℝ} (hr : 0 < r) (l w : ℝ) (v : ℂ) :
    let j := (rlImpedance r l w)⁻¹ * v
    (star v * j).re = r / (r^2 + (w*l)^2) * Complex.normSq v ∧ 0 ≤ (star v * j).re := by
  intro j
  have eq : (star v * j).re = (rlImpedance r l w)⁻¹.re * Complex.normSq v := by
    change (star v * ((rlImpedance r l w)⁻¹ * v)).re = _
    rw [mul_left_comm]
    change ((rlImpedance r l w)⁻¹ * (starRingEnd ℂ v * v)).re = _
    rw [← Complex.normSq_eq_conj_mul_self]
    simp
  exact ⟨eq.trans (congrArg (· * Complex.normSq v) (rl_admittance_real ..)),
    eq ▸ mul_nonneg (rl_passive hr.le l w) (Complex.normSq_nonneg v)⟩

/-- Finite oriented RL multigraph at one angular frequency, using RMS phasors.
Each branch has nonnegative resistance and inductance and nonzero impedance. -/
structure RLGraph (b k e : ℕ) where
  src : Fin e → Fin b ⊕ Fin k
  dst : Fin e → Fin b ⊕ Fin k
  resistance : Fin e → ℝ
  inductance : Fin e → ℝ
  frequency : ℝ
  resistance_nonneg : ∀ a, 0 ≤ resistance a
  inductance_nonneg : ∀ a, 0 ≤ inductance a
  impedance_ne_zero : ∀ a, rlImpedance (resistance a) (inductance a) frequency ≠ 0

namespace RLGraph

variable (G : RLGraph b k e)

def admittance (a : Fin e) := (rlImpedance (G.resistance a) (G.inductance a) G.frequency)⁻¹

def voltageDrop (p : (Fin b ⊕ Fin k) → ℂ) (a : Fin e) := p (G.src a) - p (G.dst a)

def branchCurrent (p : (Fin b ⊕ Fin k) → ℂ) (a : Fin e) := G.admittance a * G.voltageDrop p a

private def incidence : Matrix (Fin e) (Fin b ⊕ Fin k) ℂ :=
  fun a => Pi.single (G.src a) 1 - Pi.single (G.dst a) 1

/-- Net current supplied to the network at each vertex. -/
def current (p : (Fin b ⊕ Fin k) → ℂ) := G.incidenceᵀ *ᵥ G.branchCurrent p

def KCL (p : (Fin b ⊕ Fin k) → ℂ) := ∀ i, G.current p (.inr i) = 0

private theorem incidence_drop (p : (Fin b ⊕ Fin k) → ℂ) (a : Fin e) :
    (G.incidence *ᵥ p) a = G.voltageDrop p a := by
  simp only [incidence, mulVec, sub_dotProduct, single_dotProduct, one_mul, voltageDrop]

/-- Discrete complex Green identity with an independent test potential. -/
theorem green (q p : (Fin b ⊕ Fin k) → ℂ) :
    (fun i => star (q i)) ⬝ᵥ G.current p =
      ∑ a, star (G.voltageDrop q a) * G.branchCurrent p a := by
  let t := fun i => star (q i)
  calc
    _ = G.branchCurrent p ⬝ᵥ (G.incidence *ᵥ t) :=
      dotProduct_transpose_mulVec G.incidence t (G.branchCurrent p)
    _ = (G.incidence *ᵥ t) ⬝ᵥ G.branchCurrent p := dotProduct_comm ..
    _ = _ := Finset.sum_congr rfl fun a _ => congrArg (· * G.branchCurrent p a)
      ((G.incidence_drop t a).trans (star_sub _ _).symm)

/-- Complex terminal power before taking real parts (using conjugated voltage). -/
theorem boundary_work (p : (Fin b ⊕ Fin k) → ℂ) (h : G.KCL p) :
    ∑ i, star (p (.inl i)) * G.current p (.inl i) =
      ∑ a, G.admittance a * (Complex.normSq (G.voltageDrop p a) : ℂ) := by
  change ∀ i, G.current p (.inr i) = 0 at h
  have eq := G.green p p
  simp only [dotProduct, Fintype.sum_sum_type, h, mul_zero, Finset.sum_const_zero, add_zero] at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.normSq_eq_conj_mul_self]
  exact mul_left_comm _ _ _

theorem active_power (p : (Fin b ⊕ Fin k) → ℂ) (h : G.KCL p) :
    (∑ i, star (p (.inl i)) * G.current p (.inl i)).re =
      ∑ a, (G.admittance a).re * Complex.normSq (G.voltageDrop p a) := by
  rw [G.boundary_work p h, Complex.re_sum]
  simp

theorem joule_dissipation (p : (Fin b ⊕ Fin k) → ℂ) (h : G.KCL p) :
    (∑ i, star (p (.inl i)) * G.current p (.inl i)).re =
      ∑ a, G.resistance a / (G.resistance a ^ 2 + (G.frequency * G.inductance a)^2) *
        Complex.normSq (G.voltageDrop p a) :=
  (G.active_power p h).trans (by simp only [admittance, rl_admittance_real])

theorem passive (p : (Fin b ⊕ Fin k) → ℂ) (h : G.KCL p) :
    0 ≤ (∑ i, star (p (.inl i)) * G.current p (.inl i)).re := by
  rw [G.active_power p h]
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (rl_passive (G.resistance_nonneg a) ..) (Complex.normSq_nonneg _)

/-- The complex bilinear power form is stationary against each perturbation
with zero boundary values at a Kirchhoff solution. -/
theorem stationary (p q : (Fin b ⊕ Fin k) → ℂ) (h : G.KCL p)
    (hq : ∀ i, q (.inl i) = 0) :
    ∑ a, G.voltageDrop q a * G.branchCurrent p a = 0 := by
  have eq := G.green (fun i => star (q i)) p
  change ∀ i, G.current p (.inr i) = 0 at h
  simpa only [voltageDrop, star_sub, star_star, dotProduct, Fintype.sum_sum_type,
    hq, h, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] using eq.symm

/-- When two solved networks share interface voltages and supply opposite
currents there, their Joule losses sum to the active power at the remaining
external terminals. -/
theorem shared_port_dissipation {m n s k₁ k₂ e₁ e₂ : ℕ}
    (A : RLGraph (m+s) k₁ e₁) (B : RLGraph (s+n) k₂ e₂)
    (p : (Fin (m+s) ⊕ Fin k₁) → ℂ) (q : (Fin (s+n) ⊕ Fin k₂) → ℂ)
    (hp : A.KCL p) (hq : B.KCL q)
    (hv : ∀ i : Fin s, p (.inl (Fin.natAdd m i)) = q (.inl (Fin.castAdd n i)))
    (hi : ∀ i : Fin s, A.current p (.inl (Fin.natAdd m i)) =
      -B.current q (.inl (Fin.castAdd n i))) :
    ((∑ i : Fin m, star (p (.inl (Fin.castAdd s i))) * A.current p (.inl (Fin.castAdd s i))) +
      ∑ i : Fin n, star (q (.inl (Fin.natAdd s i))) * B.current q (.inl (Fin.natAdd s i))).re =
      (∑ a, (A.admittance a).re * Complex.normSq (A.voltageDrop p a)) +
      ∑ a, (B.admittance a).re * Complex.normSq (B.voltageDrop q a) := by
  rw [← A.active_power p hp, ← B.active_power q hq, ← Complex.add_re]
  apply congrArg Complex.re
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [hv, hi, mul_neg, Finset.sum_neg_distrib]
  abel

/-- Connectivity disregards edge orientations. -/
def Connected := Relation.EqvGen (fun v w => ∃ a, G.src a = v ∧ G.dst a = w)

def Grounded := ∀ i : Fin k, ∃ j : Fin b, G.Connected (.inr i) (.inl j)

private theorem grounded_kernel (hr : ∀ a, 0 < G.resistance a) (hg : G.Grounded) (u : Fin k → ℂ)
    (h : G.KCL (Sum.elim 0 u)) : u = 0 := by
  let p := Sum.elim (0 : Fin b → ℂ) u
  have hz : ∑ a, (G.admittance a).re * Complex.normSq (G.voltageDrop p a) = 0 := by
    rw [← G.active_power p h]
    simp [p]
  have edge (a : Fin e) : p (G.src a) = p (G.dst a) := by
    have pos : 0 < (G.admittance a).re := by
      rw [admittance, rl_admittance_real]
      exact div_pos (hr a)
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hr a)) (sq_nonneg _))
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      mul_nonneg (rl_passive (G.resistance_nonneg a) ..)
        (Complex.normSq_nonneg (G.voltageDrop p a)))).mp hz a (Finset.mem_univ a)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left pos.ne'))
  have along {v w} (hc : G.Connected v w) : p v = p w := by
    induction hc with
    | rel _ _ he => obtain ⟨a,rfl,rfl⟩ := he; exact edge a
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  funext i
  obtain ⟨j,hj⟩ := hg i
  exact along hj

private def interiorMap : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun u i := G.current (Sum.elim 0 u) (.inr i)
  map_add' u v := by
    have hh : G.branchCurrent (Sum.elim 0 (u + v)) =
        G.branchCurrent (Sum.elim 0 u) + G.branchCurrent (Sum.elim 0 v) := by
      funext a
      simp only [branchCurrent, voltageDrop, Pi.add_apply]
      cases G.src a <;> cases G.dst a <;> simp <;> ring
    funext i
    simp [current, hh, mulVec_add]
  map_smul' c u := by
    have hh : G.branchCurrent (Sum.elim 0 (c • u)) = c • G.branchCurrent (Sum.elim 0 u) := by
      funext a
      simp only [branchCurrent, voltageDrop, Pi.smul_apply, smul_eq_mul]
      cases G.src a <;> cases G.dst a <;> simp <;> ring
    funext i
    simp [current, hh, mulVec_smul]

/-- Positive edge resistances give a unique extension of every boundary assignment
when each internal vertex can reach a boundary vertex along an undirected path. -/
theorem existsUnique_extension (hr : ∀ a, 0 < G.resistance a) (hg : G.Grounded) (v : Fin b → ℂ) :
    ∃! u : Fin k → ℂ, G.KCL (Sum.elim v u) := by
  let rhs : Fin k → ℂ := fun i => -G.current (Sum.elim v 0) (.inr i)
  have solve (u : Fin k → ℂ) : G.KCL (Sum.elim v u) ↔ G.interiorMap u = rhs := by
    have split : G.branchCurrent (Sum.elim v u) =
        G.branchCurrent (Sum.elim v 0) + G.branchCurrent (Sum.elim 0 u) := by
      funext a
      simp only [branchCurrent, voltageDrop, Pi.add_apply]
      cases G.src a <;> cases G.dst a <;> simp <;> ring
    simp only [KCL, funext_iff, interiorMap, LinearMap.coe_mk, AddHom.coe_mk,
      rhs, current, split, mulVec_add, Pi.add_apply]
    exact forall_congr' fun _ => add_eq_zero_iff_neg_eq.trans eq_comm
  have inj : Function.Injective G.interiorMap := (LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr fun u hu => G.grounded_kernel hr hg u (fun i => congrFun hu i)))
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective.mp inj) rhs
  exact ⟨u,(solve u).mpr hu,fun t ht => inj (((solve t).mp ht).trans hu.symm)⟩

end RLGraph

/-- Eliminate the shared voltage from the two complex branch Ohm laws. -/
theorem series_impedance (z₁ z₂ v w j : ℂ) :
    (∃ u, v - u = z₁ * j ∧ u - w = z₂ * j) ↔ v - w = (z₁ + z₂) * j := by
  constructor
  · rintro ⟨u,h,k⟩
    rw [add_mul, ← h, ← k]
    ring
  · intro h
    refine ⟨w + z₂ * j, ?_, by ring⟩
    linear_combination h

theorem series_active_power (z₁ z₂ v w : ℂ) (h : z₁ + z₂ ≠ 0) :
    let j := (z₁ + z₂)⁻¹ * (v - w)
    (∃ u, v - u = z₁ * j ∧ u - w = z₂ * j) ∧
      (star (v - w) * j).re = (z₁ + z₂)⁻¹.re * Complex.normSq (v - w) := by
  intro j
  refine ⟨(series_impedance ..).mpr (by simp [j, h]), ?_⟩
  change (star (v-w) * ((z₁ + z₂)⁻¹ * (v-w))).re = _
  rw [mul_left_comm]
  change ((z₁ + z₂)⁻¹ * (starRingEnd ℂ (v-w) * (v-w))).re = _
  rw [← Complex.normSq_eq_conj_mul_self]
  simp

/-- A resistor in series with a mixed RL impedance at unit voltage. -/
theorem mixed_phase_witness :
    let z₁ := rlImpedance 1 0 1
    let z₂ := rlImpedance 1 1 1
    let j := (z₁ + z₂)⁻¹ * (1 - 0)
    (∃ u : ℂ, 1 - u = z₁ * j ∧ u - 0 = z₂ * j) ∧
      (star (1 : ℂ) * j).re = 2 / 5 ∧
      ((z₁⁻¹.re)⁻¹ + (z₂⁻¹.re)⁻¹)⁻¹ = (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) < 2 / 5 := by
  intro z₁ z₂ j
  have hn : z₁ + z₂ ≠ 0 := fun eq => by
    have := congrArg Complex.re eq
    norm_num [z₁,z₂,rlImpedance] at this
  refine ⟨(series_active_power z₁ z₂ 1 0 hn).1, ?_, ?_, by norm_num⟩ <;>
    norm_num [j,z₁,z₂,rlImpedance,Complex.inv_re,Complex.normSq_apply]

namespace RLGraph

/-- One ideal inductor between two terminals, with unit inductance and frequency. -/
def idealInductor : RLGraph 2 0 1 where
  src _ := .inl 0
  dst _ := .inl 1
  resistance _ := 0
  inductance _ := 1
  frequency := 1
  resistance_nonneg _ := le_rfl
  inductance_nonneg _ := zero_le_one
  impedance_ne_zero _ h := by
    have he := congrArg Complex.im h
    norm_num [rlImpedance] at he

/-- A unit voltage drop drives a purely reactive current with zero active terminal power. -/
theorem idealInductor_unit_voltage :
    let p := Sum.elim (![1, 0] : Fin 2 → ℂ) Fin.elim0
    idealInductor.branchCurrent p 0 = -Complex.I ∧ idealInductor.branchCurrent p 0 ≠ 0 ∧
      (∑ i, star (p (.inl i)) * idealInductor.current p (.inl i)).re = 0 := by
  intro p
  have impedance : rlImpedance 0 1 1 = Complex.I := Complex.ext rfl (by norm_num [rlImpedance])
  have current_eq : idealInductor.branchCurrent p 0 = -Complex.I := by
    change (rlImpedance 0 1 1)⁻¹ * (1 - 0) = -Complex.I
    simp [impedance]
  refine ⟨current_eq, current_eq ▸ neg_ne_zero.mpr Complex.I_ne_zero, ?_⟩
  rw [idealInductor.joule_dissipation p (fun i => i.elim0)]
  simp [idealInductor]

/-- Two oriented branches with a single internal node between the terminals. -/
def seriesPair (r l : Fin 2 → ℝ) (ω : ℝ) (hr : ∀ a, 0 < r a) (hl : ∀ a, 0 ≤ l a) :
    RLGraph 2 1 2 where
  src := ![.inl 0, .inr 0]
  dst := ![.inr 0, .inl 1]
  resistance := r
  inductance := l
  frequency := ω
  resistance_nonneg a := (hr a).le
  inductance_nonneg := hl
  impedance_ne_zero a h := (hr a).ne' (congrArg Complex.re h)

/-- The graph KCL solution has the series through-current, and the active
power at its two boundary nodes uses the inverse of the *sum* of impedances. -/
theorem seriesPair_solution (r l : Fin 2 → ℝ) (ω : ℝ)
    (hr : ∀ a, 0 < r a) (hl : ∀ a, 0 ≤ l a) (v w : ℂ) :
    let G := seriesPair r l ω hr hl
    let z := fun a => rlImpedance (r a) (l a) ω
    let j := (z 0 + z 1)⁻¹ * (v-w)
    ∃ u : ℂ, let p := Sum.elim ![v,w] (fun _ : Fin 1 => u)
      G.KCL p ∧ (∀ a, G.branchCurrent p a = j) ∧
        (∑ i, star (p (.inl i)) * G.current p (.inl i)).re =
          (z 0 + z 1)⁻¹.re * Complex.normSq (v-w) := by
  intro G z j
  have hn (a : Fin 2) : z a ≠ 0 := fun h =>
    (hr a).ne' (show r a = 0 from congrArg Complex.re h)
  have hs : z 0 + z 1 ≠ 0 := fun h =>
    (add_pos (hr 0) (hr 1)).ne' (show r 0 + r 1 = 0 from congrArg Complex.re h)
  obtain ⟨⟨u,h₀,h₁⟩, power⟩ := series_active_power (z 0) (z 1) v w hs
  refine ⟨u, ?_⟩
  dsimp only
  let p := Sum.elim ![v,w] (fun _ : Fin 1 => u)
  have edge (a : Fin 2) : G.branchCurrent p a = j := by
    fin_cases a
    · change (z 0)⁻¹ * (v-u) = j
      rw [h₀, ← mul_assoc, inv_mul_cancel₀ (hn 0), one_mul]
    · change (z 1)⁻¹ * (u-w) = j
      rw [h₁, ← mul_assoc, inv_mul_cancel₀ (hn 1), one_mul]
  have node (i : Fin 2 ⊕ Fin 1) : G.current p i =
      (G.incidence 0 i + G.incidence 1 i) * j := by
    simp only [current, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, edge, add_mul]
  have atMid : G.current p (.inr 0) = 0 := by
    rw [node]
    simp [G, seriesPair, incidence]
  have atLeft : G.current p (.inl 0) = j := by
    rw [node]
    simp [G, seriesPair, incidence]
  have atRight : G.current p (.inl 1) = -j := by
    rw [node]
    simp [G, seriesPair, incidence]
  refine ⟨fun i => (Subsingleton.elim i 0) ▸ atMid, edge, ?_⟩
  change (∑ i, star (p (.inl i)) * G.current p (.inl i)).re = _
  rw [Fin.sum_univ_two, atLeft, atRight]
  change (star v * j + star w * -j).re = _
  rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, ← star_sub]
  exact power

abbrev Phasors (n : ℕ) := Fin n → ℂ
abbrev Phase (n : ℕ) := Phasors n × Phasors n

/-- Complex bilinear terminal symplectic form in inward-current coordinates. -/
def complexSymplectic {n : ℕ} : Phase n →ₗ[ℂ] Module.Dual ℂ (Phase n) where
  toFun p := (-(dotProductEquiv ℂ _ p.2)).coprod (dotProductEquiv ℂ _ p.1)
  map_add' p q := by
    apply LinearMap.ext
    intro z
    change -((p.2 + q.2) ⬝ᵥ z.1) + (p.1 + q.1) ⬝ᵥ z.2 =
      (-(p.2 ⬝ᵥ z.1) + p.1 ⬝ᵥ z.2) + (-(q.2 ⬝ᵥ z.1) + q.1 ⬝ᵥ z.2)
    simp only [add_dotProduct]
    ring
  map_smul' c p := by
    apply LinearMap.ext
    intro z
    change -((c • p.2) ⬝ᵥ z.1) + (c • p.1) ⬝ᵥ z.2 =
      c * (-(p.2 ⬝ᵥ z.1) + p.1 ⬝ᵥ z.2)
    simp [smul_dotProduct, mul_add]

theorem complexSymplectic_apply {n : ℕ} (p q : Phase n) :
    complexSymplectic p q = p.1 ⬝ᵥ q.2 - p.2 ⬝ᵥ q.1 := by
  change -(p.2 ⬝ᵥ q.1) + p.1 ⬝ᵥ q.2 = _
  ring

private def symplecticEquiv (n : ℕ) : Phase n ≃ₗ[ℂ] Module.Dual ℂ (Phase n) :=
  LinearEquiv.ofInjectiveOfFinrankEq complexSymplectic (by
    intro p q h
    apply Prod.ext <;> funext j
    · have eq := LinearMap.congr_fun h (0, Pi.single j 1)
      simpa [complexSymplectic_apply] using eq
    · have eq := LinearMap.congr_fun h (Pi.single j 1, 0)
      simpa [complexSymplectic_apply] using eq) (by simp)

/-- Equality with the symplectic orthogonal for the complex bilinear form. -/
def ComplexSelfOrthogonal {n : ℕ} (R : Submodule ℂ (Phase n)) : Prop :=
  ∀ p, p ∈ R ↔ ∀ q ∈ R, complexSymplectic p q = 0

theorem ComplexSelfOrthogonal.finrank_eq {R : Submodule ℂ (Phase b)}
    (h : ComplexSelfOrthogonal R) : Module.finrank ℂ R = b := by
  let a := symplecticEquiv b
  have ortho (p : Phase b) : p ∈ R ↔ a p ∈ R.dualAnnihilator := by
    rw [h, Submodule.mem_dualAnnihilator]
    rfl
  have im : R.map a.toLinearMap = R.dualAnnihilator := by
    ext ell
    obtain ⟨p,rfl⟩ := a.surjective ell
    exact ⟨fun ⟨q,hq,he⟩ => (ortho _).mp (a.injective he ▸ hq),
      fun hp => ⟨p,(ortho _).mpr hp,rfl⟩⟩
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  rw [← im, a.finrank_map_eq] at dim
  have dim' : Module.finrank ℂ R + Module.finrank ℂ R = b + b := by
    simpa [Phase, Phasors, Module.finrank_prod] using dim
  omega

private def nodalMap (G : RLGraph b k e) :=
  G.incidenceᵀ.mulVecLin.comp
    ((Matrix.diagonal G.admittance).mulVecLin.comp G.incidence.mulVecLin)

private theorem nodalMap_apply (G : RLGraph b k e) (p : (Fin b ⊕ Fin k) → ℂ) :
    G.nodalMap p = G.current p := by
  change G.incidenceᵀ *ᵥ (diagonal G.admittance *ᵥ (G.incidence *ᵥ p)) = _
  exact congrArg (G.incidenceᵀ *ᵥ ·) (funext fun a => by
    rw [mulVec_diagonal, G.incidence_drop]; rfl)

private theorem reciprocity (G : RLGraph b k e) (p q : (Fin b ⊕ Fin k) → ℂ) :
    p ⬝ᵥ G.current q = q ⬝ᵥ G.current p := by
  unfold current
  rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, branchCurrent, G.incidence_drop]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def boundaryData (G : RLGraph b k e) :=
  (LinearMap.funLeft ℂ ℂ (Sum.inl : Fin b → Fin b ⊕ Fin k)).prod
    ((LinearMap.funLeft ℂ ℂ Sum.inl).comp G.nodalMap)

private def internalFlow (G : RLGraph b k e) :=
  (LinearMap.funLeft ℂ ℂ (Sum.inr : Fin k → Fin b ⊕ Fin k)).comp G.nodalMap

/-- Feasible terminal phasors and inward currents after eliminating internal KCL equations. -/
def behavior (G : RLGraph b k e) : Submodule ℂ (Phase b) :=
  (LinearMap.ker G.internalFlow).map G.boundaryData

theorem mem_behavior (G : RLGraph b k e) (v j : Phasors b) :
    (v,j) ∈ G.behavior ↔ ∃ u : Phasors k, G.KCL (Sum.elim v u) ∧
      ∀ a, G.current (Sum.elim v u) (.inl a) = j a := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hv : p ∘ Sum.inl = v := congrArg Prod.fst he
    have split : Sum.elim v (p ∘ Sum.inr) = p := by
      funext i
      cases i with
      | inl a => exact (congrFun hv a).symm
      | inr => rfl
    refine ⟨p ∘ Sum.inr, ?_, ?_⟩ <;> rw [split]
    · intro i
      rw [← nodalMap_apply]
      exact congrFun (show G.internalFlow p = 0 from hp) i
    · intro a
      rw [← nodalMap_apply]
      exact congrFun (congrArg Prod.snd he) a
  · rintro ⟨u,h,jh⟩
    refine ⟨Sum.elim v u, ?_, Prod.ext rfl ?_⟩
    · change G.nodalMap _ ∘ Sum.inr = 0
      exact funext fun i => (congrFun (G.nodalMap_apply _) _).trans (h i)
    · exact funext fun a => (congrFun (G.nodalMap_apply _) _).trans (jh a)

/-- Reciprocity and maximality hold even for a singular internal block. A functional
vanishing on KCL solutions factors through the internal-current map. -/
theorem behavior_selfOrthogonal (G : RLGraph b k e) : ComplexSelfOrthogonal G.behavior := by
  rintro ⟨v,j⟩
  constructor
  · rintro hv ⟨w,l⟩ hw
    obtain ⟨u,hu,hj⟩ := (G.mem_behavior ..).mp hv
    obtain ⟨t,ht,hl⟩ := (G.mem_behavior ..).mp hw
    have eq := G.reciprocity (Sum.elim v u) (Sum.elim w t)
    unfold KCL at ht hu
    simp only [dotProduct, Fintype.sum_sum_type, hu, ht, hj, hl, Sum.elim_inl, mul_zero,
      Finset.sum_const_zero, add_zero] at eq
    rw [complexSymplectic_apply, dotProduct_comm j, sub_eq_zero]
    exact eq
  · intro h
    let work := (complexSymplectic (v,j)).comp G.boundaryData
    have vanish : work ∈ LinearMap.range G.internalFlow.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun p hp => h _ ⟨p,hp,rfl⟩
    obtain ⟨ell,he⟩ := vanish
    obtain ⟨u, hu⟩ := (dotProductEquiv ℂ (Fin k)).surjective (-ell)
    have total (q : (Fin b ⊕ Fin k) → ℂ) :
        q ⬝ᵥ G.current (Sum.elim v u) = j ⬝ᵥ (q ∘ Sum.inl) := by
      rw [G.reciprocity, dotProduct, Fintype.sum_sum_type]
      have eq := LinearMap.congr_fun he q
      change ell (G.internalFlow q) = complexSymplectic (v,j) (G.boundaryData q) at eq
      rw [complexSymplectic_apply] at eq
      have negEll : u ⬝ᵥ G.internalFlow q = -ell (G.internalFlow q) := by
        change (dotProductEquiv ℂ _ u) _ = _
        exact LinearMap.congr_fun hu _
      change ell (G.internalFlow q) =
        v ⬝ᵥ (G.nodalMap q ∘ Sum.inl) - j ⬝ᵥ (q ∘ Sum.inl) at eq
      change u ⬝ᵥ (G.nodalMap q ∘ Sum.inr) = _ at negEll
      simp only [G.nodalMap_apply] at eq negEll
      change v ⬝ᵥ (G.current q ∘ Sum.inl) + u ⬝ᵥ (G.current q ∘ Sum.inr) = _
      linear_combination negEll - eq
    apply (G.mem_behavior ..).mpr
    refine ⟨u, fun i => ?_, fun a => ?_⟩
    · have hh := total (Pi.single (.inr i) 1)
      simpa [Function.comp_def, Pi.single_apply] using hh
    · have hh := total (Pi.single (.inl a) 1)
      simpa [Function.comp_def, Pi.single_apply, dotProduct, mul_ite] using hh

/-- The full phasor relation has one complex dimension per port. -/
theorem behavior_lagrangian (G : RLGraph b k e) :
    ComplexSelfOrthogonal G.behavior ∧ Module.finrank ℂ G.behavior = b :=
  ⟨G.behavior_selfOrthogonal, G.behavior_selfOrthogonal.finrank_eq⟩

/-- Active terminal power of a feasible RMS phasor pair. -/
def activePower {n : ℕ} (p : Phase n) : ℝ := ((fun i => star (p.1 i)) ⬝ᵥ p.2).re

theorem behavior_passive (G : RLGraph b k e) {p : Phase b} (hp : p ∈ G.behavior) :
    0 ≤ activePower p := by
  obtain ⟨u,hu,hj⟩ := (G.mem_behavior p.1 p.2).mp hp
  simpa only [Sum.elim_inl, hj, activePower, dotProduct] using G.passive _ hu

variable {m n s k₁ k₂ e₁ e₂ : ℕ}

/-- Join two voltage banks, converting through-currents on the right to inward currents. -/
def orientedPorts (m n : ℕ) : (Phase m × Phase n) ≃ₗ[ℂ] Phase (m+n) where
  toFun t := (Fin.append t.1.1 t.2.1, Fin.append t.1.2 (-t.2.2))
  invFun t := ((t.1 ∘ Fin.castAdd n, t.2 ∘ Fin.castAdd n),
    (t.1 ∘ Fin.natAdd m, -(t.2 ∘ Fin.natAdd m)))
  left_inv := by
    rintro ⟨⟨v,i⟩,⟨w,j⟩⟩
    simp [Function.comp_def, ← Pi.neg_def]
  right_inv := by
    rintro ⟨v,i⟩
    simp [Function.comp_def, Fin.append_castAdd_natAdd]
  map_add' := by
    intro x y
    apply Prod.ext <;> funext i <;> cases i using Fin.addCases <;> simp [add_comm]
  map_smul' := by
    intro c x
    apply Prod.ext <;> funext i <;> cases i using Fin.addCases <;> simp

private theorem oriented_form (x u : Phase m) (y v : Phase n) :
    complexSymplectic (orientedPorts m n (x,y)) (orientedPorts m n (u,v)) =
      complexSymplectic x u - complexSymplectic y v := by
  simp [complexSymplectic_apply, orientedPorts, dotProduct, Fin.sum_univ_add]
  ring

private theorem oriented_power (x : Phase m) (y : Phase n) :
    activePower (orientedPorts m n (x,y)) = activePower x - activePower y := by
  simp [activePower, orientedPorts, dotProduct, Fin.sum_univ_add, ← sub_eq_add_neg]

private def portRelation (G : RLGraph (m+n) k e) :=
  G.behavior.comap (orientedPorts m n).toLinearMap

private theorem port_orthogonal (G : RLGraph (m+n) k e) (x : Phase m) (y : Phase n) :
    (x,y) ∈ portRelation G ↔ ∀ u v, (u,v) ∈ portRelation G →
      complexSymplectic x u = complexSymplectic y v := by
  change orientedPorts m n (x,y) ∈ G.behavior ↔ _
  rw [G.behavior_selfOrthogonal]
  constructor
  · intro h u v hp
    exact sub_eq_zero.mp ((oriented_form x u y v).symm.trans (h _ hp))
  · intro h q hq
    obtain ⟨⟨u,v⟩,rfl⟩ := (orientedPorts m n).surjective q
    rw [oriented_form, h u v hq, sub_self]

private def matchedPorts (A : RLGraph (m+s) k₁ e₁) (B : RLGraph (s+n) k₂ e₂) :
    Submodule ℂ (Phase m × Phase n) where
  carrier := {p | ∃ y : Phase s, (p.1,y) ∈ portRelation A ∧ (y,p.2) ∈ portRelation B}
  zero_mem' := ⟨0, (portRelation A).zero_mem, (portRelation B).zero_mem⟩
  add_mem' := by
    rintro p q ⟨y,hy,hy'⟩ ⟨w,hw,hw'⟩
    exact ⟨y+w,(portRelation A).add_mem hy hw,(portRelation B).add_mem hy' hw'⟩
  smul_mem' := by
    rintro c p ⟨y,hy,hy'⟩
    exact ⟨c • y,(portRelation A).smul_mem c hy,(portRelation B).smul_mem c hy'⟩

/-- Black-box interconnection at a common phasor frequency. Each shared voltage
is identified and the two inward currents at that port sum to zero. -/
def composedBehavior (A : RLGraph (m+s) k₁ e₁) (B : RLGraph (s+n) k₂ e₂) :
    Submodule ℂ (Phase (m+n)) := (matchedPorts A B).map (orientedPorts m n).toLinearMap

theorem mem_composedBehavior (A : RLGraph (m+s) k₁ e₁) (B : RLGraph (s+n) k₂ e₂)
    (x : Phase m) (z : Phase n) :
    orientedPorts m n (x,z) ∈ composedBehavior A B ↔ ∃ y : Phase s,
      orientedPorts m s (x,y) ∈ A.behavior ∧ orientedPorts s n (y,z) ∈ B.behavior := by
  change _ ↔ (x,z) ∈ matchedPorts A B
  exact ⟨fun ⟨p,hp,he⟩ => (orientedPorts m n).injective he ▸ hp,
    fun h => ⟨(x,z),h,rfl⟩⟩

private theorem matched_orthogonal (A : RLGraph (m+s) k₁ e₁) (B : RLGraph (s+n) k₂ e₂)
    (x : Phase m) (z : Phase n) :
    (x,z) ∈ matchedPorts A B ↔ ∀ u v, (u,v) ∈ matchedPorts A B →
      complexSymplectic x u = complexSymplectic z v := by
  constructor
  · rintro ⟨y,ha,hb⟩ u v ⟨w,hu,hv⟩
    exact ((port_orthogonal A x y).mp ha u w hu).trans ((port_orthogonal B y z).mp hb w v hv)
  · intro h
    let R := portRelation A
    let S := portRelation B
    let left := (LinearMap.fst ℂ _ _).comp R.subtype
    let midR := (LinearMap.snd ℂ _ _).comp R.subtype
    let midS := (LinearMap.fst ℂ _ _).comp S.subtype
    let right := (LinearMap.snd ℂ _ _).comp S.subtype
    let diff : (R × S) →ₗ[ℂ] Phase s := midR.coprod (-midS)
    let work := ((complexSymplectic x).comp left).coprod (-((complexSymplectic z).comp right))
    have vanish : work ∈ LinearMap.range diff.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      rintro ⟨⟨⟨u,w⟩,hu⟩,⟨⟨w',v⟩,hv⟩⟩ eq
      change w + -w' = 0 at eq
      have he : w = w' := sub_eq_zero.mp eq
      subst w'
      exact sub_eq_zero.mpr (h u v ⟨w,hu,hv⟩)
    obtain ⟨ell,he⟩ := vanish
    obtain ⟨y,rfl⟩ := (symplecticEquiv s).surjective ell
    refine ⟨y,(port_orthogonal A x y).mpr ?_,(port_orthogonal B y z).mpr ?_⟩
    · intro u w hu
      have eq := LinearMap.congr_fun he (⟨(u,w),hu⟩, (0 : S))
      change complexSymplectic y (w + -0) = complexSymplectic x u + -(complexSymplectic z 0) at eq
      simpa using eq.symm
    · intro w v hv
      have eq := LinearMap.congr_fun he ((0 : R),⟨(w,v),hv⟩)
      change complexSymplectic y (0 + -w) = complexSymplectic x 0 + -(complexSymplectic z v) at eq
      simpa using eq

/-- Shared-port elimination preserves the complex Lagrangian condition, including dimension. -/
theorem composedBehavior_lagrangian (A : RLGraph (m+s) k₁ e₁) (B : RLGraph (s+n) k₂ e₂) :
    ComplexSelfOrthogonal (composedBehavior A B) ∧ Module.finrank ℂ (composedBehavior A B) = m+n := by
  suffices h : ComplexSelfOrthogonal (composedBehavior A B) from ⟨h,h.finrank_eq⟩
  intro p
  obtain ⟨⟨x,z⟩,rfl⟩ := (orientedPorts m n).surjective p
  rw [mem_composedBehavior]
  change (x,z) ∈ matchedPorts A B ↔ _
  rw [matched_orthogonal]
  constructor
  · intro h q hq
    obtain ⟨⟨u,v⟩,rfl⟩ := (orientedPorts m n).surjective q
    rw [oriented_form, h u v ((mem_composedBehavior ..).mp hq), sub_self]
  · intro h u v hp
    exact sub_eq_zero.mp ((oriented_form x u z v).symm.trans
      (h _ ((mem_composedBehavior ..).mpr hp)))

theorem composedBehavior_power (x : Phase m) (y : Phase s) (z : Phase n) :
    activePower (orientedPorts m n (x,z)) =
      activePower (orientedPorts m s (x,y)) + activePower (orientedPorts s n (y,z)) := by
  simp only [oriented_power]
  ring

theorem composedBehavior_passive (A : RLGraph (m+s) k₁ e₁) (B : RLGraph (s+n) k₂ e₂)
    {p : Phase (m+n)} (hp : p ∈ composedBehavior A B) : 0 ≤ activePower p := by
  obtain ⟨⟨x,z⟩,rfl⟩ := (orientedPorts m n).surjective p
  obtain ⟨y,ha,hb⟩ := (mem_composedBehavior ..).mp hp
  rw [composedBehavior_power x y z]
  exact add_nonneg (A.behavior_passive ha) (B.behavior_passive hb)

/-- At zero reactance on every edge, KCL separates into two real resistive systems. -/
theorem kcl_zero_reactance (G : RLGraph b k e)
    (hx : ∀ a, G.frequency * G.inductance a = 0) (p : (Fin b ⊕ Fin k) → ℂ) :
    G.KCL p ↔ G.KCL (fun i => ((p i).re : ℂ)) ∧ G.KCL (fun i => ((p i).im : ℂ)) := by
  have realY (a : Fin e) : G.admittance a = ((G.resistance a : ℂ)⁻¹) := by
    unfold admittance rlImpedance
    rw [hx]
    rfl
  have node (q : (Fin b ⊕ Fin k) → ℂ) (i : Fin b ⊕ Fin k) :
      G.current q i = ∑ a, (((if i = G.src a then 1 else 0 : ℝ) -
        (if i = G.dst a then 1 else 0 : ℝ)) * (G.resistance a)⁻¹ : ℝ) *
          (q (G.src a) - q (G.dst a)) := by
    simp only [current, mulVec, dotProduct, transpose_apply, branchCurrent, realY, voltageDrop]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hs : i = G.src a <;> by_cases ht : i = G.dst a <;>
      simp [incidence, Pi.single_apply, hs, ht, ← mul_assoc] <;> split_ifs <;> simp
  have parts (i : Fin b ⊕ Fin k) :
      G.current (fun j => ((p j).re : ℂ)) i = ((G.current p i).re : ℂ) ∧
      G.current (fun j => ((p j).im : ℂ)) i = ((G.current p i).im : ℂ) := by
    constructor <;> simp [node, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
  constructor
  · intro h
    exact ⟨fun i => by rw [(parts _).1,h i]; rfl, fun i => by rw [(parts _).2,h i]; rfl⟩
  · rintro ⟨hr,hi⟩ i
    apply Complex.ext
    · exact Complex.ofReal_injective (((parts _).1.symm.trans (hr i)) : _ = (0 : ℂ))
    · exact Complex.ofReal_injective (((parts _).2.symm.trans (hi i)) : _ = (0 : ℂ))

/-- The ideal inductor's entire terminal relation, with both currents directed inward. -/
theorem idealInductor_behavior (v j : Phasors 2) :
    (v,j) ∈ idealInductor.behavior ↔
      j 0 = -Complex.I * (v 0 - v 1) ∧ j 1 = Complex.I * (v 0 - v 1) := by
  have hz : rlImpedance 0 1 1 = Complex.I := Complex.ext rfl (by norm_num [rlImpedance])
  have flow (u : Phasors 0) (a : Fin 2) : idealInductor.current (Sum.elim v u) (.inl a) =
      ![-Complex.I * (v 0-v 1), Complex.I * (v 0-v 1)] a := by
    fin_cases a <;> simp [current, mulVec, dotProduct, incidence, idealInductor,
      branchCurrent, voltageDrop, admittance, hz]
  rw [mem_behavior]
  constructor
  · rintro ⟨u,_,h⟩
    exact ⟨(h 0).symm.trans (flow u 0), (h 1).symm.trans (flow u 1)⟩
  · rintro ⟨h₀,h₁⟩
    refine ⟨0, fun i => i.elim0, fun a => (flow _ a).trans ?_⟩
    fin_cases a
    · exact h₀.symm
    · exact h₁.symm

theorem idealInductor_lossless {p : Phase 2} (hp : p ∈ idealInductor.behavior) :
    activePower p = 0 := by
  obtain ⟨u,h,hj⟩ := (idealInductor.mem_behavior p.1 p.2).mp hp
  have eq := idealInductor.joule_dissipation _ h
  simp only [Sum.elim_inl, hj] at eq
  simpa [idealInductor, activePower, dotProduct] using eq

/-- Three ports connected to one center by impedances i, i and 1 at unit frequency. -/
def threePortStar : RLGraph 3 1 3 where
  src a := .inl a
  dst _ := .inr 0
  resistance := ![0,0,1]
  inductance := ![1,1,0]
  frequency := 1
  resistance_nonneg a := by fin_cases a <;> norm_num
  inductance_nonneg a := by fin_cases a <;> norm_num
  impedance_ne_zero a := by
    fin_cases a <;> intro h
    · have := congrArg Complex.im h; norm_num [rlImpedance] at this
    · have := congrArg Complex.im h; norm_num [rlImpedance] at this
    · have := congrArg Complex.re h; norm_num [rlImpedance] at this

private theorem star_kcl (v : Phasors 3) (u : Phasors 1) :
    threePortStar.KCL (Sum.elim v u) ↔
      (1 - 2*Complex.I) * u 0 = v 2 - Complex.I * (v 0 + v 1) := by
  have hi : rlImpedance 0 1 1 = Complex.I := Complex.ext rfl (by norm_num [rlImpedance])
  have hr : rlImpedance 1 0 1 = 1 := Complex.ext rfl (by norm_num [rlImpedance])
  have eq : threePortStar.current (Sum.elim v u) (.inr 0) =
      (1 - 2*Complex.I) * u 0 - (v 2 - Complex.I * (v 0 + v 1)) := by
    simp [current, mulVec, dotProduct, incidence, threePortStar, Fin.sum_univ_three,
      branchCurrent, admittance, voltageDrop, hi, hr]
    ring
  exact ⟨fun h => sub_eq_zero.mp (eq.symm.trans (h 0)), fun h i =>
    (Subsingleton.elim i 0) ▸ eq.trans (sub_eq_zero.mpr h)⟩

private theorem star_power (v : Phasors 3) (u : Phasors 1) (h : threePortStar.KCL (Sum.elim v u)) :
    activePower (v, fun a => threePortStar.current (Sum.elim v u) (.inl a)) =
      Complex.normSq (v 2 - u 0) := by
  simpa [activePower, dotProduct, threePortStar, Fin.sum_univ_three, voltageDrop] using
    threePortStar.joule_dissipation _ h

/-- Applying the real absolute value to (1,-1,0) changes the unique center phasor
from zero to (4-2i)/5 and increases active terminal power from zero to 4/5. -/
theorem threePortStar_abs_counterexample :
    let v : Fin 3 → ℝ := ![1,-1,0]
    let p : Phasors 3 := fun a => (v a : ℂ)
    let q : Phasors 3 := fun a => (|v a| : ℝ)
    let c : ℂ := (4 - 2*Complex.I)/5
    (∀ x y : ℝ, abs (abs x - abs y) ≤ |x-y|) ∧
      (∀ u : Phasors 1, threePortStar.KCL (Sum.elim p u) ↔ u 0 = 0) ∧
      (∀ u : Phasors 1, threePortStar.KCL (Sum.elim q u) ↔ u 0 = c) ∧
      (∃ j l : Phasors 3, (p,j) ∈ threePortStar.behavior ∧ (q,l) ∈ threePortStar.behavior ∧
        activePower (p,j) = 0 ∧ activePower (q,l) = 4/5 ∧ activePower (p,j) < activePower (q,l)) := by
  intro v p q c
  have hn : (1 - 2*Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hc : (1 - 2*Complex.I) * c = -2*Complex.I := by
    apply Complex.ext <;> norm_num [c, Complex.div_re, Complex.div_im, Complex.mul_re,
      Complex.mul_im, Complex.normSq_apply]
  have before (u : Phasors 1) : threePortStar.KCL (Sum.elim p u) ↔ u 0 = 0 := by
    rw [star_kcl]
    norm_num [p, v, hn]
  have after (u : Phasors 1) : threePortStar.KCL (Sum.elim q u) ↔ u 0 = c := by
    rw [star_kcl, ← mul_right_inj' (b := u 0) (c := c) hn, hc]
    norm_num [q,v, mul_comm]
  refine ⟨abs_abs_sub_abs_le_abs_sub, before, after, ?_⟩
  let u : Phasors 1 := 0
  let t : Phasors 1 := fun _ => c
  have hu := (before u).mpr rfl
  have ht := (after t).mpr rfl
  let j := fun a => threePortStar.current (Sum.elim p u) (.inl a)
  let l := fun a => threePortStar.current (Sum.elim q t) (.inl a)
  have hp : activePower (p,j) = 0 := by rw [star_power p u hu]; norm_num [p,v,u]
  have hq : activePower (q,l) = 4/5 := by
    rw [star_power q t ht]
    norm_num [q,v,t,c,Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]
  exact ⟨j,l,(threePortStar.mem_behavior ..).mpr ⟨u,hu,fun _ => rfl⟩,
    (threePortStar.mem_behavior ..).mpr ⟨t,ht,fun _ => rfl⟩,hp,hq,by rw [hp,hq]; norm_num⟩

/-- The real Dirichlet contraction inequality fails for feasible AC terminal states,
even with purely real prescribed boundary voltages. -/
theorem threePortStar_not_contractive :
    ¬ ∀ (v : Fin 3 → ℝ) (f : ℝ → ℝ), (∀ x y, |f x - f y| ≤ |x-y|) →
      ∀ j l : Phasors 3, ((fun a => (v a : ℂ)),j) ∈ threePortStar.behavior →
        ((fun a => (f (v a) : ℂ)),l) ∈ threePortStar.behavior →
        activePower ((fun a => (f (v a) : ℂ)),l) ≤ activePower ((fun a => (v a : ℂ)),j) := by
  intro h
  obtain ⟨lip,_,_,j,l,hj,hl,_,_,hlt⟩ := threePortStar_abs_counterexample
  exact (not_le_of_gt hlt) (h ![1,-1,0] abs lip j l hj hl)

end RLGraph

/-- Port groupings retain the order of phase coordinates under tensor. -/
inductive Bank
  | ports (n : ℕ)
  | pair (left right : Bank)

namespace Bank

abbrev count : Bank → ℕ
  | .ports n => n
  | .pair a b => a.count + b.count

abbrev width : Bank → ℕ
  | .ports n => n + n
  | .pair a b => a.width + b.width

end Bank

private def first (m n : ℕ) : Vec (m + n) →ₗ[ℝ] Vec m where
  toFun x := x ∘ Fin.castAdd n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def last (m n : ℕ) : Vec (m + n) →ₗ[ℝ] Vec n where
  toFun x := x ∘ Fin.natAdd m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dot_append {m n : ℕ} (x i : Vec m) (y j : Vec n) :
    Fin.append x y ⬝ᵥ Fin.append i j = x ⬝ᵥ i + y ⬝ᵥ j := by
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp

namespace Bank

/-- Extract the potential or the oriented current coordinates from a phase bank. -/
def coordinates (current : Bool) : (a : Bank) → Vec a.width →ₗ[ℝ] Vec a.count
  | .ports n => if current then last n n else first n n
  | .pair a b => SignalFlowGraphs.join.comp
      (((coordinates current a).comp (first a.width b.width)).prod
       ((coordinates current b).comp (last a.width b.width)))

def voltage := coordinates false
def flow := coordinates true

def portPower (a : Bank) (x : Vec a.width) : ℝ := a.voltage x ⬝ᵥ a.flow x

private theorem power_pair (a b : Bank) (x : Vec (a.pair b).width) :
    (a.pair b).portPower x = a.portPower (first _ _ x) + b.portPower (last _ _ x) :=
  dot_append ..

/-- Voltage of the first state paired with current of the second state. -/
def work (X : Bank) (x y : Vec X.width) := X.voltage x ⬝ᵥ X.flow y

/-- Transport an ordered coordinate vector across an equality of widths. -/
def reindex {m n : ℕ} (h : m = n) (x : Vec m) : Vec n := x ∘ Fin.cast h.symm

private theorem reindex_cancel {m n : ℕ} (h : m = n) (x : Vec n) :
    reindex h (reindex h.symm x) = x := by subst n; rfl

/-- A regrouping reindexes ordered coordinates by an equality of widths. The transported
voltage-current pairing must agree for every pair of states. -/
structure Regroup (X Y : Bank) where
  width_eq : X.width = Y.width
  work_eq : ∀ x y, X.work x y = Y.work (reindex width_eq x) (reindex width_eq y)

private theorem Regroup.reverse {X Y : Bank} (r : Regroup X Y) : Regroup Y X where
  width_eq := r.width_eq.symm
  work_eq x y := by simpa only [reindex_cancel] using
                      (r.work_eq (reindex r.width_eq.symm x) (reindex r.width_eq.symm y)).symm

private theorem work_append (X Y : Bank) (x u : Vec X.width) (y v : Vec Y.width) :
    (X.pair Y).work (Fin.append x y) (Fin.append u v) = X.work x u + Y.work y v := by
  change Fin.append (X.voltage (first _ _ _)) (Y.voltage (last _ _ _)) ⬝ᵥ
    Fin.append (X.flow (first _ _ _)) (Y.flow (last _ _ _)) = _
  simp only [dot_append, first, last, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_def, Fin.append_left, Fin.append_right, work]

private theorem splitVec {m n : ℕ} (x : Vec (m+n)) :
    ∃ (a : Vec m) (b : Vec n), x = Fin.append a b :=
  ⟨first m n x,last m n x,Fin.append_castAdd_natAdd.symm⟩

private theorem regroupAssoc (X Y Z : Bank) : Regroup ((X.pair Y).pair Z) (X.pair (Y.pair Z)) where
  width_eq := Nat.add_assoc ..
  work_eq x t := by
    obtain ⟨xy,z,rfl⟩ := splitVec x
    obtain ⟨x,y,rfl⟩ := splitVec xy
    obtain ⟨uv,w,rfl⟩ := splitVec t
    obtain ⟨u,v,rfl⟩ := splitVec uv
    have assocVec (a : Vec X.width) (b : Vec Y.width) (c : Vec Z.width) :
        reindex (Nat.add_assoc ..) (Fin.append (Fin.append a b) c) =
          Fin.append a (Fin.append b c) := by rw [Fin.append_assoc]; rfl
    simp only [assocVec, work_append, add_assoc]

private theorem empty_work (x y : Vec (ports 0).width) : (ports 0).work x y = 0 := by
  unfold work dotProduct
  exact Finset.sum_of_isEmpty _

private theorem regroupLeft (X : Bank) : Regroup ((ports 0).pair X) X where
  width_eq := Nat.zero_add _
  work_eq x y := by
    obtain ⟨a,x,rfl⟩ := splitVec x
    obtain ⟨b,y,rfl⟩ := splitVec y
    rw [work_append]
    have h (i : Vec 0) (v : Vec X.width) :
        reindex (Nat.zero_add _) (Fin.append i v) = v := by
      rw [Fin.append_left_nil i v rfl]; rfl
    rw [h, h, empty_work a b, zero_add]

private theorem regroupRight (X : Bank) : Regroup (X.pair (ports 0)) X where
  width_eq := Nat.add_zero _
  work_eq x y := by
    obtain ⟨x,a,rfl⟩ := splitVec x
    obtain ⟨y,b,rfl⟩ := splitVec y
    rw [work_append]
    rw [empty_work a b, add_zero]
    simp only [reindex, Fin.append_right_nil _ _ rfl, Fin.cast_refl, Function.comp_id]

end Bank

variable {X Y Z U : Bank}

/-- Concatenated input and output potentials, ordered inputs first. -/
private def voltages (X Y : Bank) : (Vec X.width × Vec Y.width) →ₗ[ℝ] Vec (X.count + Y.count) :=
  SignalFlowGraphs.join.comp (X.voltage.prodMap Y.voltage)

/-- Currents entering the device at both of its banks. -/
private def currents (X Y : Bank) : (Vec X.width × Vec Y.width) →ₗ[ℝ] Vec (X.count + Y.count) :=
  SignalFlowGraphs.join.comp (X.flow.prodMap (-Y.flow))

private theorem oriented_work (x : Vec X.width) (y : Vec Y.width) :
    voltages X Y (x,y) ⬝ᵥ currents X Y (x,y) = X.portPower x - Y.portPower y := by
  change Fin.append (X.voltage x) (Y.voltage y) ⬝ᵥ Fin.append (X.flow x) (-(Y.flow y)) = _
  rw [dot_append, dotProduct_neg, sub_eq_add_neg]
  rfl

/-- Finite expressions of real passive components and ideal connections. -/
inductive Circuit : Bank → Bank → Type
  | component {X Y : Bank} {k e : ℕ} (network : Network (X.count + Y.count) k e) : Circuit X Y
  | regroup {X Y : Bank} (r : X.Regroup Y) : Circuit X Y
  | wire (X : Bank) : Circuit X X
  | swap (X Y : Bank) : Circuit (X.pair Y) (Y.pair X)
  | series {X Y Z : Bank} (f : Circuit X Y) (g : Circuit Y Z) : Circuit X Z
  | tensor {X Y Z U : Bank} (f : Circuit X Y) (g : Circuit Z U) :
      Circuit (X.pair Z) (Y.pair U)

namespace Circuit

/-- Linear port semantics in the existing signal-flow PROP. -/
def blackBox : {X Y : Bank} → Circuit X Y → Rel X.width Y.width
  | _, _, .component N => N.behavior.comap ((voltages _ _).prod (currents _ _))
  | _, _, .regroup r => SignalFlowGraphs.castRel rfl r.width_eq (SignalFlowGraphs.identity ℝ _)
  | _, _, .wire X => SignalFlowGraphs.identity ℝ X.width
  | _, _, .swap X Y => SignalFlowGraphs.braiding ℝ X.width Y.width
  | _, _, .series f g => SignalFlowGraphs.comp f.blackBox g.blackBox
  | _, _, .tensor f g => SignalFlowGraphs.tensor f.blackBox g.blackBox

/-- Physical solutions retain total dissipation. Each component supplies its
internal potentials. A serial interface carries one potential and one oriented
current per port. The two currents entering the adjacent devices have opposite signs. -/
def Operates : {X Y : Bank} → Circuit X Y → Vec X.width → Vec Y.width → ℝ → Prop
  | X, Y, .component N, x, y, d =>
      ∃ u, N.internalCurrent (voltages X Y (x,y)) u = 0 ∧
        N.boundaryCurrent (voltages X Y (x,y)) u = currents X Y (x,y) ∧
        d = N.power (voltages X Y (x,y)) u
  | _, _, .regroup r, x, y, d => y = Bank.reindex r.width_eq x ∧ d = 0
  | _, _, .wire _, x, y, d => y = x ∧ d = 0
  | _, _, .swap X Y, x, y, d =>
      y = Fin.append (last X.width Y.width x) (first X.width Y.width x) ∧ d = 0
  | _, _, .series f g, x, z, d => ∃ y p q, f.Operates x y p ∧ g.Operates y z q ∧ d = p + q
  | _, _, .tensor f g, x, y, d => ∃ p q,
      f.Operates (first _ _ x) (first _ _ y) p ∧
      g.Operates (last _ _ x) (last _ _ y) q ∧ d = p + q

private theorem mem_reindex {m n : ℕ} (h : m = n) (x : Vec m) (y : Vec n) :
    (x,y) ∈ SignalFlowGraphs.castRel rfl h (SignalFlowGraphs.identity ℝ _) ↔
      y = Bank.reindex h x := by subst n; rfl

theorem blackBox_exact (f : Circuit X Y) (x : Vec X.width) (y : Vec Y.width) :
    (x,y) ∈ f.blackBox ↔ ∃ d, f.Operates x y d := by
  induction f with
  | component N =>
    change (_, _) ∈ N.behavior ↔ _
    rw [N.mem_behavior]
    exact ⟨fun ⟨u,h,j⟩ => ⟨_, u, h, j, rfl⟩, fun ⟨_,u,h,j,_⟩ => ⟨u,h,j⟩⟩
  | regroup r => exact ⟨fun h => ⟨0,(mem_reindex ..).mp h,rfl⟩,
      fun ⟨_,h,_⟩ => (mem_reindex ..).mpr h⟩
  | wire => exact ⟨fun h => ⟨0,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩
  | swap => exact ⟨fun h => ⟨0,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩
  | series f g hf hg =>
    change (∃ w, (x,w) ∈ f.blackBox ∧ (w,y) ∈ g.blackBox) ↔ _
    simp_rw [hf, hg]
    exact ⟨fun ⟨w,⟨p,h⟩,q,j⟩ => ⟨_,w,p,q,h,j,rfl⟩,
      fun ⟨_,w,p,q,h,j,_⟩ => ⟨w,⟨p,h⟩,q,j⟩⟩
  | tensor f g hf hg =>
    change ((first _ _ x, first _ _ y) ∈ f.blackBox ∧ (last _ _ x, last _ _ y) ∈ g.blackBox) ↔ _
    rw [hf,hg]
    exact ⟨fun ⟨⟨p,h⟩,q,j⟩ => ⟨_,p,q,h,j,rfl⟩, fun ⟨_,p,q,h,j,_⟩ => ⟨⟨p,h⟩,q,j⟩⟩

theorem blackBox_wire (X : Bank) : (wire X).blackBox = SignalFlowGraphs.identity ℝ X.width := rfl

theorem blackBox_swap (X Y : Bank) :
    (swap X Y).blackBox = SignalFlowGraphs.braiding ℝ X.width Y.width := rfl

theorem blackBox_series (f : Circuit X Y) (g : Circuit Y Z) :
    (f.series g).blackBox = SignalFlowGraphs.comp f.blackBox g.blackBox := rfl

theorem blackBox_tensor (f : Circuit X Y) (g : Circuit Z U) :
    (f.tensor g).blackBox = SignalFlowGraphs.tensor f.blackBox g.blackBox := rfl

theorem power_balance (f : Circuit X Y) {x : Vec X.width} {y : Vec Y.width} {d : ℝ}
    (h : f.Operates x y d) : d = X.portPower x - Y.portPower y ∧ 0 ≤ d := by
  induction f generalizing d with
  | component N =>
    obtain ⟨u,h,j,rfl⟩ := h
    exact ⟨(N.boundary_power _ u h).symm.trans (j ▸ oriented_work x y), N.power_nonneg ..⟩
  | regroup r =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨(sub_eq_zero.mpr (r.work_eq x x)).symm, le_rfl⟩
  | wire =>
    obtain ⟨rfl,rfl⟩ := h
    simp
  | swap X Y =>
    obtain ⟨rfl,rfl⟩ := h
    constructor
    · rw [Bank.power_pair X Y, Bank.power_pair Y X]
      simp [first, last, Function.comp_def, add_comm]
    · exact le_rfl
  | series f g hf hg =>
    obtain ⟨w,p,q,h,j,rfl⟩ := h
    obtain ⟨hp,hpn⟩ := hf h
    obtain ⟨hq,hqn⟩ := hg j
    exact ⟨by linarith, add_nonneg hpn hqn⟩
  | tensor f g hf hg =>
    obtain ⟨p,q,h,j,rfl⟩ := h
    obtain ⟨hp,hpn⟩ := hf h
    obtain ⟨hq,hqn⟩ := hg j
    exact ⟨by rw [Bank.power_pair, Bank.power_pair, hp, hq]; ring, add_nonneg hpn hqn⟩

theorem blackBox_passive (f : Circuit X Y) {x : Vec X.width} {y : Vec Y.width}
    (h : (x,y) ∈ f.blackBox) : 0 ≤ X.portPower x - Y.portPower y := by
  obtain ⟨d,hd⟩ := (f.blackBox_exact x y).mp h
  exact (f.power_balance hd).1 ▸ (f.power_balance hd).2

/-- The shared bank contributes opposite powers to the component balances. -/
theorem series_dissipation (f : Circuit X Y) (g : Circuit Y Z)
    {x : Vec X.width} {y : Vec Y.width} {z : Vec Z.width} {p q : ℝ}
    (hf : f.Operates x y p) (hg : g.Operates y z q) :
    (f.series g).Operates x z (p + q) ∧ p + q = X.portPower x - Z.portPower z := by
  refine ⟨⟨y,p,q,hf,hg,rfl⟩, ?_⟩
  rw [(f.power_balance hf).1, (g.power_balance hg).1]
  ring

end Circuit

@[local simp] private theorem first_append {m n : ℕ} (x : Vec m) (y : Vec n) :
    first m n (Fin.append x y) = x := funext (Fin.append_left x y)

@[local simp] private theorem last_append {m n : ℕ} (x : Vec m) (y : Vec n) :
    last m n (Fin.append x y) = y := funext (Fin.append_right x y)

private theorem append_split {m n : ℕ} (x : Vec (m + n)) :
    Fin.append (first m n x) (last m n x) = x := Fin.append_castAdd_natAdd

namespace Bank

private theorem width_eq (a : Bank) : a.width = a.count + a.count := by
  induction a with
  | ports => rfl
  | pair a b ha hb => dsimp only [width,count]; omega

private theorem coords_append (j : Bool) (a b : Bank) (x : Vec a.width) (y : Vec b.width) :
    coordinates j (a.pair b) (Fin.append x y) =
      Fin.append (coordinates j a x) (coordinates j b y) := by
  change Fin.append (coordinates j a (first _ _ (Fin.append x y))) (coordinates j b (last _ _ (Fin.append x y))) = _
  rw [first_append,last_append]

private theorem phase_surjective (a : Bank) :
    Function.Surjective (a.voltage.prod a.flow) := by
  rintro ⟨v,i⟩
  induction a with
  | ports n => exact ⟨Fin.append v i, Prod.ext (first_append ..) (last_append ..)⟩
  | pair a b ha hb =>
    obtain ⟨x,hx⟩ := ha (first _ _ v) (first _ _ i)
    obtain ⟨y,hy⟩ := hb (last _ _ v) (last _ _ i)
    refine ⟨Fin.append x y, Prod.ext ?_ ?_⟩
    · rw [show ((a.pair b).voltage.prod (a.pair b).flow (Fin.append x y)).1 =
        Fin.append (a.voltage x) (b.voltage y) from coords_append ..,
        show a.voltage x = _ from congrArg Prod.fst hx,
        show b.voltage y = _ from congrArg Prod.fst hy, append_split]
    · rw [show ((a.pair b).voltage.prod (a.pair b).flow (Fin.append x y)).2 =
        Fin.append (a.flow x) (b.flow y) from coords_append ..,
        show a.flow x = _ from congrArg Prod.snd hx,
        show b.flow y = _ from congrArg Prod.snd hy, append_split]

private theorem phase_injective (a : Bank) : Function.Injective (a.voltage.prod a.flow) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr a.phase_surjective
  simp [Vec, Signal, Module.finrank_prod, a.width_eq]

/-- The canonical symplectic form in the bank's phase-coordinate order. -/
def form (a : Bank) : Vec a.width →ₗ[ℝ] Module.Dual ℝ (Vec a.width) where
  toFun x := ((dotProductBilin ℝ ℝ (a.voltage x)).comp a.flow) -
    ((dotProductBilin ℝ ℝ (a.flow x)).comp a.voltage)
  map_add' x y := by simp [LinearMap.add_comp]; abel
  map_smul' c x := by simp [LinearMap.smul_comp, smul_sub]

private theorem form_apply (a : Bank) (x y : Vec a.width) :
    a.form x y = a.voltage x ⬝ᵥ a.flow y - a.flow x ⬝ᵥ a.voltage y := rfl

private theorem form_injective (a : Bank) : Function.Injective a.form := by
  intro x y h
  apply a.phase_injective
  apply Prod.ext <;> funext j
  · change a.voltage x j = a.voltage y j
    obtain ⟨z,hz⟩ := a.phase_surjective (0, Pi.single j 1)
    have eq := LinearMap.congr_fun h z
    simpa only [form_apply, show a.flow z = _ from congrArg Prod.snd hz,
      show a.voltage z = _ from congrArg Prod.fst hz, dotProduct_single_one,
      dotProduct_zero, sub_zero] using eq
  · change a.flow x j = a.flow y j
    obtain ⟨z,hz⟩ := a.phase_surjective (Pi.single j 1, 0)
    have eq := LinearMap.congr_fun h z
    simpa only [form_apply, show a.flow z = _ from congrArg Prod.snd hz,
      show a.voltage z = _ from congrArg Prod.fst hz, dotProduct_single_one,
      dotProduct_zero, zero_sub, neg_inj] using eq

private theorem form_surjective (a : Bank) : Function.Surjective a.form :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp a.form_injective

private theorem form_pair (a b : Bank) (x u : Vec (a.pair b).width) :
    (a.pair b).form x u = a.form (first _ _ x) (first _ _ u) +
      b.form (last _ _ x) (last _ _ u) := by
  simp only [form_apply]
  change Fin.append (a.voltage (first _ _ x)) (b.voltage (last _ _ x)) ⬝ᵥ
      Fin.append (a.flow (first _ _ u)) (b.flow (last _ _ u)) -
    Fin.append (a.flow (first _ _ x)) (b.flow (last _ _ x)) ⬝ᵥ
      Fin.append (a.voltage (first _ _ u)) (b.voltage (last _ _ u)) = _
  rw [dot_append,dot_append]
  ring

private def exchange (a b : Bank) (x : Vec (a.pair b).width) : Vec (b.pair a).width :=
  Fin.append (last _ _ x) (first _ _ x)

private theorem exchange_twice (a b : Bank) (x : Vec (a.pair b).width) :
    exchange b a (exchange a b x) = x := by
  simp only [exchange, first_append, last_append, append_split]

private theorem exchange_form (a b : Bank) (x u : Vec (a.pair b).width) :
    (a.pair b).form x u = (b.pair a).form (exchange a b x) (exchange a b u) := by
  refine (form_pair a b x u).trans (Eq.trans ?_ (form_pair b a _ _).symm)
  simp only [exchange, first_append, last_append, add_comm]

end Bank

/-- A relation equals its symplectic orthogonal in the signed product of
input and output phase spaces. -/
def SelfOrthogonal (X Y : Bank) (R : Rel X.width Y.width) : Prop :=
  ∀ x y, (x,y) ∈ R ↔ ∀ u v, (u,v) ∈ R → X.form x u = Y.form y v

private theorem packed_form (x u : Vec X.width) (y v : Vec Y.width) :
    symplectic (voltages X Y (x,y), currents X Y (x,y))
      (voltages X Y (u,v), currents X Y (u,v)) = X.form x u - Y.form y v := by
  change Fin.append (X.voltage x) (Y.voltage y) ⬝ᵥ Fin.append (X.flow u) (-(Y.flow v)) -
    Fin.append (X.flow x) (-(Y.flow y)) ⬝ᵥ Fin.append (X.voltage u) (Y.voltage v) = _
  rw [dot_append,dot_append, dotProduct_neg, neg_dotProduct, Bank.form_apply,Bank.form_apply]
  ring

private theorem pack_surjective (X Y : Bank) (p : Vec (X.count + Y.count) × Vec (X.count + Y.count)) :
    ∃ x y, (voltages X Y (x,y),currents X Y (x,y)) = p := by
  obtain ⟨v,i⟩ := p
  obtain ⟨x,hx⟩ := X.phase_surjective (first _ _ v, first _ _ i)
  obtain ⟨y,hy⟩ := Y.phase_surjective (last _ _ v, -(last _ _ i))
  refine ⟨x,y,Prod.ext ?_ ?_⟩
  · change Fin.append (X.voltage x) (Y.voltage y) = _
    rw [show X.voltage x = _ from congrArg Prod.fst hx,
      show Y.voltage y = _ from congrArg Prod.fst hy, append_split]
  · change Fin.append (X.flow x) (-(Y.flow y)) = _
    rw [show X.flow x = _ from congrArg Prod.snd hx,
      show Y.flow y = _ from congrArg Prod.snd hy, neg_neg, append_split]

private theorem component_orthogonal (N : Network (X.count + Y.count) k e) :
    SelfOrthogonal X Y (Circuit.component N).blackBox := by
  intro x y
  change (voltages _ _ (x,y), currents _ _ (x,y)) ∈ N.behavior ↔ _
  rw [N.behavior_lagrangian.1]
  constructor
  · intro h u v huv
    exact sub_eq_zero.mp ((packed_form x u y v).symm.trans (h _ huv))
  · intro h p hp
    obtain ⟨u,v,rfl⟩ := pack_surjective X Y p
    rw [packed_form, h u v hp, sub_self]

/-- Elimination of a shared phase bank preserves maximal isotropy. A
functional vanishing on matched pairs factors through the mismatch map. -/
private theorem series_orthogonal {R : Rel X.width Y.width} {S : Rel Y.width Z.width}
    (hr : SelfOrthogonal X Y R) (hs : SelfOrthogonal Y Z S) :
    SelfOrthogonal X Z (SignalFlowGraphs.comp R S) := by
  intro x z
  constructor
  · rintro ⟨y,h,j⟩ u v ⟨w,hu,hv⟩
    exact ((hr x y).mp h u w hu).trans ((hs y z).mp j w v hv)
  · intro h
    let left := (LinearMap.fst ℝ _ _).comp R.subtype
    let midR := (LinearMap.snd ℝ _ _).comp R.subtype
    let midS := (LinearMap.fst ℝ _ _).comp S.subtype
    let right := (LinearMap.snd ℝ _ _).comp S.subtype
    let diff : (R × S) →ₗ[ℝ] Vec Y.width := midR.coprod (-midS)
    let work : Module.Dual ℝ (R × S) :=
      ((X.form x).comp left).coprod (-((Z.form z).comp right))
    have vanish : work ∈ LinearMap.range diff.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      rintro ⟨⟨⟨u,w⟩,hu⟩,⟨⟨w',v⟩,hv⟩⟩ eq
      change w + -w' = 0 at eq
      have he : w = w' := sub_eq_zero.mp eq
      subst w'
      exact sub_eq_zero.mpr (h u v ⟨w,hu,hv⟩)
    obtain ⟨ell,he⟩ := vanish
    obtain ⟨y,rfl⟩ := Y.form_surjective ell
    refine ⟨y,(hr x y).mpr ?_,(hs y z).mpr ?_⟩
    · intro u w hu
      have hh := LinearMap.congr_fun he (⟨(u,w),hu⟩, (0 : S))
      change Y.form y (w + -0) = X.form x u + -(Z.form z 0) at hh
      simpa using hh.symm
    · intro w v hv
      have hh := LinearMap.congr_fun he ((0 : R),⟨(w,v),hv⟩)
      change Y.form y (0 + -w) = X.form x 0 + -(Z.form z v) at hh
      simpa using hh

private theorem tensor_orthogonal {R : Rel X.width Y.width} {S : Rel Z.width U.width}
    (hr : SelfOrthogonal X Y R) (hs : SelfOrthogonal Z U S) :
    SelfOrthogonal (X.pair Z) (Y.pair U) (SignalFlowGraphs.tensor R S) := by
  intro x y
  constructor
  · rintro ⟨hx,hy⟩ u v ⟨hu,hv⟩
    exact (Bank.form_pair ..).trans (((congrArg₂ (· + ·) ((hr _ _).mp hx _ _ hu)
      ((hs _ _).mp hy _ _ hv))).trans (Bank.form_pair ..).symm)
  · intro h
    constructor
    · apply (hr _ _).mpr
      intro u v huv
      have eq := h (Fin.append u 0) (Fin.append v 0)
        ((SignalFlowGraphs.mem_tensor R S ..).mpr ⟨huv,S.zero_mem⟩)
      change X.form (first _ _ x) u = Y.form (first _ _ y) v
      have eh := (Bank.form_pair X Z x (Fin.append u 0)).symm.trans
        (eq.trans (Bank.form_pair Y U y (Fin.append v 0)))
      simpa only [first_append, last_append, map_zero, add_zero] using eh
    · apply (hs _ _).mpr
      intro u v huv
      have eq := h (Fin.append 0 u) (Fin.append 0 v)
        ((SignalFlowGraphs.mem_tensor R S ..).mpr ⟨R.zero_mem,huv⟩)
      change Z.form (last _ _ x) u = U.form (last _ _ y) v
      have eh := (Bank.form_pair X Z x (Fin.append 0 u)).symm.trans
        (eq.trans (Bank.form_pair Y U y (Fin.append 0 v)))
      simpa only [first_append, last_append, map_zero, zero_add] using eh

theorem Circuit.blackBox_selfOrthogonal (f : Circuit X Y) : SelfOrthogonal X Y f.blackBox := by
  induction f with
  | component N => exact component_orthogonal N
  | series _ _ hf hg => exact series_orthogonal hf hg
  | tensor _ _ hf hg => exact tensor_orthogonal hf hg
  | @regroup X Y r =>
    have form (x u : Vec X.width) :
        X.form x u = Y.form (Bank.reindex r.width_eq x) (Bank.reindex r.width_eq u) := by
      rw [Bank.form_apply, Bank.form_apply, dotProduct_comm (X.flow x),
        dotProduct_comm (Y.flow _)]
      exact congrArg₂ (· - ·) (r.work_eq x u) (r.work_eq u x)
    intro x y
    change (_,_) ∈ SignalFlowGraphs.castRel _ _ _ ↔ _
    rw [mem_reindex]
    constructor
    · rintro rfl u v hv
      rw [(mem_reindex ..).mp hv]
      exact form x u
    · intro h
      apply Y.form_injective
      apply LinearMap.ext
      intro v
      let u := Bank.reindex r.width_eq.symm v
      have hv : Bank.reindex r.width_eq u = v := Bank.reindex_cancel ..
      exact ((h u v ((mem_reindex ..).mpr hv.symm)).symm.trans (form x u)).trans
        (congrArg (Y.form _) hv)
  | wire X =>
    intro x y
    change y = x ↔ _
    constructor
    · rintro rfl u v (rfl : v = u)
      rfl
    · intro h
      exact X.form_injective (LinearMap.ext fun u => (h u u rfl).symm)
  | swap X Y =>
    intro x y
    change y = Bank.exchange X Y x ↔ _
    constructor
    · rintro rfl u v (rfl : v = Bank.exchange X Y u)
      exact Bank.exchange_form X Y x u
    · intro h
      apply (Y.pair X).form_injective
      apply LinearMap.ext
      intro v
      let u := Bank.exchange Y X v
      have eq : Bank.exchange X Y u = v := Bank.exchange_twice Y X v
      exact ((h u v eq.symm).symm.trans (Bank.exchange_form X Y x u)).trans
        (congrArg ((Y.pair X).form (Bank.exchange X Y x)) eq)

private def signedForm (X Y : Bank) : (Vec X.width × Vec Y.width) →ₗ[ℝ]
    Module.Dual ℝ (Vec X.width × Vec Y.width) where
  toFun p := (X.form p.1).coprod (-(Y.form p.2))
  map_add' p q := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.coprod_apply]
    abel
  map_smul' c p := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.coprod_apply, mul_add]

private theorem signed_injective (X Y : Bank) : Function.Injective (signedForm X Y) := by
  intro p q eq
  apply Prod.ext
  · apply X.form_injective
    apply LinearMap.ext
    intro u
    have he := LinearMap.congr_fun eq (u,0)
    simpa [signedForm,LinearMap.coprod_apply] using he
  · apply Y.form_injective
    apply LinearMap.ext
    intro v
    have he := LinearMap.congr_fun eq (0,v)
    simpa [signedForm,LinearMap.coprod_apply] using he

theorem SelfOrthogonal.finrank_eq {R : Rel X.width Y.width} (h : SelfOrthogonal X Y R) :
    Module.finrank ℝ R = X.count + Y.count := by
  let a := LinearEquiv.ofInjectiveOfFinrankEq (signedForm X Y) (signed_injective X Y) (by simp)
  have ortho (p : Vec X.width × Vec Y.width) :
      p ∈ R ↔ a p ∈ R.dualAnnihilator := by
    rw [h p.1 p.2, Submodule.mem_dualAnnihilator]
    exact ⟨fun h ⟨u,v⟩ huv => sub_eq_zero.mpr (h u v huv),
      fun h u v huv => sub_eq_zero.mp (h (u,v) huv)⟩
  have image_eq : R.map a.toLinearMap = R.dualAnnihilator := by
    ext ell
    obtain ⟨p,rfl⟩ := a.surjective ell
    exact ⟨fun ⟨q,hq,he⟩ => (ortho _).mp (a.injective he ▸ hq),
      fun h => ⟨p,(ortho p).mpr h,rfl⟩⟩
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  rw [← image_eq, a.finrank_map_eq] at dim
  have dim' : Module.finrank ℝ R + Module.finrank ℝ R = X.width + Y.width := by
    simpa [Module.finrank_prod, Vec, Signal] using dim
  have hx := X.width_eq
  have hy := Y.width_eq
  omega

/-- Every circuit denotes a Lagrangian relation for the input symplectic form
minus the output form. Its dimension is the number of physical terminals. -/
theorem Circuit.blackBox_lagrangian (f : Circuit X Y) :
    SelfOrthogonal X Y f.blackBox ∧ Module.finrank ℝ f.blackBox = X.count + Y.count :=
  ⟨f.blackBox_selfOrthogonal, f.blackBox_selfOrthogonal.finrank_eq⟩

open CategoryTheory
open scoped MonoidalCategory

/-- Circuits are identified when they have the same physical terminal states
and dissipate the same power at each such state. By `Circuit.power_balance`,
the terminal states uniquely determine the dissipation `d`. -/
def CircuitEquiv (f g : Circuit X Y) : Prop :=
  ∀ x y d, f.Operates x y d ↔ g.Operates x y d

theorem blackBox_respects {f g : Circuit X Y} :
    CircuitEquiv f g ↔ f.blackBox = g.blackBox := by
  constructor
  · intro h
    ext ⟨x,y⟩
    simp only [Circuit.blackBox_exact]
    exact exists_congr fun d => h x y d
  · intro he x y d
    have transfer {a b : Circuit X Y} (eq : a.blackBox = b.blackBox) (h : a.Operates x y d) :
        b.Operates x y d := by
      have hm := (a.blackBox_exact ..).mpr ⟨d,h⟩
      rw [eq, b.blackBox_exact] at hm
      obtain ⟨q,hq⟩ := hm
      exact ((b.power_balance hq).1.trans (a.power_balance h).1.symm) ▸ hq
    exact ⟨transfer he, transfer he.symm⟩

/-- A phase bank viewed as an object of the category of linear Lagrangian relations. -/
structure LagRel where
  bank : Bank

namespace LagRel

/-- Morphisms are all linear relations equal to their signed symplectic orthogonal. -/
abbrev Hom (A B : LagRel) :=
  {R : Rel A.bank.width B.bank.width // SelfOrthogonal A.bank B.bank R}

private def ofCircuit (f : Circuit X Y) : Hom ⟨X⟩ ⟨Y⟩ :=
  ⟨f.blackBox, f.blackBox_selfOrthogonal⟩

instance : Category LagRel where
  Hom := Hom
  id A := ofCircuit (.wire A.bank)
  comp f g := ⟨SignalFlowGraphs.comp f.val g.val, series_orthogonal f.property g.property⟩
  id_comp f := Subtype.ext (SignalFlowGraphs.identity_comp f.val)
  comp_id f := Subtype.ext (SignalFlowGraphs.comp_identity f.val)
  assoc f g h := Subtype.ext (SignalFlowGraphs.comp_assoc f.val g.val h.val)

private def underlying : LagRel ⥤ SignalFlowGraphs.Arity ℝ where
  obj A := A.bank.width
  map f := f.val

instance : underlying.Faithful where
  map_injective := Subtype.ext

private def tensor {A B C D : LagRel} (f : A ⟶ B) (g : C ⟶ D) :
    Hom ⟨A.bank.pair C.bank⟩ ⟨B.bank.pair D.bank⟩ :=
  ⟨SignalFlowGraphs.tensor f.val g.val, tensor_orthogonal f.property g.property⟩

private theorem regroup_map (r : Bank.Regroup X Y) :
    underlying.map (ofCircuit (.regroup r)) =
      eqToHom (C := SignalFlowGraphs.Arity ℝ) r.width_eq := by
  change SignalFlowGraphs.castRel rfl r.width_eq (SignalFlowGraphs.identity ℝ _) = _
  exact (show ∀ (i j : SignalFlowGraphs.Arity ℝ) (h : i = j),
    SignalFlowGraphs.castRel rfl h (SignalFlowGraphs.identity ℝ i) = eqToHom h
    from fun i j h => by subst j; rfl) _ _ _

private def regroupIso (r : Bank.Regroup X Y) : (⟨X⟩ : LagRel) ≅ ⟨Y⟩ where
  hom := ofCircuit (.regroup r)
  inv := ofCircuit (.regroup r.reverse)
  hom_inv_id := underlying.map_injective (by
    rw [Functor.map_comp, regroup_map, regroup_map]
    exact eqToHom_trans (C := SignalFlowGraphs.Arity ℝ) r.width_eq r.width_eq.symm)
  inv_hom_id := underlying.map_injective (by
    rw [Functor.map_comp, regroup_map, regroup_map]
    exact eqToHom_trans (C := SignalFlowGraphs.Arity ℝ) r.width_eq.symm r.width_eq)

instance : MonoidalCategoryStruct LagRel where
  tensorObj A B := ⟨A.bank.pair B.bank⟩
  tensorUnit := ⟨.ports 0⟩
  tensorHom := tensor
  whiskerLeft X _ _ f := tensor (𝟙 X) f
  whiskerRight f Y := tensor f (𝟙 Y)
  associator X Y Z := regroupIso (Bank.regroupAssoc X.bank Y.bank Z.bank)
  leftUnitor X := regroupIso (Bank.regroupLeft X.bank)
  rightUnitor X := regroupIso (Bank.regroupRight X.bank)

private theorem identity_padding {m n : ℕ} (R : Rel m n) :
    R = SignalFlowGraphs.comp (SignalFlowGraphs.identity ℝ m)
      (SignalFlowGraphs.comp R (SignalFlowGraphs.identity ℝ n)) := by simp

private def inducing : Monoidal.InducingFunctorData underlying where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq _ _ := identity_padding _
  whiskerLeft_eq _ _ _ _ := identity_padding _
  whiskerRight_eq _ _ := identity_padding _
  associator_eq X Y Z := by
    apply (regroup_map (Bank.regroupAssoc X.bank Y.bank Z.bank)).trans
    have coherence (a b c : SignalFlowGraphs.Arity ℝ) :
        (α_ a b c).hom = (𝟙 _ ≫ (𝟙 (a ⊗ b) ⊗ₘ 𝟙 c)) ≫
          (α_ a b c).hom ≫ ((𝟙 a ⊗ₘ 𝟙 (b ⊗ c)) ≫ 𝟙 _) := by simp
    exact (congrArg Iso.hom (SignalFlowGraphs.arity_strict (K := ℝ) X.bank.width Y.bank.width Z.bank.width).1.symm).trans
      (coherence _ _ _)
  leftUnitor_eq X := by
    apply (regroup_map (Bank.regroupLeft X.bank)).trans
    have coherence (a : SignalFlowGraphs.Arity ℝ) :
        (λ_ a).hom = (𝟙 _ ≫ (𝟙 (𝟙_ _) ⊗ₘ 𝟙 a)) ≫ (λ_ a).hom := by simp
    exact (congrArg Iso.hom (SignalFlowGraphs.arity_strict (K := ℝ) X.bank.width X.bank.width X.bank.width).2.1.symm).trans
      (coherence _)
  rightUnitor_eq X := by
    apply (regroup_map (Bank.regroupRight X.bank)).trans
    have coherence (a : SignalFlowGraphs.Arity ℝ) :
        (ρ_ a).hom = (𝟙 _ ≫ (𝟙 a ⊗ₘ 𝟙 (𝟙_ _))) ≫ (ρ_ a).hom := by simp
    exact (congrArg Iso.hom (SignalFlowGraphs.arity_strict (K := ℝ) X.bank.width X.bank.width X.bank.width).2.2.symm).trans
      (coherence _)

instance : MonoidalCategory LagRel := Monoidal.induced underlying inducing

instance : underlying.Monoidal := Monoidal.fromInducedMonoidal underlying inducing

private def swapIso (X Y : LagRel) : X ⊗ Y ≅ Y ⊗ X where
  hom := ofCircuit (.swap X.bank Y.bank)
  inv := ofCircuit (.swap Y.bank X.bank)
  hom_inv_id := Subtype.ext SignalFlowGraphs.braiding_involution
  inv_hom_id := Subtype.ext SignalFlowGraphs.braiding_involution

private theorem swap_preserved (X Y : LagRel) :
    Functor.LaxMonoidal.μ underlying X Y ≫ underlying.map (swapIso X Y).hom =
      (β_ (underlying.obj X) (underlying.obj Y)).hom ≫
        Functor.LaxMonoidal.μ underlying Y X := by
  let swap := SignalFlowGraphs.braiding ℝ X.bank.width Y.bank.width
  change SignalFlowGraphs.comp (SignalFlowGraphs.identity ℝ (X.bank.width + Y.bank.width)) swap =
    SignalFlowGraphs.comp swap (SignalFlowGraphs.identity ℝ (Y.bank.width + X.bank.width))
  simp

instance : BraidedCategory LagRel :=
  BraidedCategory.ofFaithful underlying swapIso swap_preserved

instance : underlying.Braided where
  braided := swap_preserved

instance : SymmetricCategory LagRel := SymmetricCategory.ofFaithful underlying

end LagRel

/-- Objects are finite banks with ordered phase coordinates. -/
abbrev CircuitCat := Bank

namespace CircuitCat

private def behaviorSetoid (X Y : Bank) : Setoid (Circuit X Y) :=
  ⟨CircuitEquiv, ⟨fun _ => blackBox_respects.mpr rfl,
    fun h => blackBox_respects.mpr (blackBox_respects.mp h).symm,
    fun h j => blackBox_respects.mpr ((blackBox_respects.mp h).trans (blackBox_respects.mp j))⟩⟩

def Hom (X Y : Bank) := Quotient (behaviorSetoid X Y)

def ofCircuit (f : Circuit X Y) : Hom X Y := Quot.mk _ f

def blackBoxQuot : Hom X Y → Rel X.width Y.width := Quot.lift Circuit.blackBox
  (fun _ _ h => blackBox_respects.mp h)

private theorem faithful : Function.Injective (@blackBoxQuot X Y) := by
  intro f g
  exact Quot.inductionOn f fun _ => Quot.inductionOn g fun _ h =>
    Quot.sound (blackBox_respects.mpr h)

private def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.map₂ Circuit.series (fun a b hf c d hg => blackBox_respects.mpr (by
    rw [Circuit.blackBox_series, Circuit.blackBox_series, blackBox_respects.mp (show CircuitEquiv a b from hf),
      blackBox_respects.mp (show CircuitEquiv c d from hg)])) f g

private def tensor (f : Hom X Y) (g : Hom Z U) : Hom (X.pair Z) (Y.pair U) :=
  Quotient.map₂ Circuit.tensor (fun _ _ hf _ _ hg => blackBox_respects.mpr
    (congrArg₂ SignalFlowGraphs.tensor (blackBox_respects.mp hf) (blackBox_respects.mp hg))) f g

private theorem map_compose (f : Hom X Y) (g : Hom Y Z) :
    blackBoxQuot (compose f g) = SignalFlowGraphs.comp (blackBoxQuot f) (blackBoxQuot g) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl

private theorem map_tensor (f : Hom X Y) (g : Hom Z U) :
    blackBoxQuot (tensor f g) = SignalFlowGraphs.tensor (blackBoxQuot f) (blackBoxQuot g) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl

instance : Category CircuitCat where
  Hom := Hom
  id X := ofCircuit (.wire X)
  comp := compose
  id_comp f := faithful (by rw [map_compose]; exact SignalFlowGraphs.identity_comp _)
  comp_id f := faithful (by rw [map_compose]; exact SignalFlowGraphs.comp_identity _)
  assoc f g h := faithful (by simp only [map_compose, SignalFlowGraphs.comp_assoc])

/-- Black-boxing preserves the port bank and maps a circuit to its Lagrangian relation. -/
def blackBoxFunctor : CircuitCat ⥤ LagRel where
  obj X := ⟨X⟩
  map f := ⟨blackBoxQuot f, Quot.inductionOn f fun c => c.blackBox_selfOrthogonal⟩
  map_id _ := rfl
  map_comp f g := Subtype.ext (map_compose f g)

instance : blackBoxFunctor.Faithful where
  map_injective h := faithful (congrArg Subtype.val h)

private def regroupIso (r : Bank.Regroup X Y) : X ≅ Y where
  hom := ofCircuit (.regroup r)
  inv := ofCircuit (.regroup r.reverse)
  hom_inv_id := blackBoxFunctor.map_injective (by
    rw [Functor.map_comp]
    exact (LagRel.regroupIso r).hom_inv_id)
  inv_hom_id := blackBoxFunctor.map_injective (by
    rw [Functor.map_comp]
    exact (LagRel.regroupIso r).inv_hom_id)

instance : MonoidalCategoryStruct CircuitCat where
  tensorObj := Bank.pair
  tensorUnit := .ports 0
  tensorHom := tensor
  whiskerLeft X _ _ f := tensor (ofCircuit (.wire X)) f
  whiskerRight f Y := tensor f (ofCircuit (.wire Y))
  associator X Y Z := regroupIso (Bank.regroupAssoc X Y Z)
  leftUnitor X := regroupIso (Bank.regroupLeft X)
  rightUnitor X := regroupIso (Bank.regroupRight X)

private def inducing : Monoidal.InducingFunctorData blackBoxFunctor where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq f g := Subtype.ext ((map_tensor f g).trans (LagRel.identity_padding _))
  whiskerLeft_eq X _ _ f := Subtype.ext
    ((map_tensor (ofCircuit (.wire X)) f).trans (LagRel.identity_padding _))
  whiskerRight_eq f Y := Subtype.ext
    ((map_tensor f (ofCircuit (.wire Y))).trans (LagRel.identity_padding _))
  associator_eq X Y Z := by
    let A := blackBoxFunctor.obj X
    let B := blackBoxFunctor.obj Y
    let C := blackBoxFunctor.obj Z
    change (α_ A B C).hom = (𝟙 _ ≫ (𝟙 (A ⊗ B) ⊗ₘ 𝟙 C)) ≫
      (α_ A B C).hom ≫ ((𝟙 A ⊗ₘ 𝟙 (B ⊗ C)) ≫ 𝟙 _)
    simp
  leftUnitor_eq X := by
    let A := blackBoxFunctor.obj X
    change (λ_ A).hom = (𝟙 _ ≫ (𝟙 (𝟙_ LagRel) ⊗ₘ 𝟙 A)) ≫ (λ_ A).hom
    simp
  rightUnitor_eq X := by
    let A := blackBoxFunctor.obj X
    change (ρ_ A).hom = (𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 (𝟙_ LagRel))) ≫ (ρ_ A).hom
    simp

instance : MonoidalCategory CircuitCat := Monoidal.induced blackBoxFunctor inducing

instance : blackBoxFunctor.Monoidal := Monoidal.fromInducedMonoidal blackBoxFunctor inducing

private def swapIso (X Y : CircuitCat) : X ⊗ Y ≅ Y ⊗ X where
  hom := ofCircuit (.swap X Y)
  inv := ofCircuit (.swap Y X)
  hom_inv_id := faithful SignalFlowGraphs.braiding_involution
  inv_hom_id := faithful SignalFlowGraphs.braiding_involution

private theorem swap_preserved (X Y : CircuitCat) :
    Functor.LaxMonoidal.μ blackBoxFunctor X Y ≫ blackBoxFunctor.map (swapIso X Y).hom =
      (β_ (blackBoxFunctor.obj X) (blackBoxFunctor.obj Y)).hom ≫
        Functor.LaxMonoidal.μ blackBoxFunctor Y X := by
  change 𝟙 _ ≫ (LagRel.swapIso ⟨X⟩ ⟨Y⟩).hom = (LagRel.swapIso ⟨X⟩ ⟨Y⟩).hom ≫ 𝟙 _
  simp

instance : BraidedCategory CircuitCat :=
  BraidedCategory.ofFaithful blackBoxFunctor swapIso swap_preserved

instance : blackBoxFunctor.Braided where
  braided := swap_preserved

instance : SymmetricCategory CircuitCat := SymmetricCategory.ofFaithful blackBoxFunctor

theorem blackBoxQuot_id (X : CircuitCat) :
    blackBoxQuot (𝟙 X) = SignalFlowGraphs.identity ℝ X.width := rfl

theorem blackBoxQuot_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    blackBoxQuot (f ≫ g) = SignalFlowGraphs.comp (blackBoxQuot f) (blackBoxQuot g) :=
  map_compose f g

theorem blackBoxQuot_tensor (f : X ⟶ Y) (g : Z ⟶ U) :
    blackBoxQuot (f ⊗ₘ g) = SignalFlowGraphs.tensor (blackBoxQuot f) (blackBoxQuot g) :=
  map_tensor f g

theorem blackBoxQuot_braiding (X Y : CircuitCat) :
    blackBoxQuot (β_ X Y).hom = SignalFlowGraphs.braiding ℝ X.width Y.width := rfl

/-- The image consists of passive, maximal Lagrangian linear relations. -/
theorem image_lagrangian_passive (f : X ⟶ Y) :
    SelfOrthogonal X Y (blackBoxQuot f) ∧ Module.finrank ℝ (blackBoxQuot f) = X.count + Y.count ∧
      ∀ x y, (x,y) ∈ blackBoxQuot f → 0 ≤ X.portPower x - Y.portPower y :=
  Quot.inductionOn f fun a => ⟨a.blackBox_lagrangian.1, a.blackBox_lagrangian.2,
    fun _ _ h => a.blackBox_passive h⟩

/-- Each black-box morphism dissipates nonnegative power in its original bank coordinates. -/
theorem image_passive (f : X ⟶ Y) {x : Vec X.width} {y : Vec Y.width}
    (h : (x,y) ∈ (blackBoxFunctor.map f).val) : 0 ≤ X.portPower x - Y.portPower y :=
  (image_lagrangian_passive f).2.2 x y h

end CircuitCat

namespace Examples

/-- Branches between the same two terminals, with no hidden nodes. -/
def branches (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) : ResistorGraph 2 0 e where
  src _ := .inl 0
  dst _ := .inl 1
  conductance := g
  nonneg := h

def terminal (v i : ℝ) : Vec (Bank.ports 1).width := ![v,i]

private theorem terminal_eta (x : Vec (Bank.ports 1).width) : terminal (x 0) (x 1) = x := by
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

private theorem terminal_power (v i : ℝ) : (Bank.ports 1).portPower (terminal v i) = v * i := by
  change (∑ a : Fin 1, _ * _) = _
  rw [Fin.sum_univ_one]
  rfl

private theorem branches_current (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) (v : Vec 2) (u : Vec 0) :
    (branches g h).network.boundaryCurrent v u =
      ![(∑ a, g a) * (v 0 - v 1), -((∑ a, g a) * (v 0 - v 1))] := by
  let G := branches g h
  change G.network.boundaryᵀ *ᵥ G.network.drop v u = _
  rw [G.drop_split]
  funext i
  fin_cases i
  all_goals
    simp only [mulVec, dotProduct, ResistorGraph.network, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change G.weightedIncidence a _ * ((G.weightedIncidence *ᵥ Sum.elim v u) a) = _
    rw [G.weighted_drop]
    simp [G, branches, ResistorGraph.weightedIncidence, ResistorGraph.incidence,
      ← mul_assoc, Real.mul_self_sqrt (h a)]

def parallelDevice (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) :
    Circuit (.ports 1) (.ports 1) := .component (branches g h).network

theorem parallelDevice_law (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) (v i w j : ℝ) :
    (terminal v i, terminal w j) ∈ (parallelDevice g h).blackBox ↔
      i = (∑ a, g a) * (v - w) ∧ j = i := by
  let x := (terminal v i, terminal w j)
  change (voltages _ _ x, currents _ _ x) ∈ (branches g h).network.behavior ↔ _
  rw [Network.mem_behavior]
  have hv : voltages (.ports 1) (.ports 1) x = ![v,w] := by
    funext t
    change Fin 2 at t
    fin_cases t <;> rfl
  have hj : currents (.ports 1) (.ports 1) x = ![i,-j] := by
    funext t
    change Fin 2 at t
    fin_cases t <;> rfl
  rw [hv, hj]
  simp only [branches_current, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨u,_,eq⟩
    have h0 := congrFun eq 0
    have h1 := congrFun eq 1
    change _ = i at h0
    change -((∑ a, g a) * (v-w)) = -j at h1
    exact ⟨h0.symm, (neg_inj.mp h1).symm.trans h0⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨0, Subsingleton.elim .., rfl⟩

theorem parallelDevice_power (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) (v w : ℝ) :
    let i := (∑ a, g a) * (v - w)
    (parallelDevice g h).Operates (terminal v i) (terminal w i) ((∑ a, g a) * (v - w)^2) := by
  intro i
  obtain ⟨p,hp⟩ := ((parallelDevice g h).blackBox_exact ..).mp
    ((parallelDevice_law g h v i w i).mpr ⟨rfl,rfl⟩)
  have eq := ((parallelDevice g h).power_balance hp).1
  rw [terminal_power, terminal_power] at eq
  convert hp using 1
  dsimp [i] at eq ⊢
  linarith only [eq, show v * ((∑ a, g a) * (v-w)) - w * ((∑ a, g a) * (v-w)) =
    (∑ a, g a) * (v-w)^2 by ring]

def resistor (r : ℝ) (hr : 0 < r) : Circuit (.ports 1) (.ports 1) :=
  parallelDevice (e := 1) (fun _ => r⁻¹) (fun _ => inv_nonneg.mpr hr.le)

theorem resistor_law {r : ℝ} (hr : 0 < r) (v i w j : ℝ) :
    (terminal v i, terminal w j) ∈ (resistor r hr).blackBox ↔ v - w = r * i ∧ j = i := by
  rw [resistor, parallelDevice_law]
  simp only [Fin.sum_univ_one]
  constructor
  · rintro ⟨hi,rfl⟩
    exact ⟨by rw [hi, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul], rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨by rw [h, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul], rfl⟩

theorem series_resistance {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (v i w j : ℝ) :
    (terminal v i, terminal w j) ∈ ((resistor r hr).series (resistor s hs)).blackBox ↔
      v - w = (r + s) * i ∧ j = i := by
  rw [Circuit.blackBox_series, SignalFlowGraphs.mem_comp]
  constructor
  · rintro ⟨y,h,k⟩
    rw [← terminal_eta y] at h k
    obtain ⟨h,h'⟩ := (resistor_law hr ..).mp h
    obtain ⟨k,k'⟩ := (resistor_law hs ..).mp k
    rw [h'] at k
    exact ⟨by linarith, k'.trans h'⟩
  · rintro ⟨h,rfl⟩
    exact ⟨terminal (v - r*j) j, (resistor_law hr ..).mpr ⟨by ring,rfl⟩,
      (resistor_law hs ..).mpr ⟨by linarith,rfl⟩⟩

theorem parallel_resistance {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (v i w j : ℝ) :
    let g : Fin 2 → ℝ := ![r⁻¹,s⁻¹]
    let h : ∀ a, 0 ≤ g a := by
      intro a
      fin_cases a
      · exact inv_nonneg.mpr hr.le
      · exact inv_nonneg.mpr hs.le
    (terminal v i, terminal w j) ∈ (parallelDevice g h).blackBox ↔
      v - w = (r⁻¹ + s⁻¹)⁻¹ * i ∧ j = i := by
  intro g h
  rw [parallelDevice_law]
  simp only [g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hn : r⁻¹ + s⁻¹ ≠ 0 := ne_of_gt (by positivity)
  constructor
  · rintro ⟨hi,rfl⟩
    exact ⟨by rw [hi, ← mul_assoc, inv_mul_cancel₀ hn, one_mul], rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨by rw [h, ← mul_assoc, mul_inv_cancel₀ hn, one_mul], rfl⟩

/-- Real active conductance Re(1/Z) of one isolated branch at a prescribed real drop.
`RLGraph.behavior` gives the full phasor law, including the reactive current. -/
def rlBranch (r l w : ℝ) (hr : 0 < r) (_hl : 0 ≤ l) : ResistorGraph 2 0 1 :=
  branches (fun _ => (rlImpedance r l w)⁻¹.re) (fun _ => rl_passive hr.le l w)

theorem rl_dirichlet {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (w : ℝ) (v : Vec 2) :
    let N := (rlBranch r l w hr hl).network
    N.energy v 0 = (r / (r^2 + (w*l)^2)) * (v 0 - v 1)^2 / 2 ∧
      IsLagrangian N.behavior := by
  intro N
  refine ⟨?_, N.behavior_lagrangian⟩
  change (rlBranch r l w hr hl).network.power v 0 / 2 = _
  rw [ResistorGraph.dissipation, Fin.sum_univ_one]
  change (rlImpedance r l w)⁻¹.re * (v 0 - v 1)^2 / 2 = _
  rw [rl_admittance_real]

/-- Two series resistors with prescribed through-current: both individual
Joule losses occur in one physical solution and sum to the terminal power. -/
theorem series_joule {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (v i : ℝ) :
    let x := terminal (v + (r + s)*i) i
    let z := terminal v i
    ((resistor r hr).series (resistor s hs)).Operates x z (r*i^2 + s*i^2) ∧
      r*i^2 + s*i^2 = (Bank.ports 1).portPower x - (Bank.ports 1).portPower z := by
  intro x z
  let y := terminal (v + s*i) i
  have operate (t : ℝ) (ht : 0 < t) (a b : ℝ) (eq : a-b = t*i) :
      (resistor t ht).Operates (terminal a i) (terminal b i) (t*i^2) := by
    obtain ⟨p,hp⟩ := ((resistor t ht).blackBox_exact ..).mp ((resistor_law ht ..).mpr ⟨eq,rfl⟩)
    have h := ((resistor t ht).power_balance hp).1
    rw [terminal_power, terminal_power, ← sub_mul, eq] at h
    simpa only [h, pow_two, mul_assoc] using hp
  exact Circuit.series_dissipation _ _ (y := y)
    (operate r hr _ _ (by ring)) (operate s hs _ _ (by ring))

/-- Two identical RL branches at the same frequency, each with voltage drop
one. The real port relation composes at the midpoint, and each active power
equals the real part of the full complex branch current. -/
theorem rl_series_witness {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (w : ℝ) :
    let C : Circuit (.ports 1) (.ports 1) := .component (rlBranch r l w hr hl).network
    let j := (rlImpedance r l w)⁻¹ * (1 : ℂ)
    let g := r / (r^2 + (w*l)^2)
    j.re = g ∧ (C.series C).Operates (terminal 2 g) (terminal 0 g) (g + g) ∧
      (terminal 2 g, terminal 0 g) ∈ SignalFlowGraphs.comp C.blackBox C.blackBox ∧
      SelfOrthogonal (.ports 1) (.ports 1) (C.series C).blackBox ∧
      g + g = ((star (2 : ℂ)) * j).re := by
  intro C j g
  have hreal : j.re = g := by simpa [j,g] using rl_admittance_real r l w
  have branch (a b : ℝ) (h : a - b = 1) :
      C.Operates (terminal a g) (terminal b g) g := by
    have run := parallelDevice_power (e := 1) (fun _ => (rlImpedance r l w)⁻¹.re)
      (fun _ => rl_passive hr.le l w) a b
    simpa only [Fin.sum_univ_one, h, one_pow, mul_one, ← rl_admittance_real, g, C,
      rlBranch, parallelDevice] using run
  have h1 := branch 2 1 (by norm_num)
  have h2 := branch 1 0 (by norm_num)
  have hs := (C.series_dissipation C h1 h2).1
  refine ⟨hreal, hs, ((C.series C).blackBox_exact ..).mpr ⟨_,hs⟩,
    (C.series C).blackBox_lagrangian.1, ?_⟩
  simp [hreal, two_mul]

end Examples

end
end FormalChem.Composition.PassiveNetworks
