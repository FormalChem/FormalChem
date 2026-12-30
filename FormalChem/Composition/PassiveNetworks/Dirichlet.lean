module

public import FormalChem.Composition.GraphicalLinearAlgebra
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Dirichlet forms, resistor networks and branch impedances

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.PassiveNetworks

noncomputable section

open Matrix Chemlib.Composition
open scoped Matrix
open SignalFlowGraphs (Signal)

/-- Real vectors indexed by a finite coordinate set. -/
abbrev Vec (n : ℕ) := Signal ℝ n
/-- Linear relation on boundary data. -/
abbrev Rel (m n : ℕ) := GraphicalLinearAlgebra.LinRel ℝ m n

variable {b k e : ℕ}

/-- Column blocks of a weighted incidence operator, or of a general real
Gram factor for positive semidefinite dissipation. -/
structure Network (b k e : ℕ) where
  /-- Boundary component of the voltage drop. -/
  boundary : Matrix (Fin e) (Fin b) ℝ
  /-- Interior component of the voltage drop. -/
  interior : Matrix (Fin e) (Fin k) ℝ

namespace Network

variable (N : Network b k e)

/-- Branch drops from boundary and interior potentials. -/
def drop (v : Vec b) (u : Vec k) : Vec e := N.boundary *ᵥ v + N.interior *ᵥ u

/-- Power dissipated by the network. -/
def power (v : Vec b) (u : Vec k) : ℝ := N.drop v u ⬝ᵥ N.drop v u

/-- Dirichlet energy of the potential extension. -/
def energy (v : Vec b) (u : Vec k) : ℝ := N.power v u / 2

/-- Currents at boundary nodes. -/
def boundaryCurrent (v : Vec b) (u : Vec k) : Vec b := N.boundaryᵀ *ᵥ N.drop v u

/-- Currents at interior nodes. -/
def internalCurrent (v : Vec b) (u : Vec k) : Vec k := N.interiorᵀ *ᵥ N.drop v u

/-- Dissipated power is nonnegative. -/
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
  · rw [finrank_range_mulVecLin, finrank_range_mulVecLin]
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
@[no_expose] def extension : Vec b →ₗ[ℝ] Vec k := N.exists_extension_map.choose

/-- The selected extension satisfies Kirchhoff’s current law. -/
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

/-- Kirchhoff balance characterizes energy minimizers. -/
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

/-- Symmetry of the response operator. -/
theorem response_symmetric (v w : Vec b) : v ⬝ᵥ N.response w = N.response v ⬝ᵥ w :=
  N.reciprocity v w _ _ (N.extension_kcl v) (N.extension_kcl w)

/-- Boundary currents are independent of the minimizing extension. -/
theorem boundary_current_unique (v : Vec b) (u : Vec k) (h : N.internalCurrent v u = 0) :
    N.boundaryCurrent v u = N.response v := by
  funext i
  have a := N.reciprocity v (Pi.single i 1) u _ h (N.extension_kcl _)
  have c := N.response_symmetric v (Pi.single i 1)
  exact (by simpa only [dotProduct_single_one] using a.symm.trans c)

/-- Boundary power equals internal dissipation. -/
theorem boundary_power (v : Vec b) (u : Vec k) (h : N.internalCurrent v u = 0) :
    v ⬝ᵥ N.boundaryCurrent v u = N.power v u := by
  simpa only [h, dotProduct_zero, add_zero, power] using N.green v v u u

/-- Positive semidefiniteness of the response. -/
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

/-- Boundary relation of the network. -/
def behavior : Rel b b := N.response.graph

/-- Membership criterion for network behavior. -/
theorem mem_behavior (v j : Vec b) : (v, j) ∈ N.behavior ↔
    ∃ u, N.internalCurrent v u = 0 ∧ N.boundaryCurrent v u = j := by
  change j = N.response v ↔ _
  exact ⟨fun h => ⟨N.extension v, N.extension_kcl v, h.symm⟩,
    fun ⟨u, h, hj⟩ => hj.symm.trans (N.boundary_current_unique v u h)⟩

/-- Passivity of network behavior. -/
theorem behavior_passive {v j : Vec b} (h : (v, j) ∈ N.behavior) : 0 ≤ v ⬝ᵥ j :=
  (show j = N.response v from h) ▸ N.response_psd v

end Network

/-- Canonical symplectic pairing on boundary data. -/
def symplectic (p q : Vec b × Vec b) : ℝ := p.1 ⬝ᵥ q.2 - p.2 ⬝ᵥ q.1

/-- Vanishing of the pairing on a relation. -/
def IsIsotropic (R : Rel b b) : Prop := ∀ p ∈ R, ∀ q ∈ R, symplectic p q = 0

/-- Maximal isotropy of a boundary relation. -/
def IsLagrangian (R : Rel b b) : Prop :=
  (∀ p, p ∈ R ↔ ∀ q ∈ R, symplectic p q = 0) ∧ Module.finrank ℝ R = b

/-- Network behavior is isotropic. -/
theorem Network.behavior_isotropic (N : Network b k e) : IsIsotropic N.behavior := by
  rintro ⟨v, i⟩ hi ⟨w, j⟩ hj
  change i = N.response v at hi
  change j = N.response w at hj
  subst i j
  exact sub_eq_zero.mpr (N.response_symmetric v w)

/-- Network behavior is Lagrangian. -/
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
  /-- Source vertex of each branch. -/
  src : Fin e → Fin b ⊕ Fin k
  /-- Target vertex of each branch. -/
  dst : Fin e → Fin b ⊕ Fin k
  /-- Conductance of each branch. -/
  conductance : Fin e → ℝ
  nonneg : ∀ a, 0 ≤ conductance a

namespace ResistorGraph

variable (G : ResistorGraph b k e)

/-- Oriented branch incidence matrix. -/
def incidence : Matrix (Fin e) (Fin b ⊕ Fin k) ℝ :=
  fun a => Pi.single (G.src a) 1 - Pi.single (G.dst a) 1

/-- Incidence weighted by square roots of conductances. -/
def weightedIncidence : Matrix (Fin e) (Fin b ⊕ Fin k) ℝ :=
  fun a => Real.sqrt (G.conductance a) • G.incidence a

/-- Conductance Laplacian of the graph. -/
def laplacian := G.weightedIncidenceᵀ * G.weightedIncidence

/-- Dirichlet network induced by the resistor graph. -/
def network : Network b k e where
  boundary a i := G.weightedIncidence a (.inl i)
  interior a i := G.weightedIncidence a (.inr i)

/-- Weighted incidence applied to potentials. -/
theorem weighted_drop (p : (Fin b ⊕ Fin k) → ℝ) (a : Fin e) :
    (G.weightedIncidence *ᵥ p) a = Real.sqrt (G.conductance a) * (p (G.src a) - p (G.dst a)) := by
  change (Real.sqrt _ • (Pi.single (G.src a) (1 : ℝ) - Pi.single (G.dst a) 1)) ⬝ᵥ p = _
  rw [smul_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct]
  simp

/-- Entry formula for the graph Laplacian. -/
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

/-- Diagonal Laplacian entries. -/
theorem laplacian_diag (i : Fin b ⊕ Fin k) :
    G.laplacian i i = ∑ a, if (G.src a = i ∧ G.dst a ≠ i) ∨
      (G.dst a = i ∧ G.src a ≠ i) then G.conductance a else 0 := by
  rw [G.laplacian_entry]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : G.src a = i <;> by_cases ht : G.dst a = i <;>
    simp [incidence, hs, ht]

/-- Off-diagonal Laplacian entries. -/
theorem laplacian_offdiag {i j : Fin b ⊕ Fin k} (h : i ≠ j) :
    G.laplacian i j = -∑ a, if (G.src a = i ∧ G.dst a = j) ∨
      (G.dst a = i ∧ G.src a = j) then G.conductance a else 0 := by
  rw [G.laplacian_entry, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : G.src a = i <;> by_cases ht : G.dst a = i <;>
    by_cases hu : G.src a = j <;> by_cases hw : G.dst a = j <;>
    simp_all [incidence]

/-- Splitting drops into boundary and interior contributions. -/
theorem drop_split (v : Vec b) (u : Vec k) :
    G.network.drop v u = G.weightedIncidence *ᵥ Sum.elim v u := by
  funext a
  simp [network, Network.drop, mulVec, dotProduct, Fintype.sum_sum_type]

/-- Graph dissipation as a sum over edges. -/
theorem dissipation (v : Vec b) (u : Vec k) :
    G.network.power v u =
      ∑ a, G.conductance a * (Sum.elim v u (G.src a) - Sum.elim v u (G.dst a)) ^ 2 := by
  simp only [Network.power, G.drop_split, dotProduct, G.weighted_drop]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Real.sq_sqrt (G.nonneg a)]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

/-- Power as the Laplacian quadratic form. -/
theorem laplacian_power (v : Vec b) (u : Vec k) :
    (Sum.elim v u) ⬝ᵥ (G.laplacian *ᵥ Sum.elim v u) = G.network.power v u := by
  rw [laplacian, ← mulVec_mulVec, dotProduct_transpose_mulVec, Network.power, G.drop_split]

/-- Node currents given by the Laplacian. -/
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

/-- Real part of series RL admittance. -/
theorem rl_admittance_real (r l w : ℝ) :
    (rlImpedance r l w)⁻¹.re = r / (r ^ 2 + (w * l) ^ 2) := by
  simp [rlImpedance, Complex.inv_re, Complex.normSq_apply, pow_two, div_eq_mul_inv]

/-- Passivity of a series RL branch. -/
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

/-- Active power in the series connection. -/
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

end
end FormalChem.Composition.PassiveNetworks
