module

public import FormalChem.Composition.PassiveNetworks.Dirichlet
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Complex port relations of resistive and inductive networks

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

variable {b k e : ℕ}

/-- Finite oriented RL multigraph at one angular frequency, using RMS phasors.
Each branch has nonnegative resistance and inductance and nonzero impedance. -/
structure RLGraph (b k e : ℕ) where
  /-- Source of each branch. -/
  src : Fin e → Fin b ⊕ Fin k
  /-- Target of each branch. -/
  dst : Fin e → Fin b ⊕ Fin k
  /-- Branch resistance. -/
  resistance : Fin e → ℝ
  /-- Branch inductance. -/
  inductance : Fin e → ℝ
  /-- Angular frequency. -/
  frequency : ℝ
  resistance_nonneg : ∀ a, 0 ≤ resistance a
  inductance_nonneg : ∀ a, 0 ≤ inductance a
  impedance_ne_zero : ∀ a, rlImpedance (resistance a) (inductance a) frequency ≠ 0

namespace RLGraph

variable (G : RLGraph b k e)

/-- Complex branch admittance. -/
def admittance (a : Fin e) := (rlImpedance (G.resistance a) (G.inductance a) G.frequency)⁻¹

/-- Oriented branch voltage difference. -/
def voltageDrop (p : (Fin b ⊕ Fin k) → ℂ) (a : Fin e) := p (G.src a) - p (G.dst a)

/-- Phasor current through each branch. -/
def branchCurrent (p : (Fin b ⊕ Fin k) → ℂ) (a : Fin e) := G.admittance a * G.voltageDrop p a

private def incidence : Matrix (Fin e) (Fin b ⊕ Fin k) ℂ :=
  fun a => Pi.single (G.src a) 1 - Pi.single (G.dst a) 1

/-- Net current supplied to the network at each vertex. -/
@[no_expose] def current (p : (Fin b ⊕ Fin k) → ℂ) := G.incidenceᵀ *ᵥ G.branchCurrent p

/-- Kirchhoff balance for the branch currents. -/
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

/-- Active power expressed through branch admittances. -/
theorem active_power (p : (Fin b ⊕ Fin k) → ℂ) (h : G.KCL p) :
    (∑ i, star (p (.inl i)) * G.current p (.inl i)).re =
      ∑ a, (G.admittance a).re * Complex.normSq (G.voltageDrop p a) := by
  rw [G.boundary_work p h, Complex.re_sum]
  simp

/-- Joule dissipation in the branch resistances. -/
theorem joule_dissipation (p : (Fin b ⊕ Fin k) → ℂ) (h : G.KCL p) :
    (∑ i, star (p (.inl i)) * G.current p (.inl i)).re =
      ∑ a, G.resistance a / (G.resistance a ^ 2 + (G.frequency * G.inductance a)^2) *
        Complex.normSq (G.voltageDrop p a) :=
  (G.active_power p h).trans (by simp only [admittance, rl_admittance_real])

/-- Nonnegative active power of an RL graph. -/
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
    (A : RLGraph (m + s) k₁ e₁) (B : RLGraph (s + n) k₂ e₂)
    (p : (Fin (m + s) ⊕ Fin k₁) → ℂ) (q : (Fin (s + n) ⊕ Fin k₂) → ℂ)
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

/-- Every internal vertex is connected to a boundary vertex. -/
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

/-- Complex vectors of phasors. -/
abbrev Phasors (n : ℕ) := Fin n → ℂ
/-- Boundary voltage and current phasors. -/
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

/-- Coordinate expression for the complex symplectic pairing. -/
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

/-- Dimension of a complex self-orthogonal relation. -/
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
@[no_expose] def behavior (G : RLGraph b k e) : Submodule ℂ (Phase b) :=
  (LinearMap.ker G.internalFlow).map G.boundaryData

/-- Membership criterion for the phasor relation. -/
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

/-- Passivity of the phasor relation. -/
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

private def portRelation (G : RLGraph (m + n) k e) :=
  G.behavior.comap (orientedPorts m n).toLinearMap

private theorem port_orthogonal (G : RLGraph (m + n) k e) (x : Phase m) (y : Phase n) :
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

private def matchedPorts (A : RLGraph (m + s) k₁ e₁) (B : RLGraph (s + n) k₂ e₂) :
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
@[no_expose] def composedBehavior (A : RLGraph (m + s) k₁ e₁) (B : RLGraph (s + n) k₂ e₂) :
    Submodule ℂ (Phase (m+n)) := (matchedPorts A B).map (orientedPorts m n).toLinearMap

/-- Membership criterion after connecting two networks. -/
theorem mem_composedBehavior (A : RLGraph (m + s) k₁ e₁) (B : RLGraph (s + n) k₂ e₂)
    (x : Phase m) (z : Phase n) :
    orientedPorts m n (x,z) ∈ composedBehavior A B ↔ ∃ y : Phase s,
      orientedPorts m s (x,y) ∈ A.behavior ∧ orientedPorts s n (y,z) ∈ B.behavior := by
  change _ ↔ (x,z) ∈ matchedPorts A B
  exact ⟨fun ⟨p,hp,he⟩ => (orientedPorts m n).injective he ▸ hp,
    fun h => ⟨(x,z),h,rfl⟩⟩

private theorem matched_orthogonal (A : RLGraph (m + s) k₁ e₁) (B : RLGraph (s + n) k₂ e₂)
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
theorem composedBehavior_lagrangian (A : RLGraph (m + s) k₁ e₁) (B : RLGraph (s + n) k₂ e₂) :
    ComplexSelfOrthogonal (composedBehavior A B) ∧ Module.finrank ℂ (composedBehavior A B) =
      m+n := by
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

/-- Power balance across the shared interface. -/
theorem composedBehavior_power (x : Phase m) (y : Phase s) (z : Phase n) :
    activePower (orientedPorts m n (x,z)) =
      activePower (orientedPorts m s (x,y)) + activePower (orientedPorts s n (y,z)) := by
  simp only [oriented_power]
  ring

/-- Passivity is preserved by connection. -/
theorem composedBehavior_passive (A : RLGraph (m + s) k₁ e₁) (B : RLGraph (s + n) k₂ e₂)
    {p : Phase (m + n)} (hp : p ∈ composedBehavior A B) : 0 ≤ activePower p := by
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

/-- Ideal inductors dissipate no active power. -/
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
        activePower (p,j) = 0 ∧ activePower (q,l) = 4/5 ∧ activePower (p,j) < activePower
          (q,l)) := by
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
    norm_num [q, v, t, c, Complex.normSq_apply, Complex.div_re, Complex.div_im,
      Complex.mul_re, Complex.mul_im]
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

end
end FormalChem.Composition.PassiveNetworks
