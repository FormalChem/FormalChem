module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Chemlib.ComputationalChemistry.Equivariance
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Chemlib.Structure.MolecularGraph
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Fixed-topology molecular mechanics

The simple graph supplies unordered bonds, paths of length two and three, and
nonbonded pairs. Canonical orientations count each interaction once. Coefficients
and pair exclusions (zero profiles) are fixed for the molecule. Length, bend and
signed dihedral are computed from Cartesian positions. Smoothness is local to
a regular coordinate chart and the chosen interaction profiles.

A chord of a spanning tree labels a fundamental ring. The Z-matrix count is a
count of reference coordinates for a nonsingular sequential placement.
Optimality statements concern attained minima; the force field alone does not
specify a minimisation algorithm.

Reference: A. R. Leach, Molecular Modelling: Principles and Applications,
second edition (2001), chapter 2.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ComputationalChemistry.MolecularMechanicsForceField

open Chemlib.ComputationalChemistry
open Matrix Equivariance
open scoped BigOperators Topology

noncomputable section

/-- Cartesian displacement vector. -/
abbrev Vec := Fin 3 → ℝ
/-- Atom pair. -/
abbrev Pair (n : ℕ) := Fin n × Fin n
/-- Three-atom angle index. -/
abbrev Bend (n : ℕ) := Fin n × Fin n × Fin n
/-- Four-atom torsion index. -/
abbrev Torsion (n : ℕ) := Fin n × Fin n × Fin n × Fin n

variable {n : ℕ}

/-- Bonded atom pairs. -/
def bonds (G : SimpleGraph (Fin n)) : Finset (Pair n) := by
  classical exact Finset.univ.filter fun (i, j) => i < j ∧ G.Adj i j

/-- Bonded triples defining angles. -/
def bends (G : SimpleGraph (Fin n)) : Finset (Bend n) := by
  classical exact Finset.univ.filter fun (i, j, k) => i < k ∧ G.Adj i j ∧ G.Adj j k

/-- Bonded quadruples defining torsions. -/
def torsions (G : SimpleGraph (Fin n)) : Finset (Torsion n) := by
  classical exact Finset.univ.filter fun (i, j, k, l) =>
    i < l ∧ i ≠ k ∧ j ≠ l ∧ G.Adj i j ∧ G.Adj j k ∧ G.Adj k l

/-- Pairs included in the nonbonded interaction. -/
def nonbonded (G : SimpleGraph (Fin n)) : Finset (Pair n) := by
  classical exact Finset.univ.filter fun (i, j) => i < j ∧ ¬ G.Adj i j

/-- Euclidean length of a displacement. -/
def length3 (v : Vec) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- Distance between the two indexed atoms. -/
def bondLength (r : Config (Fin n)) (p : Pair n) : ℝ := length3 (r p.2 - r p.1)

/-- Angle between the two bonds. -/
def bondAngle (r : Config (Fin n)) : Bend n → ℝ := fun (i, j, k) =>
  let u := r i - r j
  let v := r k - r j
  Real.arccos ((u ⬝ᵥ v) / (length3 u * length3 v))

/-- Argument of the two plane normals around the oriented central bond.
The real and imaginary parts have the same positive scale on regular paths. -/
def dihedral (r : Config (Fin n)) : Torsion n → ℝ := fun (i, j, k, l) =>
  let u := r j - r i
  let v := r k - r j
  let w := r l - r k
  Complex.arg ⟨crossProduct u v ⬝ᵥ crossProduct v w, length3 v * (u ⬝ᵥ crossProduct v w)⟩

/-- Matrix type for Cartesian rotations. -/
abbrev Rotation := Matrix (Fin 3) (Fin 3) ℝ

/-- Rigid motion of the molecular coordinates. -/
def rigid (Q : Rotation) (a : Vec) (r : Config (Fin n)) : Config (Fin n) :=
  translate a (applyOrth Q r)

private theorem rigid_sub (Q : Rotation) (a : Vec) (r : Config (Fin n)) (i j : Fin n) :
    rigid Q a r i - rigid Q a r j = Q *ᵥ (r i - r j) := by
  simp [rigid, translate, applyOrth, mulVec_sub]

variable {Q : Rotation}

private theorem rotation_dot (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) (u v : Vec) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  have h := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hQ).1
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

private theorem rotation_triple (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) (u v w : Vec) :
    (Q *ᵥ u) ⬝ᵥ crossProduct (Q *ᵥ v) (Q *ᵥ w) = u ⬝ᵥ crossProduct v w := by
  let M : Rotation := ![u, v, w]
  have he : (![Q *ᵥ u, Q *ᵥ v, Q *ᵥ w] : Rotation) = M * Qᵀ := by
    ext i j
    change (![Q *ᵥ u, Q *ᵥ v, Q *ᵥ w] i) j = ∑ k, M i k * Q j k
    fin_cases i <;> simp [M, mulVec, dotProduct, mul_comm]
  rw [triple_product_eq_det, he, det_mul, det_transpose,
    (mem_specialOrthogonalGroup_iff.mp hQ).2, mul_one, triple_product_eq_det]

/-- Rigid motions preserve bond lengths. -/
theorem bondLength_rigid (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (a : Vec) (r : Config (Fin n)) (p : Pair n) :
    bondLength (rigid Q a r) p = bondLength r p := by
  simp only [bondLength, rigid_sub, length3, rotation_dot hQ]

/-- Rigid motions preserve bond angles. -/
theorem bondAngle_rigid (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (a : Vec) (r : Config (Fin n)) (b : Bend n) :
    bondAngle (rigid Q a r) b = bondAngle r b := by
  obtain ⟨i,j,k⟩ := b
  simp only [bondAngle, rigid_sub, length3, rotation_dot hQ]

/-- Rigid motions preserve dihedral angles. -/
theorem dihedral_rigid (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (a : Vec) (r : Config (Fin n)) (d : Torsion n) :
    dihedral (rigid Q a r) d = dihedral r d := by
  obtain ⟨i,j,k,l⟩ := d
  simp only [dihedral, rigid_sub, length3, cross_dot_cross, rotation_dot hQ, rotation_triple hQ]

/-- Connectivity and interaction parameters of the molecule. -/
structure ForceField (n : ℕ) where
  /-- Molecular connectivity. -/
  graph : SimpleGraph (Fin n)
  /-- Stretching force constant. -/
  stretchK : Pair n → ℝ
  /-- Equilibrium bond length. -/
  restLength : Pair n → ℝ
  /-- Bending force constant. -/
  bendK : Bend n → ℝ
  /-- Equilibrium bond angle. -/
  restAngle : Bend n → ℝ
  /-- Torsion potential. -/
  torsional : Torsion n → ℝ → ℝ
  /-- Van der Waals potential. -/
  vanDerWaals : Pair n → ℝ → ℝ
  /-- Electrostatic potential. -/
  electrostatic : Pair n → ℝ → ℝ

/-- Quadratic energy about an equilibrium value. -/
def harmonic (k q₀ q : ℝ) : ℝ := k / 2 * (q - q₀) ^ 2

variable (P : ForceField n)

/-- Total bond stretching energy. -/
def stretchEnergy (r : Config (Fin n)) : ℝ :=
  ∑ p ∈ bonds P.graph, harmonic (P.stretchK p) (P.restLength p) (bondLength r p)

/-- Total angle bending energy. -/
def bendEnergy (r : Config (Fin n)) : ℝ :=
  ∑ b ∈ bends P.graph, harmonic (P.bendK b) (P.restAngle b) (bondAngle r b)

/-- Sum of torsional contributions. -/
def torsionEnergy (r : Config (Fin n)) : ℝ :=
  ∑ d ∈ torsions P.graph, P.torsional d (dihedral r d)

/-- Sum of van der Waals interactions. -/
def vdwEnergy (r : Config (Fin n)) : ℝ :=
  ∑ p ∈ nonbonded P.graph, P.vanDerWaals p (bondLength r p)

/-- Sum of electrostatic interactions. -/
def electrostaticEnergy (r : Config (Fin n)) : ℝ :=
  ∑ p ∈ nonbonded P.graph, P.electrostatic p (bondLength r p)

/-- Total molecular mechanics potential. -/
def potential (r : Config (Fin n)) : ℝ :=
  stretchEnergy P r + bendEnergy P r + torsionEnergy P r + vdwEnergy P r + electrostaticEnergy P r

/-- Rigid motions preserve the total potential. -/
theorem potential_rigid (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (a : Vec) (r : Config (Fin n)) : potential P (rigid Q a r) = potential P r := by
  simp only [potential, stretchEnergy, bendEnergy, torsionEnergy, vdwEnergy, electrostaticEnergy,
    bondLength_rigid hQ, bondAngle_rigid hQ, dihedral_rigid hQ]

/-- Translation invariance gives zero net force. -/
theorem sum_force_eq_zero (r : Config (Fin n)) (hr : DifferentiableAt ℝ (potential P) r) :
    ∑ i, force (potential P) r i = 0 := by
  refine Equivariance.sum_force_eq_zero (V := potential P) (r := r) ?_ hr
  intro a s
  have he : rigid 1 a s = translate a s := by funext i; simp [rigid, translate, applyOrth]
  rw [← he]
  exact potential_rigid P (specialOrthogonalGroup (Fin 3) ℝ).one_mem a s

/-- Rotation invariance gives zero net torque. -/
theorem sum_torque_eq_zero (r : Config (Fin n)) (hr : DifferentiableAt ℝ (potential P) r) :
    ∑ i, crossProduct (r i) (force (potential P) r i) = 0 := by
  refine sum_torque_eq_zero_of_SO3 (V := potential P) (r := r) ?_ hr
  intro R hR s
  have he : rigid R 0 s = applyOrth R s := by funext i; simp [rigid, translate]
  rw [← he]
  exact potential_rigid P hR 0 s

/-- Stretching energy is nonnegative. -/
theorem stretchEnergy_nonneg (hk : ∀ p ∈ bonds P.graph, 0 ≤ P.stretchK p) (r : Config (Fin n)) :
    0 ≤ stretchEnergy P r :=
  Finset.sum_nonneg fun p hp => mul_nonneg (div_nonneg (hk p hp) (by norm_num)) (sq_nonneg _)

/-- Bending energy is nonnegative. -/
theorem bendEnergy_nonneg (hk : ∀ b ∈ bends P.graph, 0 ≤ P.bendK b) (r : Config (Fin n)) :
    0 ≤ bendEnergy P r :=
  Finset.sum_nonneg fun b hb => mul_nonneg (div_nonneg (hk b hb) (by norm_num)) (sq_nonneg _)

/-- Geometry realizing equilibrium lengths and angles. -/
structure AtRestGeometry (r : Config (Fin n)) : Prop where
  lengths : ∀ p ∈ bonds P.graph, bondLength r p = P.restLength p
  angles : ∀ b ∈ bends P.graph, bondAngle r b = P.restAngle b

/-- The rest geometry minimizes the harmonic energy. -/
theorem harmonic_equilibrium_global_min (r : Config (Fin n)) (h : AtRestGeometry P r)
    (hs : ∀ p ∈ bonds P.graph, 0 ≤ P.stretchK p) (hb : ∀ b ∈ bends P.graph, 0 ≤ P.bendK b) :
    stretchEnergy P r + bendEnergy P r = 0 ∧
    ∀ s, stretchEnergy P r + bendEnergy P r ≤ stretchEnergy P s + bendEnergy P s := by
  have z₁ : stretchEnergy P r = 0 :=
    Finset.sum_eq_zero fun p hp => by simp [h.lengths p hp, harmonic]
  have z₂ : bendEnergy P r = 0 :=
    Finset.sum_eq_zero fun b hb => by simp [h.angles b hb, harmonic]
  rw [z₁, z₂, zero_add]
  exact ⟨rfl, fun s => add_nonneg (stretchEnergy_nonneg P hs s) (bendEnergy_nonneg P hb s)⟩

/-- Simultaneous rest geometry minimises the full potential if each remaining
interaction also attains its minimum over accessible configurations there. -/
theorem potential_equilibrium_global_min (r : Config (Fin n)) (h : AtRestGeometry P r)
    (hs : ∀ p ∈ bonds P.graph, 0 ≤ P.stretchK p) (hb : ∀ b ∈ bends P.graph, 0 ≤ P.bendK b)
    (ht : ∀ d ∈ torsions P.graph, ∀ s, P.torsional d (dihedral r d) ≤ P.torsional d (dihedral s d))
    (hv : ∀ p ∈ nonbonded P.graph, ∀ s,
      P.vanDerWaals p (bondLength r p) ≤ P.vanDerWaals p (bondLength s p))
    (he : ∀ p ∈ nonbonded P.graph, ∀ s,
      P.electrostatic p (bondLength r p) ≤ P.electrostatic p (bondLength s p)) :
    ∀ s, potential P r ≤ potential P s := fun s =>
  add_le_add (add_le_add (add_le_add ((harmonic_equilibrium_global_min P r h hs hb).2 s)
    (Finset.sum_le_sum fun d hd => ht d hd s)) (Finset.sum_le_sum fun p hp => hv p hp s))
    (Finset.sum_le_sum fun p hp => he p hp s)

/-- Each edge outside a spanning tree closes its unique tree path.
The number of such chords agrees with the molecular graph cycle rank. -/
theorem spanningTree_chord_count [DecidableRel P.graph.Adj]
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hle : T ≤ P.graph) :
    (∀ i j, P.graph.Adj i j → ¬ T.Adj i j → ¬ (T ⊔ SimpleGraph.edge i j).IsAcyclic) ∧
    ((P.graph.edgeSet \ T.edgeSet).ncard : ℤ) =
      Chemlib.Structure.MolecularGraph.cycleRank P.graph := by
  constructor
  · intro i j hij hchord hacyclic
    exact ((SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp hacyclic).2
      (hT.connected i j)).elim hij.ne hchord
  have h₁ := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hle)
  have h₂ := hT.ncard_edgeSet_add_one
  have h₃ := SimpleGraph.card_connectedComponent_eq_one_iff.mpr (hT.connected.mono hle)
  rw [Nat.card_eq_fintype_card] at h₂ h₃
  rw [Chemlib.Structure.MolecularGraph.cycleRank, SimpleGraph.edgeFinset_card,
    Set.fintypeCard_eq_ncard, h₃]
  omega

/-- In a Z-matrix the atom of index i contributes min(i,3) entries:
length, bend and torsion as earlier reference atoms become available. -/
abbrev ZMatrixSlot (n : ℕ) := (i : Fin n) × Fin (min i.val 3)

private theorem card_slots (hn : 3 ≤ n) : Fintype.card (ZMatrixSlot n) = 3 * n - 6 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [ZMatrixSlot, Fintype.card_sigma, Fintype.card_fin]
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      _ = (∑ i : Fin (3 + m), min i.val 3) + min (3 + m) 3 :=
        Fin.sum_univ_castSucc (fun i : Fin ((3 + m) + 1) => min i.val 3)
      _ = _ := by omega

/-- Omitting specified redundant torsion entries removes exactly that many
slots from the Z-matrix count. The third slot at an atom is its torsion. -/
theorem zMatrixSlot_count (hn : 3 ≤ n) :
    Fintype.card (ZMatrixSlot n) = 3 * n - 6 ∧
    ∀ redundant : Finset {s : ZMatrixSlot n // s.2.val = 2},
      (redundant.map (Function.Embedding.subtype _))ᶜ.card = 3 * n - 6 - redundant.card := by
  refine ⟨card_slots hn, fun redundant => ?_⟩
  rw [Finset.card_compl, Finset.card_map, card_slots hn]

/-- Local regularity of the selected coordinate charts and scalar profiles. -/
structure RegularAt (r : Config (Fin n)) : Prop where
  lengths : ∀ p ∈ bonds P.graph, ContDiffAt ℝ ⊤ (fun s => bondLength s p) r
  angles : ∀ b ∈ bends P.graph, ContDiffAt ℝ ⊤ (fun s => bondAngle s b) r
  dihedrals : ∀ d ∈ torsions P.graph, ContDiffAt ℝ ⊤ (fun s => dihedral s d) r
  distances : ∀ p ∈ nonbonded P.graph, ContDiffAt ℝ ⊤ (fun s => bondLength s p) r
  torsional : ∀ d ∈ torsions P.graph, ContDiffAt ℝ ⊤ (P.torsional d) (dihedral r d)
  vdw : ∀ p ∈ nonbonded P.graph, ContDiffAt ℝ ⊤ (P.vanDerWaals p) (bondLength r p)
  charge : ∀ p ∈ nonbonded P.graph, ContDiffAt ℝ ⊤ (P.electrostatic p) (bondLength r p)

/-- Smoothness of the potential at a regular geometry. -/
theorem potential_smoothAt (r : Config (Fin n)) (h : RegularAt P r) :
    ContDiffAt ℝ ⊤ (potential P) r := by
  have hs : ContDiffAt ℝ ⊤ (stretchEnergy P) r := ContDiffAt.sum fun p hp =>
    contDiffAt_const.mul (((h.lengths p hp).sub contDiffAt_const).pow 2)
  have hb : ContDiffAt ℝ ⊤ (bendEnergy P) r := ContDiffAt.sum fun b hb =>
    contDiffAt_const.mul (((h.angles b hb).sub contDiffAt_const).pow 2)
  have ht : ContDiffAt ℝ ⊤ (torsionEnergy P) r :=
    ContDiffAt.sum fun d hd => (h.torsional d hd).comp r (h.dihedrals d hd)
  have hv : ContDiffAt ℝ ⊤ (vdwEnergy P) r :=
    ContDiffAt.sum fun p hp => (h.vdw p hp).comp r (h.distances p hp)
  have he : ContDiffAt ℝ ⊤ (electrostaticEnergy P) r :=
    ContDiffAt.sum fun p hp => (h.charge p hp).comp r (h.distances p hp)
  exact (((hs.add hb).add ht).add hv).add he

private theorem curvature_nonneg {f : ℝ → ℝ} (hm : IsLocalMin f 0) (hc : ContinuousAt f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hm.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 0] fun _ => f 0 :=
    Filter.EventuallyLE.antisymm hmax hm
  have hz := hconst.deriv.deriv_eq
  simp at hz
  linarith

/-- At a smooth local minimum the force on each atom vanishes.
The Hessian quadratic form, evaluated as the second derivative along each
Cartesian line at a twice differentiable site, is positive semidefinite. -/
theorem localMin_force_and_curvature (r : Config (Fin n)) (h : IsLocalMin (potential P) r)
    (hr : ContDiffAt ℝ 2 (potential P) r) :
    (∀ i, force (potential P) r i = 0) ∧
    ∀ v : Config (Fin n), 0 ≤ deriv (deriv fun t : ℝ => potential P (r + t • v)) 0 := by
  constructor
  · intro i
    funext k
    simp [force, grad, h.fderiv_eq_zero]
  · intro v
    let p (t : ℝ) := r + t • v
    have hp : ContinuousAt p 0 := by dsimp [p]; fun_prop
    have h0 : p 0 = r := by simp [p]
    have hm : IsLocalMin (potential P) (p 0) := h0.symm ▸ h
    apply curvature_nonneg (hm.comp_continuous hp)
    exact (h0.symm ▸ hr.continuousAt).comp hp

/-- A converged minimizing sequence in a basin attains its basin infimum at a
continuous limit in the interior. The neighbourhood permits a local minimum. -/
theorem localMin_of_minimizing_sequence (r : Config (Fin n)) (s : ℕ → Config (Fin n))
    {U : Set (Config (Fin n))} (hU : U ∈ 𝓝 r) (hb : BddBelow (potential P '' U))
    (hc : ContinuousAt (potential P) r) (hs : Filter.Tendsto s Filter.atTop (𝓝 r))
    (he : Filter.Tendsto (potential P ∘ s) Filter.atTop (𝓝 (sInf (potential P '' U)))) :
    IsLocalMin (potential P) r := by
  have heq := tendsto_nhds_unique (hc.tendsto.comp hs) he
  exact Filter.mem_of_superset hU fun x hx => heq ▸ csInf_le hb ⟨x, hx, rfl⟩

/-- The gradient in a bond length or bend angle is linear in its displacement. -/
theorem harmonic_hasDerivAt (k q₀ q : ℝ) :
    HasDerivAt (harmonic k q₀) (k * (q - q₀)) q := by
  have h := (((hasDerivAt_id' q).sub_const q₀).pow 2).const_mul (k / 2)
  convert h using 1
  · rfl
  norm_num
  ring

/-- The second derivative recovers the stretch or bend constant at every coordinate. -/
theorem harmonic_curvature (k q₀ q : ℝ) : deriv (deriv (harmonic k q₀)) q = k := by
  rw [show deriv (harmonic k q₀) = fun x => k * (x - q₀) from
    funext fun x => (harmonic_hasDerivAt k q₀ x).deriv]
  simp

/-- Away from rest the generalized force acts strictly against displacement. -/
theorem harmonic_restoring_force {k q₀ q : ℝ} (hk : 0 < k) (hq : q ≠ q₀) :
    -deriv (harmonic k q₀) q * (q - q₀) < 0 := by
  rw [(harmonic_hasDerivAt k q₀ q).deriv, neg_mul, mul_assoc, ← sq]
  exact neg_neg_of_pos (mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hq)))

/-- A 12-6 radial profile for the van der Waals term, used at positive separations. -/
def lennardJones (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- Completing the square separates the well depth from the radial energy penalty. -/
theorem lennardJones_gap (ε σ r : ℝ) :
    lennardJones ε σ r + ε = ε * (2 * (σ / r) ^ 6 - 1) ^ 2 := by
  unfold lennardJones
  ring

/-- At positive distance the radial gradient factors into a scale and a balance
between the attractive and repulsive terms. -/
theorem lennardJones_hasDerivAt (ε σ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (lennardJones ε σ)
      (24 * ε / r * (σ / r) ^ 6 * (1 - 2 * (σ / r) ^ 6)) r := by
  have h := (hasDerivAt_const r σ).div (hasDerivAt_id' r) hr.ne'
  have hd := ((h.pow 12).sub (h.pow 6)).const_mul (4 * ε)
  convert hd using 1
  · rfl
  norm_num
  ring

/-- The positive sixth root gives the stationary separation and its exact well
depth. Every other positive separation has strictly greater energy. -/
theorem lennardJones_unique_well {ε σ : ℝ} (he : 0 < ε) (hs : 0 < σ) :
    let d := (2 : ℝ) ^ ((6 : ℝ)⁻¹) * σ
    0 < d ∧ HasDerivAt (lennardJones ε σ) 0 d ∧ lennardJones ε σ d = -ε ∧
      ∀ r : ℝ, 0 < r → r ≠ d → -ε < lennardJones ε σ r := by
  intro d
  have hd : 0 < d := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hs
  have hpow : d ^ 6 = 2 * σ ^ 6 := by
    unfold d
    rw [mul_pow]
    congr 1
    simpa using Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 2 by norm_num)
      (show (6 : ℕ) ≠ 0 by decide)
  have hb : 2 * (σ / d) ^ 6 = 1 := by
    rw [div_pow, ← mul_div_assoc, ← hpow, div_self (pow_ne_zero _ hd.ne')]
  refine ⟨hd, ?_, ?_, ?_⟩
  · simpa [hb] using lennardJones_hasDerivAt ε σ hd
  · apply eq_neg_iff_add_eq_zero.mpr
    rw [lennardJones_gap, hb]
    ring
  · intro r hr hne
    have hn : 2 * (σ / r) ^ 6 - 1 ≠ 0 := by
      intro hz
      have h := sub_eq_zero.mp hz
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hr.ne'), one_mul, ← hpow] at h
      exact hne (le_antisymm
        (le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) hd.le h.ge)
        (le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) hr.le h.le))
    linarith only [lennardJones_gap ε σ r, mul_pos he (sq_pos_of_ne_zero hn)]

end

end FormalChem.ComputationalChemistry.MolecularMechanicsForceField
