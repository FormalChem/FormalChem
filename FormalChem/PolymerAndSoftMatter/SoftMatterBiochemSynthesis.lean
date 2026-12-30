module

public import FormalChem.PolymerAndSoftMatter.DLVOColloids
public import FormalChem.PolymerAndSoftMatter.DepletionInteraction
public import FormalChem.PolymerAndSoftMatter.ManningCondensation
public import FormalChem.PolymerAndSoftMatter.MarkHouwink
public import FormalChem.PolymerAndSoftMatter.PersistenceLength
public import FormalChem.PolymerAndSoftMatter.ReptationDynamics
public import FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium
public import FormalChem.PolymerAndSoftMatter.ZimmDynamics
public import FormalChem.Biochemistry.BisubstrateKinetics
public import FormalChem.Biochemistry.MembranePotentialGHK
public import FormalChem.Biochemistry.PhotosyntheticQuantumRequirement
public import FormalChem.Biochemistry.ScatchardAnalysis
public import FormalChem.Biochemistry.SequenceAlignmentOptimality

/-!
# Polymer conformation, transport and biochemical readout

## Physical scope

Colloid energies add at a common surface gap in a dilute sedimenting bath.
Each residue contributes one fixed contour increment. Sequence substitutions
leave this increment and persistence length unchanged. The rod estimate and
tube renewal law are compared at the same segment count. The dilute solution
limit uses the Zimm spectrum. The membrane passes a single monovalent counterion
whose free concentration follows Manning condensation. For the photon budget,
occupied sites supply the first substrate and rates refer to a common time interval.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis

open FormalChem.Biochemistry Filter
open scoped Topology

open DLVOColloids DepletionInteraction SedimentationEquilibrium in
/-- Below the DLVO threshold the combined attraction weakens with height and stays negative. -/
theorem stratified_attraction {a B κ R σ r n kT dm g x y : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hc : B < Real.exp 1 * a * κ)
    (hR : 0 < R) (hr : 2 * R < r) (hs : r < 2 * (R + σ))
    (hn : 0 < n) (ht : 0 < kT) (hm : 0 < dm) (hg : 0 < g) (hxy : x < y) :
    let U := fun z => DLVOColloids.potential a B κ (r - 2 * R) +
      DepletionInteraction.potential (kT * profile n kT dm g z) R σ r
    U x < U y ∧ U y < 0 := by
  have h := potential_neg (mul_pos ht (profile_pos (kT := kT) (dm := dm) (g := g)
    (z := y) hn)) hR hr.le hs
  have hp := mul_pos ht (profile_pos (kT := kT) (dm := dm) (g := g) (z := y) hn)
  have hv : 0 < overlapVolume (R + σ) r := by
    rw [DepletionInteraction.potential, neg_mul, neg_lt_zero] at h
    exact pos_of_mul_pos_right h hp.le
  refine ⟨add_lt_add_right ?_ _, add_neg (potential_neg_of_lt_critical ha hκ hc (sub_pos.mpr hr)) h⟩
  exact mul_lt_mul_of_pos_right
    (neg_lt_neg (mul_lt_mul_of_pos_left (profile_decay hn hm hg ht hxy) ht)) hv

open SequenceAlignmentOptimality PersistenceLength in
/-- An optimal edit script bounds the increase in mean squared end-to-end distance. -/
theorem edited_chain_size {A : Type*} (xs ys : List A) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    meanSquare (ys.length * b) p ≤ meanSquare ((xs.length + editDistance xs ys : ℕ) * b) p := by
  have length_bound {u v : List A} {n : ℕ} (h : EditScript u v n) :
      v.length ≤ u.length + n := by
    induction h with
    | done => simp
    | more e _ ih =>
      cases e <;> simp only [List.length_append, List.length_cons] at * <;> omega
  have h := length_bound (editDistance_isLeast xs ys).1
  exact (strictMono_length hp).monotoneOn (by rw [Set.mem_Ici]; positivity)
    (by rw [Set.mem_Ici]; positivity) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb.le)

open PersistenceLength ReptationDynamics in
/-- The cubic renewal law bounds the loss of squared extension from the rigid rod limit. -/
theorem extension_loss {N Ne a b p thermal friction : ℝ} (hn : 0 < N)
    (ha : 0 < a) (he : 0 < Ne) (hb : 0 < b) (hp : 0 < p) (ht : 0 < thermal)
    (hf : 0 < friction) (mesh : a ^ 2 = Ne * b ^ 2) :
    (N * b) ^ 2 - meanSquare (N * b) p ≤
      renewalTime N Ne a thermal friction * Real.pi ^ 2 * a ^ 2 * thermal /
        (3 * p * friction * b) := by
  have h := (rod_bounds (mul_pos hn hb) hp).1
  rw [le_div_iff₀ (sq_pos_of_pos (mul_pos hn hb))] at h
  rw [renewal_cubic ha he mesh]
  field_simp at h ⊢
  linarith

open ZimmDynamics MarkHouwink in
/-- The limiting log reduced viscosity has the Mark–Houwink slope fixed by coil size. -/
theorem dilute_log_viscosity (M : ZimmDynamics.ZimmDynamicsModel)
    {nu m mass avogadro : ℝ} (hu : 1 / 3 < nu) (hm : 0 < m) (hM : 0 < mass)
    (ha : 0 < avogadro) :
    let K := M.floryFactor avogadro nu * M.length ^ 3 / m ^ (3 * nu)
    Tendsto (fun c => Real.log ((solutionViscosity M.eta c avogadro (M.kB * M.T) mass
      (fun j => M.modeTime nu (mass / m) (j + 1)) - M.eta) / (M.eta * c)))
      (𝓝[>] 0) (𝓝 (Real.log K + viscosityExponent nu * Real.log mass)) := by
  have hk := div_pos (mul_pos (M.floryFactor_pos ha hu) (pow_pos M.length_pos 3))
    (Real.rpow_pos_of_pos hm (3 * nu))
  dsimp only
  rw [← log_viscosity hk hM]
  exact (M.mark_houwink hu hm hM avogadro).log
    (mul_pos hk (Real.rpow_pos_of_pos hM _)).ne'

open ManningCondensation MembranePotentialGHK in
/-- Above condensation, free cation density and reversal voltage lose bare-spacing dependence. -/
theorem condensed_voltage (a : Unit → Ion) (P : Unit → ℝ) (T : ℝ)
    {b L c : ℝ} (hb : 0 < b) (hl : b < L) (hp : 0 < P ()) (hz : (a ()).cation = true)
    (hi : (a ()).inside = c / b * (1 - condensedFraction 1 (L / b))) :
    voltage {()} a P T = T * Real.log ((a ()).outside / (c / L)) := by
  have hL := hb.trans hl
  rw [condensedFraction_monovalent_spacing L b hb hl, sub_sub_cancel] at hi
  have he : (a ()).inside = c / L := by rw [hi]; field_simp
  rw [singlePermeant_nernst () a P T hp, Ion.nernst, Ion.z, ite_eq_left hz, div_one, he]

open BisubstrateKinetics ScatchardAnalysis PhotosyntheticQuantumRequirement in
/-- A binding-limited carbon fixation rate imposes a lower bound on absorbed photon flux. -/
theorem bound_substrate_photons (d : Denominator) {c k f B n extra q : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hf : 0 < f) (hb : 0 < B) (hn : 0 < n)
    (hd : 0 < d.value (bound c k f) B)
    (budget : PhotonBudget (4 * initialRate n d (bound c k f) B) extra q) :
    8 / line n d (1 / B) (1 / bound c k f) + extra ≤ q := by
  rw [← reciprocal_rate d (bound_range hc hk hf).1 hb hn hd, one_div, div_inv_eq_mul]
  exact carbonPhotonRequirement rfl budget

end FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis
