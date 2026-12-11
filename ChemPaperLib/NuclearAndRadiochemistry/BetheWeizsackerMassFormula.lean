import ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-!
# The Bethe–Weizsäcker liquid-drop mass formula (CAT-NUC-005)

We use the spherical, globally parametrised model of Krane, *Introductory Nuclear
Physics* (1988), Ch. 3, in energy units with light speed one. We choose the
smooth Coulomb convention proportional to `Z²` used in `IsotopeAndStability`,
and pairing magnitude proportional to `1 / √A`. Shell, deformation and
residual neutron–proton corrections are outside this model.

The pairing contribution to binding is positive for even–even nuclei, negative
for odd–odd nuclei and zero at odd mass. The smooth binding parabola selects
the nearest *feasible* integer(s), including ties. Atomic-mass minimisation
also includes the neutron–hydrogen mass difference. Pairing splits the even-A
chain into two parabolas. At A = 8 the example below has smooth vertex 3,
but 2 and 4 both bind more strongly than 3, and 8 binds less strongly than 3.
Thus parity alone cannot order total binding or decide beta stability.

The peak and fusion/fission trends are for smooth binding per nucleon at a
fixed positive proton fraction, with continuously varying mass. They describe
binding differences for mass-conserving partitions, without a reaction-rate
or barrier model.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.BetheWeizsackerMassFormula

noncomputable section

open Set
open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-- Global liquid-drop coefficients. Their physical domain is specified by `ModelAssumptions`. -/
structure Coefficients where
  volume : ℝ
  surface : ℝ
  coulomb : ℝ
  asymmetry : ℝ
  pairing : ℝ

structure ModelAssumptions (c : Coefficients) : Prop where
  volume_pos : 0 < c.volume
  surface_pos : 0 < c.surface
  coulomb_pos : 0 < c.coulomb
  asymmetry_pos : 0 < c.asymmetry
  pairing_pos : 0 < c.pairing

/-- Radius in units of the constant radius scale. -/
def radius (A : ℝ) : ℝ := A ^ (1 / 3 : ℝ)

def smoothBinding (c : Coefficients) (A Z : ℝ) : ℝ :=
  c.volume * A - c.surface * radius A ^ 2 - c.coulomb * Z ^ 2 * A ^ (-(1 / 3 : ℝ)) -
    c.asymmetry * (A - 2 * Z) ^ 2 / A

def pairingTerm (c : Coefficients) (A Z : ℕ) : ℝ :=
  if Even A then
    if Even Z then c.pairing / Real.sqrt A else -(c.pairing / Real.sqrt A)
  else 0

def bindingEnergy (c : Coefficients) (A Z : ℕ) : ℝ :=
  smoothBinding c A Z + pairingTerm c A Z

/-- Atomic rest energy in the neutral-hydrogen convention (electron binding neglected). -/
def atomicMass (c : Coefficients) (mH mn : ℝ) (A Z : ℕ) : ℝ :=
  mH * Z + mn * ((A : ℝ) - Z) - bindingEnergy c A Z

def curvature (c : Coefficients) (A : ℝ) : ℝ :=
  4 * c.asymmetry / A + c.coulomb * A ^ (-(1 / 3 : ℝ))

def bindingVertex (c : Coefficients) (A : ℝ) : ℝ :=
  betaStableZ A c.coulomb c.asymmetry 0 0

theorem modelAssumptions_satisfiable : ∃ c, ModelAssumptions c :=
  ⟨⟨1, 1, 1, 1, 1⟩, ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

/-- Strict signs for the volume, surface, Coulomb prefactor, asymmetry
prefactor and even–even pairing shift at every positive mass. -/
theorem modelAssumptions_bridge {c : Coefficients} (h : ModelAssumptions c)
    {A : ℝ} (hA : 0 < A) :
    0 < c.volume * A ∧ 0 < c.surface * radius A ^ 2 ∧
    0 < c.coulomb * A ^ (-(1 / 3 : ℝ)) ∧ 0 < c.asymmetry / A ∧
    0 < c.pairing / Real.sqrt A :=
  ⟨mul_pos h.volume_pos hA, mul_pos h.surface_pos (sq_pos_of_pos (Real.rpow_pos_of_pos hA _)),
   mul_pos h.coulomb_pos (Real.rpow_pos_of_pos hA _), div_pos h.asymmetry_pos hA,
   div_pos h.pairing_pos (Real.sqrt_pos.2 hA)⟩

/-- Expanding the atomic mass defect recovers all five contributions. -/
theorem massDefect_five_terms (c : Coefficients) (mH mn : ℝ) (A Z : ℕ) :
    mH * Z + mn * ((A : ℝ) - Z) - atomicMass c mH mn A Z =
      c.volume * A - c.surface * radius A ^ 2 - c.coulomb * (Z : ℝ) ^ 2 *
      (A : ℝ) ^ (-(1 / 3 : ℝ)) - c.asymmetry * ((A : ℝ) - 2 * Z) ^ 2 / A +
      pairingTerm c A Z := by
  simp [atomicMass, bindingEnergy, smoothBinding]

private theorem curvature_pos {c : Coefficients} (h : ModelAssumptions c)
    {A : ℝ} (hA : 0 < A) : 0 < curvature c A :=
  add_pos (div_pos (mul_pos (by norm_num) h.asymmetry_pos) hA)
    (mul_pos h.coulomb_pos (Real.rpow_pos_of_pos hA _))

private theorem smooth_eq (c : Coefficients) (A Z : ℝ) :
    smoothBinding c A Z = c.volume * A - c.surface * radius A ^ 2 -
      bwMass A c.coulomb c.asymmetry 0 0 Z := by
  simp [smoothBinding, bwMass]
  ring

theorem smoothBinding_strictConcave {c : Coefficients} (h : ModelAssumptions c)
    {A : ℝ} (hA : 0 < A) : StrictConcaveOn ℝ univ (smoothBinding c A) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy s t hs ht hst
  have hm := (bwMass_strictConvex (mH := 0) (mn := 0) hA h.coulomb_pos h.asymmetry_pos).2
    hx hy hxy hs ht hst
  simp only [smul_eq_mul, smooth_eq] at *
  linarith only [hm, congrArg (· * (c.volume * A - c.surface * radius A ^ 2)) hst]

theorem smoothBinding_vertex_gap {c : Coefficients} (h : ModelAssumptions c)
    {A : ℝ} (hA : 0 < A) (Z : ℝ) :
    smoothBinding c A (bindingVertex c A) - smoothBinding c A Z =
      curvature c A * (Z - bindingVertex c A) ^ 2 := by
  simp only [smooth_eq, sub_sub_sub_cancel_left]
  exact bwMass_sub_betaStableZ hA h.coulomb_pos h.asymmetry_pos Z

/-- Nearest is relative to the physical charge lattice; equal distances allow ties. -/
theorem smoothBinding_integer_max_iff {c : Coefficients} (h : ModelAssumptions c)
    {A z : ℕ} (hA : 0 < A) :
    (z ≤ A ∧ ∀ w : ℕ, w ≤ A → smoothBinding c A w ≤ smoothBinding c A z) ↔
    (z ≤ A ∧ ∀ w : ℕ, w ≤ A → |(z : ℝ) - bindingVertex c A| ≤ |(w : ℝ) - bindingVertex c A|) := by
  have hp : 0 < (A : ℝ) := by exact_mod_cast hA
  have pair (w : ℕ) : smoothBinding c A w ≤ smoothBinding c A z ↔
      |(z : ℝ) - bindingVertex c A| ≤ |(w : ℝ) - bindingVertex c A| := by
    rw [← sub_le_sub_iff_left (smoothBinding c A (bindingVertex c A)),
      smoothBinding_vertex_gap h hp, smoothBinding_vertex_gap h hp,
      mul_le_mul_iff_right₀ (curvature_pos h hp), sq_le_sq]
  exact and_congr_right fun _ => ⟨fun H w hw => (pair w).mp (H w hw),
    fun H w hw => (pair w).mpr (H w hw)⟩

/-- The neutron count is A − Z. Odd mass gives unlike parities and zero pairing. -/
theorem pairing_isobar_branches (c : Coefficients) {A Z : ℕ} (hz : Z ≤ A) :
    (Even Z ∧ Even (A - Z) → pairingTerm c A Z = c.pairing / Real.sqrt A) ∧
    (Odd Z ∧ Odd (A - Z) → pairingTerm c A Z = -(c.pairing / Real.sqrt A)) ∧
    (Odd A → pairingTerm c A Z = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hz', hn⟩
    have ha : Even A := Nat.add_sub_cancel' hz ▸ hz'.add hn
    simp [pairingTerm, ha, hz']
  · rintro ⟨hz', hn⟩
    have ha : Even A := Nat.add_sub_cancel' hz ▸ hz'.add_odd hn
    simp [pairingTerm, ha, Nat.not_even_iff_odd.mpr hz']
  · intro ha
    simp [pairingTerm, Nat.not_even_iff_odd.mpr ha]

/-- An exact discrete optimum criterion including the competition between branches. -/
theorem pairedBinding_integer_max_iff {c : Coefficients} (h : ModelAssumptions c)
    {A z : ℕ} (hA : 0 < A) :
    (z ≤ A ∧ ∀ w : ℕ, w ≤ A → bindingEnergy c A w ≤ bindingEnergy c A z) ↔
    (z ≤ A ∧ ∀ w : ℕ, w ≤ A →
      curvature c A * (((z : ℝ) - bindingVertex c A) ^ 2 - ((w : ℝ) - bindingVertex c A) ^ 2)
        ≤ pairingTerm c A z - pairingTerm c A w) := by
  have hp : 0 < (A : ℝ) := by exact_mod_cast hA
  apply and_congr_right
  intro _
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  simp only [bindingEnergy, mul_sub, ← smoothBinding_vertex_gap h hp]
  constructor <;> intro H <;> linarith

theorem evenEven_beats_oddOdd_iff (c : Coefficients) {A e o : ℕ}
    (hA : Even A) (he : Even e) (ho : Odd o) :
    bindingEnergy c A o < bindingEnergy c A e ↔
    smoothBinding c A o - smoothBinding c A e < 2 * (c.pairing / Real.sqrt A) := by
  simp only [bindingEnergy, pairingTerm, hA, he, Nat.not_even_iff_odd.mpr ho, ite_true, ite_false]
  constructor <;> intro H <;> linarith

/-- A single even-mass chain refutes global concavity, smooth rounding with pairing,
and unconditional dominance of all even–even isobars over all odd–odd ones. -/
theorem pairing_counterexample :
    let c : Coefficients := ⟨1, 1, 1 / 3, 1, 2 * Real.sqrt 8⟩
    ModelAssumptions c ∧ bindingVertex c 8 = 3 ∧
      bindingEnergy c 8 3 < bindingEnergy c 8 2 ∧ bindingEnergy c 8 3 < bindingEnergy c 8 4 ∧
      bindingEnergy c 8 8 < bindingEnergy c 8 3 := by
  intro c
  have hr : radius 8 = 2 := by
    unfold radius
    rw [one_div, show (8 : ℝ) = 2 ^ 3 by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 2)
      (by decide : 3 ≠ 0)
  have hi : (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 2⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← hr]; rfl
  have hs : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨⟨by norm_num [c], by norm_num [c], by norm_num [c], by norm_num [c],
    by dsimp [c]; positivity⟩, ?_⟩
  norm_num [c, bindingVertex, betaStableZ, bindingEnergy, smoothBinding, pairingTerm, hr, hi,
    hs.ne', Nat.even_iff]

/-- Actual atomic-mass comparison uses the mass vertex with unequal constituent
masses and subtracts the pairing shift. The volume and surface terms cancel. -/
theorem atomicMass_valley_difference {c : Coefficients} (h : ModelAssumptions c)
    (mH mn : ℝ) {A : ℕ} (hA : 0 < A) (z w : ℕ) :
    let v := betaStableZ A c.coulomb c.asymmetry mH mn
    atomicMass c mH mn A z - atomicMass c mH mn A w =
      curvature c A * (((z : ℝ) - v) ^ 2 - ((w : ℝ) - v) ^ 2) -
        (pairingTerm c A z - pairingTerm c A w) := by
  intro v
  have hp : 0 < (A : ℝ) := by exact_mod_cast hA
  dsimp only [v, curvature]
  rw [mul_sub, ← bwMass_sub_betaStableZ hp h.coulomb_pos h.asymmetry_pos,
    ← bwMass_sub_betaStableZ hp h.coulomb_pos h.asymmetry_pos]
  unfold atomicMass bindingEnergy smoothBinding bwMass
  ring

/-- Smooth binding per nucleon on the ray Z = x A. -/
def specificBinding (c : Coefficients) (x A : ℝ) : ℝ := smoothBinding c A (x * A) / A

/-- Critical mass for a fixed nonzero charge fraction. -/
def peakMass (c : Coefficients) (x : ℝ) : ℝ := c.surface / (2 * (c.coulomb * x ^ 2))

private theorem radius_cube {A : ℝ} (hA : 0 < A) : radius A ^ 3 = A := by
  simpa [radius, one_div] using Real.rpow_inv_natCast_pow hA.le (by decide : 3 ≠ 0)

theorem specificBinding_eq {A : ℝ} (hA : 0 < A) (c : Coefficients) (x : ℝ) :
    specificBinding c x A = c.volume - c.surface / radius A -
      c.coulomb * x ^ 2 * radius A ^ 2 - c.asymmetry * (1 - 2 * x) ^ 2 := by
  unfold specificBinding smoothBinding
  rw [Real.rpow_neg hA.le]
  have hr : 0 < radius A := Real.rpow_pos_of_pos hA _
  change (c.volume * A - c.surface * radius A ^ 2 -
    c.coulomb * (x * A) ^ 2 * (radius A)⁻¹ - c.asymmetry * (A - 2 * (x * A)) ^ 2 / A) / A = _
  generalize he : radius A = r at *
  have hc := he ▸ radius_cube hA
  rw [← hc]
  field_simp [hr.ne']

private theorem specificBinding_deriv {c : Coefficients} {x A : ℝ} (hA : 0 < A) :
    HasDerivAt (specificBinding c x)
      ((c.surface - 2 * (c.coulomb * x ^ 2) * A) / (3 * A * radius A)) A := by
  let r := radius A
  have hr : 0 < r := Real.rpow_pos_of_pos hA _
  have hd : HasDerivAt radius (r / (3 * A)) A := by
    convert (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hA.ne')) using 1
    · rfl
    · rw [Real.rpow_sub hA, Real.rpow_one]
      dsimp [r, radius]
      ring
  have hf := (((hasDerivAt_const A c.volume).sub
    ((hasDerivAt_const A c.surface).div hd hr.ne')).sub
    ((hd.pow 2).const_mul (c.coulomb * x ^ 2))).sub_const (c.asymmetry * (1 - 2 * x) ^ 2)
  apply HasDerivAt.congr_of_eventuallyEq _ (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hA)
    (fun y hy => specificBinding_eq hy c x))
  convert hf using 1
  dsimp only [Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat]
  change (c.surface - 2 * (c.coulomb * x ^ 2) * A) / (3 * A * r) = _
  rw [show radius A = r from rfl]
  have hc : r ^ 3 = A := radius_cube hA
  rw [← hc]
  field_simp [hr.ne', hA.ne']
  ring

private theorem chargeFactor_pos {c : Coefficients} (h : ModelAssumptions c)
    {x : ℝ} (hx : 0 < x) : 0 < 2 * (c.coulomb * x ^ 2) :=
  mul_pos (by norm_num) (mul_pos h.coulomb_pos (sq_pos_of_pos hx))

theorem specificBinding_strictMono_below_peak {c : Coefficients} (h : ModelAssumptions c)
    {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (specificBinding c x) (Ioc 0 (peakMass c x)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun A hA =>
    (specificBinding_deriv hA.1).continuousAt.continuousWithinAt)
  intro A hA
  rw [interior_Ioc] at hA
  rw [(specificBinding_deriv hA.1).deriv]
  apply div_pos _ (mul_pos (mul_pos (by norm_num) hA.1) (Real.rpow_pos_of_pos hA.1 _))
  exact sub_pos.mpr (mul_comm A _ ▸ (lt_div_iff₀ (chargeFactor_pos h hx)).mp hA.2)

theorem specificBinding_strictAnti_above_peak {c : Coefficients} (h : ModelAssumptions c)
    {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (specificBinding c x) (Ici (peakMass c x)) := by
  have hp := div_pos h.surface_pos (chargeFactor_pos h hx)
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun A hA =>
    (specificBinding_deriv (hp.trans_le hA)).continuousAt.continuousWithinAt)
  intro A hA
  rw [interior_Ici] at hA
  have hpos := hp.trans hA
  rw [(specificBinding_deriv hpos).deriv]
  apply div_neg_of_neg_of_pos _ (mul_pos (mul_pos (by norm_num) hpos) (Real.rpow_pos_of_pos hpos _))
  exact sub_neg.mpr (mul_comm A _ ▸ (div_lt_iff₀ (chargeFactor_pos h hx)).mp hA)

theorem specificBinding_unique_peak {c : Coefficients} (h : ModelAssumptions c)
    {x A : ℝ} (hx : 0 < x) (hA : 0 < A) :
    specificBinding c x A ≤ specificBinding c x (peakMass c x) ∧
      (specificBinding c x A = specificBinding c x (peakMass c x) ↔ A = peakMass c x) := by
  have hp : 0 < peakMass c x := div_pos h.surface_pos (chargeFactor_pos h hx)
  rcases lt_trichotomy A (peakMass c x) with hlt | heq | hgt
  · have hs := specificBinding_strictMono_below_peak h hx ⟨hA, hlt.le⟩ ⟨hp, le_rfl⟩ hlt
    exact ⟨hs.le, iff_of_false hs.ne hlt.ne⟩
  · simp [heq]
  · have hs := specificBinding_strictAnti_above_peak h hx (show peakMass c x ≤ peakMass c x from le_rfl)
      hgt.le hgt
    exact ⟨hs.le, iff_of_false hs.ne hgt.ne'⟩

/-- At fixed proton fraction fusion gains binding if the whole system is below
the peak; splitting gains binding if both parts are already above the peak. -/
theorem fusion_fission_binding_trends {c : Coefficients} (h : ModelAssumptions c)
    {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    let B := fun A => smoothBinding c A (x * A)
    (a + b ≤ peakMass c x → B a + B b < B (a + b)) ∧
    (peakMass c x ≤ a → peakMass c x ≤ b → B (a + b) < B a + B b) := by
  intro B
  have total := add_pos ha hb
  have law (A : ℝ) (hA : 0 < A) : B A = A * specificBinding c x A := by
    dsimp [B, specificBinding]
    field_simp
  rw [law a ha, law b hb, law _ total, add_mul]
  have ha' : a < a + b := lt_add_of_pos_right _ hb
  have hb' : b < a + b := lt_add_of_pos_left _ ha
  constructor
  · intro hsum
    have inc := specificBinding_strictMono_below_peak h hx
    exact add_lt_add (mul_lt_mul_of_pos_left (inc ⟨ha, ha'.le.trans hsum⟩ ⟨total, hsum⟩ ha') ha)
      (mul_lt_mul_of_pos_left (inc ⟨hb, hb'.le.trans hsum⟩ ⟨total, hsum⟩ hb') hb)
  · intro hpa hpb
    have dec := specificBinding_strictAnti_above_peak h hx
    exact add_lt_add (mul_lt_mul_of_pos_left (dec hpa (hpa.trans ha'.le) ha') ha)
      (mul_lt_mul_of_pos_left (dec hpb (hpb.trans hb'.le) hb') hb)

end

end ChemPaperLib.NuclearAndRadiochemistry.BetheWeizsackerMassFormula
