module

public import FormalChem.Kinetics.OscillatoryInstability.ReturnMap

/-!
# Periodic orbits near onset and their transverse multiplier

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Kinetics.OscillatoryInstability

open Chemlib.Dynamics FormalChem.Dynamics Brusselator Set Filter Topology
open scoped NNReal

open PoincareBendixson LaSalle BendixsonDulac

variable {A B : ℝ}

/-- Scaled rotation coordinates for B = 1 + A² + e². -/
def scaled (A e : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1-A)/e, -A*((z.1-A)+(z.2-(1+A^2+e^2)/A))/e)

private def physical (A e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (A+e*p.1,(1+A^2+e^2)/A-e*p.1-e*p.2/A)

private theorem scaled_physical (hA : 0 < A) {e : ℝ} (he : 0 < e) (p : ℝ × ℝ) :
    scaled A e (physical A e p) = p := by
  apply Prod.ext <;> dsimp [scaled,physical] <;> field_simp <;> ring

private theorem physical_scaled (hA : 0 < A) {e : ℝ} (he : 0 < e) (p : ℝ × ℝ) :
    physical A e (scaled A e p) = p := by
  apply Prod.ext <;> dsimp [scaled,physical] <;> field_simp <;> ring

private def quadraticTerm (A x y : ℝ) := (1/A-A)*x^2-2*x*y
private def cubicTerm (A x y : ℝ) := x-x^3-x^2*y/A

private def scaledVelocity (A e : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-A*z.2+e*quadraticTerm A z.1 z.2+e^2*cubicTerm A z.1 z.2+e^3*z.1^2/A,A*z.1)

private theorem scaled_derivative {e : ℝ} (hA : 0 < A) (he : 0 < e)
    {z : ℝ → ℝ × ℝ} {t : ℝ} {J : Set ℝ}
    (hd : HasDerivWithinAt z (velocity A (1 + A ^ 2 + e ^ 2) (z t)) J t) :
    HasDerivWithinAt (fun s => scaled A e (z s)) (scaledVelocity A e (scaled A e (z t))) J t := by
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  apply (((dx.sub_const A).div_const e).prodMk
    ((((dx.sub_const A).add (dy.sub_const ((1+A^2+e^2)/A))).const_mul
        (-A)).div_const e)).congr_deriv
  apply Prod.ext <;> dsimp [scaled, scaledVelocity, velocity, field, quadraticTerm,
      cubicTerm] <;> field_simp <;> ring

/-! Write B−Bc=e² and divide both rotation coordinates by e. In these
coordinates the leading field is pure rotation. Adding homogeneous cubic
and quartic corrections to the squared radius cancels angle-dependent
terms through order e² in its time derivative. -/

/-- Correct the Euclidean squared radius through weight four. The cubic
and quartic corrections remove the angular variation of its derivative. -/
private def third (A x y : ℝ) :=
  -4/(3*A)*x^3 - 2*(1/A-A)/A*x^2*y - 4*(1/A-A)/(3*A)*y^3

private def fourth (A x y : ℝ) :=
  let h := 1/A-A
  let m := (-6-4*h/A)/8
  let c := -(6-4*h^2)/(2*A^2)
  (-x*y/A) + ((m+2+4*h/A)/A)*x^3*y + c*x^2*y^2 - m/A*x*y^3 + c/2*y^4

/-- Squared radius with cubic and quartic corrections. -/
@[no_expose] def correctedRadiusSq (A e : ℝ) (z : ℝ × ℝ) :=
  radiusSq z + e*third A z.1 z.2 + e^2*fourth A z.1 z.2

private def thirdX (A x y : ℝ) := -4/A*x^2-4*(1/A-A)/A*x*y
private def thirdY (A x y : ℝ) := -2*(1/A-A)/A*x^2-4*(1/A-A)/A*y^2

private def fourthX (A x y : ℝ) :=
  let h := 1/A-A
  let m := (-6-4*h/A)/8
  let c := -(6-4*h^2)/(2*A^2)
  (-y/A) + 3*((m+2+4*h/A)/A)*x^2*y + 2*c*x*y^2 - m/A*y^3

private def fourthY (A x y : ℝ) :=
  let h := 1/A-A
  let m := (-6-4*h/A)/8
  let c := -(6-4*h^2)/(2*A^2)
  (-x/A) + ((m+2+4*h/A)/A)*x^3 + 2*c*x^2*y - 3*m/A*x*y^2 + 2*c*y^3

/-- Scaled rate of change of the corrected squared radius. -/
@[no_expose] def normalizedRate (A e : ℝ) (z : ℝ × ℝ) :=
  let x := z.1
  let y := z.2
  let q := quadraticTerm A x y
  let c := cubicTerm A x y
  radiusSq z + 2*firstLyapunov A*(radiusSq z)^2 +
    e*(2*x*(x^2/A)+thirdX A x y*c+fourthX A x y*q) +
    e^2*(thirdX A x y*(x^2/A)+fourthX A x y*c) + e^3*fourthX A x y*(x^2/A)

private theorem corrected_rate_identity (hA : 0 < A) (e : ℝ) (z : ℝ × ℝ) :
    let w := scaledVelocity A e z
    (2*z.1+e*thirdX A z.1 z.2+e^2*fourthX A z.1 z.2)*w.1 +
    (2*z.2+e*thirdY A z.1 z.2+e^2*fourthY A z.1 z.2)*w.2 = e^2*normalizedRate A e z := by
  dsimp [scaledVelocity,normalizedRate,radiusSq,thirdX,thirdY,fourthX,fourthY,
    quadraticTerm,cubicTerm]
  rw [firstLyapunov_value hA]
  field_simp
  ring

private theorem directional_corrected (A e : ℝ) (z w : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => correctedRadiusSq A e (z+t • w))
      ((2*z.1+e*thirdX A z.1 z.2+e^2*fourthX A z.1 z.2)*w.1 +
       (2*z.2+e*thirdY A z.1 z.2+e^2*fourthY A z.1 z.2)*w.2) 0 := by
  have diff : DifferentiableAt ℝ (fun t : ℝ => correctedRadiusSq A e (z+t • w)) 0 := by
    unfold correctedRadiusSq radiusSq third fourth
    fun_prop
  apply diff.hasDerivAt.congr_deriv
  dsimp [correctedRadiusSq,radiusSq,third,fourth,thirdX,thirdY,fourthX,fourthY]
  simp (disch := fun_prop) [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_div_const]
  ring

private theorem corrected_derivative (hA : 0 < A) (e : ℝ)
    {z : ℝ → ℝ × ℝ} {t : ℝ} {J : Set ℝ} (hd : HasDerivWithinAt z (scaledVelocity A e (z t)) J t) :
    HasDerivWithinAt (fun s => correctedRadiusSq A e (z s)) (e^2*normalizedRate A e (z t)) J t := by
  have diff : Differentiable ℝ (correctedRadiusSq A e) := by
    unfold correctedRadiusSq radiusSq third fourth
    fun_prop
  let w := scaledVelocity A e (z t)
  have d := (diff (z t)).hasFDerivAt
  have line := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add (z t)
  have line' : HasDerivAt (fun u : ℝ => z t + u • w) w 0 := by simpa using line
  have along : HasDerivAt (fun u : ℝ => correctedRadiusSq A e (z t+u • w))
      (fderiv ℝ (correctedRadiusSq A e) (z t) w) 0 :=
    d.comp_hasDerivAt_of_eq (f := fun u : ℝ => z t+u • w) 0 line' (by simp)
  exact (d.comp_hasDerivWithinAt t hd).congr_deriv ((along.unique
    (directional_corrected A e (z t) w)).trans (corrected_rate_identity hA e (z t)))

/-- The corrected radius satisfies the local amplitude equation. -/
theorem local_amplitude_equation (hA : 0 < A) {e : ℝ} (he : 0 < e) {z : ℝ → ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt z (velocity A (1 + A ^ 2 + e ^ 2) (z t)) t) :
    HasDerivAt (fun s => correctedRadiusSq A e (scaled A e (z s)))
      (e^2*normalizedRate A e (scaled A e (z t))) t :=
  hasDerivWithinAt_univ.mp (corrected_derivative hA e (scaled_derivative hA he hd.hasDerivWithinAt))

private theorem radius_controls_norm (z : ℝ × ℝ) : ‖z‖^2 ≤ radiusSq z := by
  rw [Prod.norm_def]
  rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨e,_⟩ | ⟨e,_⟩ <;>
    rw [e, Real.norm_eq_abs, sq_abs] <;> unfold radiusSq <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

private def sectionEnergy (A e r : ℝ) := correctedRadiusSq A e (0,-r)

private theorem section_order (A H c : ℝ) (hc : 0 < c) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ r ∈ Icc 0 H,
      (sectionEnergy A e c ≤ sectionEnergy A e r ↔ c ≤ r) ∧
      (sectionEnergy A e r ≤ sectionEnergy A e c ↔ r ≤ c) := by
  let v := 4*(1/A-A)/(3*A)
  let w := -(6-4*(1/A-A)^2)/(4*A^2)
  let coef := fun p : ℝ × ℝ => p.2+c + p.1*v*(p.2^2+p.2*c+c^2) +
    p.1^2*w*(p.2+c)*(p.2^2+c^2)
  have cont : Continuous coef := by unfold coef; fun_prop
  have pos : ∀ᶠ e in 𝓝 (0:ℝ), ∀ r ∈ Icc 0 H, 0 < coef (e,r) :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun r hr =>
      cont.continuousAt.tendsto.eventually (Ioi_mem_nhds (show 0 < coef (0,r) by
        simpa [coef] using add_pos_of_nonneg_of_pos hr.1 hc)))
  filter_upwards [pos] with e he
  intro r hr
  have fac : sectionEnergy A e r-sectionEnergy A e c = (r-c)*coef (e,r) := by
    dsimp [sectionEnergy,correctedRadiusSq,radiusSq,third,fourth,coef,v,w]
    ring
  constructor
  · rw [← sub_nonneg (a := sectionEnergy A e r), fac, mul_nonneg_iff_of_pos_right (he r hr),
      sub_nonneg]
  · rw [← sub_nonpos (a := sectionEnergy A e r),fac]
    exact ⟨fun v => sub_nonpos.mp (nonpos_of_mul_nonpos_left v (he r hr)),
      fun v => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v) (he r hr).le⟩

private def amplitudeBand (A e l h H : ℝ) : Set (ℝ × ℝ) :=
  {z | ‖z‖ ≤ H ∧ sectionEnergy A e l ≤ correctedRadiusSq A e z ∧
    correctedRadiusSq A e z ≤ sectionEnergy A e h}

private theorem band_compact (A e l h H : ℝ) : IsCompact (amplitudeBand A e l h H) := by
  have cc : Continuous (correctedRadiusSq A e) := by
      unfold correctedRadiusSq radiusSq third fourth; fun_prop
  exact (isCompact_closedBall (0 : ℝ × ℝ) H).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const cc).inter (isClosed_le cc continuous_const)))
    (fun z hz => by simpa using hz.1)

private theorem band_estimates (A a l h b : ℝ) (ha : 0 < a) (hal : a < l) (hlh : l < h)
    (hhb : h < b)
    (growth : 0 < l ^ 2 + 2 * firstLyapunov A * (l ^ 2) ^ 2)
    (decay : h ^ 2 + 2 * firstLyapunov A * (h ^ 2) ^ 2 < 0) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ z ∈ amplitudeBand A e l h (b+1),
      (correctedRadiusSq A e z = sectionEnergy A e l → 0 < normalizedRate A e z) ∧
      (correctedRadiusSq A e z = sectionEnergy A e h → normalizedRate A e z < 0) ∧
      (a^2 < radiusSq z ∧ radiusSq z < b^2 ∧ ‖z‖ < b+1) := by
  let W := fun p : ℝ × (ℝ × ℝ) => correctedRadiusSq A p.1 p.2
  let L := fun p : ℝ × (ℝ × ℝ) => sectionEnergy A p.1 l
  let U := fun p : ℝ × (ℝ × ℝ) => sectionEnergy A p.1 h
  let G := fun p : ℝ × (ℝ × ℝ) => normalizedRate A p.1 p.2
  let R := fun p : ℝ × (ℝ × ℝ) => radiusSq p.2
  have cw : Continuous W := by unfold W correctedRadiusSq radiusSq third fourth; fun_prop
  have cl : Continuous L := by
      unfold L sectionEnergy correctedRadiusSq radiusSq third fourth; fun_prop
  have cu : Continuous U := by
      unfold U sectionEnergy correctedRadiusSq radiusSq third fourth; fun_prop
  have cg : Continuous G := by
    unfold G normalizedRate radiusSq thirdX fourthX quadraticTerm cubicTerm
    fun_prop
  have cr : Continuous R := by unfold R radiusSq; fun_prop
  let Good := {p : ℝ × (ℝ × ℝ) | (W p ≠ L p ∨ 0 < G p) ∧ (W p ≠ U p ∨ G p < 0) ∧
    (W p < L p ∨ U p < W p ∨ (a^2 < R p ∧ R p < b^2 ∧ ‖p.2‖ < b+1))}
  have op : IsOpen Good := by
    unfold Good
    exact ((isOpen_ne_fun cw cl).union (isOpen_lt (continuous_const (y := (0:ℝ))) cg)).inter
      (((isOpen_ne_fun cw cu).union (isOpen_lt cg (continuous_const (y := (0:ℝ))))).inter
      ((isOpen_lt cw cl).union ((isOpen_lt cu cw).union ((isOpen_lt (continuous_const
          (y := a^2)) cr).inter
      ((isOpen_lt cr (continuous_const (y := b^2))).inter (isOpen_lt (continuous_snd
          (X := ℝ) (Y := ℝ × ℝ)).norm (continuous_const (y := b+1))))))))
  have base (z : ℝ × ℝ) : ((0:ℝ),z) ∈ Good := by
    change (_ ∨ _) ∧ (_ ∨ _) ∧ (_ ∨ _ ∨ _)
    simp only [W,L,U,G,R,correctedRadiusSq,sectionEnergy,normalizedRate,zero_mul,
      zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),add_zero]
    have sq (r : ℝ) : radiusSq (0,-r) = r^2 := by simp [radiusSq]
    rw [sq,sq]
    refine ⟨or_iff_not_imp_left.mpr (fun e => by rw [not_not] at e; rwa [e]),
      or_iff_not_imp_left.mpr (fun e => by rw [not_not] at e; rwa [e]), ?_⟩
    by_cases lo : radiusSq z < l^2
    · exact Or.inl lo
    by_cases hi : h^2 < radiusSq z
    · exact Or.inr (Or.inl hi)
    have low := lt_of_lt_of_le (pow_lt_pow_left₀ hal ha.le (by decide : 2 ≠ 0)) (le_of_not_gt lo)
    have high := lt_of_le_of_lt (le_of_not_gt hi) (pow_lt_pow_left₀ hhb
        ((ha.trans hal).trans hlh).le (by decide : 2 ≠ 0))
    exact Or.inr (Or.inr ⟨low,high,by nlinarith [radius_controls_norm z, norm_nonneg z]⟩)
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) (b+1), (e,z) ∈ Good :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually (fun z _ =>
        op.mem_nhds (base z))
  filter_upwards [ev] with e hev
  intro z hz
  obtain ⟨hn,lo,hi⟩ := hz
  obtain ⟨g,d,s⟩ := hev z (by simpa using hn)
  exact ⟨fun eq => g.resolve_left (not_not.mpr eq),fun eq => d.resolve_left (not_not.mpr eq),
    (s.resolve_left lo.not_gt).resolve_left hi.not_gt⟩

private theorem local_periodic_band (hA : 0 < A) {a l h b : ℝ} (ha : 0 < a) (hal : a < l)
    (hlh : l < h) (hhb : h < b) (growth : 0 < l ^ 2 + 2 * firstLyapunov A * (l ^ 2) ^ 2)
    (decay : h ^ 2 + 2 * firstLyapunov A * (h ^ 2) ^ 2 < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ γ T, IsPeriodicOrbit (velocity A (1+A^2+e^2)) γ T ∧
      ∀ t, a^2 < radiusSq (scaled A e (γ t)) ∧ radiusSq (scaled A e (γ t)) < b^2 := by
  have lp := ha.trans hal
  have hp := lp.trans hlh
  filter_upwards [(band_estimates A a l h b ha hal hlh hhb growth decay).filter_mono
      nhdsWithin_le_nhds,
    (section_order A (b+1) l lp).filter_mono nhdsWithin_le_nhds,
    (section_order A (b+1) h hp).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with e est lower upper (he : 0 < e)
  let B := 1+A^2+e^2
  let D := amplitudeBand A e l h (b+1)
  let K := physical A e '' D
  have iffK (x : ℝ × ℝ) : x ∈ K ↔ scaled A e x ∈ D := by
    constructor
    · rintro ⟨p,hp,rfl⟩
      rwa [scaled_physical hA he]
    · intro hx
      exact ⟨_,hx,physical_scaled hA he x⟩
  have hK : IsCompact K := (band_compact ..).image (by unfold physical; fun_prop)
  obtain ⟨F,k,L,eq,lip,bound⟩ := bounded_extension hK A B
  obtain ⟨m⟩ := complete_model lip bound
  have inv : IsForwardInvariant m.flow K := by
    intro T hT x hx
    let z := fun t => m.flow t x
    let u := fun t => scaled A e (z t)
    have cz : Continuous z := m.flow.continuous continuous_id continuous_const
    have cu : Continuous u := by unfold u scaled; fun_prop
    have cc : IsClosed ((z ⁻¹' K) ∩ Icc 0 T) := (hK.isClosed.preimage cz).inter isClosed_Icc
    apply cc.Icc_subset_of_forall_mem_nhdsWithin (by simpa [z] using hx) _ (right_mem_Icc.mpr hT)
    rintro t ⟨ht,_⟩
    have mem := (iffK (z t)).1 ht
    have ⟨ins,out,_,_,hn⟩ := est (u t) mem
    have d := local_amplitude_equation hA he ((m.solves x t).congr_deriv (eq ht))
    have dir : HasDerivWithinAt (fun s => correctedRadiusSq A e (u s))
        (e^2*normalizedRate A e (u t)) (Ioi t) t := d.hasDerivWithinAt
    have el := stays_above dir mem.2.1 (fun et => mul_pos (sq_pos_of_pos he) (ins et.symm))
    have eu := stays_above dir.neg (neg_le_neg mem.2.2) (fun et =>
      neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos he) (out (neg_injective et.symm))))
    have en : ∀ᶠ s in 𝓝[>] t, ‖u s‖ < b+1 := (cu.norm.continuousAt.eventually_lt_const
        hn).filter_mono nhdsWithin_le_nhds
    filter_upwards [en,el,eu] with s n' l' u'
    exact (iffK _).2 ⟨n'.le,l',neg_le_neg_iff.mp u'⟩
  have reg (p : ℝ × ℝ) (mem : p ∈ K) : F p ≠ 0 := by
    intro zero
    have p₀ := (velocity_zero_iff hA B p).mp ((eq mem).symm.trans zero)
    have z := (est _ ((iffK p).mp mem)).2.2.1
    rw [p₀] at z
    simp [B,scaled,radiusSq,not_lt_of_ge (sq_nonneg a)] at z
  have sec (y : ℝ) : y ∈ Icc (B/A+e*l/A) (B/A+e*h/A) ↔ (A,y) ∈ K ∧ B/A < y := by
    let r := A*(y-B/A)/e
    have sc : scaled A e (A,y) = (0,-r) := by simp [scaled,r,B,neg_mul,neg_div]
    have yr : y = B/A+e*r/A := by dsimp [r]; field_simp; ring
    have scale (c : ℝ) : y-(B/A+e*c/A) = e/A*(r-c) := by rw [yr]; ring
    have norm' (pos : 0 ≤ r) : ‖((0:ℝ), -r)‖ = r := by
        simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg pos, pos]
    have mul := div_pos he hA
    rw [iffK,sc]
    constructor
    · rintro ⟨low,high⟩
      have ll : l ≤ r := by
          have := (scale l).symm ▸ (sub_nonneg.mpr low);
          nlinarith [nonneg_of_mul_nonneg_right this mul]
      have uu : r ≤ h := by
          have := (scale h).symm ▸ (sub_nonpos.mpr high);
          nlinarith [nonpos_of_mul_nonpos_right this mul]
      have range' : r ∈ Icc 0 (b+1) := ⟨lp.le.trans ll,by linarith⟩
      exact ⟨⟨(norm' range'.1).trans_le range'.2,((lower r range').1).2 ll,
        ((upper r range').2).2 uu⟩,by linarith [div_pos (mul_pos he lp) hA]⟩
    · rintro ⟨⟨hn,lo,hi⟩,above⟩
      have rp : 0 < r := div_pos (mul_pos hA (sub_pos.mpr above)) he
      have hr : r ∈ Icc 0 (b+1) := ⟨rp.le,(norm' rp.le) ▸ hn⟩
      have ll := ((lower r hr).1).1 lo
      have uu := ((upper r hr).2).1 hi
      exact ⟨sub_nonneg.mp ((scale l) ▸ mul_nonneg mul.le (sub_nonneg.mpr ll)),
        sub_nonpos.mp ((scale h) ▸ mul_nonpos_of_nonneg_of_nonpos mul.le (sub_nonpos.mpr uu))⟩
  obtain ⟨γ,T,per,inside⟩ := cycle_of_section hA m lip.continuous hK inv reg eq
    (l := B/A+e*l/A) (h := B/A+e*h/A) (by gcongr) sec
  exact ⟨γ,T,per,fun t => ⟨(est _ ((iffK _).1 (inside ⟨t,rfl⟩))).2.2.1,
    (est _ ((iffK _).1 (inside ⟨t,rfl⟩))).2.2.2.1⟩⟩

/-- Radius in the fixed linear rotation coordinates centered at the moving steady state. -/
def amplitude (A B : ℝ) (z : ℝ × ℝ) :=
  Real.sqrt ((z.1-A)^2+(-A*((z.1-A)+(z.2-B/A)))^2)

/-- Leading amplitude coefficient derived from the first Lyapunov coefficient. -/
def amplitudeFactor (A : ℝ) := (Real.sqrt (2*(-firstLyapunov A)))⁻¹

/-- For every bracket around the predicted leading amplitude and every
sufficiently small positive excess, a periodic orbit of the original field
lies in that bracket throughout its period, in units of the square root of
the excess. -/
theorem local_cycle_amplitude (hA : 0 < A) {a b : ℝ} (ha : 0 < a)
    (hl : a < amplitudeFactor A) (hu : amplitudeFactor A < b) :
    ∀ᶠ B in 𝓝[>] (1+A^2), ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧
      ∀ t, a * Real.sqrt (B-(1+A^2)) < amplitude A B (γ t) ∧
        amplitude A B (γ t) < b * Real.sqrt (B-(1+A^2)) := by
  have hc := neg_pos.mpr (supercritical_crossing hA).2
  let s := 2*(-firstLyapunov A)
  have hs : 0 < s := by dsimp [s]; positivity
  have rpos : 0 < amplitudeFactor A := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have root : s*(amplitudeFactor A)^2 = 1 := by
    unfold amplitudeFactor
    rw [inv_pow,Real.sq_sqrt hs.le,mul_inv_cancel₀ hs.ne']
  obtain ⟨l,al,lr⟩ := exists_between hl
  obtain ⟨h,rh,hb⟩ := exists_between hu
  have lpos := ha.trans al
  have hpos := rpos.trans rh
  have growth : 0 < l^2+2*firstLyapunov A*(l^2)^2 := by
    have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lr lpos.le (by decide : 2 ≠ 0)) hs
    rw [root] at h
    dsimp [s] at h
    linarith only [mul_pos (sq_pos_of_pos lpos) (sub_pos.mpr h)]
  have decay : h^2+2*firstLyapunov A*(h^2)^2 < 0 := by
    have he := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ rh rpos.le (by decide : 2 ≠ 0)) hs
    rw [root] at he
    dsimp [s] at he
    linarith only [mul_pos (sq_pos_of_pos hpos) (sub_pos.mpr he)]
  have sqrtLim : Tendsto (fun B : ℝ => Real.sqrt (B-(1+A^2))) (𝓝[>] (1+A^2)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin (fun _ h =>
        Real.sqrt_pos.mpr (sub_pos.mpr h))⟩
    have h := (continuous_id.sub (continuous_const (y := 1+A^2))).sqrt.continuousAt (x := 1+A^2)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [sqrtLim.eventually (local_periodic_band hA ha al (lr.trans rh) hb growth decay),
    self_mem_nhdsWithin] with B ⟨γ,T,per,band⟩ (hB : 1+A^2 < B)
  let e := Real.sqrt (B-(1+A^2))
  have he : 0 < e := Real.sqrt_pos.mpr (sub_pos.mpr hB)
  have be : 1+A^2+e^2 = B := by dsimp [e]; rw [Real.sq_sqrt (sub_pos.mpr hB).le]; ring
  refine ⟨γ,T,be ▸ per,fun t => ?_⟩
  have eq : amplitude A B (γ t) = e*Real.sqrt (radiusSq (scaled A e (γ t))) := by
    unfold amplitude scaled radiusSq
    rw [be,div_pow,div_pow,← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq he.le,
      ← mul_div_assoc, mul_div_cancel_left₀ _ he.ne']
  rw [eq]
  have ht := band t
  have l' := (Real.lt_sqrt ha.le).2 ht.1
  have u' := (Real.sqrt_lt' (hpos.trans hb)).2 ht.2
  exact ⟨by change a*e < _; linarith only [mul_lt_mul_of_pos_left l' he],
    by change _ < b*e; linarith only [mul_lt_mul_of_pos_left u' he]⟩

/-- Trace of the concentration Jacobian at an arbitrary point. -/
def divergenceAt (B : ℝ) (z : ℝ × ℝ) := -(B+1)+2*z.1*z.2-z.1^2

private def logDensity (A e : ℝ) (z : ℝ × ℝ) :=
  let h := 1/A-A
  let m := (-3-2*h/A)/2
  e*(-2/A*z.1-2*h/A*z.2) + e^2*(z.1^2/A^2 - m/A*z.1*z.2)

private def weightedDivergence (A e : ℝ) (z : ℝ × ℝ) :=
  let m := (-3-2*(1/A-A)/A)/2
  let d := 2*z.1/A^2-m/A*z.2
  let q := quadraticTerm A z.1 z.2
  let c := cubicTerm A z.1 z.2
  1+4*firstLyapunov A*radiusSq z +
    e*(2*z.1/A - 2/A*c + d*q) + e^2*(-2/A*(z.1^2/A)+d*c) + e^3*d*(z.1^2/A)

private theorem density_derivative (hA : 0 < A) {e : ℝ} (he : 0 < e) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (sol : HasDerivAt γ (velocity A (1 + A ^ 2 + e ^ 2) (γ t)) t) :
    HasDerivAt (fun s => logDensity A e (scaled A e (γ s)))
      (e^2*weightedDivergence A e (scaled A e (γ t))-divergenceAt (1+A^2+e^2) (γ t)) t := by
  let z := scaled A e (γ t)
  have hd := hasDerivWithinAt_univ.mp (scaled_derivative hA he sol.hasDerivWithinAt)
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  let m := (-3-2*(1/A-A)/A)/2
  apply ((((dx.const_mul (-2/A)).sub (dy.const_mul (2*(1/A-A)/A))).const_mul e).add
    ((((dx.pow 2).div_const (A^2)).sub ((dx.const_mul (m/A)).mul dy)).const_mul (e^2))).congr_deriv
  let w := scaledVelocity A e z
  change e*((-2/A)*w.1 - (2*(1/A-A)/A)*w.2) +
    e^2*((2*z.1^(2-1)*w.1)/A^2 - ((m/A)*w.1*z.2+(m/A)*z.1*w.2)) =
    e^2*weightedDivergence A e z-divergenceAt (1+A^2+e^2) (γ t)
  have back := physical_scaled hA he (γ t)
  change physical A e z = γ t at back
  -- Express the physical trace in the same affine coordinates as the density.
  have trace : divergenceAt (1+A^2+e^2) (γ t) = divergenceAt (1+A^2+e^2) (physical A e z) :=
    congrArg _ back.symm
  rw [trace]
  dsimp only [w,scaledVelocity, weightedDivergence, divergenceAt, physical, radiusSq, quadraticTerm,
    cubicTerm, m]
  rw [firstLyapunov_value hA]
  field_simp
  ring

private theorem negative_weighted_divergence (hA : 0 < A) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ z : ℝ × ℝ,
      (3*amplitudeFactor A/4)^2 ≤ radiusSq z → radiusSq z ≤ (2*amplitudeFactor A)^2 →
      weightedDivergence A e z < -(1/16) := by
  let R := amplitudeFactor A
  have hc := neg_pos.mpr (supercritical_crossing hA).2
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have root : 2*(-firstLyapunov A)*R^2 = 1 := by
    dsimp [R, amplitudeFactor]; rw [inv_pow, Real.sq_sqrt (by positivity),
        mul_inv_cancel₀ (by positivity)]
  let K := {z : ℝ × ℝ | (3*R/4)^2 ≤ radiusSq z ∧ radiusSq z ≤ (2*R)^2}
  have cr : Continuous radiusSq := by unfold radiusSq; fun_prop
  have compact : IsCompact K := (isCompact_closedBall (0 : ℝ × ℝ) (2*R)).of_isClosed_subset
    ((isClosed_le continuous_const cr).inter (isClosed_le cr continuous_const)) (fun z hz => by
      rw [Metric.mem_closedBall,dist_zero_right]
      have hi : radiusSq z ≤ (2*R)^2 := hz.2
      nlinarith [radius_controls_norm z,norm_nonneg z])
  have cc : Continuous (fun p : ℝ × (ℝ × ℝ) => weightedDivergence A p.1 p.2) := by
    unfold weightedDivergence radiusSq quadraticTerm cubicTerm
    fun_prop
  have eq (z : ℝ × ℝ) : weightedDivergence A 0 z = 1+4*firstLyapunov A*radiusSq z := by
    simp [weightedDivergence]
  have h := compact.eventually_forall_of_forall_eventually (P := fun e z =>
      weightedDivergence A e z < -(1/16))
    (fun z hz => cc.continuousAt.eventually_lt_const (show weightedDivergence A 0 z < -(1/16) by
      rw [eq]
      have lo : (3*R/4)^2 ≤ radiusSq z := hz.1
      linarith only [mul_le_mul_of_nonpos_left lo (supercritical_crossing hA).2.le,root]))
  exact h.mono fun _ hw z lo hi => hw z ⟨lo,hi⟩

private theorem amplitude_scaled (A : ℝ) {e : ℝ} (he : 0 < e) (z : ℝ × ℝ) :
    amplitude A (1+A^2+e^2) z = e*Real.sqrt (radiusSq (scaled A e z)) := by
  unfold amplitude scaled radiusSq
  rw [div_pow,div_pow,← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq he.le,
    ← mul_div_assoc,mul_div_cancel_left₀ _ he.ne']

/-- The planar transverse Floquet multiplier, expressed as the exponential
of the integrated divergence over a full turn. -/
def transverseMultiplier (B : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) :=
  Real.exp (∫ t in (0:ℝ)..T, divergenceAt B (γ t))

/-- The branch born at onset has strictly contracting transverse multiplier
as well as the physical square-root amplitude, uniformly in the phase. -/
theorem attracting_hopf_branch (hA : 0 < A) {a b : ℝ} (ha : 0 < a)
    (hl : a < amplitudeFactor A) (hu : amplitudeFactor A < b) :
    ∀ᶠ B in 𝓝[>] (1+A^2), ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧
      0 < transverseMultiplier B γ T ∧ transverseMultiplier B γ T < 1 ∧
      ∀ t, a*Real.sqrt (B-(1+A^2)) < amplitude A B (γ t) ∧
        amplitude A B (γ t) < b*Real.sqrt (B-(1+A^2)) := by
  let R := amplitudeFactor A
  have hneg := neg_pos.mpr (supercritical_crossing hA).2
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  let l := max a (3*R/4)
  let u := min b (2*R)
  have lh : l < R := max_lt hl (by linarith)
  have uh : R < u := lt_min hu (by linarith)
  have lim : Tendsto (fun B : ℝ => Real.sqrt (B-(1+A^2))) (𝓝[>] (1+A^2)) (𝓝 0) := by
    have cc := (continuous_id.sub (continuous_const (y := 1+A^2))).sqrt.continuousAt (x := 1+A^2)
    simpa using cc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [local_cycle_amplitude hA (ha.trans_le (le_max_left ..)) lh uh,
    lim.eventually (negative_weighted_divergence hA), self_mem_nhdsWithin] with B ⟨γ,
        T, per, band⟩ neg (hB : 1+A^2 < B)
  let e := Real.sqrt (B-(1+A^2))
  have he : 0 < e := Real.sqrt_pos.mpr (sub_pos.mpr hB)
  have be : 1+A^2+e^2 = B := by dsimp [e]; rw [Real.sq_sqrt (sub_pos.mpr hB).le]; ring
  have inband (t : ℝ) := band t
  have wd (t : ℝ) : weightedDivergence A e (scaled A e (γ t)) < -(1/16) := by
    have amp := amplitude_scaled A he (γ t)
    rw [be] at amp
    obtain ⟨lb,ub⟩ := band t
    change l*e < _ at lb
    change _ < u*e at ub
    rw [amp,mul_comm e] at lb ub
    have low := (le_max_right a (3*R/4)).trans_lt ((mul_lt_mul_iff_left₀ he).mp lb)
    have high := ((mul_lt_mul_iff_left₀ he).mp ub).trans_le (min_le_right b (2*R))
    exact neg _ ((Real.lt_sqrt (by positivity)).1 low).le ((Real.sqrt_lt'
        (by positivity)).1 high).le
  let H := fun t => logDensity A e (scaled A e (γ t))
  let V := fun t => divergenceAt B (γ t)
  let G := fun t => e^2*weightedDivergence A e (scaled A e (γ t))
  have cg : Continuous γ := continuous_iff_continuousAt.mpr (fun t =>
      (per.trajectory t).continuousAt)
  have cV : Continuous V := by unfold V divergenceAt; fun_prop
  have cG : Continuous G := by
    unfold G weightedDivergence radiusSq quadraticTerm cubicTerm scaled
    fun_prop
  have deriv (t : ℝ) : HasDerivAt H (G t - V t) t := by
    have d := density_derivative hA he (show HasDerivAt γ (velocity A (1+A^2+e^2) (γ t)) t by
      rw [be]; exact per.trajectory t)
    rwa [be] at d
  have same := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
    (fun t _ => deriv t) ((cG.sub cV).intervalIntegrable ..)
  have finish : H T = H 0 := by unfold H; rw [show γ T = γ 0 by simpa using per.periodic 0]
  rw [intervalIntegral.integral_sub (cG.intervalIntegrable ..) (cV.intervalIntegrable ..),
      finish, sub_self,
    sub_eq_zero] at same
  have bound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) per.positive.le
    (cG.intervalIntegrable 0 T) (intervalIntegrable_const (c := e^2*(-(1/16)))) (fun t _ =>
      mul_le_mul_of_nonneg_left (wd t).le (sq_nonneg e))
  have exponent : (∫ t in (0:ℝ)..T, V t) < 0 := by
    rw [← same]
    apply bound.trans_lt
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_neg_of_pos_of_neg per.positive (mul_neg_of_pos_of_neg (sq_pos_of_pos he)
        (by norm_num))
  refine ⟨γ,T,per,Real.exp_pos _,Real.exp_lt_one_iff.mpr exponent,fun t => ?_⟩
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left ..) he.le).trans_lt (inband t).1,
    (inband t).2.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) he.le)⟩

end FormalChem.Kinetics.OscillatoryInstability

end
