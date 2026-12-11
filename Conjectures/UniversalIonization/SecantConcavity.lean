import Conjectures.UniversalIonization.IntervalArith

namespace Conjectures.UniversalIonization.SecantConcavity

open IntervalArith

structure CosTerm where
  cn : Int
  cd : Int
  wn : Int
  wd : Int

structure CosCert where
  bExp : Nat
  kn : Int
  kd : Int
  m2 : Int
  terms : List CosTerm

noncomputable def certTermsReal (c : CosCert) : List (ℝ × ℝ) :=
  c.terms.map fun t => ((t.cn:ℝ)/t.cd, (t.wn:ℝ)/t.wd)

noncomputable def certH (bExp : Nat) (κ : ℝ) (terms : List (ℝ × ℝ)) (u : ℝ) : ℝ :=
  ((1-κ)/2)*Real.exp u - (κ/2)*Real.exp (-u) + (1/2)*Real.exp (-(bExp:ℝ)*u) -
    (terms.map fun cw => cw.1*Real.cos (cw.2*u)).sum

theorem secant_concavity_lower_bound {f f' f'' : ℝ → ℝ} {a b M2 : ℝ}
    (hab : a ≤ b) (hM2 : 0 ≤ M2)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, f'' x ≤ M2) :
    ∀ t ∈ Set.Icc a b, min (f a) (f b) - M2*(b-a)^2/8 ≤ f t := by
  let g x := f x - M2/2*(x-a)*(x-b)
  let g' x := f' x - M2/2*((x-a)+(x-b))
  have hg x (hx : x ∈ Set.Icc a b) : HasDerivAt g (g' x) x := by
    dsimp [g,g']
    convert (hf x hx).sub ((((hasDerivAt_id x).sub_const a).const_mul (M2/2)).mul
      ((hasDerivAt_id x).sub_const b)) using 1
    · rfl
    · dsimp; ring
  have hg' x (hx : x ∈ Set.Icc a b) : HasDerivAt g' (f'' x - M2) x := by
    dsimp [g']
    convert (hf' x hx).sub ((((hasDerivAt_id x).sub_const a).add
      ((hasDerivAt_id x).sub_const b)).const_mul (M2/2)) using 1
    · rfl
    · ring
  have hc : ConcaveOn ℝ (Set.Icc a b) g := concaveOn_of_hasDerivWithinAt2_nonpos
    (convex_Icc a b) (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hg' x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonpos.mpr (hbound x (interior_subset hx)))
  intro t ht
  have h := hc.min_le_of_mem_Icc (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) ht
  simp only [g,sub_self,mul_zero,zero_mul,sub_zero] at h
  nlinarith only [h, mul_nonneg hM2 (sq_nonneg (2*t-a-b))]

private def validTerm (t : CosTerm) : Prop :=
  0 ≤ t.cn ∧ 0 < t.cd ∧ 0 < t.wd ∧ t.wn.natAbs ≤ 100*t.wd.toNat

private instance (t : CosTerm) : Decidable (validTerm t) := by unfold validTerm; infer_instance

private def validNode (n : Int × Int) : Prop :=
  0 < n.2 ∧ 0 ≤ n.1 ∧ n.1 ≤ 3*n.2

private instance (n : Int × Int) : Decidable (validNode n) := by unfold validNode; infer_instance

-- The positive denominators allow both certificate-wide comparisons by cross multiplication.
private def fracAdd (a b : Int × Int) : Int × Int :=
  (a.1*b.2 + b.1*a.2, a.2*b.2)

private def budgetChecks (c : CosCert) : Bool :=
  let curvature := c.terms.foldl (fun a t =>
    fracAdd a (t.cn*t.wn^2, t.cd*t.wd^2))
    (21*(c.kd-c.kn)+c.kd*(c.bExp:ℤ)^2,2*c.kd)
  let coeffs := c.terms.foldl (fun a t => fracAdd a (t.cn,t.cd)) (0,1)
  decide (curvature.1 ≤ c.m2*curvature.2 ∧
    40*c.kd*coeffs.1 ≤ (400*(c.kd-c.kn)-c.kn)*coeffs.2)

def checkCertValid (c : CosCert) : Bool :=
  decide (0 < c.kn ∧ c.kn < c.kd ∧ 0 < c.m2 ∧ c.bExp ≤ 10) &&
    c.terms.all (fun t => decide (validTerm t)) && budgetChecks c

private def cosCharge (t : CosTerm) (un ud : Int) : Int :=
  cdiv (t.cn*(cosFixed (t.wn*un) (t.wd*ud)).2) t.cd

def hLowerFixed (c : CosCert) (un ud : Int) : Int :=
  fdiv ((c.kd-c.kn)*(expFixed un ud).1) (2*c.kd) -
    cdiv (c.kn*(expFixed (-un) ud).2) (2*c.kd) +
    fdiv (expFixed (-(c.bExp:ℤ)*un) ud).1 2 -
    (c.terms.map fun t => cosCharge t un ud).sum

private def penalty (c : CosCert) (a b : Int × Int) : Int :=
  let num := b.1*a.2-a.1*b.2
  let den := a.2*b.2
  cdiv (scaleS*c.m2*num*num) (8*den*den)

private def checkFrom (c : CosCert) (a : Int × Int) (va : Int) : List (Int × Int) → Bool
  | [] => a == (3,1)
  | b :: bs =>
    let vb := hLowerFixed c b.1 b.2
    decide (validNode b ∧ a.1*b.2 < b.1*a.2 ∧ penalty c a b ≤ min va vb) &&
      checkFrom c b vb bs

def checkLeaves (c : CosCert) : List (Int × Int) → Bool
  | [] => false
  | a :: bs => checkCertValid c && (a == (0,1)) && checkFrom c a (hLowerFixed c a.1 a.2) bs

private theorem cert_facts {c : CosCert} (hc : checkCertValid c = true) :
    (0 < c.kn ∧ c.kn < c.kd ∧ 0 < c.m2 ∧ c.bExp ≤ 10) ∧ ∀ t ∈ c.terms, validTerm t := by
  simp only [checkCertValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  exact hc.1

private theorem term_nonneg {c : CosCert} (hc : checkCertValid c = true) :
    ∀ cw ∈ certTermsReal c, 0 ≤ cw.1 := by
  intro cw hw
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  obtain ⟨h1,h2,_,_⟩ := (cert_facts hc).2 t ht
  exact div_nonneg (by exact_mod_cast h1) (by exact_mod_cast h2.le)

private theorem kappa_mem {c : CosCert} (hc : checkCertValid c = true) :
    0 ≤ (c.kn:ℝ)/c.kd ∧ (c.kn:ℝ)/c.kd ≤ 1 := by
  obtain ⟨hn,hnd,_,_⟩ := (cert_facts hc).1
  have hd : (0:ℝ) < c.kd := by exact_mod_cast hn.trans hnd
  exact ⟨div_nonneg (by exact_mod_cast hn.le) hd.le,
    (div_le_one hd).mpr (by exact_mod_cast hnd.le)⟩

private noncomputable def nodeVal (a : Int × Int) : ℝ := (a.1:ℝ)/a.2

private theorem node_range {a : Int × Int} (ha : validNode a) :
    nodeVal a ∈ Set.Icc (0:ℝ) 3 := by
  obtain ⟨hd,hn,hh⟩ := ha
  have hd' : (0:ℝ) < a.2 := by exact_mod_cast hd
  exact ⟨div_nonneg (by exact_mod_cast hn) hd'.le,
    (div_le_iff₀ hd').mpr (by exact_mod_cast hh)⟩

private theorem fuel_of_abs {p q : Int} (hq : 0 < q) (h : |p| ≤ 300*q) :
    4*p.natAbs ≤ 2^20*q.toNat := by
  rw [← Int.natCast_natAbs] at h
  omega

private theorem cos_fuel (t : CosTerm) (ht : validTerm t) (a : Int × Int) (ha : validNode a) :
    4*(t.wn*a.1).natAbs ≤ 2^20*(t.wd*a.2).toNat := by
  obtain ⟨_,_,hw,hf⟩ := ht
  obtain ⟨hd,hn,hh⟩ := ha
  apply fuel_of_abs (mul_pos hw hd)
  have hw' : |t.wn| ≤ 100*t.wd := by rw [← Int.natCast_natAbs]; omega
  rw [abs_mul, abs_of_nonneg hn]
  nlinarith only [mul_le_mul_of_nonneg_right hw' hn, mul_le_mul_of_nonneg_left hh hw.le]

private theorem cosCharge_sound (t : CosTerm) (ht : validTerm t) (a : Int × Int) (ha : validNode a) :
    (t.cn:ℝ)/t.cd * Real.cos ((t.wn:ℝ)/t.wd*nodeVal a) ≤ (cosCharge t a.1 a.2:ℝ)/scaleS := by
  have hS : (0:ℝ) < (scaleS:ℝ) := by norm_num [scaleS]
  have hc := (cosFixed_sound _ _ (mul_pos ht.2.2.1 ha.1) (cos_fuel t ht a ha)).2
  push_cast at hc
  rw [show (t.wn:ℝ)*a.1/((t.wd:ℝ)*a.2) = (t.wn:ℝ)/t.wd*nodeVal a by
    unfold nodeVal; ring] at hc
  change Real.cos _ ≤ ((cosFixed (t.wn*a.1) (t.wd*a.2)).2:ℝ)/scaleS at hc
  have hn : (0:ℝ) ≤ (t.cn:ℝ)/t.cd := div_nonneg (by exact_mod_cast ht.1)
    (by exact_mod_cast ht.2.1.le)
  apply (mul_le_mul_of_nonneg_left hc hn).trans
  apply (le_div_iff₀ hS).2
  apply le_trans _ (cdiv_sound _ _ ht.2.1)
  push_cast
  apply le_of_eq
  field_simp

private theorem hLowerFixed_sound (c : CosCert) (hc : checkCertValid c = true)
    (a : Int × Int) (ha : validNode a) :
    (hLowerFixed c a.1 a.2:ℝ)/scaleS ≤
      certH c.bExp ((c.kn:ℝ)/c.kd) (certTermsReal c) (nodeVal a) := by
  obtain ⟨hn,hnd,_,hb⟩ := (cert_facts hc).1
  have hd := hn.trans hnd
  have hdr : (0:ℝ) < c.kd := by exact_mod_cast hd
  have hn' : (0:ℝ) ≤ c.kn := by exact_mod_cast hn.le
  have hnd' : (0:ℝ) ≤ (c.kd:ℝ)-c.kn := sub_nonneg.mpr (by exact_mod_cast hnd.le)
  have hS : (0:ℝ) < (scaleS:ℝ) := by norm_num [scaleS]
  have hpa : |a.1| ≤ 300*a.2 := by rw [abs_of_nonneg ha.2.1]; linarith [ha.1,ha.2.2]
  have hep := (expFixed_sound _ _ ha.1 (fuel_of_abs ha.1 hpa)).1
  have hneg : |(-a.1)| ≤ 300*a.2 := by simpa only [abs_neg] using hpa
  have hen' := (expFixed_sound _ _ ha.1 (fuel_of_abs ha.1 hneg)).2
  have hb' : (c.bExp:ℤ) ≤ 10 := by exact_mod_cast hb
  have hba : |(-(c.bExp:ℤ)*a.1)| ≤ 300*a.2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg ha.2.1]
    nlinarith only [mul_le_mul_of_nonneg_right hb' ha.2.1, ha.2.2, ha.1]
  have heb := (expFixed_sound _ _ ha.1 (fuel_of_abs ha.1 hba)).1
  change _ ≤ Real.exp (nodeVal a) at hep
  push_cast at hen' heb
  rw [neg_div] at hen'
  change Real.exp (-(nodeVal a)) ≤ _ at hen'
  rw [mul_div_assoc] at heb
  change _ ≤ Real.exp (-(c.bExp:ℝ)*nodeVal a) at heb
  have hterm : ∀ (ts : List CosTerm), (∀ t ∈ ts, validTerm t) →
      ((ts.map fun t => (t.cn:ℝ)/t.cd*Real.cos ((t.wn:ℝ)/t.wd*nodeVal a)).sum) ≤
      ((ts.map fun t => cosCharge t a.1 a.2).sum:ℝ)/scaleS := by
    intro ts hv
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
      exact add_le_add (cosCharge_sound t (hv t (by simp)) a ha)
        (ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)))
  have hsum := hterm c.terms (cert_facts hc).2
  let e := (expFixed a.1 a.2).1
  let en := (expFixed (-a.1) a.2).2
  let eb := (expFixed (-(c.bExp:ℤ)*a.1) a.2).1
  change (e:ℝ)/scaleS ≤ Real.exp (nodeVal a) at hep
  change Real.exp (-nodeVal a) ≤ (en:ℝ)/scaleS at hen'
  change (eb:ℝ)/scaleS ≤ Real.exp (-(c.bExp:ℝ)*nodeVal a) at heb
  have hp1 := fdiv_sound ((c.kd-c.kn)*e) (2*c.kd) (by omega)
  have hn1 := cdiv_sound (c.kn*en) (2*c.kd) (by omega)
  have hb1 := fdiv_sound eb 2 (by decide)
  push_cast at hp1 hn1 hb1
  have hp2 := mul_le_mul_of_nonneg_left hep (div_nonneg hnd' (by positivity : (0:ℝ) ≤ 2*c.kd))
  have hn2 := mul_le_mul_of_nonneg_left hen' (div_nonneg hn' (by positivity : (0:ℝ) ≤ 2*c.kd))
  have eq1 : (1-(c.kn:ℝ)/c.kd)/2 = ((c.kd:ℝ)-c.kn)/(2*c.kd) := by field_simp
  have eq2 : ((c.kn:ℝ)/c.kd)/2 = (c.kn:ℝ)/(2*c.kd) := by ring
  unfold hLowerFixed certH certTermsReal
  simp only [Int.cast_sub,Int.cast_add,sub_div,add_div,List.map_map,Function.comp_def,eq1,eq2]
  apply sub_le_sub _ hsum
  apply add_le_add
  · apply sub_le_sub
    · apply le_trans (div_le_div_of_nonneg_right hp1 hS.le)
      convert hp2 using 1 <;> ring
    · apply hn2.trans
      apply le_trans _ (div_le_div_of_nonneg_right hn1 hS.le)
      exact le_of_eq (by ring)
  · apply (div_le_div_of_nonneg_right hb1 hS.le).trans
    calc
      _ = (1/2:ℝ)*((eb:ℝ)/scaleS) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left heb (by norm_num)

private noncomputable def cosSum (ts : List (ℝ × ℝ)) (u : ℝ) :=
  (ts.map fun t => t.1*Real.cos (t.2*u)).sum

private noncomputable def sinSlope (ts : List (ℝ × ℝ)) (u : ℝ) :=
  (ts.map fun t => -(t.1*t.2)*Real.sin (t.2*u)).sum

private noncomputable def cosCurv (ts : List (ℝ × ℝ)) (u : ℝ) :=
  (ts.map fun t => -(t.1*t.2^2)*Real.cos (t.2*u)).sum

private theorem cosSum_derivs (ts : List (ℝ × ℝ)) (u : ℝ) :
    HasDerivAt (cosSum ts) (sinSlope ts u) u ∧ HasDerivAt (sinSlope ts) (cosCurv ts u) u := by
  induction ts with
  | nil => exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | cons t ts ih =>
    have hd := (hasDerivAt_id u).const_mul t.2
    constructor
    · convert ((hd.cos.const_mul t.1).add ih.1) using 1
      · rfl
      · change -(t.1*t.2)*Real.sin (t.2*u) + sinSlope ts u = _
        dsimp only [id_eq]
        ring
    · convert ((hd.sin.const_mul (-(t.1*t.2))).add ih.2) using 1
      · rfl
      · change -(t.1*t.2^2)*Real.cos (t.2*u) + cosCurv ts u = _
        dsimp only [id_eq]
        ring

private theorem cosCurv_bound (ts : List (ℝ × ℝ)) (u : ℝ) (ht : ∀ t ∈ ts, 0 ≤ t.1) :
    -(cosCurv ts u) ≤ (ts.map fun t => t.1*t.2^2).sum := by
  induction ts with
  | nil => simp [cosCurv]
  | cons t ts ih =>
    have H := ih (fun v hv => ht v (List.mem_cons_of_mem _ hv))
    have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (t.2*u))
      (mul_nonneg (ht t (by simp)) (sq_nonneg t.2))
    change -(-(t.1*t.2^2)*Real.cos (t.2*u) + cosCurv ts u) ≤ t.1*t.2^2 + (ts.map fun v => v.1*v.2^2).sum
    linarith

private theorem cert_secant (b : Nat) (κ M : ℝ) (ts : List (ℝ × ℝ))
    (hk : 0 ≤ κ ∧ κ ≤ 1) (hM : 0 ≤ M) (ht : ∀ t ∈ ts, 0 ≤ t.1)
    (hm : ((1-κ)/2)*21+(b:ℝ)^2/2+(ts.map fun t => t.1*t.2^2).sum ≤ M)
    {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) (hz : z ≤ 3) :
    ∀ u ∈ Set.Icc a z, min (certH b κ ts a) (certH b κ ts z)-M*(z-a)^2/8 ≤ certH b κ ts u := by
  let A := (1-κ)/2
  let B := κ/2
  let d1 u := A*Real.exp u + B*Real.exp (-u) - (b:ℝ)/2*Real.exp (-(b:ℝ)*u) - sinSlope ts u
  let d2 u := A*Real.exp u - B*Real.exp (-u) + (b:ℝ)^2/2*Real.exp (-(b:ℝ)*u) - cosCurv ts u
  apply secant_concavity_lower_bound (f' := d1) (f'' := d2) haz hM
  · intro x _
    have he := (hasDerivAt_id x).neg.exp
    have hb := ((hasDerivAt_id x).const_mul (-(b:ℝ))).exp
    convert ((((Real.hasDerivAt_exp x).const_mul A).sub (he.const_mul B)).add
      (hb.const_mul (1/2:ℝ))).sub (cosSum_derivs ts x).1 using 1
    · rfl
    · dsimp [d1]; ring
  · intro x _
    have he := (hasDerivAt_id x).neg.exp
    have hb := ((hasDerivAt_id x).const_mul (-(b:ℝ))).exp
    convert ((((Real.hasDerivAt_exp x).const_mul A).add (he.const_mul B)).sub
      (hb.const_mul ((b:ℝ)/2))).sub (cosSum_derivs ts x).2 using 1
    · rfl
    · dsimp [d2]; ring
  · intro x hx
    have hA : 0 ≤ A := by dsimp [A]; linarith [hk.2]
    have hB : 0 ≤ B := by dsimp [B]; linarith [hk.1]
    have hx' := ha.trans hx.1
    have h1 := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (hx.2.trans hz)).trans
      exp_three_lt_twentyone.le) hA
    have h2 := mul_nonneg hB (Real.exp_pos (-x)).le
    have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg b)) hx')) (by positivity : 0 ≤ (b:ℝ)^2/2)
    dsimp [d2]
    change A*21 + _ + _ ≤ M at hm
    linarith only [hm,h1,h2,h3,cosCurv_bound ts x ht]

private theorem penalty_sound (c : CosCert) (a b : Int × Int) (ha : validNode a) (hb : validNode b) :
    (c.m2:ℝ)*(nodeVal b-nodeVal a)^2/8 ≤ (penalty c a b:ℝ)/scaleS := by
  have hS : (0:ℝ) < (scaleS:ℝ) := by norm_num [scaleS]
  apply (le_div_iff₀ hS).2
  unfold penalty
  apply le_trans _ (cdiv_sound _ _ (by have := ha.1; have := hb.1; positivity))
  dsimp [nodeVal]
  push_cast
  have hd1 : (a.2:ℝ) ≠ 0 := by exact_mod_cast ha.1.ne'
  have hd2 : (b.2:ℝ) ≠ 0 := by exact_mod_cast hb.1.ne'
  apply le_of_eq
  field_simp

private theorem checkFrom_sound (c : CosCert) (hc : checkCertValid c = true)
    (hm : ((1-(c.kn:ℝ)/c.kd)/2)*21+(c.bExp:ℝ)^2/2+
      ((certTermsReal c).map fun t => t.1*t.2^2).sum ≤ (c.m2:ℝ))
    (bs : List (Int × Int)) (a : Int × Int) (ha : validNode a)
    (hcheck : checkFrom c a (hLowerFixed c a.1 a.2) bs = true)
    (hla : 0 ≤ certH c.bExp ((c.kn:ℝ)/c.kd) (certTermsReal c) (nodeVal a)) :
    ∀ u ∈ Set.Icc (nodeVal a) 3, 0 ≤ certH c.bExp ((c.kn:ℝ)/c.kd) (certTermsReal c) u := by
  induction bs generalizing a with
  | nil =>
    simp only [checkFrom,beq_iff_eq] at hcheck
    subst a
    intro u hu
    have hu' : u = nodeVal (3,1) := by simpa [nodeVal,Set.mem_Icc] using hu
    rwa [hu']
  | cons b bs ih =>
    simp only [checkFrom,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    obtain ⟨⟨hb,hab,hpen⟩,htail⟩ := hcheck
    have ha' : (0:ℝ) < a.2 := by exact_mod_cast ha.1
    have hb' : (0:ℝ) < b.2 := by exact_mod_cast hb.1
    have hab' : nodeVal a ≤ nodeVal b := ((div_lt_div_iff₀ ha' hb').mpr (by exact_mod_cast hab)).le
    have hM : (0:ℝ) ≤ c.m2 := by exact_mod_cast (cert_facts hc).1.2.2.1.le
    have hs := cert_secant c.bExp _ _ _ (kappa_mem hc) hM (term_nonneg hc) hm
      (node_range ha).1 hab' (node_range hb).2
    have hS : (0:ℝ) ≤ (scaleS:ℝ) := by norm_num [scaleS]
    have hpa := (penalty_sound c a b ha hb).trans
      ((div_le_div_of_nonneg_right (by exact_mod_cast (le_min_iff.mp hpen).1) hS).trans
        (hLowerFixed_sound c hc a ha))
    have hpb := (penalty_sound c a b ha hb).trans
      ((div_le_div_of_nonneg_right (by exact_mod_cast (le_min_iff.mp hpen).2) hS).trans
        (hLowerFixed_sound c hc b hb))
    intro u hu
    by_cases hub : u ≤ nodeVal b
    · exact (sub_nonneg.mpr (le_min hpa hpb)).trans (hs u ⟨hu.1,hub⟩)
    · exact ih b hb htail ((by positivity : 0 ≤ (c.m2:ℝ)*(nodeVal b-nodeVal a)^2/8).trans hpb)
        u ⟨le_of_not_ge hub,hu.2⟩

theorem checkLeaves_sound (c : CosCert) (nodes : List (Int × Int))
    (hcheck : checkLeaves c nodes = true)
    (hm2 : ((1-(c.kn:ℝ)/c.kd)/2)*21+((c.bExp:ℝ)^2)/2+
      ((certTermsReal c).map fun cw => cw.1*cw.2^2).sum ≤ (c.m2:ℝ)) :
    ∀ u ∈ Set.Icc (0:ℝ) 3, 0 ≤ certH c.bExp ((c.kn:ℝ)/c.kd) (certTermsReal c) u := by
  cases nodes with
  | nil => simp [checkLeaves] at hcheck
  | cons a bs =>
    simp only [checkLeaves,Bool.and_eq_true,beq_iff_eq] at hcheck
    obtain ⟨⟨hc,rfl⟩,hh⟩ := hcheck
    have ha : validNode (0,1) := by decide
    have h0 : 0 ≤ certH c.bExp ((c.kn:ℝ)/c.kd) (certTermsReal c) (nodeVal (0,1)) := by
      cases bs with
      | nil => simp [checkFrom] at hh
      | cons b bs =>
        simp only [checkFrom,Bool.and_eq_true,decide_eq_true_eq] at hh
        have h := (penalty_sound c (0,1) b ha hh.1.1).trans
          ((div_le_div_of_nonneg_right (by exact_mod_cast (le_min_iff.mp hh.1.2.2).1)
            (by norm_num [scaleS] : (0:ℝ) ≤ scaleS)).trans (hLowerFixed_sound c hc (0,1) ha))
        have hM : (0:ℝ) ≤ c.m2 := by exact_mod_cast (cert_facts hc).1.2.2.1.le
        exact (by positivity : 0 ≤ (c.m2:ℝ)*(nodeVal b-nodeVal (0,1))^2/8).trans h
    simpa [nodeVal] using checkFrom_sound c hc hm2 bs (0,1) ha hh h0

private theorem cosSum_le (ts : List (ℝ × ℝ)) (u : ℝ) (ht : ∀ t ∈ ts, 0 ≤ t.1) :
    cosSum ts u ≤ (ts.map Prod.fst).sum := by
  induction ts with
  | nil => simp [cosSum]
  | cons t ts ih =>
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (t.2*u)) (ht t (by simp)))
      (ih (fun v hv => ht v (List.mem_cons_of_mem _ hv)))

theorem certH_nonneg_of_checkLeaves (c : CosCert) (nodes : List (Int × Int))
    (hcheck : checkLeaves c nodes = true)
    (hm2 : ((1-(c.kn:ℝ)/c.kd)/2)*21+((c.bExp:ℝ)^2)/2+
      ((certTermsReal c).map fun cw => cw.1*cw.2^2).sum ≤ (c.m2:ℝ))
    (htail : 0 ≤ ((1-(c.kn:ℝ)/c.kd)/2)*20-((c.kn:ℝ)/c.kd)/40-
      ((certTermsReal c).map Prod.fst).sum) :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ certH c.bExp ((c.kn:ℝ)/c.kd) (certTermsReal c) u := by
  intro u hu
  by_cases h3 : u ≤ 3
  · exact checkLeaves_sound c nodes hcheck hm2 u ⟨hu,h3⟩
  have hc : checkCertValid c = true := by
    cases nodes <;> simp_all [checkLeaves]
  let k := (c.kn:ℝ)/c.kd
  obtain ⟨hk,hk'⟩ := kappa_mem hc
  have he := exp_three_gt_twenty.le.trans (Real.exp_le_exp.mpr (le_of_not_ge h3))
  have hen : Real.exp (-u) ≤ 1/20 := by
    rw [Real.exp_neg, inv_eq_one_div]
    gcongr
  have h1 := mul_le_mul_of_nonneg_left he (by dsimp [k]; linarith : 0 ≤ (1-k)/2)
  have h2 := mul_le_mul_of_nonneg_left hen (by dsimp [k]; linarith : 0 ≤ k/2)
  have h4 := cosSum_le (certTermsReal c) u (term_nonneg hc)
  change 0 ≤ (1-k)/2*20-k/40-_ at htail
  change 0 ≤ (1-k)/2*Real.exp u-k/2*Real.exp (-u)+1/2*Real.exp _-cosSum _ _
  linarith only [htail,h1,h2,h4,Real.exp_pos (-(c.bExp:ℝ)*u)]

end Conjectures.UniversalIonization.SecantConcavity
