import Mathlib

namespace Conjectures.UniversalIonization.IntervalArith

def scaleS : Int := 1099511627776

def fdiv (a b : Int) : Int := a.ediv b

def cdiv (a b : Int) : Int := -((-a).ediv b)

theorem fdiv_sound (a b : Int) (hb : 0 < b) :
    (fdiv a b : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem cdiv_sound (a b : Int) (hb : 0 < b) :
    (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  simpa only [cdiv, fdiv, Int.cast_neg, neg_div, neg_neg] using neg_le_neg (fdiv_sound (-a) b hb)

def mulRatInt (alo ahi p q : Int) : Int × Int :=
  if 0 ≤ p then (fdiv (alo*p) q, cdiv (ahi*p) q)
  else (fdiv (ahi*p) q, cdiv (alo*p) q)

private def Bounds (i : Int × Int) (x : ℝ) : Prop := (i.1 : ℝ) ≤ x ∧ x ≤ (i.2 : ℝ)

private theorem mul_bounds {i : Int × Int} {x : ℝ} (h : Bounds i x)
    (p q : Int) (hq : 0 < q) :
    Bounds (mulRatInt i.1 i.2 p q) (x * p / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  unfold mulRatInt
  split_ifs with hp
  · have hpr : (0 : ℝ) ≤ p := by exact_mod_cast hp
    constructor
    · apply (fdiv_sound _ _ hq).trans
      push_cast
      gcongr
      exact h.1
    · apply le_trans _ (cdiv_sound _ _ hq)
      push_cast
      gcongr
      exact h.2
  · have hpr : (p : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hp)
    constructor
    · apply (fdiv_sound _ _ hq).trans
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right h.2 hpr) hqr.le
    · apply le_trans _ (cdiv_sound _ _ hq)
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right h.1 hpr) hqr.le

def halveSteps (p q : Int) (fuel k : Nat) : Nat × Int :=
  match fuel with
  | 0 => (k, q)
  | n+1 => if 4 * p.natAbs ≤ q.toNat then (k,q) else halveSteps p (2*q) n (k+1)

private theorem halve_spec (p q : Int) (n k : Nat) (hq : 0 < q)
    (hf : 4 * p.natAbs ≤ 2^n * q.toNat) :
    let r := halveSteps p q n k
    0 < r.2 ∧ 4 * p.natAbs ≤ r.2.toNat ∧ (2:ℤ)^k * r.2 = 2^r.1 * q := by
  induction n generalizing k q with
  | zero => simpa [halveSteps] using And.intro hq (by simpa using hf)
  | succ n ih =>
    simp only [halveSteps]
    split_ifs with h
    · exact ⟨hq, h, rfl⟩
    · have hh := ih (2*q) (k+1) (by omega) (by
        rw [Int.toNat_mul (by decide) hq.le]
        simpa [pow_succ, Nat.mul_assoc] using hf)
      exact ⟨hh.1, hh.2.1, by
        have he := hh.2.2
        rw [pow_succ] at he
        nlinarith only [he]⟩

private abbrev sR : ℝ := (scaleS : ℝ)

private theorem scale_pos : (0 : ℝ) < sR := by norm_num [scaleS]

private def expTaylor (p q : Int) : Nat → (Int × Int) × (Int × Int)
  | 0 => ((scaleS,scaleS),(scaleS,scaleS))
  | n+1 =>
    let (t,s) := expTaylor p q n
    let v := mulRatInt t.1 t.2 p (q * (n+1 : Nat))
    (v, (s.1 + v.1, s.2 + v.2))

private def expBase (p q : Int) : Int × Int :=
  let (t,s) := expTaylor p q 10
  let rem := cdiv (2 * max |t.1| |t.2| * |p|) (q * 11)
  (max 0 (s.1-rem), s.2+rem)

private def expSquare (i : Int × Int) : Int × Int :=
  (fdiv (i.1*i.1) scaleS, cdiv (i.2*i.2) scaleS)

def expFixed (p q : Int) : Int × Int :=
  let (k,qs) := halveSteps p q 20 0
  expSquare^[k] (expBase p qs)

private theorem expTaylor_spec (p q : Int) (hq : 0 < q) (n : Nat) :
    let y := (p : ℝ) / q
    let r := expTaylor p q n
    Bounds r.1 (sR * y^n / n.factorial) ∧
      Bounds r.2 (sR * ∑ j ∈ Finset.range (n+1), y^j / j.factorial) := by
  induction n with
  | zero => simp [Bounds,expTaylor]
  | succ n ih =>
    dsimp only at ih ⊢
    let r := expTaylor p q n
    let y := (p : ℝ) / q
    let v := mulRatInt r.1.1 r.1.2 p (q * (n+1 : Nat))
    have ht : Bounds v (sR * y^(n+1) / (n+1).factorial) := by
      have h := mul_bounds ih.1 p (q * (n+1 : Nat)) (by positivity)
      convert h using 1
      dsimp [y]
      push_cast
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    refine ⟨ht, ?_⟩
    change Bounds (r.2.1 + v.1, r.2.2 + v.2) _
    rw [Finset.sum_range_succ, mul_add]
    have hs := ih.2
    change Bounds r.2 _ at hs
    unfold Bounds at *
    push_cast
    rw [← mul_div_assoc]
    exact ⟨add_le_add hs.1 ht.1, add_le_add hs.2 ht.2⟩

private theorem expBase_spec (p q : Int) (hq : 0 < q)
    (hy : |(p:ℝ)/q| ≤ 1) : Bounds (expBase p q) (sR * Real.exp ((p:ℝ)/q)) := by
  let y := (p:ℝ)/q
  let r := expTaylor p q 10
  let m := max |r.1.1| |r.1.2|
  have ht := (expTaylor_spec p q hq 10).1
  have hs := (expTaylor_spec p q hq 10).2
  change Bounds r.1 (sR * y^10 / (10:Nat).factorial) at ht
  change Bounds r.2 (sR * ∑ j ∈ Finset.range 11, y^j / j.factorial) at hs
  have hm : |sR * y^10 / (10:Nat).factorial| ≤ (m:ℝ) := by
    rw [abs_le]
    dsimp [m]
    push_cast
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans ht.1),
      ht.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let rem := cdiv (2*m*|p|) (q*11)
  have hr := cdiv_sound (2*m*|p|) (q*11) (by omega)
  change _ ≤ (rem:ℝ) at hr
  push_cast at hr
  have he := Real.exp_bound (x := y) hy (n := 11) (by decide)
  have herr : |sR * (Real.exp y - ∑ j ∈ Finset.range 11, y^j / j.factorial)| ≤ (rem:ℝ) := by
    rw [abs_mul, abs_of_pos scale_pos]
    apply (mul_le_mul_of_nonneg_left he scale_pos.le).trans
    calc
      _ ≤ |sR * y^10 / (10:Nat).factorial| * (2 * |y| / 11) := by
        rw [abs_div (sR * y^10), abs_mul, abs_of_pos scale_pos, abs_pow]
        norm_num [Nat.factorial]
        rw [pow_succ |y| 10]
        linarith only [show 0 ≤ sR * |y|^10 * |y| by exact mul_nonneg (mul_nonneg scale_pos.le (by positivity)) (abs_nonneg _)]
      _ ≤ (m:ℝ) * (2 * |y| / 11) := by gcongr
      _ = 2 * (m:ℝ) * |(p:ℝ)| / ((q:ℝ)*11) := by dsimp [y]; rw [abs_div, abs_of_pos hq']; ring
      _ ≤ _ := hr
  have hh := abs_le.mp herr
  change Bounds (max 0 (r.2.1-rem), r.2.2+rem) _
  unfold Bounds
  push_cast
  refine ⟨max_le (mul_nonneg scale_pos.le (Real.exp_pos _).le) ?_, ?_⟩ <;>
    linarith [hh.1, hh.2, hs.1, hs.2]


private theorem reduced_angle (p q : Int) (hq : 0 < q)
    (hf : 4 * p.natAbs ≤ 2^20 * q.toNat) :
    let r := halveSteps p q 20 0
    0 < r.2 ∧ |(p:ℝ)/r.2| ≤ 1 ∧ (2:ℝ)^r.1 * ((p:ℝ)/r.2) = (p:ℝ)/q := by
  let r := halveSteps p q 20 0
  obtain ⟨hd, ha, he⟩ := halve_spec p q 20 0 hq hf
  change 0 < r.2 at hd
  change 4 * p.natAbs ≤ r.2.toNat at ha
  change (2:ℤ)^0 * r.2 = 2^r.1*q at he
  simp only [pow_zero,one_mul] at he
  have he' : (r.2:ℝ) = 2^r.1 * (q:ℝ) := by exact_mod_cast he
  have ha' : (p.natAbs:ℤ) ≤ r.2 := by omega
  rw [Int.natCast_natAbs] at ha'
  have har : |(p:ℝ)| ≤ r.2 := by exact_mod_cast ha'
  refine ⟨hd, ?_, ?_⟩
  · change |(p:ℝ)/r.2| ≤ 1
    rw [abs_div, abs_of_pos (by exact_mod_cast hd : (0:ℝ) < r.2)]
    exact (div_le_one (by exact_mod_cast hd)).2 har
  · change (2:ℝ)^r.1 * ((p:ℝ)/r.2) = (p:ℝ)/q
    rw [he']
    field_simp

private theorem expSquare_spec {i : Int × Int} {x : ℝ} (h : Bounds i (sR*x))
    (hl : 0 ≤ i.1) :
    Bounds (expSquare i) (sR*x^2) ∧ 0 ≤ (expSquare i).1 := by
  have hS : (0:ℤ) < scaleS := by decide
  have hl' : (0:ℝ) ≤ i.1 := by exact_mod_cast hl
  have hx := hl'.trans h.1
  refine ⟨⟨(fdiv_sound _ _ hS).trans ?_, le_trans ?_ (cdiv_sound _ _ hS)⟩,
    Int.ediv_nonneg (mul_self_nonneg _) hS.le⟩
  · push_cast
    apply (div_le_iff₀ scale_pos).2
    nlinarith only [mul_self_le_mul_self hl' h.1]
  · push_cast
    apply (le_div_iff₀ scale_pos).2
    nlinarith only [mul_self_le_mul_self hx h.2]

private theorem expIter_spec (k : Nat) (i : Int × Int) (y : ℝ)
    (h : Bounds i (sR*Real.exp y)) (hl : 0 ≤ i.1) :
    Bounds (expSquare^[k] i) (sR * Real.exp (2^k*y)) ∧ 0 ≤ (expSquare^[k] i).1 := by
  induction k with
  | zero => simpa using And.intro h hl
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, show (2:ℝ)^k*2*y = 2^k*y+2^k*y by ring,
      Real.exp_add, ← sq]
    exact expSquare_spec ih.1 ih.2

private theorem bounds_unscale {i : Int × Int} {x : ℝ} (h : Bounds i (sR*x)) :
    (i.1:ℝ)/sR ≤ x ∧ x ≤ (i.2:ℝ)/sR := by
  rw [div_le_iff₀ scale_pos, le_div_iff₀ scale_pos, mul_comm x]
  exact h

theorem expFixed_sound (p q : Int) (hq : 0 < q)
    (hfuel : 4 * p.natAbs ≤ 2^20 * q.toNat) :
    let (lo,hi) := expFixed p q
    (lo:ℝ)/(scaleS:ℝ) ≤ Real.exp ((p:ℝ)/q) ∧ Real.exp ((p:ℝ)/q) ≤ (hi:ℝ)/(scaleS:ℝ) := by
  obtain ⟨hd, hy, he⟩ := reduced_angle p q hq hfuel
  have h := (expIter_spec (halveSteps p q 20 0).1 _ _ (expBase_spec p _ hd hy) (le_max_left _ _)).1
  rw [he] at h
  exact bounds_unscale h

private def cosMag (p q : Int) : Nat → Int × Int
  | 0 => (scaleS,scaleS)
  | n+1 =>
    let i := cosMag p q n
    mulRatInt i.1 i.2 (p*p) (q*q*((2*n+1)*(2*n+2) : Nat))

private def cosBase (p q : Int) : Int × Int :=
  let n := p*p
  let d := q*q
  let step (a : Int × Int) (factor : Int) := mulRatInt a.1 a.2 n (d*factor)
  let a1 := step (scaleS,scaleS) 2
  let a2 := step a1 12
  let a3 := step a2 30
  let a4 := step a3 56
  let a5 := step a4 90
  let a6 := step a5 132
  (max (-scaleS) (scaleS-a1.2+a2.1-a3.2+a4.1-a5.2),
   min scaleS (scaleS-a1.1+a2.2-a3.1+a4.2-a5.1+a6.2))

def cosDouble (i : Int × Int) : Int × Int :=
  let l := if 0 ≤ i.1 then i.1 else if i.2 ≤ 0 then -i.2 else 0
  let h := if 0 ≤ i.1 then i.2 else if i.2 ≤ 0 then -i.1 else max (-i.1) i.2
  (max (-scaleS) (fdiv (2*l*l) scaleS - scaleS),
   min scaleS (cdiv (2*h*h) scaleS - scaleS))

def cosFixed (p q : Int) : Int × Int :=
  let pa := Int.ofNat p.natAbs
  let (k,qs) := halveSteps pa q 20 0
  cosDouble^[k] (cosBase pa qs)

private theorem cosMag_spec (p q : Int) (hq : 0 < q) (n : Nat) :
    Bounds (cosMag p q n) (sR*((p:ℝ)/q)^(2*n)/(2*n).factorial) := by
  induction n with
  | zero => simp [cosMag,Bounds]
  | succ n ih =>
    have h := mul_bounds ih (p*p) (q*q*((2*n+1)*(2*n+2) : Nat)) (by positivity)
    convert h using 1
    · rfl
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, pow_succ]
    push_cast
    field_simp
    ring

private theorem cosSeries_bounds (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (∑ j ∈ Finset.range 6, (-1:ℝ)^j * (y^(2*j)/(2*j).factorial)) ≤ Real.cos y ∧
    Real.cos y ≤ ∑ j ∈ Finset.range 7, (-1:ℝ)^j * (y^(2*j)/(2*j).factorial) := by
  let a (n : Nat) : ℝ := y^(2*n)/(2*n).factorial
  have ha : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [a]
    apply div_le_div₀ (by positivity) _ (by positivity)
      (by exact_mod_cast Nat.factorial_le (show 2*n ≤ 2*(n+1) by omega))
    exact pow_le_pow_of_le_one hy hy' (by omega)
  have h := (Real.hasSum_cos y).tendsto_sum_nat
  simp only [mul_div_assoc] at h
  exact ⟨ha.alternating_series_le_tendsto h 3, ha.tendsto_le_alternating_series h 3⟩

private theorem cosBase_spec (p q : Int) (hq : 0 < q) (hp : 0 ≤ p)
    (hy : |(p:ℝ)/q| ≤ 1) : Bounds (cosBase p q) (sR * Real.cos ((p:ℝ)/q)) := by
  let y := (p:ℝ)/q
  obtain ⟨hl, hh⟩ := cosSeries_bounds y (by dsimp [y]; positivity) ((le_abs_self _).trans hy)
  let a := cosMag p q
  have mag (n : Nat) := cosMag_spec p q hq n
  change ∀ n, Bounds (a n) (sR*y^(2*n)/(2*n).factorial) at mag
  have L := mul_le_mul_of_nonneg_left hl scale_pos.le
  have H := mul_le_mul_of_nonneg_left hh scale_pos.le
  norm_num [Finset.sum_range_succ, Nat.factorial] at L H
  change ((max (-scaleS) (scaleS-(a 1).2+(a 2).1-(a 3).2+(a 4).1-(a 5).2):ℤ):ℝ) ≤
    sR*Real.cos y ∧ sR*Real.cos y ≤
    ((min scaleS (scaleS-(a 1).1+(a 2).2-(a 3).1+(a 4).2-(a 5).1+(a 6).2):ℤ):ℝ)
  push_cast
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos y) scale_pos.le]
  · have h1 := (mag 1).2
    have h2 := (mag 2).1
    have h3 := (mag 3).2
    have h4 := (mag 4).1
    have h5 := (mag 5).2
    norm_num [Nat.factorial] at h1 h2 h3 h4 h5
    linarith
  · nlinarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one y) scale_pos.le]
  · have h1 := (mag 1).1
    have h2 := (mag 2).2
    have h3 := (mag 3).1
    have h4 := (mag 4).2
    have h5 := (mag 5).1
    have h6 := (mag 6).2
    norm_num [Nat.factorial] at h1 h2 h3 h4 h5 h6
    linarith

private theorem cosDouble_spec {i : Int × Int} {y : ℝ} (hc : Bounds i (sR*Real.cos y)) :
    Bounds (cosDouble i) (sR*Real.cos (2*y)) := by
  let x := sR*Real.cos y
  let l := if 0 ≤ i.1 then i.1 else if i.2 ≤ 0 then -i.2 else 0
  let h := if 0 ≤ i.1 then i.2 else if i.2 ≤ 0 then -i.1 else max (-i.1) i.2
  have hx : (i.1:ℝ) ≤ x ∧ x ≤ (i.2:ℝ) := hc
  have hmag : 0 ≤ (l:ℝ) ∧ (l:ℝ) ≤ |x| ∧ |x| ≤ (h:ℝ) := by
    dsimp [l,h]
    split_ifs with hl hh
    · have hl' : (0:ℝ) ≤ i.1 := by exact_mod_cast hl
      rwa [abs_of_nonneg (hl'.trans hx.1), and_iff_right hl']
    · have hh' : (i.2:ℝ) ≤ 0 := by exact_mod_cast hh
      rw [abs_of_nonpos (hx.2.trans hh')]
      push_cast
      exact ⟨by linarith, by linarith [hx.2], by linarith [hx.1]⟩
    · push_cast
      exact ⟨le_rfl, abs_nonneg _, abs_le.mpr ⟨by linarith [le_max_left (-(i.1:ℝ)) (i.2:ℝ), hx.1],
        hx.2.trans (le_max_right _ _)⟩⟩
  have hlo := mul_self_le_mul_self hmag.1 hmag.2.1
  have hhi := mul_self_le_mul_self (abs_nonneg _) hmag.2.2
  rw [abs_mul_abs_self] at hlo hhi
  change ((max (-scaleS) (fdiv (2*l*l) scaleS-scaleS):ℤ):ℝ) ≤ _ ∧
    _ ≤ ((min scaleS (cdiv (2*h*h) scaleS-scaleS):ℤ):ℝ)
  push_cast
  have hs : 0 < scaleS := by decide
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*y)) scale_pos.le]
  · rw [sub_le_iff_le_add]
    apply (fdiv_sound _ _ hs).trans
    apply (div_le_iff₀ scale_pos).2
    push_cast
    rw [Real.cos_two_mul]
    dsimp [x] at hlo
    nlinarith only [hlo]
  · nlinarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one (2*y)) scale_pos.le]
  · rw [le_sub_iff_add_le]
    apply le_trans _ (cdiv_sound _ _ hs)
    apply (le_div_iff₀ scale_pos).2
    push_cast
    rw [Real.cos_two_mul]
    dsimp [x] at hhi
    nlinarith only [hhi]

private theorem cosIter_spec (k : Nat) (i : Int × Int) (y : ℝ)
    (h : Bounds i (sR*Real.cos y)) : Bounds (cosDouble^[k] i) (sR*Real.cos (2^k*y)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ, show (2:ℝ)^k*2*y = 2*(2^k*y) by ring]
    exact cosDouble_spec ih

theorem cosFixed_sound (p q : Int) (hq : 0 < q)
    (hfuel : 4*p.natAbs ≤ 2^20*q.toNat) :
    let (lo,hi) := cosFixed p q
    (lo:ℝ)/(scaleS:ℝ) ≤ Real.cos ((p:ℝ)/q) ∧ Real.cos ((p:ℝ)/q) ≤ (hi:ℝ)/(scaleS:ℝ) := by
  let pa := Int.ofNat p.natAbs
  obtain ⟨hd, hy, he⟩ := reduced_angle pa q hq hfuel
  have h := cosIter_spec (halveSteps pa q 20 0).1 _ _ (cosBase_spec pa _ hd (Int.natCast_nonneg _) hy)
  rw [he] at h
  have heq : (pa:ℝ)/q = |(p:ℝ)/q| := by
    simp [pa, abs_div, abs_of_pos (show (0:ℝ) < q by exact_mod_cast hq), Nat.cast_natAbs]
  rw [heq, Real.cos_abs] at h
  exact bounds_unscale h

theorem exp_three_gt_twenty : (20:ℝ) < Real.exp 3 := by
  rw [show (3:ℝ) = ((3:Nat):ℝ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
  exact (by norm_num : (20:ℝ) < 2.7182818283^3).trans
    (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide))

theorem exp_three_lt_twentyone : Real.exp 3 < (21:ℝ) := by
  rw [show (3:ℝ) = ((3:Nat):ℝ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : 3 ≠ 0)).trans
    (by norm_num)

end Conjectures.UniversalIonization.IntervalArith
