import Conjectures.BeIonization.Bernstein

namespace BeIonization.HomogeneousBe7

open BeIonization.Bernstein
open scoped RealInnerProductSpace
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

def radiusSum {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ i, ‖x i‖

def weightedRepulsionHalf {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if (i : ℕ) < (j : ℕ) then
    (‖x i‖^2 + ‖x j‖^2 + 1/2) / ‖x i - x j‖ else 0

def P₂ (t : ℝ) := (3*t^2-1)/2
def P₃ (t : ℝ) := (5*t^3-3*t)/2

def minorant (v w : ℝ) :=
  let t := 2*w-1
  791/1000 + 425/1000*v*t + 40/1000*v*P₃ t +
    121/2000*v^2*P₂ t + 221/2000*v^4*P₂ t

private def gridPoly : List (List ℚ) :=
  [[1497276],
   [-1057480,-5913516,7593600,-5062400],
   [-247744,4302144,-5420424,8150400,-9209600,7680000,-2560000],
   [225060,-746336,-1451184,6102344,-9936000,11948800,-7680000,2560000],
   [-713885,4146096,-2904152,-4739328,7207244,-5808000,2323200],
   [411060,-2928195,6210324,-9228088,9553848,-3716124],
   [-53482,230724,1074944,-6730776,12200968,-10608000,4243200],
   [0,53482,-641784,2567136,-3850704,1925352],
   [-48841,586092,-2344368,3516552,-1758276],
   [0,48841,-586092,2344368,-3516552,1758276]]

private theorem grid_eval (v w : ℝ) : evalPoly2D gridPoly v w =
    4000000*((1-v/2)^2-(1-v*w)*(minorant v w)^2) := by
  norm_num [evalPoly2D, evalPolyReal, horner, gridPoly, minorant, P₂, P₃]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf0 : checkBernstein2D gridPoly (0) (1/2) (0) (1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf100 : checkBernstein2D gridPoly (1/2) (3/4) (0) (1/2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf1010 : checkBernstein2D gridPoly (3/4) (1) (0) (1/4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf1011 : checkBernstein2D gridPoly (3/4) (1) (1/4) (1/2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf1100 : checkBernstein2D gridPoly (1/2) (3/4) (1/2) (3/4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf11010 : checkBernstein2D gridPoly (1/2) (5/8) (3/4) (1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf11011 : checkBernstein2D gridPoly (5/8) (3/4) (3/4) (1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf11100 : checkBernstein2D gridPoly (3/4) (7/8) (1/2) (3/4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf111010 : checkBernstein2D gridPoly (7/8) (1) (1/2) (5/8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf111011 : checkBernstein2D gridPoly (7/8) (1) (5/8) (3/4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf1111 : checkBernstein2D gridPoly (3/4) (1) (3/4) (1) = true := by decide +kernel

theorem minorant_square_nonneg (v w : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) : 0 ≤ (1-v/2)^2-(1-v*w)*(minorant v w)^2 := by
  have gv : 0 ≤ evalPoly2D gridPoly v w := by
    obtain ⟨hv₀,hv₁⟩ := hv
    obtain ⟨hw₀,hw₁⟩ := hw
    by_cases h0 : v ≤ 1/2
    · apply checkBernstein2D_sound _ _ _ _ _ leaf0
      all_goals constructor <;> push_cast <;> linarith
    · by_cases h1 : w ≤ 1/2
      · by_cases h2 : v ≤ 3/4
        · apply checkBernstein2D_sound _ _ _ _ _ leaf100
          all_goals constructor <;> push_cast <;> linarith
        · by_cases h3 : w ≤ 1/4
          · apply checkBernstein2D_sound _ _ _ _ _ leaf1010
            all_goals constructor <;> push_cast <;> linarith
          · apply checkBernstein2D_sound _ _ _ _ _ leaf1011
            all_goals constructor <;> push_cast <;> linarith
      · by_cases h2 : v ≤ 3/4
        · by_cases h3 : w ≤ 3/4
          · apply checkBernstein2D_sound _ _ _ _ _ leaf1100
            all_goals constructor <;> push_cast <;> linarith
          · by_cases h4 : v ≤ 5/8
            · apply checkBernstein2D_sound _ _ _ _ _ leaf11010
              all_goals constructor <;> push_cast <;> linarith
            · apply checkBernstein2D_sound _ _ _ _ _ leaf11011
              all_goals constructor <;> push_cast <;> linarith
        · by_cases h3 : w ≤ 3/4
          · by_cases h4 : v ≤ 7/8
            · apply checkBernstein2D_sound _ _ _ _ _ leaf11100
              all_goals constructor <;> push_cast <;> linarith
            · by_cases h5 : w ≤ 5/8
              · apply checkBernstein2D_sound _ _ _ _ _ leaf111010
                all_goals constructor <;> push_cast <;> linarith
              · apply checkBernstein2D_sound _ _ _ _ _ leaf111011
                all_goals constructor <;> push_cast <;> linarith
          · apply checkBernstein2D_sound _ _ _ _ _ leaf1111
            all_goals constructor <;> push_cast <;> linarith
  rw [grid_eval] at gv
  linarith

open MeasureTheory Set

private theorem laplace (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∫ t : ℝ in Ioi 0, t^m * Real.exp (-(a*t)) = m.factorial / a^(m+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (m : ℝ)+1 by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast] at h
  simpa [div_pow, div_eq_mul_inv, mul_comm] using h

/-- Finite Laplace Gram form for positive radii and arbitrary real weights. -/
private theorem laplace_psd {N : ℕ} (m : ℕ) (r u : Fin N → ℝ) (hr : ∀ i, 0 < r i) :
    0 ≤ ∑ i, ∑ j, u i*u j/(r i+r j)^(m+1) := by
  let F (i j : Fin N) (t : ℝ) := (u i*u j)*(t^m*Real.exp (-((r i+r j)*t)))
  have hI (i j : Fin N) : IntegrableOn (F i j) (Ioi 0) := by
    have hm := laplace m _ (add_pos (hr i) (hr j))
    have hp : 0 < (m.factorial : ℝ)/(r i+r j)^(m+1) := by positivity [hr i, hr j]
    exact (Integrable.of_integral_ne_zero (hm.trans_ne hp.ne')).const_mul _
  have he (i j : Fin N) : ∫ t in Ioi 0, F i j t =
      (m.factorial : ℝ)*(u i*u j/(r i+r j)^(m+1)) := by
    rw [show (fun t => F i j t) = _ by rfl, integral_const_mul, laplace m _ (add_pos (hr i) (hr j))]
    ring
  have h := setIntegral_nonneg (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := fun t : ℝ => ∑ i, ∑ j, F i j t)
    (by
      intro t ht
      have hs : (∑ i, ∑ j, F i j t) = t^m*(∑ i, u i*Real.exp (-(r i*t)))^2 := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [F, add_mul, neg_add_rev, Real.exp_add]
        ring
      exact hs ▸ mul_nonneg (pow_nonneg ht.le _) (sq_nonneg _))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))] at h
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j), he, ← Finset.mul_sum] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

def direction (x : Space) : Space :=
  if x = 0 then EuclideanSpace.single 0 1 else ‖x‖⁻¹ • x

private theorem norm_direction (x : Space) : ‖direction x‖ = 1 := by
  by_cases h : x = 0
  · simp [direction,h]
  · simp [direction,h,norm_smul]

private theorem radius_direction (x : Space) : ‖x‖ • direction x = x := by
  by_cases h : x = 0
  · simp [h]
  · simp [direction,h,smul_smul]

inductive LegendreDegree where
  | one | two | three

def legendre : LegendreDegree → ℝ → ℝ
  | .one => id
  | .two => P₂
  | .three => P₃

private abbrev Feature := ℝ × (Space → ℝ)

-- Real spherical harmonics on the unit sphere, with their squared
-- normalization constants kept outside the coordinate functions.
private def features : LegendreDegree → List Feature
  | .one => [(1,fun x => x 0),(1,fun x => x 1),(1,fun x => x 2)]
  | .two =>
    [(1,fun x => (3*x 2^2-1)/2), (3,fun x => x 0*x 2), (3,fun x => x 1*x 2),
     (3/4,fun x => x 0^2-x 1^2), (3,fun x => x 0*x 1)]
  | .three =>
    [(1,fun x => x 2*(5*x 2^2-3)/2),
     (3/8,fun x => x 0*(5*x 2^2-1)), (3/8,fun x => x 1*(5*x 2^2-1)),
     (15/4,fun x => x 2*(x 0^2-x 1^2)), (15,fun x => x 0*x 1*x 2),
     (5/8,fun x => x 0*(x 0^2-3*x 1^2)), (5/8,fun x => x 1*(3*x 0^2-x 1^2))]

private def featureSum (fs : List Feature) (x y : Space) : ℝ :=
  (fs.map (fun (c,f) => c*f x*f y)).sum

private theorem features_pos (l : LegendreDegree) : ∀ a ∈ features l, 0 ≤ a.1 := by
  cases l <;> norm_num [features]

private theorem features_eq (l : LegendreDegree) (x y : Space) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    featureSum (features l) x y = legendre l ⟪x,y⟫ := by
  have unit (z : Space) (h : ‖z‖=1) : z 0^2+z 1^2+z 2^2-1 = 0 := by
    have e := real_inner_self_eq_norm_sq z
    rw [PiLp.inner_apply] at e
    simp [Fin.sum_univ_succ, h] at e
    nlinarith
  have ux := unit x hx
  have uy := unit y hy
  cases l <;>
    simp [featureSum, features, legendre, P₂, P₃, PiLp.inner_apply, Fin.sum_univ_succ] <;> grobner


private theorem feature_psd {N : ℕ} (m : ℕ) (r u : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (n : Fin N → Space) (fs : List Feature) (hp : ∀ a ∈ fs, 0 ≤ a.1) :
    0 ≤ ∑ i, ∑ j, u i*u j/(r i+r j)^(m+1) * featureSum fs (n i) (n j) := by
  induction fs with
  | nil => simp [featureSum]
  | cons a fs ih =>
    have ha := hp a (by simp)
    have hb := ih (fun b hb => hp b (by simp [hb]))
    have hc := laplace_psd m r (fun i => u i * a.2 (n i)) hr
    have step (i j : Fin N) :
        u i*u j/(r i+r j)^(m+1) * featureSum (a::fs) (n i) (n j) =
        a.1*((u i*a.2 (n i))*(u j*a.2 (n j))/(r i+r j)^(m+1)) +
          u i*u j/(r i+r j)^(m+1) * featureSum fs (n i) (n j) := by
      simp [featureSum]; ring
    simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg ha hc) hb

def pairSum {N : ℕ} (f : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

private theorem double_eq {N : ℕ} (f : Fin N → Fin N → ℝ) (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2*pairSum f + ∑ i, f i i := by
  have eqn (i j : Fin N) : f i j = (if i < j then f i j else 0) +
      (if j < i then f j i else 0) + (if j=i then f i i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.asymm,h.ne']
    · simp [h]
    · simp [h,h.asymm,h.ne,hs i j]
  calc
    _ = ∑ i, ∑ j, ((if i < j then f i j else 0) +
        (if j < i then f j i else 0) + (if j=i then f i i else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => eqn i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pairSum]
      rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
      ring

def radialV (r s : ℝ) := 4*r*s/(r+s)^2

def angularRadialKernel (k : ℕ) (l : LegendreDegree) (x y : Space) :=
  (‖x‖+‖y‖)*(radialV ‖x‖ ‖y‖)^k * legendre l ⟪direction x,direction y⟫

theorem laplace_legendre_pair_bound {N : ℕ} (x : Fin N → Space) (k : ℕ) (l : LegendreDegree) (hk : 0 < k) :
    -radiusSum x ≤ pairSum (fun i j => angularRadialKernel k l (x i) (x j)) := by
  let r (i : Fin N) := ‖x i‖
  let t (i : Fin N) := if r i = 0 then 1 else r i
  let m := 2*k-2
  have hm : 2*k=m+2 := by dsimp [m]; omega
  have hp (i : Fin N) : 0 < t i := by
    dsimp [t]
    split
    · norm_num
    · exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm ‹r i ≠ 0›)
  have key (i j : Fin N) : angularRadialKernel k l (x i) (x j) =
      4^k*((r i)^k*(r j)^k/(t i+t j)^(m+1) *
        featureSum (features l) (direction (x i)) (direction (x j))) := by
    rw [features_eq _ _ _ (norm_direction _) (norm_direction _)]
    change (r i+r j)*(radialV (r i) (r j))^k * _ = _
    by_cases hi : r i = 0
    · simp [hi,radialV,zero_pow hk.ne']
    by_cases hj : r j = 0
    · simp [hj,radialV,zero_pow hk.ne']
    have hsum : 0 < r i+r j := by
      have := lt_of_le_of_ne (show 0 ≤ r i from norm_nonneg _) (Ne.symm hi)
      exact add_pos_of_pos_of_nonneg this (norm_nonneg _)
    simp only [radialV, t, ite_false, hi, hj, div_pow, mul_pow, ← pow_mul, hm,
      show m+2=m+1+1 by omega, pow_succ (r i+r j) (m+1)]
    field_simp [hsum.ne']
  have h := feature_psd m t (fun i => (r i)^k) hp (fun i => direction (x i))
    (features l) (features_pos _)
  have hfull : 0 ≤ ∑ i, ∑ j, angularRadialKernel k l (x i) (x j) := by
    simp_rw [key, ← Finset.mul_sum]
    exact mul_nonneg (by positivity) h
  have hsym (i j : Fin N) : angularRadialKernel k l (x i) (x j) = angularRadialKernel k l (x j) (x i) := by
    unfold angularRadialKernel radialV
    rw [real_inner_comm (direction (x i)) (direction (x j))]
    ring
  have diag (i : Fin N) : angularRadialKernel k l (x i) (x i) = 2*‖x i‖ := by
    by_cases hz : ‖x i‖ = 0
    · simp [angularRadialKernel,hz]
    have hvdiag : radialV ‖x i‖ ‖x i‖ = 1 := by unfold radialV; field_simp; nlinarith
    cases l <;> norm_num [angularRadialKernel,hvdiag,norm_direction,legendre,P₂,P₃] <;> ring
  rw [double_eq _ hsym] at hfull
  simp_rw [diag, ← Finset.mul_sum] at hfull
  unfold radiusSum
  linarith

private theorem pair_mono {N : ℕ} {f g : Fin N → Fin N → ℝ}
    (h : ∀ i j, i < j → f i j ≤ g i j) : pairSum f ≤ pairSum g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    by_cases hij : i < j <;> simp [hij, h]

private theorem pair_add {N : ℕ} (f g : Fin N → Fin N → ℝ) :
    pairSum (fun i j => f i j + g i j) = pairSum f + pairSum g := by
  simp only [pairSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

private theorem pair_mul {N : ℕ} (a : ℝ) (f : Fin N → Fin N → ℝ) :
    pairSum (fun i j => a*f i j) = a*pairSum f := by
  simp only [pairSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

private theorem pair_const (N : ℕ) (a : ℝ) :
    pairSum (fun _ _ : Fin N => a) = a*N*((N:ℝ)-1)/2 := by
  have h := double_eq (fun _ _ : Fin N => a) (by simp)
  simp at h
  linarith

private theorem pair_radius {N : ℕ} (x : Fin N → Space) :
    pairSum (fun i j => ‖x i‖+‖x j‖) = ((N:ℝ)-1)*radiusSum x := by
  have h := double_eq (fun i j => ‖x i‖+‖x j‖) (fun _ _ => add_comm ..)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, radiusSum] at *
  linarith

private theorem radius_pos {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) : 0 < radiusSum x := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij := hd i j (by simp [i,j,Fin.ext_iff])
  have bound (k : Fin N) : ‖x k‖ ≤ radiusSum x :=
    Finset.single_le_sum (fun a _ => norm_nonneg (x a)) (Finset.mem_univ k)
  by_cases h : x i = 0
  · exact (norm_pos_iff.mpr (fun hj => hij (h.trans hj.symm))).trans_le (bound j)
  · exact (norm_pos_iff.mpr h).trans_le (bound i)

/-- The reciprocal-distance estimate uses the tangent to 1/d at twice the
mean radius, together with the triangle inequality on each distinct pair. -/
theorem cauchy_pair_bound {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)^2*((N:ℝ)-1)/(4*radiusSum x) ≤ pairSum (fun i j => 1/‖x i-x j‖) := by
  let a := 2*radiusSum x/N
  have hnn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hR := radius_pos hN x hd
  have ht := pair_mono (f := fun i j => 2*a + (-1)*(‖x i‖+‖x j‖))
    (g := fun i j => a^2*(1/‖x i-x j‖)) (fun i j hij => by
      have hd' := norm_pos_iff.mpr (sub_ne_zero.mpr (hd i j hij.ne))
      have tri := norm_sub_le (x i) (x j)
      calc
        _ ≤ 2*a-‖x i-x j‖ := by linarith
        _ ≤ _ := by
          rw [mul_one_div, le_div_iff₀ hd']
          nlinarith [sq_nonneg (a-‖x i-x j‖)])
  rw [pair_add, pair_mul (-1), pair_mul (a^2), pair_radius, pair_const] at ht
  dsimp [a] at ht
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp [hnn.ne'] at ht
  nlinarith only [ht]

private theorem pair_minorant (x y : Space) (hxy : x ≠ y) :
    let s := ‖x‖+‖y‖
    let v := radialV ‖x‖ ‖y‖
    let w := (1+⟪direction x,direction y⟫)/2
    s * minorant v w ≤ (‖x‖^2+‖y‖^2)/‖x-y‖ := by
  dsimp only
  let s := ‖x‖+‖y‖
  let v := radialV ‖x‖ ‖y‖
  let c := ⟪direction x,direction y⟫
  let w := (1+c)/2
  change s * minorant v w ≤ _
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hs : 0<s := hd.trans_le (norm_sub_le _ _)
  have hv : v ∈ Icc (0:ℝ) 1 := by
    constructor
    · dsimp [v,radialV]; positivity
    · apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
      dsimp [s]; nlinarith [sq_nonneg (‖x‖-‖y‖)]
  have hc : |c| ≤ 1 := by simpa [c,norm_direction] using abs_real_inner_le_norm (direction x) (direction y)
  have hw : w ∈ Icc (0:ℝ) 1 := by
    have hh := abs_le.mp hc
    dsimp [w]; constructor <;> linarith [hh.1,hh.2]
  have hi : ⟪x,y⟫ = ‖x‖*‖y‖*c := by
    calc
      _ = ⟪‖x‖ • direction x,‖y‖ • direction y⟫ := by rw [radius_direction,radius_direction]
      _ = _ := by simp [real_inner_smul_left, real_inner_smul_right,c]; ring
  have e₁ : 1-v/2 = (‖x‖^2+‖y‖^2)/s^2 := by
    dsimp [v,radialV]; change 1-(4*‖x‖*‖y‖/s^2)/2 = _
    field_simp [hs.ne']; dsimp [s]; ring
  have e₂ : 1-v*w = ‖x-y‖^2/s^2 := by
    dsimp [w,v,radialV]; change 1-(4*‖x‖*‖y‖/s^2)*((1+c)/2) = _
    rw [norm_sub_sq_real, hi]
    field_simp [hs.ne']; dsimp [s]; ring
  have hb := minorant_square_nonneg v w hv hw
  rw [e₁,e₂] at hb
  field_simp [hs.ne'] at hb
  apply (le_div_iff₀ hd).mpr
  have hn : 0 ≤ ‖x‖^2+‖y‖^2 := by positivity
  apply le_of_pow_le_pow_left₀ (n := 2) (by omega) hn
  nlinarith only [hb]

private theorem coercivity {N : ℕ} (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    ((791*(N:ℝ)-1427)/1000)*radiusSum x ≤
      pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) := by
  let K k l (i j : Fin N) := angularRadialKernel k l (x i) (x j)
  have hp := pair_mono (f := fun i j => 791/1000*(‖x i‖+‖x j‖) +
      425/1000*K 1 .one i j + 40/1000*K 1 .three i j + 121/2000*K 2 .two i j + 221/2000*K 4 .two i j)
    (g := fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) (fun i j hij => by
      apply le_trans (le_of_eq _) (pair_minorant _ _ (hd i j hij.ne))
      simp [K,angularRadialKernel,minorant,legendre,P₂,P₃]; ring)
  rw [pair_add, pair_add, pair_add, pair_add, pair_mul, pair_mul, pair_mul, pair_mul,
    pair_mul, pair_radius] at hp
  have h₁ := laplace_legendre_pair_bound x 1 .one (by decide)
  have h₂ := laplace_legendre_pair_bound x 1 .three (by decide)
  have h₃ := laplace_legendre_pair_bound x 2 .two (by decide)
  have h₄ := laplace_legendre_pair_bound x 4 .two (by decide)
  dsimp only [K] at hp
  linarith

theorem constant_screen_ge_seven (N : ℕ) (hN : 7 ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hdist : ∀ i j, i ≠ j → x i ≠ x j) :
    weightedRepulsionHalf x - 4 * radiusSum x ≥ (N : ℝ) * (4 / 7 : ℝ) := by
  let R := radiusSum x
  have hR : 0 < R := radius_pos (by omega) x hdist
  have hn : (7:ℝ) ≤ N := by exact_mod_cast hN
  have splitE : weightedRepulsionHalf x =
      pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) +
      (1/2)*pairSum (fun i j => 1/‖x i-x j‖) := by
    rw [← pair_mul, ← pair_add]
    unfold weightedRepulsionHalf pairSum
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (if i<j then _ else _) = (if i<j then _ else _)
    split <;> ring
  rw [splitE]
  have h₁ := coercivity x hdist
  have h₂ := cauchy_pair_bound (by omega) x hdist
  change ((791*(N:ℝ)-1427)/1000)*R ≤ _ at h₁
  change (N:ℝ)^2*((N:ℝ)-1)/(4*R) ≤ _ at h₂
  change _ - 4*R ≥ _
  have hδ : (11/100:ℝ)*R ≤ ((791*(N:ℝ)-1427)/1000)*R-4*R := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) hR.le]
  have hsmall : (N:ℝ)^2*6/(4*R) ≤ (N:ℝ)^2*((N:ℝ)-1)/(4*R) := by
    gcongr; linarith
  have hAM : (N:ℝ)*(4/7) ≤ 11/100*R + (1/2)*((N:ℝ)^2*6/(4*R)) := by
    field_simp [hR.ne']
    nlinarith only [sq_nonneg (11*R-200/7*(N:ℝ)), sq_nonneg (N:ℝ)]
  linarith

end
end BeIonization.HomogeneousBe7
