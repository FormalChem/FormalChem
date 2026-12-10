import ChemPaperLib.SurfaceAndCatalysis.TriangularPairDiffusion.Relaxation

/-! # From microscopic bond exchanges to the nearest-neighbour readout

The physical backward generator acts on observables of Boolean H occupancy
configurations. The pair-moment identity expresses its action using six
coefficients, without enumerating the fixed-inventory configuration space.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.TriangularPairDiffusion

open Finset ContinuousLinearMap
open scoped BigOperators
noncomputable section

abbrev Configuration := Site → Bool
abbrev Observable := Configuration → ℝ
abbrev Bond := Site × Fin 3

def swapBond (b : Bond) : Equiv.Perm Site := Equiv.swap b.1 (b.1 + direction b.2)

private theorem translate_swap (z a b x : Site) :
    Equiv.swap (z+a) (z+b) (z+x) = z + Equiv.swap a b x := by
  by_cases ha : x = a
  · subst x; simp
  by_cases hb : x = b
  · subst x; simp
  simp [Equiv.swap_apply_def, ha, hb]

/-- The diagonal contributes no pair. -/
def kernel (v : Profile) (x y : Site) : ℝ :=
  if x = y then 0 else v (shell (y-x))

theorem physical_pair_generator (v : Profile) (x y : Site) :
    ∑ b : Bond, (kernel v (swapBond b x) (swapBond b y) - kernel v x y) =
      kernel (rhs v) x y := by
  by_cases h : x = y
  · subst y; simp [kernel]
  let r := y - x
  have hr : r ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  let shift : Equiv.Perm Bond := (Equiv.addLeft x).prodCongr (Equiv.refl _)
  have hs (b : Bond) (c : Site) :
      swapBond (shift b) (x + c) = x + swapBond b c := by
    change Equiv.swap (x+b.1) ((x+b.1)+direction b.2) (x+c) = _
    rw [add_assoc, translate_swap]
    rfl
  have hx (b : Bond) : swapBond (shift b) x = x + swapBond b 0 := by simpa using hs b 0
  have hy (b : Bond) : swapBond (shift b) y = x + swapBond b r := by
    simpa [r, add_comm] using hs b r
  let term := fun b : Bond => kernel v (swapBond b x) (swapBond b y) - kernel v x y
  calc
    ∑ b, term b = ∑ b, term (shift b) := (Equiv.sum_comp shift term).symm
    _ = ∑ b : Bond, (v (shell (movedSeparation r b)) - v (shell r)) := by
      apply sum_congr rfl
      intro b _
      have nh := (swapBond (shift b)).injective.ne h
      simp only [term, kernel, ite_eq_right nh, ite_eq_right h]
      rw [hx, hy]
      have he : x + swapBond b r - (x + swapBond b 0) = movedSeparation r b := by
        change x + swapBond b r - (x + swapBond b 0) = swapBond b r - swapBond b 0
        abel
      rw [he]
    _ = _ := by simpa [kernel,h,r] using radial_generator v r hr

def pairWeight (η : Configuration) (x y : Site) : ℝ := if η x && η y then 1 else 0

def moment (v : Profile) (η : Configuration) : ℝ :=
  ∑ x, ∑ y, kernel v x y * pairWeight η x y

private theorem moment_swap (v : Profile) (η : Configuration) (b : Bond) :
    moment v (η ∘ swapBond b) =
      ∑ x, ∑ y, kernel v (swapBond b x) (swapBond b y) * pairWeight η x y := by
  let k := fun x y => kernel v (swapBond b x) (swapBond b y) * pairWeight η x y
  calc
    _ = ∑ x, ∑ y, k (swapBond b x) (swapBond b y) := by
      simp [moment, k, swapBond, pairWeight]
    _ = ∑ x, ∑ y, k (swapBond b x) y := by
      apply sum_congr rfl
      intro x _
      exact Equiv.sum_comp (swapBond b) _
    _ = _ := Equiv.sum_comp (swapBond b) (fun x => ∑ y, k x y)

/-- One unit-rate independent clock per unordered bond, including exchanges
that leave a Boolean configuration unchanged. -/
def microscopic (f : Observable) (η : Configuration) : ℝ :=
  ∑ b : Bond, (f (η ∘ swapBond b) - f η)

theorem moment_generator (v : Profile) (η : Configuration) :
    microscopic (moment v) η = moment (rhs v) η := by
  let d := fun b x y => kernel v (swapBond b x) (swapBond b y) - kernel v x y
  calc
    _ = ∑ b : Bond, ∑ x, ∑ y, d b x y * pairWeight η x y := by
      unfold microscopic
      apply sum_congr rfl
      intro b _
      rw [moment_swap]
      simp only [d, sub_mul, sum_sub_distrib, moment]
    _ = ∑ x, ∑ y, (∑ b : Bond, d b x y) * pairWeight η x y := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by simp only [d, physical_pair_generator, moment]

set_option maxHeartbeats 1800000 in
private theorem moment_decompose (v : Profile) (η : Configuration) :
    moment v η = ∑ j : Shell, v j * (overlap η j : ℝ) := by
  have shift (x : Site) : (∑ y, kernel v x y * pairWeight η x y) =
      ∑ r : Site, (if r = 0 then 0 else v (shell r)) * pairWeight η x (x+r) := by
    calc
      _ = ∑ r : Site, kernel v x (x+r) * pairWeight η x (x+r) :=
        (Equiv.sum_comp (Equiv.addLeft x) (fun y => kernel v x y * pairWeight η x y)).symm
      _ = _ := by
        apply sum_congr rfl
        intro r _
        by_cases h : r = 0 <;> simp [kernel, h]
  unfold moment
  simp_rw [shift]
  rw [sum_comm]
  calc
    _ = ∑ r : Site, ∑ j : Shell, v j * (if r ≠ 0 ∧ shell r = j then
          ∑ x, pairWeight η x (x+r) else 0) := by
      apply sum_congr rfl
      intro r _
      by_cases h : r = 0 <;> simp [h, mul_ite, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum]
      congr 1
      simp only [overlap, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, pairWeight]

theorem moment_weighted (v : Profile) (η : Configuration) :
    moment v η = 36 * weighted v (initial η) := by
  rw [moment_decompose]
  suffices h : ∀ n : Profile, (∑ j, v j * n j) =
      36 * weighted v (fun j => n j / (36 * (size j : ℝ))) from h _
  intro n
  simp [weighted, size, Fin.sum_univ_succ]
  ring

def momentMap : Profile →L[ℝ] Observable where
  toFun := moment
  map_add' u v := by
    funext η
    change moment (u+v) η = moment u η + moment v η
    rw [moment_decompose, moment_decompose, moment_decompose]
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c v := by
    funext η
    change moment (c • v) η = c * moment v η
    rw [moment_decompose, moment_decompose]
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  cont := by
    apply continuous_pi
    intro η
    change Continuous (fun v : Profile => moment v η)
    simp_rw [moment_decompose]
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const

def microGenerator : Observable →L[ℝ] Observable where
  toFun := microscopic
  map_add' f g := by funext η; simp [microscopic, add_sub_add_comm, sum_add_distrib]
  map_smul' c f := by funext η; simp [microscopic, smul_eq_mul, mul_sub, mul_sum]; ring
  cont := by unfold microscopic; fun_prop

/-- The backward Markov semigroup evaluated at an initial configuration. -/
def microFlow (f : Observable) (t : ℝ) : Observable :=
  (NormedSpace.exp (t • microGenerator)) f

set_option maxRecDepth 8192 in
theorem moment_semigroup (v : Profile) (t : ℝ) :
    microFlow (moment v) t = moment (flow v t) := by
  have hp (n : ℕ) : ((t • microGenerator)^n) (momentMap v) =
      momentMap (((t • generator)^n) v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp only [smul_apply, map_smul]
      let k := ((t • generator)^n) v
      have hm : microscopic (moment k) = moment (rhs k) := funext (moment_generator k)
      change t • microscopic (moment k) = t • moment (rhs k)
      exact congrArg (fun f : Observable => t • f) hm
  have hl := (ContinuousLinearMap.apply ℝ Observable (momentMap v)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • microGenerator))
  have hr := momentMap.hasSum ((ContinuousLinearMap.apply ℝ Profile v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • generator)))
  change ((ContinuousLinearMap.apply ℝ Observable (momentMap v)) (NormedSpace.exp (t • microGenerator))) =
    momentMap ((ContinuousLinearMap.apply ℝ Profile v) (NormedSpace.exp (t • generator)))
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  apply tsum_congr
  intro n
  change (n.factorial : ℝ)⁻¹ • (((t • microGenerator)^n) (momentMap v)) =
    momentMap ((n.factorial : ℝ)⁻¹ • (((t • generator)^n) v))
  rw [hp, map_smul]

private theorem weighted_deriv {p q : ℝ → Profile} {dp dq : Profile} {s : ℝ}
    (hp : HasDerivAt p dp s) (hq : HasDerivAt q dq s) :
    HasDerivAt (fun t => weighted (p t) (q t)) (weighted dp (q s) + weighted (p s) dq) s := by
  have d (i : Shell) := (hasDerivAt_pi.mp hp i).mul (hasDerivAt_pi.mp hq i)
  have H := ((((((d 0).const_mul 6).add ((d 1).const_mul 6)).add ((d 2).const_mul 3)).add
    ((d 3).const_mul 6)).add ((d 4).const_mul 12)).add ((d 5).const_mul 2)
  convert H using 1
  · ext u; dsimp [weighted]; ring
  · dsimp [weighted]; ring

private theorem weighted_flow (u v : Profile) (t : ℝ) :
    weighted (flow u t) v = weighted u (flow v t) := by
  let f := fun s => weighted (flow u s) (flow v (t-s))
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have inner : HasDerivAt (fun z : ℝ => t-z) (-1) s := by
      exact (hasDerivAt_id' s).const_sub t
    have back := (flow_deriv v (t-s)).scomp s inner
    apply (weighted_deriv (flow_deriv u s) back).congr_deriv
    rw [← weighted_reversibility]
    simp [weighted, smul_eq_mul]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  simpa [f] using hc

/-- For every Boolean configuration, the expected nearest-neighbour fraction
under the full site-exchange process equals the first coordinate of the exact
six-dimensional solution with that configuration's shell profile. -/
theorem microscopic_nearest (η : Configuration) (t : ℝ) :
    microFlow (fun ξ => initial ξ 0) t η = flow (initial η) t 0 := by
  let basis : Profile := ![1,0,0,0,0,0]
  have hobs : moment basis = (216 : ℝ) • (fun ξ => initial ξ 0) := by
    funext ξ
    simp [moment_weighted, weighted, basis, smul_eq_mul]
    ring
  have h := congrFun (moment_semigroup basis t) η
  rw [hobs, moment_weighted, weighted_flow] at h
  simp [microFlow, map_smul, weighted, basis, smul_eq_mul] at h ⊢
  linarith

theorem microscopic_flux_bound (kf kr : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |tafel kf kr (microFlow (fun ξ => initial ξ 0) t rows) -
       tafel kf kr (microFlow (fun ξ => initial ξ 0) t isolated)| ≤
       |kf-kr| * (Real.sqrt (29/162) * Real.exp (-(9/2)*t)) := by
  simp_rw [microscopic_nearest]
  exact prepared_flux_bound kf kr ht

def inventory (η : Configuration) : ℕ := (univ.filter fun x => η x = true).card

/-- Exact finite-inventory normalization. The shell-weighted two-point count
equals the number of ordered pairs of distinct occupied sites divided by 36. -/
theorem inventory_mass (η : Configuration) :
    36 * mass (initial η) = (inventory η : ℝ) * ((inventory η : ℝ)-1) := by
  let occ := fun x : Site => if η x then (1 : ℝ) else 0
  have bitSum : (∑ x, occ x) = (inventory η : ℝ) := by simp [inventory,occ]
  have pair (x y : Site) : kernel (fun _ => 1) x y * pairWeight η x y =
      occ x * occ y - if y = x then occ x else 0 := by
    by_cases h : x = y
    · subst y
      cases h : η x <;> simp [kernel,pairWeight,occ,h]
    · cases ha : η x <;> cases hb : η y <;> simp [kernel,pairWeight,occ,h,Ne.symm h,ha,hb]
  have hm : moment (fun _ => 1) η = (∑ x, occ x)^2 - ∑ x, occ x := by
    unfold moment
    simp_rw [pair]
    simp [sum_sub_distrib, ← mul_sum, ← sum_mul, sq]
  rw [moment_weighted,bitSum] at hm
  simpa [weighted,mass,mul_sub,sq] using hm

private theorem uniform_first (c t : ℝ) : flow (fun _ => c) t 0 = c := by
  let e : Profile := ![1,0,0,0,0,0]
  have h := weighted_flow e (fun _ => c) t
  have hl : weighted (flow e t) (fun _ => c) = c * mass (flow e t) := by
    unfold weighted mass
    ring
  rw [hl,flow_mass] at h
  simp [weighted,mass,e] at h
  linarith

/-- All configurations with twelve H atoms converge in this readout to 11/105,
with an explicit bound from their initial shell-averaged pair deviations. -/
theorem fixed_inventory_decay (η : Configuration) (hH : inventory η = 12) {t : ℝ} (ht : 0 ≤ t) :
    let v : Profile := initial η - fun _ => 11/105
    |microFlow (fun ξ => initial ξ 0) t η - 11/105| ≤
      Real.sqrt (weighted v v / 6) * Real.exp (-(9/2)*t) := by
  let v : Profile := initial η - fun _ => 11/105
  have hm := inventory_mass η
  rw [hH] at hm
  norm_num at hm
  have hv : mass v = 0 := by
    have heq : mass v = mass (initial η) - 35*(11/105) := by
      simp [v,mass]
      ring
    rw [heq]
    linarith
  have hd : flow v t 0 = flow (initial η) t 0 - 11/105 := by
    calc
      _ = flow (initial η) t 0 - flow (fun _ => 11/105) t 0 := by simp [v,flow]
      _ = _ := by rw [uniform_first]
  dsimp only
  rw [microscopic_nearest, ← hd]
  exact nearest_decay v hv ht

end
end ChemPaperLib.SurfaceAndCatalysis.TriangularPairDiffusion
