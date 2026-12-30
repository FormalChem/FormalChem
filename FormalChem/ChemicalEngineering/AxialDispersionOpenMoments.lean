module

public import FormalChem.ChemicalEngineering.AxialDispersion
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Open–open axial dispersion: conservative concentration moments

The point pulse is at dimensionless position zero. The concentration moments on each
half-line are independent functions, with their one-sided values matched at the pulse.
The conservative flux is continuous for positive-order moments and jumps by one for
the zeroth moment. Upstream flux vanishes at negative infinity; downstream the
exponentially growing homogeneous concentration mode is excluded.

The boundary-value problem, not the time-dependent impulse PDE, is solved here.
These are concentration-response moments, not the moments of first-passage times
or of the closed-closed reactor. The zeroth concentration moment at the observation
point is one, so the first two integrals are already normalized.

Reference: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed.,
companion web chapter 18, §18.4 (open-open boundary conditions).

## Physical Scope

1. `OpenMomentBalance` specifies two concentration and two flux functions, with
   the spatial derivative, conservative source, two jump conditions and two end limits.
2. Constant positive Péclet number, one-dimensional dispersion, a point pulse, and
   one-sided differentiability at the junction are the idealizations.
3. The construction applies on the two infinite half-lines, not a finite
   Danckwerts reactor, and the three sources represent orders zero, one and two.
4. The normalization and open-boundary variance are consequences, not premise
   fields. The BVP proof does not justify differentiating an arbitrary PDE under
   an improper time integral or discarding its boundary terms.
5. `openMomentBalance_nonempty` supplies the explicit p = 1 model, and
   `openMomentHierarchy_solves` exhibits all profiles for arbitrary p > 0.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.AxialDispersion

open Set Filter Real
open scoped Topology

noncomputable section

/-- Separate concentration and conservative flux profiles on the two half-lines. -/
structure OpenMoment where
  /-- Left-half concentration profile. -/
  mLeft : ℝ → ℝ
  /-- Right-half concentration profile. -/
  mRight : ℝ → ℝ
  /-- Left-half conservative flux profile. -/
  jLeft : ℝ → ℝ
  /-- Right-half conservative flux profile. -/
  jRight : ℝ → ℝ

/-- Half-line balances with an explicit flux jump and upstream/downstream end conditions.
Derivatives at zero are one-sided, so the two derivatives need not agree. -/
structure OpenMomentBalance (p jump : ℝ) (sourceLeft sourceRight : ℝ → ℝ)
    (u : OpenMoment) : Prop where
  gradientLeft : ∀ x ∈ Iic 0, HasDerivWithinAt u.mLeft
    (p * (u.mLeft x - u.jLeft x)) (Iic 0) x
  gradientRight : ∀ x ∈ Ici 0, HasDerivWithinAt u.mRight
    (p * (u.mRight x - u.jRight x)) (Ici 0) x
  balanceLeft : ∀ x ∈ Iic 0, HasDerivWithinAt u.jLeft (sourceLeft x) (Iic 0) x
  balanceRight : ∀ x ∈ Ici 0, HasDerivWithinAt u.jRight (sourceRight x) (Ici 0) x
  concentrationMatch : u.mLeft 0 = u.mRight 0
  fluxJump : u.jRight 0 - u.jLeft 0 = jump
  upstream : Tendsto u.jLeft atBot (𝓝 0)
  downstream : Tendsto (fun x => exp (-p * x) * u.mRight x) atTop (𝓝 0)

private theorem constant_on_left {f : ℝ → ℝ}
    (hf : ∀ x ∈ Iic 0, HasDerivWithinAt f 0 (Iic 0) x) {x : ℝ}
    (hx : x ∈ Iic 0) : f x = f 0 := by
  apply (convex_Iic (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hf t ht).differentiableWithinAt) _ hx (by simp)
  intro t ht
  simpa using (hf t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 t ht)

private theorem constant_on_right {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ici 0, HasDerivWithinAt f 0 (Ici 0) x) {x : ℝ}
    (hx : x ∈ Ici 0) : f x = f 0 := by
  apply (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hf t ht).differentiableWithinAt) _ hx (by simp)
  intro t ht
  simpa using (hf t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)

private theorem left_constant_zero {f : ℝ → ℝ}
    (hf : ∀ x ∈ Iic 0, HasDerivWithinAt f 0 (Iic 0) x)
    (hl : Tendsto f atBot (𝓝 0)) : ∀ x ∈ Iic 0, f x = 0 := by
  have hlim : Tendsto f atBot (𝓝 (f 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (constant_on_left hf hx).symm
  have hzero := tendsto_nhds_unique hlim hl
  intro x hx
  exact (constant_on_left hf hx).trans hzero

private theorem right_constant_zero {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ici 0, HasDerivWithinAt f 0 (Ici 0) x)
    (hl : Tendsto f atTop (𝓝 0)) : ∀ x ∈ Ici 0, f x = 0 := by
  have hlim : Tendsto f atTop (𝓝 (f 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (constant_on_right hf hx).symm
  have hzero := tendsto_nhds_unique hlim hl
  intro x hx
  exact (constant_on_right hf hx).trans hzero

/-- The four solution functions agree on their physical half-lines if their sources
and pulse jump agree. Upstream fixes flux, downstream fixes the integrating factor. -/
theorem openMomentBalance_unique {p jump : ℝ} {sL sR tL tR : ℝ → ℝ} {u v : OpenMoment}
    (hu : OpenMomentBalance p jump sL sR u) (hv : OpenMomentBalance p jump tL tR v)
    (hsL : EqOn sL tL (Iic 0)) (hsR : EqOn sR tR (Ici 0)) :
    EqOn u.mLeft v.mLeft (Iic 0) ∧ EqOn u.mRight v.mRight (Ici 0) ∧
      EqOn u.jLeft v.jLeft (Iic 0) ∧ EqOn u.jRight v.jRight (Ici 0) := by
  have h0L : (0 : ℝ) ∈ Iic 0 := by simp
  have h0R : (0 : ℝ) ∈ Ici 0 := by simp
  have hjL' : ∀ x ∈ Iic 0, HasDerivWithinAt (fun x => u.jLeft x - v.jLeft x) 0 (Iic 0) x := by
    intro x hx
    rw [show (fun y => u.jLeft y - v.jLeft y) = u.jLeft - v.jLeft by rfl]
    simpa [hsL hx] using (hu.balanceLeft x hx).sub (hv.balanceLeft x hx)
  have hjL : EqOn u.jLeft v.jLeft (Iic 0) := by
    have hlim : Tendsto (fun x => u.jLeft x - v.jLeft x) atBot (𝓝 0) := by
      simpa using hu.upstream.sub hv.upstream
    intro x hx
    exact sub_eq_zero.mp (left_constant_zero hjL' hlim x hx)
  have hjR0 : u.jRight 0 = v.jRight 0 := by
    linarith [hu.fluxJump, hv.fluxJump, hjL h0L]
  have hjR' : ∀ x ∈ Ici 0, HasDerivWithinAt (fun x => u.jRight x - v.jRight x) 0 (Ici 0) x := by
    intro x hx
    rw [show (fun y => u.jRight y - v.jRight y) = u.jRight - v.jRight by rfl]
    simpa [hsR hx] using (hu.balanceRight x hx).sub (hv.balanceRight x hx)
  have hjR : EqOn u.jRight v.jRight (Ici 0) := by
    intro x hx
    have h := constant_on_right hjR' hx
    simpa [hjR0, sub_eq_zero] using h
  let F (m n : ℝ → ℝ) (x : ℝ) := exp (-p * x) * (m x - n x)
  have hF {s : Set ℝ} {m n j k : ℝ → ℝ}
      (hm : ∀ x ∈ s, HasDerivWithinAt m (p * (m x - j x)) s x)
      (hn : ∀ x ∈ s, HasDerivWithinAt n (p * (n x - k x)) s x)
      (hj : EqOn j k s) : ∀ x ∈ s, HasDerivWithinAt (F m n) 0 s x := by
    intro x hx
    apply (((hasDerivAt_id x).const_mul (-p)).exp.hasDerivWithinAt.mul
      ((hm x hx).sub (hn x hx))).congr_deriv
    dsimp [F]
    rw [hj hx]
    ring
  have hFR := hF hu.gradientRight hv.gradientRight hjR
  have hFRlim : Tendsto (F u.mRight v.mRight) atTop (𝓝 0) := by
    simpa [F, mul_sub] using hu.downstream.sub hv.downstream
  have hmR : EqOn u.mRight v.mRight (Ici 0) := by
    intro x hx
    have h := right_constant_zero hFR hFRlim x hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (exp_ne_zero _))
  have hmL0 : u.mLeft 0 = v.mLeft 0 := by
    rw [hu.concentrationMatch, hv.concentrationMatch, hmR h0R]
  have hFL := hF hu.gradientLeft hv.gradientLeft hjL
  refine ⟨?_, hmR, hjL, hjR⟩
  intro x hx
  have h := constant_on_left hFL hx
  have hz : F u.mLeft v.mLeft 0 = 0 := by simp [F, hmL0]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.trans hz)).resolve_left (exp_ne_zero _))

private theorem exp_quad_tail {p : ℝ} (hp : 0 < p) (a b c : ℝ) :
    Tendsto (fun x : ℝ => exp (-p * x) * (a * x ^ 2 + b * x + c)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => exp (-p * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have h1 : Tendsto (fun x : ℝ => x * exp (-p * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 p hp
  have h2 : Tendsto (fun x : ℝ => x ^ 2 * exp (-p * x)) atTop (𝓝 0) := by
    simpa [Real.rpow_two] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 p hp
  have h : Tendsto (fun x : ℝ => a * (x ^ 2 * exp (-p * x)) +
      b * (x * exp (-p * x)) + c * exp (-p * x)) atTop (𝓝 0) := by
    simpa using ((h2.const_mul a).add (h1.const_mul b)).add (h0.const_mul c)
  apply h.congr
  intro x
  ring

private theorem exp_linear_left {p : ℝ} (hp : 0 < p) (b c : ℝ) :
    Tendsto (fun x : ℝ => exp (p * x) * (b * x + c)) atBot (𝓝 0) := by
  apply ((exp_quad_tail hp 0 (-b) c).comp
    (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop)).congr
  intro x
  dsimp [Function.comp_def]
  rw [show -p * -x = p * x by ring]
  ring

/-- Zeroth concentration and flux moments of the unit point-pulse problem. -/
def openMomentZero (p : ℝ) : OpenMoment where
  mLeft x := exp (p * x)
  mRight _ := 1
  jLeft _ := 0
  jRight _ := 1

/-- First concentration and flux moments. -/
def openMomentOne (p : ℝ) : OpenMoment where
  mLeft x := exp (p * x) * (2 / p - x)
  mRight x := x + 2 / p
  jLeft x := exp (p * x) / p
  jRight x := x + 1 / p

/-- Second concentration and flux moments. -/
def openMomentTwo (p : ℝ) : OpenMoment where
  mLeft x := exp (p * x) * (x ^ 2 - 6 * x / p + 12 / p ^ 2)
  mRight x := x ^ 2 + 6 * x / p + 12 / p ^ 2
  jLeft x := exp (p * x) * (6 / p ^ 2 - 2 * x / p)
  jRight x := x ^ 2 + 4 * x / p + 6 / p ^ 2

/-- The zeroth solution satisfies the actual moment equations and end conditions. -/
theorem openMomentZero_solves {p : ℝ} (hp : 0 < p) :
    OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) (openMomentZero p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    simpa [openMomentZero, mul_comm] using
      (((hasDerivAt_id x).const_mul p).exp.hasDerivWithinAt (s := Iic 0))
  · intro x _
    simpa [openMomentZero] using (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt (s := Ici 0)
  · intro x _
    exact (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt
  · intro x _
    exact (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt
  · simp [openMomentZero]
  · norm_num [openMomentZero]
  · exact tendsto_const_nhds
  · simpa [openMomentZero] using exp_quad_tail hp 0 0 1

/-- The first-order solution has the zeroth concentration moment as source. -/
theorem openMomentOne_solves {p : ℝ} (hp : 0 < p) :
    OpenMomentBalance p 0 (openMomentZero p).mLeft (openMomentZero p).mRight
      (openMomentOne p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    apply ((((hasDerivAt_id x).const_mul p).exp.mul
      ((hasDerivAt_id x).const_sub (2 / p))).hasDerivWithinAt).congr_deriv
    dsimp [openMomentOne]
    field_simp
    ring
  · intro x _
    apply ((hasDerivAt_id x).add_const (2 / p)).hasDerivWithinAt.congr_deriv
    dsimp [openMomentOne]
    field_simp
    ring
  · intro x _
    apply (((hasDerivAt_id x).const_mul p).exp.div_const p).hasDerivWithinAt.congr_deriv
    dsimp [openMomentZero]
    field_simp
  · intro x _
    exact ((hasDerivAt_id x).add_const (1 / p)).hasDerivWithinAt
  · simp [openMomentOne]
  · simp [openMomentOne]
  · apply (exp_linear_left hp 0 (1 / p)).congr
    intro x
    dsimp [openMomentOne]
    ring
  · simpa [openMomentOne] using exp_quad_tail hp 0 1 (2 / p)

/-- The second-order solution has twice the first concentration moment as source. -/
theorem openMomentTwo_solves {p : ℝ} (hp : 0 < p) :
    OpenMomentBalance p 0 (fun x => 2 * (openMomentOne p).mLeft x)
      (fun x => 2 * (openMomentOne p).mRight x) (openMomentTwo p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    apply (((hasDerivAt_id x).const_mul p).exp.mul
      ((((hasDerivAt_id x).pow 2).sub
        (((hasDerivAt_id x).const_mul 6).div_const p)).add_const
          (12 / p ^ 2))).hasDerivWithinAt.congr_deriv
    dsimp [openMomentTwo]
    field_simp
    ring
  · intro x _
    apply ((((hasDerivAt_id x).pow 2).add
      (((hasDerivAt_id x).const_mul 6).div_const p)).add_const
        (12 / p ^ 2)).hasDerivWithinAt.congr_deriv
    dsimp [openMomentTwo]
    field_simp
    ring
  · intro x _
    apply (((hasDerivAt_id x).const_mul p).exp.mul
      ((((hasDerivAt_id x).const_mul 2).div_const p).const_sub
        (6 / p ^ 2))).hasDerivWithinAt.congr_deriv
    dsimp [openMomentOne]
    field_simp
    ring
  · intro x _
    apply ((((hasDerivAt_id x).pow 2).add
      (((hasDerivAt_id x).const_mul 4).div_const p)).add_const
        (6 / p ^ 2)).hasDerivWithinAt.congr_deriv
    dsimp [openMomentOne]
    ring
  · simp [openMomentTwo]
  · simp [openMomentTwo]
  · apply (exp_linear_left hp (-2 / p) (6 / p ^ 2)).congr
    intro x
    dsimp [openMomentTwo]
    ring
  · apply (exp_quad_tail hp 1 (6 / p) (12 / p ^ 2)).congr
    intro x
    dsimp [openMomentTwo]
    ring

/-- Explicit existence for the complete first three moment balances. -/
theorem openMomentHierarchy_solves {p : ℝ} (hp : 0 < p) :
    OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) (openMomentZero p) ∧
    OpenMomentBalance p 0 (openMomentZero p).mLeft (openMomentZero p).mRight
      (openMomentOne p) ∧
    OpenMomentBalance p 0 (fun x => 2 * (openMomentOne p).mLeft x)
      (fun x => 2 * (openMomentOne p).mRight x) (openMomentTwo p) :=
  ⟨openMomentZero_solves hp, openMomentOne_solves hp, openMomentTwo_solves hp⟩

/-- Zero-argument non-vacuity witness. -/
theorem openMomentBalance_nonempty :
    ∃ u : OpenMoment, OpenMomentBalance 1 1 (fun _ => 0) (fun _ => 0) u :=
  ⟨openMomentZero 1, openMomentZero_solves one_pos⟩

/-- The complete three-level boundary-value problem is unique on its two half-lines. -/
theorem openMomentHierarchy_unique {p : ℝ} (hp : 0 < p) {u₀ u₁ u₂ : OpenMoment}
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x) (fun x => 2 * u₁.mRight x) u₂) :
    ∀ x : ℝ,
      (x ≤ 0 → u₀.mLeft x = (openMomentZero p).mLeft x ∧
        u₁.mLeft x = (openMomentOne p).mLeft x ∧ u₂.mLeft x = (openMomentTwo p).mLeft x ∧
        u₀.jLeft x = (openMomentZero p).jLeft x ∧ u₁.jLeft x = (openMomentOne p).jLeft x ∧
        u₂.jLeft x = (openMomentTwo p).jLeft x) ∧
      (0 ≤ x → u₀.mRight x = (openMomentZero p).mRight x ∧
        u₁.mRight x = (openMomentOne p).mRight x ∧ u₂.mRight x = (openMomentTwo p).mRight x ∧
        u₀.jRight x = (openMomentZero p).jRight x ∧ u₁.jRight x = (openMomentOne p).jRight x ∧
        u₂.jRight x = (openMomentTwo p).jRight x) := by
  obtain ⟨hm₀L, hm₀R, hj₀L, hj₀R⟩ := openMomentBalance_unique h₀
    (openMomentZero_solves hp) (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨hm₁L, hm₁R, hj₁L, hj₁R⟩ := openMomentBalance_unique h₁
    (openMomentOne_solves hp) hm₀L hm₀R
  obtain ⟨hm₂L, hm₂R, hj₂L, hj₂R⟩ := openMomentBalance_unique h₂ (openMomentTwo_solves hp)
    (fun _ hx => congrArg (2 * ·) (hm₁L hx)) (fun _ hx => congrArg (2 * ·) (hm₁R hx))
  intro x
  exact ⟨fun hx => ⟨hm₀L hx, hm₁L hx, hm₂L hx, hj₀L hx, hj₁L hx, hj₂L hx⟩,
    fun hx => ⟨hm₀R hx, hm₁R hx, hm₂R hx, hj₀R hx, hj₁R hx, hj₂R hx⟩⟩

/-- Outlet-plane normalization, mean and variance derived from the three balances.
The first-passage flux variance and closed-closed residence-time variance are not substituted. -/
theorem openVariance_from_balances {p : ℝ} (hp : 0 < p) {u₀ u₁ u₂ : OpenMoment}
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x) (fun x => 2 * u₁.mRight x) u₂) :
    u₀.mRight 1 = 1 ∧ u₁.mRight 1 = 1 + 2 / p ∧
      u₂.mRight 1 - (u₁.mRight 1) ^ 2 = openVariance p := by
  obtain ⟨hm₀, hm₁, hm₂, _, _, _⟩ :=
    (openMomentHierarchy_unique hp h₀ h₁ h₂ 1).2 (by norm_num)
  refine ⟨hm₀, hm₁, ?_⟩
  rw [hm₁, hm₂]
  dsimp [openMomentOne, openMomentTwo, openVariance]
  field_simp
  ring

/-- The concentration-response variance is strictly larger than the first-passage value. -/
theorem openVariance_gt_firstPassage {p : ℝ} (hp : 0 < p) :
    2 / p < openVariance p := by
  unfold openVariance
  linarith [show 0 < 8 / p ^ 2 by positivity]

/-- The open resident-concentration variance exceeds the closed-closed variance
at every positive Péclet number. Both are in nominal space-time units. -/
theorem closedVariance_lt_openVariance {p : ℝ} (hp : 0 < p) :
    closedVariance p < openVariance p := by
  rw [closedVariance_eq hp, openVariance]
  have he : exp (-p) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.mpr (neg_lt_zero.mpr hp)
  have hc : 0 < 2 * (1 - exp (-p)) / p ^ 2 :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr he)) (by positivity)
  have ho : 0 < 8 / p ^ 2 := by positivity
  linarith only [hc, ho]

/-- The closed-closed first outlet moment is one, whereas the open
resident-concentration first moment is larger by (2/p). -/
theorem closed_open_outlet_mean_lt {p : ℝ} (hp : 0 < p) {m j n k : ℝ → ℝ}
    {u₀ u₁ u₂ : OpenMoment}
    (hc₁ : MomentBalance p (fun _ => 1) m j)
    (hc₂ : MomentBalance p (fun x => 2 * m x) n k)
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x) (fun x => 2 * u₁.mRight x) u₂) :
    m 1 = 1 ∧ u₁.mRight 1 = 1 + 2 / p ∧ m 1 < u₁.mRight 1 := by
  have hc := closedVariance_from_balances hp hc₁ hc₂
  have ho := openVariance_from_balances hp h₀ h₁ h₂
  refine ⟨hc.1, ho.2.1, ?_⟩
  rw [hc.1, ho.2.1]
  linarith only [show 0 < 2 / p by positivity]

/-- The central concentration moments of the two boundary-value problems obey
the strict closed/open variance comparison. -/
theorem closed_open_outlet_variance_lt {p : ℝ} (hp : 0 < p) {m j n k : ℝ → ℝ}
    {u₀ u₁ u₂ : OpenMoment}
    (hc₁ : MomentBalance p (fun _ => 1) m j)
    (hc₂ : MomentBalance p (fun x => 2 * m x) n k)
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x) (fun x => 2 * u₁.mRight x) u₂) :
    n 1 - (m 1) ^ 2 < u₂.mRight 1 - (u₁.mRight 1) ^ 2 := by
  rw [(closedVariance_from_balances hp hc₁ hc₂).2,
    (openVariance_from_balances hp h₀ h₁ h₂).2.2]
  exact closedVariance_lt_openVariance hp

/-- The normalized conservative net-flux outlet moments differ from both the
resident-concentration moments and first-passage-time observables.
This statement concerns the steady balance variables, not a time-dependent flux law. -/
theorem openNetFlux_outlet_moments {p : ℝ} (hp : 0 < p) {u₀ u₁ u₂ : OpenMoment}
    (h₀ : OpenMomentBalance p 1 (fun _ => 0) (fun _ => 0) u₀)
    (h₁ : OpenMomentBalance p 0 u₀.mLeft u₀.mRight u₁)
    (h₂ : OpenMomentBalance p 0 (fun x => 2 * u₁.mLeft x) (fun x => 2 * u₁.mRight x) u₂) :
    u₀.jRight 1 = 1 ∧ u₁.jRight 1 = 1 + 1 / p ∧
      u₂.jRight 1 - (u₁.jRight 1) ^ 2 = 2 / p + 5 / p ^ 2 := by
  obtain ⟨_, _, _, hj₀, hj₁, hj₂⟩ :=
    (openMomentHierarchy_unique hp h₀ h₁ h₂ 1).2 (by norm_num)
  refine ⟨hj₀, hj₁, ?_⟩
  rw [hj₁, hj₂]
  dsimp [openMomentOne, openMomentTwo]
  field_simp
  ring

end

end FormalChem.ChemicalEngineering.AxialDispersion
