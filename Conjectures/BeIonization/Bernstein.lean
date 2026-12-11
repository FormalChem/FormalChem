import Mathlib

namespace BeIonization.Bernstein

variable {A : Type*} {B : Type*}

def horner (f : A → ℝ) (x : ℝ) : List A → ℝ
  | [] => 0
  | a :: p => f a + x * horner f x p

def evalPolyReal (p : List ℚ) (x : ℝ) := horner (fun q : ℚ => (q : ℝ)) x p

def evalPoly2D (p : List (List ℚ)) (v w : ℝ) := horner (evalPolyReal · w) v p

def addWith (add : A → A → A) : List A → List A → List A
  | [], q => q
  | p, [] => p
  | a::p, b::q => add a b :: addWith add p q

def addPoly {A} [Add A] : List A → List A → List A := addWith (· + ·)

def mulPoly {A} [Zero A] [Add A] [Mul A] : List A → List A → List A
  | [], _ => []
  | a::p, q => addPoly (q.map (a * ·)) (0 :: mulPoly p q)

def shiftPoly (p : List ℚ) (lo : ℚ) : List ℚ :=
  p.foldr (fun a q => addPoly [a] (mulPoly [lo,1] q)) []

private theorem eval_map (f : B → ℝ) (g : A → ℝ) (φ : A → B) (s x : ℝ)
    (h : ∀ a, f (φ a) = s * g a) (p : List A) :
    horner f x (p.map φ) = s * horner g x p := by
  induction p with
  | nil => simp [horner]
  | cons a p ih => simp only [List.map_cons, horner, h, ih]; ring

private theorem eval_add (f : A → ℝ) (add : A → A → A)
    (h : ∀ a b, f (add a b) = f a + f b) (p q : List A) (x : ℝ) :
    horner f x (addWith add p q) = horner f x p + horner f x q := by
  induction p generalizing q with
  | nil => simp [addWith, horner]
  | cons a p ih =>
    cases q with
    | nil => simp [addWith, horner]
    | cons b q => simp only [addWith, horner, h, ih]; ring

-- Homogeneous substitution x = L(t)/H(t). Both entries share the same
-- exponent of H. Thus the first entry contains the unnormalized Bernstein
-- coefficients when L = lo + hi*t and H = 1+t.
def linear (add : A → A → A) (scale : ℤ → A → A) (zero : A)
    (a b : ℤ) (p : List A) :=
  addWith add (p.map (scale a)) (zero :: p.map (scale b))

def transform (add : A → A → A) (scale : ℤ → A → A) (zero : A)
    (a b c d : ℤ) : List A → List A × List ℤ
  | [] => ([],[1])
  | [u] => ([u],[1])
  | u::v::p =>
    let (num,den) := transform add scale zero a b c d (v::p)
    let den' := linear (· + ·) (· * ·) 0 c d den
    (addWith add (den'.map (fun z => scale z u)) (linear add scale zero a b num), den')

private abbrev intVal (z : ℤ) : ℝ := z

private theorem eval_linear (f : A → ℝ) (add : A → A → A) (scale : ℤ → A → A)
    (zero : A) (ha : ∀ a b, f (add a b) = f a + f b)
    (hs : ∀ z u, f (scale z u) = z * f u) (hz : f zero = 0)
    (a b : ℤ) (p : List A) (t : ℝ) :
    horner f t (linear add scale zero a b p) = (a + b*t) * horner f t p := by
  rw [linear, eval_add f add ha, horner, hz,
    eval_map f f _ _ _ (hs a), eval_map f f _ _ _ (hs b)]
  ring

private theorem transform_spec (f : A → ℝ) (add : A → A → A) (scale : ℤ → A → A)
    (zero : A) (ha : ∀ a b, f (add a b) = f a + f b)
    (hs : ∀ z u, f (scale z u) = z * f u) (hz : f zero = 0)
    (a b c d : ℤ) (t x : ℝ) (hx : a + b*t = x*(c + d*t)) (hp : 0 < c + d*t) :
    ∀ p : List A,
      let result := transform add scale zero a b c d p
      0 < horner intVal t result.2 ∧
        horner f t result.1 = horner f x p * horner intVal t result.2
  | [] => by simp [transform, horner, intVal]
  | [u] => by simp [transform, horner, intVal]
  | u::v::p => by
    obtain ⟨hpos, heq⟩ := transform_spec f add scale zero ha hs hz a b c d t x hx hp (v::p)
    simp only [transform, eval_add f add ha,
      eval_linear f add scale zero ha hs hz]
    rw [eval_map f intVal _ (f u) t (fun z => (hs z u).trans (mul_comm ..))]
    simp only [eval_linear intVal (· + ·) (· * ·) 0 (fun _ _ => Int.cast_add ..)
      (fun _ _ => Int.cast_mul ..) (by simp [intVal])]
    exact ⟨mul_pos hp hpos, by rw [heq, hx]; simp only [horner]; ring⟩

-- Clear all monomial denominators before any affine or basis arithmetic.
def clearDen : List ℚ → List ℤ × ℕ
  | [] => ([],1)
  | a::p =>
    let (l,d) := clearDen p
    (a.num * (d : ℤ) :: l.map ((a.den : ℤ) * ·), a.den*d)

private theorem clear_spec (p : List ℚ) (x : ℝ) :
    0 < (clearDen p).2 ∧ horner intVal x (clearDen p).1 = (clearDen p).2 * evalPolyReal p x := by
  induction p with
  | nil => simp [clearDen, horner, evalPolyReal]
  | cons a p ih =>
    obtain ⟨hd,he⟩ := ih
    refine ⟨Nat.mul_pos a.den_pos hd, ?_⟩
    simp only [clearDen, horner, evalPolyReal, Int.cast_mul, Int.cast_natCast, intVal, Nat.cast_mul]
    rw [eval_map intVal intVal _ (a.den : ℝ) x (fun z => by simp [intVal]), he]
    have h : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
    rw [Rat.cast_def]
    unfold evalPolyReal
    field_simp

private def checkIntOn (p : List ℤ) (lo hi : ℚ) : Bool :=
  let h : ℤ := lo.den * (hi.den : ℤ)
  let t := transform (· + ·) (· * ·) (0 : ℤ)
    (lo.num * hi.den) (hi.num * lo.den) h h p
  decide (lo < hi) && t.1.all (fun z => decide (0 ≤ z))

def checkBernstein1D (p : List ℚ) (lo hi : ℚ) : Bool :=
  checkIntOn (clearDen p).1 lo hi

private theorem horner_nonneg (f : A → ℝ) (p : List A) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ a ∈ p, 0 ≤ f a) : 0 ≤ horner f x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    exact add_nonneg (h a (by simp)) (mul_nonneg hx (ih fun b hb => h b (by simp [hb])))

private theorem continuous_horner (f : A → ℝ) (p : List A) : Continuous (fun x => horner f x p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

private theorem interval_sound (f : A → ℝ) (add : A → A → A) (scale : ℤ → A → A)
    (zero : A) (ha : ∀ a b, f (add a b) = f a + f b)
    (hs : ∀ z u, f (scale z u) = z * f u) (hz : f zero = 0)
    (p : List A) (lo hi : ℚ) (hlt : lo < hi)
    (hc : ∀ u ∈ (transform add scale zero (lo.num * hi.den) (hi.num * lo.den)
      (lo.den * (hi.den : ℤ)) (lo.den * (hi.den : ℤ)) p).1, 0 ≤ f u)
    (x : ℝ) (hl : (lo : ℝ) ≤ x) (hr : x ≤ (hi : ℝ)) : 0 ≤ horner f x p := by
  have hlt' : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
  suffices Set.Ico (lo : ℝ) (hi : ℝ) ⊆ {y | 0 ≤ horner f y p} by
    have hh := closure_minimal this (isClosed_le continuous_const (continuous_horner f p))
    rw [closure_Ico hlt'.ne] at hh
    exact hh ⟨hl,hr⟩
  intro y hy
  obtain ⟨hyo, hyi⟩ := hy
  let t := (y-lo)/(hi-y)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyo) (sub_nonneg.mpr hyi.le)
  have hdl : (0:ℝ) < lo.den := by exact_mod_cast lo.den_pos
  have hdh : (0:ℝ) < hi.den := by exact_mod_cast hi.den_pos
  have hnum (q : ℚ) : (q.num : ℝ) = (q : ℝ)*q.den := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]
  have ht' : (hi-y)*t = y-lo := by
    dsimp [t]; field_simp
  obtain ⟨hp,he⟩ := transform_spec f add scale zero ha hs hz
    (lo.num * hi.den) (hi.num * lo.den) (lo.den * (hi.den : ℤ)) (lo.den * (hi.den : ℤ)) t y
    (by push_cast; rw [hnum lo,hnum hi]; linear_combination (lo.den : ℝ)*hi.den*ht')
    (by push_cast; positivity) p
  exact nonneg_of_mul_nonneg_left (he ▸ horner_nonneg f _ t ht hc) hp

private theorem checkIntOn_sound (p : List ℤ) (lo hi : ℚ)
    (h : checkIntOn p lo hi = true) (x : ℝ) (hl : (lo : ℝ) ≤ x)
    (hr : x ≤ (hi : ℝ)) : 0 ≤ horner intVal x p := by
  simp only [checkIntOn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact interval_sound intVal (· + ·) (· * ·) 0 (fun _ _ => Int.cast_add ..)
    (fun _ _ => Int.cast_mul ..) (by simp [intVal]) p lo hi h.1
    (fun u hu => by unfold intVal; exact_mod_cast h.2 u hu) x hl hr

theorem checkBernstein1D_sound (p : List ℚ) (lo hi : ℚ)
    (h : checkBernstein1D p lo hi = true) (x : ℝ) (hl : (lo : ℝ) ≤ x)
    (hr : x ≤ (hi : ℝ)) : 0 ≤ evalPolyReal p x := by
  have hh := checkIntOn_sound _ lo hi h x hl hr
  obtain ⟨hd,he⟩ := clear_spec p x
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast hd)

private theorem eval_mul (p q : List ℚ) (x : ℝ) :
    evalPolyReal (mulPoly p q) x = evalPolyReal p x * evalPolyReal q x := by
  let f := fun z : ℚ => (z : ℝ)
  change horner f x _ = horner f x _ * horner f x _
  induction p with
  | nil => simp [mulPoly,horner]
  | cons a p ih =>
    rw [mulPoly, addPoly, eval_add f _ (fun _ _ => Rat.cast_add ..), horner,
      eval_map f f _ (a : ℝ) x (fun _ => Rat.cast_mul ..), ih, horner]
    simp [f]; ring

theorem shiftPoly_eval (p : List ℚ) (lo : ℚ) (x : ℝ) :
    evalPolyReal (shiftPoly p lo) x = evalPolyReal p (lo+x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change horner _ x (addWith _ [a] (mulPoly [lo,1] (shiftPoly p lo))) = _
    rw [eval_add _ _ (fun _ _ => Rat.cast_add ..)]
    change _ + evalPolyReal (mulPoly _ _) _ = _
    rw [eval_mul, ih]
    simp [evalPolyReal, horner]

theorem shiftPoly_nonneg (p : List ℚ) (lo : ℚ)
    (h : ∀ a ∈ shiftPoly p lo, 0 ≤ a) (x : ℝ) (hx : (lo : ℝ) ≤ x) : 0 ≤ evalPolyReal p x := by
  have hh := horner_nonneg (fun q : ℚ => (q : ℝ)) (shiftPoly p lo) (x-lo) (sub_nonneg.mpr hx)
    (fun a ha => by exact_mod_cast h a ha)
  change 0 ≤ evalPolyReal _ _ at hh
  simpa [shiftPoly_eval] using hh

private def scaleRow (z : ℤ) (p : List ℤ) := p.map (z * ·)

private def clearGrid : List (List ℚ) → List (List ℤ) × ℕ
  | [] => ([],1)
  | p::ps =>
    let (row,d) := clearDen p
    let (rows,e) := clearGrid ps
    (scaleRow e row :: rows.map (scaleRow d), d*e)

private theorem scaleRow_eval (z : ℤ) (p : List ℤ) (w : ℝ) :
    horner intVal w (scaleRow z p) = z * horner intVal w p :=
  eval_map _ _ _ _ _ (fun _ => Int.cast_mul ..) _

private theorem clearGrid_spec (p : List (List ℚ)) (v w : ℝ) :
    0 < (clearGrid p).2 ∧ horner (horner intVal w) v (clearGrid p).1 =
      (clearGrid p).2 * evalPoly2D p v w := by
  induction p with
  | nil => simp [clearGrid, evalPoly2D, horner]
  | cons a p ih =>
    obtain ⟨hd,hr⟩ := clear_spec a w
    obtain ⟨he,hs⟩ := ih
    refine ⟨Nat.mul_pos hd he, ?_⟩
    simp only [clearGrid,horner,scaleRow_eval,hr,Nat.cast_mul,Int.cast_natCast]
    rw [eval_map (horner intVal w) (horner intVal w) _ _ _ (fun l => scaleRow_eval _ l w), hs]
    push_cast; simp only [evalPoly2D,horner]; ring

def checkBernstein2D (p : List (List ℚ)) (v₀ v₁ w₀ w₁ : ℚ) : Bool :=
  let h : ℤ := v₀.den * (v₁.den : ℤ)
  let rows := (transform addPoly scaleRow []
    (v₀.num * v₁.den) (v₁.num * v₀.den) h h (clearGrid p).1).1
  decide (v₀ < v₁) && rows.all (fun q => checkIntOn q w₀ w₁)

theorem checkBernstein2D_sound (p : List (List ℚ)) (v₀ v₁ w₀ w₁ : ℚ)
    (h : checkBernstein2D p v₀ v₁ w₀ w₁ = true) (v w : ℝ)
    (hv : v ∈ Set.Icc (v₀ : ℝ) v₁) (hw : w ∈ Set.Icc (w₀ : ℝ) w₁) :
    0 ≤ evalPoly2D p v w := by
  simp only [checkBernstein2D, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hh := interval_sound (horner intVal w) addPoly scaleRow []
    (fun a b => eval_add _ _ (fun _ _ => Int.cast_add ..) a b w)
    (fun z l => scaleRow_eval z l w) rfl (clearGrid p).1 v₀ v₁ h.1
    (fun q hq => checkIntOn_sound q _ _ (h.2 q hq) w hw.1 hw.2) v hv.1 hv.2
  obtain ⟨hd,he⟩ := clearGrid_spec p v w
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast hd)

abbrev Box := (ℚ × ℚ) × (ℚ × ℚ)

theorem boxes_sound (p : List (List ℚ)) (boxes : List Box)
    (hc : ∀ b ∈ boxes, checkBernstein2D p b.1.1 b.1.2 b.2.1 b.2.2 = true)
    (hcover : ∀ v ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, ∃ b ∈ boxes,
      v ∈ Set.Icc (b.1.1 : ℝ) b.1.2 ∧ w ∈ Set.Icc (b.2.1 : ℝ) b.2.2)
    (v w : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) : 0 ≤ evalPoly2D p v w := by
  obtain ⟨b,hb,hv',hw'⟩ := hcover v hv w hw
  exact checkBernstein2D_sound p _ _ _ _ (hc b hb) v w hv' hw'

/-- Midpoint subdivision in homogeneous Bernstein coordinates. If the
original form is F(s,t), the two integer grids represent F(2s+t,t)
and F(s,s+2t). Both have the same positive scaling factor 2^degree.
The homogeneous Horner recurrence implements the de Casteljau split
without rational arithmetic. -/
def subdivide (p : List ℤ) : List ℤ × List ℤ :=
  ((transform (· + ·) (· * ·) 0 0 1 2 1 p).1,
   (transform (· + ·) (· * ·) 0 1 2 1 0 p).1)

def checkSubdivided : ℕ → List ℤ → Bool
  | 0, p => p.all (fun z => decide (0 ≤ z))
  | n+1, p => p.all (fun z => decide (0 ≤ z)) ||
    (checkSubdivided n (subdivide p).1 && checkSubdivided n (subdivide p).2)

theorem checkSubdivided_sound (depth : ℕ) (p : List ℤ) (h : checkSubdivided depth p = true)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ horner (fun z : ℤ => (z : ℝ)) t p := by
  have base (p : List ℤ) (t : ℝ) (ht : 0 ≤ t) (hp : p.all (fun z => decide (0 ≤ z)) = true) : 0 ≤ horner intVal t p := by
    simp only [List.all_eq_true, decide_eq_true_eq] at hp
    exact horner_nonneg _ _ _ ht (fun a ha => by unfold intVal; exact_mod_cast hp a ha)
  induction depth generalizing p t with
  | zero => exact base _ _ ht h
  | succ n ih =>
    simp only [checkSubdivided, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain hp | ⟨hl,hr⟩ := h
    · exact base _ _ ht hp
    · have pass (a b c d : ℤ) (u : ℝ) (hu : 0 ≤ u) (he : a+b*u=t*(c+d*u))
          (hd : 0<c+d*u) (hc : checkSubdivided n
            (transform (· + ·) (· * ·) 0 a b c d p).1 = true) : 0 ≤ horner intVal t p := by
        obtain ⟨hpos,heq⟩ := transform_spec intVal (· + ·) (· * ·) 0
          (fun _ _ => Int.cast_add ..) (fun _ _ => Int.cast_mul ..) (by simp [intVal])
          a b c d u t he hd p
        have hh := ih _ hc u hu
        exact nonneg_of_mul_nonneg_left (heq ▸ hh) hpos
      by_cases hlt : t < 1
      · apply pass 0 1 2 1 (2*t/(1-t)) (by positivity) _ _ hl
        · push_cast; field_simp [show 1-t ≠ 0 by linarith]; ring
        · push_cast; positivity
      · apply pass 1 2 1 0 ((t-1)/2) (by linarith) _ _ hr <;> push_cast <;> linarith

end BeIonization.Bernstein
