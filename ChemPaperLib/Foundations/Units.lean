/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Base dimensions and units
-/

namespace ChemPaperLib.Foundations.Units

noncomputable section

/-- Primitive dimensions indexing the exponent vector. -/
inductive BaseDimension
  | length | mass | time | current | temperature | amount | luminousIntensity
  deriving DecidableEq

/-- Rational exponent of each base dimension. -/
abbrev Dimension := BaseDimension → ℚ

/-- Unit exponent vector for one base dimension. -/
def base (b : BaseDimension) : Dimension := fun i => if i = b then 1 else 0

/-- Dimension of cubed length. -/
def Volume : Dimension := 3 • base .length
/-- Amount of substance per volume. -/
def Concentration : Dimension := base .amount - Volume
/-- Concentration change per unit time. -/
def ReactionRate : Dimension := Concentration - base .time
/-- Energy per electric charge. -/
def ElectricPotential : Dimension := base .mass + 2 • base .length - 3 • base .time - base .current
/-- Energy per amount of substance. -/
def MolarEnergy : Dimension := base .mass + 2 • base .length - 2 • base .time - base .amount

/-- Electric current times duration. -/
def Charge : Dimension := base .current + base .time
/-- Mass times squared length divided by squared time. -/
def Energy : Dimension := base .mass + 2 • base .length - 2 • base .time
/-- Energy per absolute temperature. -/
def Entropy : Dimension := Energy - base .temperature
/-- Entropy per amount of substance. -/
def MolarEntropy : Dimension := Entropy - base .amount
/-- Energy times duration. -/
def Action : Dimension := Energy + base .time
/-- Charge per amount of substance. -/
def MolarCharge : Dimension := Charge - base .amount
/-- Inverse dimension of amount of substance. -/
def ReciprocalAmount : Dimension := -base .amount

/-- Real magnitude indexed by its physical dimension. -/
@[ext] structure Quantity (d : Dimension) where
  /-- Numerical magnitude of the quantity. -/
  value : ℝ

namespace Quantity

variable {d e : Dimension}

/-- Transport a quantity along equality of dimensions without changing its magnitude. -/
def cast (h : d = e) (q : Quantity d) : Quantity e :=
  have _ := h
  ⟨q.value⟩

@[simp] theorem cast_value (h : d = e) (q : Quantity d) : (cast h q).value = q.value := rfl

instance : Add (Quantity d) := ⟨fun x y => ⟨x.value + y.value⟩⟩
instance : Sub (Quantity d) := ⟨fun x y => ⟨x.value - y.value⟩⟩
instance : HMul (Quantity d) (Quantity e) (Quantity (d + e)) :=
  ⟨fun x y => ⟨x.value * y.value⟩⟩
instance : HDiv (Quantity d) (Quantity e) (Quantity (d - e)) :=
  ⟨fun x y => ⟨x.value / y.value⟩⟩

@[simp] theorem add_value (x y : Quantity d) : (x + y).value = x.value + y.value := rfl
@[simp] theorem sub_value (x y : Quantity d) : (x - y).value = x.value - y.value := rfl
@[simp] theorem mul_value (x : Quantity d) (y : Quantity e) :
    (x * y).value = x.value * y.value := rfl
@[simp] theorem div_value (x : Quantity d) (y : Quantity e) :
    (x / y).value = x.value / y.value := rfl

theorem add_sub_cancel (x y : Quantity d) : x + y - y = x :=
  Quantity.ext (_root_.add_sub_cancel_right x.value y.value)

end Quantity

theorem concentration_add_volume : Concentration + Volume = base .amount :=
  sub_add_cancel _ _

theorem reactionRate_add_time : ReactionRate + base .time = Concentration :=
  sub_add_cancel _ _

theorem electricPotential_add_charge : ElectricPotential + (base .current + base .time) =
    MolarEnergy + base .amount := by
  funext i
  simp [ElectricPotential, MolarEnergy, sub_eq_add_neg]
  ring

theorem reciprocalAmount_add_entropy : ReciprocalAmount + Entropy = MolarEntropy := by
  rw [ReciprocalAmount, MolarEntropy, sub_eq_add_neg, add_comm]

theorem reciprocalAmount_add_charge : ReciprocalAmount + Charge = MolarCharge := by
  rw [ReciprocalAmount, MolarCharge, sub_eq_add_neg, add_comm]

/-- Exact SI Avogadro constant in reciprocal moles. -/
def avogadroConstant : Quantity ReciprocalAmount := ⟨(602214076 : ℝ) * (10 : ℝ) ^ (15 : ℕ)⟩
/-- Exact SI Boltzmann constant in joules per kelvin. -/
def boltzmannConstant : Quantity Entropy := ⟨(1380649 : ℝ) / (10 : ℝ) ^ (29 : ℕ)⟩
/-- Exact elementary charge in coulombs. -/
def elementaryCharge : Quantity Charge := ⟨(1602176634 : ℝ) / (10 : ℝ) ^ (28 : ℕ)⟩
/-- Exact Planck constant in joule seconds. -/
def planckConstant : Quantity Action := ⟨(662607015 : ℝ) / (10 : ℝ) ^ (42 : ℕ)⟩
/-- Molar gas constant from the Avogadro and Boltzmann constants. -/
def gasConstant : Quantity MolarEntropy :=
  Quantity.cast reciprocalAmount_add_entropy (avogadroConstant * boltzmannConstant)
/-- Faraday constant from the Avogadro constant and elementary charge. -/
def faradayConstant : Quantity MolarCharge :=
  Quantity.cast reciprocalAmount_add_charge (avogadroConstant * elementaryCharge)

theorem avogadroConstant_pos : 0 < avogadroConstant.value := by
  unfold avogadroConstant
  exact mul_pos (by norm_num) (pow_pos (by norm_num) _)

theorem boltzmannConstant_pos : 0 < boltzmannConstant.value := by
  unfold boltzmannConstant
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)

theorem elementaryCharge_pos : 0 < elementaryCharge.value := by
  unfold elementaryCharge
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)

theorem planckConstant_pos : 0 < planckConstant.value := by
  unfold planckConstant
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)

theorem gasConstant_value_eq :
    gasConstant.value = avogadroConstant.value * boltzmannConstant.value := rfl

theorem faradayConstant_value_eq :
    faradayConstant.value = avogadroConstant.value * elementaryCharge.value := rfl

theorem gasConstant_pos : 0 < gasConstant.value :=
  mul_pos avogadroConstant_pos boltzmannConstant_pos

theorem faradayConstant_pos : 0 < faradayConstant.value :=
  mul_pos avogadroConstant_pos elementaryCharge_pos

end
end ChemPaperLib.Foundations.Units
