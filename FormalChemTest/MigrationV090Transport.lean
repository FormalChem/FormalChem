/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.Dynamics.CenterManifold
public import FormalChem.Dynamics.GlobalAttractor.Semiflows
public import FormalChem.Dynamics.PoincareBendixson
public import FormalChem.Kinetics.OscillatoryInstability.ReturnMap

/-!
# Transport from FormalChem f12b0a59 and chemlib 9243fb52

The left propositions and changed dependencies are frozen from the source release.
The right propositions use only the types of the corresponding candidate declarations.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped NNReal ContDiff
open Chemlib.Dynamics.FirstIntegrals Chemlib.Dynamics.BendixsonDulac
open Chemlib.Dynamics.LaSalle

namespace Legacy
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ModelAssumptions (f : E → E) where
  flow : Flow ℝ E
  solves : ∀ z t, HasDerivAt (fun s => flow s z) (f (flow t z)) t

variable {f : E → E}

def flowEquiv : ModelAssumptions f ≃ FlowModel f where
  toFun m := ⟨m.flow, m.solves⟩
  invFun m := ⟨m.flow, m.solves⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem flowEquiv_flow (m : ModelAssumptions f) : (flowEquiv m).flow = m.flow := rfl

theorem flowEquiv_solves (m : ModelAssumptions f) :
    (flowEquiv m).solves = m.solves := rfl
end

section
open FormalChem.Dynamics.GlobalAttractor
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Y → Y}

def forwardSemiflow (m : ModelAssumptions f) : Semiflow Y where
  toFun t x := m.flow t x
  cont' := by
    change Continuous (fun p : ℝ≥0 × Y => m.flow (p.1 : ℝ) p.2)
    exact (NNReal.continuous_coe.comp continuous_fst).flow _ continuous_snd
  map_add' t s x := m.flow.map_add (t : ℝ) s x
  map_zero' x := m.flow.map_zero_apply x
end

open FormalChem.Dynamics.PoincareBendixson
variable {F : Plane → Plane}

def SeparatedAt (m : ModelAssumptions F) (x p : Plane) : Prop :=
  ∃ v : Plane, ∃ d > (0 : ℝ), (F p).1 * v.2 - (F p).2 * v.1 ≠ 0 ∧
    HasPlanarJordanSeparation (fun t => m.flow t x) (fun k => p + k • v) (Ioo (-d) d)

def oscillatorModel : ModelAssumptions oscillatorField where
  flow := oscillatorFlow
  solves z t := by
    have hc := Real.hasDerivAt_cos t
    have hs := Real.hasDerivAt_sin t
    apply (((hc.const_mul z.1).add (hs.const_mul z.2)).prodMk
      ((hc.const_mul z.2).sub (hs.const_mul z.1))).congr_deriv
    ext <;> dsimp [oscillatorField, oscillatorFlow] <;> ring

def spiralModel : ModelAssumptions spiralField where
  flow := spiralFlow
  solves z t := by
    exact FormalChem.Dynamics.PoincareBendixson.spiralModel.solves z t

end Legacy

namespace FormalChemTest.MigrationV090Transport

open Legacy (flowEquiv)
universe u

section
open FormalChem.Dynamics.CenterManifold

theorem flatVelocity_counterexample :
    (∃ (minus : Legacy.ModelAssumptions (flatVelocity (-1)))
        (plus : Legacy.ModelAssumptions (flatVelocity 1)),
        (∀ n, iteratedDeriv n (flatVelocity (-1)) 0 = iteratedDeriv n (flatVelocity 1) 0) ∧
        AsymptoticallyStable minus.flow ∧ ¬ Chemlib.Dynamics.LaSalle.StableAt plus.flow 0 ∧
        ∀ x > 0, StrictMonoOn (plus.flow · x) (Ici 0) ∧ Tendsto (plus.flow · x) atTop atTop) ↔
    (type_of% @FormalChem.Dynamics.CenterManifold.flatVelocity_counterexample) := by
  constructor
  · rintro ⟨m, p, h⟩
    exact ⟨flowEquiv m, flowEquiv p, h⟩
  · rintro ⟨m, p, h⟩
    exact ⟨flowEquiv.symm m, flowEquiv.symm p, h⟩

theorem leadingOrder_halfAxis :
    (∀ {V : ℝ → ℝ} (m : Legacy.ModelAssumptions V)
      {k : ℕ} (_hk : 2 ≤ k) {c : ℝ} (_hc : c ≠ 0)
      (_approx : (fun x => V x - c * x ^ k) =O[𝓝 0] (fun x : ℝ => x ^ (k + 1))),
      ∃ R > (0:ℝ), ∀ σ : ℝ, σ*σ = 1 →
        (σ*c*σ^k < 0 → ∀ x, 0 < σ*x → σ*x ≤ R →
          (∀ t ≥ 0, σ*m.flow t x ≤ σ*x) ∧ Tendsto (m.flow · x) atTop (𝓝 0)) ∧
        (0 < σ*c*σ^k → ∀ x, 0 < σ*x → σ*x < R → ∃ t ≥ 0, R ≤ σ*m.flow t x)) ↔
    (type_of% @FormalChem.Dynamics.CenterManifold.leadingOrder_halfAxis) := by
  constructor
  · intro h F m
    exact @h F (flowEquiv.symm m)
  · intro h F m
    exact @h F (flowEquiv m)

theorem leadingOrder_stability :
    (∀ {V : ℝ → ℝ} (m : Legacy.ModelAssumptions V)
      {k : ℕ} (_hk : 2 ≤ k) {c : ℝ} (_hc : c ≠ 0)
      (_approx : (fun x => V x - c * x ^ k) =O[𝓝 0] (fun x : ℝ => x ^ (k + 1))),
      (Odd k → c < 0 → AsymptoticallyStable m.flow) ∧
      ((0 < c ∨ Even k) → ¬ Chemlib.Dynamics.LaSalle.StableAt m.flow 0)) ↔
    (type_of% @FormalChem.Dynamics.CenterManifold.leadingOrder_stability) := by
  constructor
  · intro h F m
    exact @h F (flowEquiv.symm m)
  · intro h F m
    exact @h F (flowEquiv m)

end

section
open FormalChem.Dynamics.GlobalAttractor

theorem laSalle_nonincreasing :
    (∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Y → Y}
      (m : Legacy.ModelAssumptions f) {V : Y → ℝ}
      (_hV : Differentiable ℝ V) (_hd : ∀ x, Chemlib.Dynamics.LaSalle.orbitalDerivative f V x ≤ 0)
      (t : ℝ≥0) (x : Y),
      V (Legacy.forwardSemiflow m t x) ≤ V x) ↔
    (type_of% @FormalChem.Dynamics.GlobalAttractor.laSalle_nonincreasing.{u}) := by
  constructor
  · intro h Y instY spaceY f m
    exact @h Y instY spaceY f (flowEquiv.symm m)
  · intro h Y instY spaceY f m
    exact @h Y instY spaceY f (flowEquiv m)

end

section
open FormalChem.Dynamics.PoincareBendixson

theorem oscillator_poincare_bendixson :
    (∀ {x : Plane} (_hx : 0 < radiusSq x),
      ∃ p T, IsPeriodicOrbit oscillatorField (fun t => Legacy.oscillatorModel.flow t p) T ∧
        omega Legacy.oscillatorModel.flow x = range (fun t => Legacy.oscillatorModel.flow t p) ∧
        omega Legacy.oscillatorModel.flow x = {z | radiusSq z = radiusSq x}) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.oscillator_poincare_bendixson) := Iff.rfl

theorem oscillator_trapping_annulus :
    (∀ {x : Plane} (_hx : x ∈ hopfAnnulus),
      ∃ p T, IsPeriodicOrbit oscillatorField (fun t => Legacy.oscillatorModel.flow t p) T ∧
        omega Legacy.oscillatorModel.flow x = range (fun t => Legacy.oscillatorModel.flow t p) ∧
        range (fun t => Legacy.oscillatorModel.flow t p) ⊆ hopfAnnulus ∧
        ∀ U : Set Plane, IsOpen U → range (fun t => Legacy.oscillatorModel.flow t p) ⊆ U →
          ∀ᶠ t in atTop, Legacy.oscillatorModel.flow t x ∈ U) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.oscillator_trapping_annulus) := Iff.rfl

theorem periodic_limit :
    (∀ {F : Plane → Plane} {m : Legacy.ModelAssumptions F} {x p : Plane}
      (_hC : ContDiff ℝ 1 (Function.uncurry m.flow))
      (_h : Legacy.SeparatedAt m x p) (_hp : p ∈ omega m.flow x) {T : ℝ}
      (_hper : IsPeriodicOrbit F (fun t => m.flow t p) T),
      omega m.flow x = range (fun t => m.flow t p)) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.periodic_limit) := by
  constructor
  · intro h F m
    exact @h F (flowEquiv.symm m)
  · intro h F m
    exact @h F (flowEquiv m)

theorem poincare_bendixson :
    (∀ {F : Plane → Plane} {m : Legacy.ModelAssumptions F} {x : Plane}
      (_hC : ContDiff ℝ 1 (Function.uncurry m.flow))
      (_hJ : ∀ p ∈ omega m.flow x, F p ≠ 0 → Legacy.SeparatedAt m x p)
      (_hne : (omega m.flow x).Nonempty) (_hc : IsCompact (omega m.flow x))
      (_hreg : ∀ p ∈ omega m.flow x, F p ≠ 0),
      ∃ p T, IsPeriodicOrbit F (fun t => m.flow t p) T ∧
        omega m.flow x = range (fun t => m.flow t p)) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.poincare_bendixson) := by
  constructor
  · intro h F m
    exact @h F (flowEquiv.symm m)
  · intro h F m
    exact @h F (flowEquiv m)

theorem recurrent_limit :
    (∀ {F : Plane → Plane} {m : Legacy.ModelAssumptions F} {x p : Plane}
      (_hC : ContDiff ℝ 1 (Function.uncurry m.flow))
      (_h : Legacy.SeparatedAt m x p) (_hp : p ∈ omega m.flow x) (_hr : p ∈ omega m.flow p),
      ∃ T > 0, IsPeriodicOrbit F (fun t => m.flow t p) T ∧
        omega m.flow x = range (fun t => m.flow t p)) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.recurrent_limit) := by
  constructor
  · intro h F m
    exact @h F (flowEquiv.symm m)
  · intro h F m
    exact @h F (flowEquiv m)

theorem regular_flow_box :
    (∀ {F : Plane → Plane} {m : Legacy.ModelAssumptions F} {p : Plane}
      (_hC : ContDiff ℝ 1 (Function.uncurry m.flow)) (_hp : F p ≠ 0),
      ∃ v : Plane, (F p).1 * v.2 - (F p).2 * v.1 ≠ 0 ∧
        ∃ e : OpenPartialHomeomorph Plane Plane, (e : Plane → Plane) = sweep m.flow p v ∧
          (0 : Plane) ∈ e.source) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.regular_flow_box) := by
  constructor
  · intro h F m
    exact @h F (flowEquiv.symm m)
  · intro h F m
    exact @h F (flowEquiv m)

theorem spiralFlow_smooth :
    (ContDiff ℝ ∞ (Function.uncurry Legacy.spiralModel.flow)) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiralFlow_smooth) := Iff.rfl

theorem spiral_annulus_invariant :
    (IsForwardInvariant Legacy.spiralModel.flow hopfAnnulus) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiral_annulus_invariant) := Iff.rfl

theorem spiral_annulus_omega :
    (∀ {x : Plane} (_hx : x ∈ hopfAnnulus),
      omega Legacy.spiralModel.flow x = {z | radiusSq z = 1}) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiral_annulus_omega) := Iff.rfl

theorem spiral_distinct_crossings :
    (let x : Plane := (1/2, 0)
      let p : Plane := (1, 0)
      ∃ r ∈ Ioo (1/2 : ℝ) 1,
        Legacy.spiralModel.flow 0 x = x ∧ Legacy.spiralModel.flow (2*Real.pi) x = (r, 0) ∧
        ∃ g, JordanLevel g ∧ g (r, 0) = 0 ∧
          OrientedDeparture (fun t => g (Legacy.spiralModel.flow t x)) (2*Real.pi) ∧
          ∀ k ∈ Ioo (-1 : ℝ) 1, (k-(r-1))*((r-1)-(-1/2)) ≤ 0 → g (p+k • p) ≤ 0) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiral_distinct_crossings) := Iff.rfl

theorem spiral_poincare_bendixson :
    (let x : Plane := (1/2,0)
      ∃ p T, IsPeriodicOrbit spiralField (fun t => Legacy.spiralModel.flow t p) T ∧
        omega Legacy.spiralModel.flow x = range (fun t => Legacy.spiralModel.flow t p) ∧
        range (fun t => Legacy.spiralModel.flow t p) = {z | radiusSq z = 1}) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiral_poincare_bendixson) := Iff.rfl

theorem spiral_radial_ode :
    (∀ (x : Plane) (t : ℝ),
      HasDerivAt (fun u => radiusSq (Legacy.spiralModel.flow u x))
        (2 * radiusSq (Legacy.spiralModel.flow t x) * (1 - radiusSq (Legacy.spiralModel.flow t x)) /
          (1 + radiusSq (Legacy.spiralModel.flow t x))) t) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiral_radial_ode) := Iff.rfl

theorem spiral_radius_limit :
    (∀ {x : Plane} (_hx : x ≠ 0),
      Tendsto (fun t => radiusSq (Legacy.spiralModel.flow t x)) atTop (𝓝 1)) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiral_radius_limit) := Iff.rfl

theorem spiral_radius_order :
    (∀ {x : Plane} (_hx : 0 < radiusSq x),
      (radiusSq x < 1 → StrictMono (fun t => radiusSq (Legacy.spiralModel.flow t x))) ∧
      (1 < radiusSq x → StrictAnti (fun t => radiusSq (Legacy.spiralModel.flow t x)))) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiral_radius_order) := Iff.rfl

theorem spiral_trapping_annulus :
    (let x : Plane := (1/2,0)
      ∃ p T, IsPeriodicOrbit spiralField (fun t => Legacy.spiralModel.flow t p) T ∧
        omega Legacy.spiralModel.flow x = range (fun t => Legacy.spiralModel.flow t p) ∧
        omega Legacy.spiralModel.flow x = {z | radiusSq z = 1} ∧
        ∀ U : Set Plane, IsOpen U → {z | radiusSq z = 1} ⊆ U →
          ∀ᶠ t in atTop, Legacy.spiralModel.flow t x ∈ U) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.spiral_trapping_annulus) := Iff.rfl

theorem straight_flow_box :
    (∀ {F : Plane → Plane} {m : Legacy.ModelAssumptions F} {p v : Plane}
      (_hC : ContDiff ℝ 1 (Function.uncurry m.flow))
      (_hdet : (F p).1 * v.2 - (F p).2 * v.1 ≠ 0),
      ∃ e : OpenPartialHomeomorph Plane Plane, (e : Plane → Plane) = sweep m.flow p v ∧
        (0 : Plane) ∈ e.source) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.straight_flow_box) := by
  constructor
  · intro h F m
    exact @h F (flowEquiv.symm m)
  · intro h F m
    exact @h F (flowEquiv m)

theorem trapping_annulus :
    (∀ {F : Plane → Plane} {m : Legacy.ModelAssumptions F} {x : Plane}
      (_hC : ContDiff ℝ 1 (Function.uncurry m.flow))
      {K : Set Plane} (_hc : IsCompact K) (_hi : IsForwardInvariant m.flow K)
      {a : ℝ} (_ha : m.flow a x ∈ K) (_hreg : ∀ p ∈ K, F p ≠ 0)
      (_hJ : ∀ p ∈ K, F p ≠ 0 → Legacy.SeparatedAt m x p),
      ∃ p T, IsPeriodicOrbit F (fun t => m.flow t p) T ∧
        omega m.flow x = range (fun t => m.flow t p) ∧ range (fun t => m.flow t p) ⊆ K ∧
        ∀ U : Set Plane, IsOpen U → range (fun t => m.flow t p) ⊆ U → ∀ᶠ t in atTop,
            m.flow t x ∈ U) ↔
    (type_of% @FormalChem.Dynamics.PoincareBendixson.trapping_annulus) := by
  constructor
  · intro h F m
    exact @h F (flowEquiv.symm m)
  · intro h F m
    exact @h F (flowEquiv m)

end

section
open FormalChem.Kinetics.OscillatoryInstability Chemlib.Dynamics

theorem complete_model :
    (∀ {F : (ℝ × ℝ) → ℝ × ℝ} {K L : ℝ≥0} (_lip : LipschitzWith K F)
      (_bounded : ∀ x, ‖F x‖ ≤ L),
      Nonempty (Legacy.ModelAssumptions F)) ↔
    (type_of% @FormalChem.Kinetics.OscillatoryInstability.complete_model) := by
  constructor
  · exact fun h F K L hl hb => (@h F K L hl hb).map flowEquiv
  · exact fun h F K L hl hb => (@h F K L hl hb).map flowEquiv.symm

theorem cycle_of_section :
    (∀ {A B : ℝ} (_hA : 0 < A) {F : (ℝ × ℝ) → ℝ × ℝ} (m : Legacy.ModelAssumptions F)
      (_cF : Continuous F) {K : Set (ℝ × ℝ)} (_hK : IsCompact K) (_inv : IsForwardInvariant m.flow K)
      (_reg : ∀ x ∈ K, F x ≠ 0) (_eq : EqOn F (velocity A B) K)
      {l h : ℝ} (_lh : l ≤ h)
      (_section_iff : ∀ y, y ∈ Icc l h ↔ (A, y) ∈ K ∧ B / A < y),
      ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧ range γ ⊆ K) ↔
    (type_of% @FormalChem.Kinetics.OscillatoryInstability.cycle_of_section) := by
  constructor
  · intro h A B hA F m
    exact @h A B hA F (flowEquiv.symm m)
  · intro h A B hA F m
    exact @h A B hA F (flowEquiv m)

theorem invariant_for_extension :
    (∀ {A B : ℝ} {F : (ℝ × ℝ) → ℝ × ℝ} (m : Legacy.ModelAssumptions F)
      (P : Polygon A B) {K : Set (ℝ × ℝ)} (_sub : K ⊆ trappingPolygon P)
      (_agree : EqOn F (velocity A B) (trappingPolygon P))
      (_inv : ∀ {T : ℝ} {z : ℝ → ℝ × ℝ}, z 0 ∈ K →
        FirstIntegrals.IsTrajectoryOn (velocity A B) z (Icc 0 T) → MapsTo z (Icc 0 T) K),
      IsForwardInvariant m.flow K) ↔
    (type_of% @FormalChem.Kinetics.OscillatoryInstability.invariant_for_extension) := by
  constructor
  · intro h A B F m
    exact @h A B F (flowEquiv.symm m)
  · intro h A B F m
    exact @h A B F (flowEquiv m)

end

end FormalChemTest.MigrationV090Transport
