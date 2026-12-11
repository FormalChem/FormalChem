import Papers.ElectrocatalysisHER_OER.Defs
import Conjectures.ElectrocatalysisGlobalLimits.Core

namespace Conjectures.ElectrocatalysisGlobalLimits

open Papers.ElectrocatalysisHER_OER
open scoped BigOperators Fin.NatCast

noncomputable section

private theorem christiansenWeight_mul_prod_eq_oerTreeWeight {kp km : Fin 4 → ℝ}
    (hp : ∀ i, 0 < kp i) (j : Fin 4) :
    christiansenWeight kp km j * (∏ i, kp i) = oerTreeWeight kp km j := by
  unfold christiansenWeight oerTreeWeight
  rw [← Equiv.sum_comp (Equiv.addLeft j) (fun i => christiansenTerm kp km i j),
    ← Equiv.prod_comp (Equiv.addLeft j) kp]
  let pathProd (d : ℕ) : ℝ :=
    ∏ r : Fin d, km (j + (r.val : Fin 4)) / kp (j + (r.val : Fin 4))
  have hterm (d : Fin 4) :
      christiansenTerm kp km (j + d) j = (kp (j + d))⁻¹ * pathProd d.val := by
    unfold christiansenTerm pathProd
    rw [cyclicDist_add]
  simp only [Equiv.coe_addLeft, hterm, Fin.sum_univ_four, Fin.prod_univ_four, add_zero,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  simp only [pathProd, Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two,
    Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, mul_one]
  field_simp [(hp j).ne', (hp (j + 1)).ne', (hp (j + 2)).ne', (hp (j + 3)).ne']

theorem christiansenDenom_mul_prod_eq_oerDenom {kp km : Fin 4 → ℝ}
    (hp : ∀ i, 0 < kp i) (_hm : ∀ i, 0 < km i) :
    christiansenDenom kp km * (∏ i, kp i) = oerDenom kp km := by
  unfold christiansenDenom oerDenom
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => christiansenWeight_mul_prod_eq_oerTreeWeight hp j)

theorem unicyclicNetFlux_eq_oerNetFlux {kp km : Fin 4 → ℝ}
    (hp : ∀ i, 0 < kp i) (hm : ∀ i, 0 < km i) :
    unicyclicNetFlux kp km = oerNetFlux kp km := by
  have hprod : (∏ i, kp i) ≠ 0 := (Finset.prod_pos (fun i _ => hp i)).ne'
  have hnum : 1 - (∏ i, km i / kp i) = ((∏ i, kp i) - ∏ i, km i) / ∏ i, kp i := by
    rw [Finset.prod_div_distrib, sub_div, div_self hprod]
  unfold unicyclicNetFlux oerNetFlux
  rw [hnum, div_div, mul_comm (∏ i, kp i),
    christiansenDenom_mul_prod_eq_oerDenom hp hm]

namespace UnicyclicECatParams

def toOERBVParams (p : UnicyclicECatParams 4) : OERBVParams where
  a := p.k0Fwd
  b := p.k0Rev
  α := p.α
  f := p.f
  a_pos := p.k0Fwd_pos
  b_pos := p.k0Rev_pos
  f_pos := p.f_pos

theorem flux_eq_oerNetFluxBV (p : UnicyclicECatParams 4) (hn : ∀ i, p.n i = 1) (η : ℝ) :
    p.flux η = oerNetFluxBV p.toOERBVParams η := by
  rw [flux, unicyclicNetFlux_eq_oerNetFlux (p.kFwd_pos η) (p.kRev_pos η)]
  simp only [oerNetFluxBV, toOERBVParams]
  congr 1
  · funext i
    simp only [kFwd, hn, one_mul]
  · funext i
    simp only [kRev, hn, one_mul]

end UnicyclicECatParams

end
end Conjectures.ElectrocatalysisGlobalLimits
