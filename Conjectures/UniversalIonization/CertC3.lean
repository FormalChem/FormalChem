import Conjectures.UniversalIonization.SecantConcavity
import Conjectures.UniversalIonization.CosineSOSCore

namespace Conjectures.UniversalIonization.CertC3

open SecantConcavity CosineSOSCore

def certC3 : CosCert where
  bExp := 3
  kn := 4327
  kd := 5000
  m2 := 12
  terms := [
    ⟨127, 2500, 153, 25⟩,
    ⟨81, 5000, 278, 25⟩,
    ⟨51, 10000, 414, 25⟩,
    ⟨13, 10000, 553, 25⟩]

def nodesC3 : List (Int × Int) :=
  [(0, 1), (1, 16), (3, 32), (1, 8), (9, 64), (5, 32), (21, 128),
   (11, 64), (23, 128), (3, 16), (25, 128), (13, 64), (27, 128), (7, 32),
   (15, 64), (1, 4), (17, 64), (9, 32), (37, 128), (19, 64), (39, 128),
   (5, 16), (41, 128), (21, 64), (43, 128), (11, 32), (45, 128), (23, 64),
   (47, 128), (3, 8), (49, 128), (25, 64), (13, 32), (27, 64), (7, 16),
   (29, 64), (15, 32), (31, 64), (1, 2), (33, 64), (67, 128), (17, 32),
   (69, 128), (35, 64), (71, 128), (9, 16), (73, 128), (37, 64), (75, 128),
   (19, 32), (77, 128), (39, 64), (79, 128), (5, 8), (81, 128), (41, 64),
   (83, 128), (21, 32), (85, 128), (43, 64), (87, 128), (11, 16), (89, 128),
   (45, 64), (91, 128), (23, 32), (93, 128), (47, 64), (95, 128), (3, 4),
   (97, 128), (49, 64), (25, 32), (51, 64), (13, 16), (53, 64), (27, 32),
   (7, 8), (29, 32), (15, 16), (31, 32), (63, 64), (1, 1), (65, 64),
   (33, 32), (67, 64), (17, 16), (35, 32), (9, 8), (19, 16), (5, 4),
   (3, 2), (7, 4), (2, 1), (5, 2), (3, 1)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem check_C3_s2_m4 : checkLeaves certC3 nodesC3 = true := by
  decide +kernel

theorem cert_c3_nonneg :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ witnessH 3 (4327 / 5000) (certTermsReal certC3) u := by
  apply certH_nonneg_of_checkLeaves certC3 nodesC3 check_C3_s2_m4 <;>
    norm_num [certTermsReal, certC3, List.map, List.sum_cons]

theorem betaRad_s2_ge_c3 : (4327 / 5000 : ℝ) ≤ betaRad 2 := by
  apply betaRad_ge_of_cert_s2 (by norm_num) ?_ cert_c3_nonneg
  norm_num [certTermsReal, certC3, List.map, List.mem_cons, forall_eq_or_imp]

end Conjectures.UniversalIonization.CertC3
