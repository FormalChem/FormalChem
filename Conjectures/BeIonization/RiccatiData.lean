-- Certificate data from cert/riccati_certs.json.
import Conjectures.BeIonization.RadialRiccati

namespace BeIonization.RiccatiData

open BeIonization.RadialRiccati

def certS0 : RiccatiCert where
  ell := 0
  tau := mkRat (-102) 25
  cuts := []
  tailAlpha := mkRat (-31) 19
  knots := [
    (mkRat 0 1, mkRat (-4) 1),
    (mkRat 1 64, mkRat (-4) 1),
    (mkRat 1 31, mkRat (-623) 156),
    (mkRat 1 16, mkRat (-808) 203),
    (mkRat 11 118, mkRat (-289) 73),
    (mkRat 16 127, mkRat (-994) 253),
    (mkRat 41 254, mkRat (-731) 188),
    (mkRat 40 199, mkRat (-832) 217),
    (mkRat 62 251, mkRat (-252) 67),
    (mkRat 51 167, mkRat (-1799) 492),
    (mkRat 107 270, mkRat (-431) 124),
    (mkRat 157 250, mkRat (-476) 159),
    (mkRat 79 110, mkRat (-431) 153),
    (mkRat 65 82, mkRat (-351) 131),
    (mkRat 127 148, mkRat (-59) 23),
    (mkRat 113 123, mkRat (-493) 200),
    (mkRat 79 81, mkRat (-278) 117),
    (mkRat 63 61, mkRat (-552) 241),
    (mkRat 1039 954, mkRat (-661) 299),
    (mkRat 438 383, mkRat (-810) 379),
    (mkRat 127 106, mkRat (-523) 253),
    (mkRat 251 200, mkRat (-833) 417),
    (mkRat 127 97, mkRat (-147) 76),
    (mkRat 661 484, mkRat (-799) 427),
    (mkRat 518 363, mkRat (-428) 237),
    (mkRat 186 125, mkRat (-211) 121),
    (mkRat 17 11, mkRat (-859) 509),
    (mkRat 29 18, mkRat (-187) 115),
    (mkRat 106 63, mkRat (-189) 121),
    (mkRat 7 4, mkRat (-200) 133)]

theorem certS0_ell : certS0.ell = 0 := rfl

theorem certS0_tau : (certS0.tau : ℝ) = -102 / 25 := by
  change (mkRat (-102) 25 : ℝ) = _
  rw [Rat.cast_mkRat_of_ne_zero] <;> norm_num

theorem certS0_cuts_len : certS0.cuts.length = 0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certS0_valid : RiccatiCertValid certS0 :=
  riccatiCertValid_of_check certS0 (by decide +kernel)

def certS1 : RiccatiCert where
  ell := 0
  tau := mkRat (-81) 100
  cuts := [mkRat 11 21]
  tailAlpha := mkRat (-3) 17
  knots := [
    (mkRat 0 1, mkRat (-23) 11),
    (mkRat 1 143, mkRat (-44) 21),
    (mkRat 2 81, mkRat (-40) 19),
    (mkRat 5 109, mkRat (-203) 96),
    (mkRat 29 429, mkRat (-1042) 491),
    (mkRat 17 186, mkRat (-515) 242),
    (mkRat 3 26, mkRat (-292) 137),
    (mkRat 8 57, mkRat (-113) 53),
    (mkRat 42 253, mkRat (-213) 100),
    (mkRat 17 87, mkRat (-529) 249),
    (mkRat 223 985, mkRat (-863) 408),
    (mkRat 120 461, mkRat (-477) 227),
    (mkRat 299 997, mkRat (-283) 136),
    (mkRat 81 235, mkRat (-581) 283),
    (mkRat 85 214, mkRat (-534) 265),
    (mkRat 57 121, mkRat (-219) 112),
    (mkRat 11 21, mkRat (-21) 11),
    (mkRat 65 76, mkRat (-113) 70),
    (mkRat 199 200, mkRat (-833) 555),
    (mkRat 39 35, mkRat (-161) 114),
    (mkRat 39 32, mkRat (-122) 91),
    (mkRat 62 47, mkRat (-106) 83),
    (mkRat 217 153, mkRat (-217) 178),
    (mkRat 1410 931, mkRat (-832) 713),
    (mkRat 331 206, mkRat (-149) 133),
    (mkRat 167 98, mkRat (-115) 107),
    (mkRat 1839 1024, mkRat (-299) 289),
    (mkRat 83 44, mkRat (-416) 417),
    (mkRat 105 53, mkRat (-25) 26),
    (mkRat 490 237, mkRat (-174) 187),
    (mkRat 277 128, mkRat (-449) 500),
    (mkRat 70 31, mkRat (-178) 205),
    (mkRat 293 124, mkRat (-103) 123),
    (mkRat 145 59, mkRat (-73) 90),
    (mkRat 141 55, mkRat (-105) 134),
    (mkRat 1157 434, mkRat (-22) 29),
    (mkRat 158 57, mkRat (-47) 64),
    (mkRat 1339 466, mkRat (-161) 226),
    (mkRat 236 79, mkRat (-683) 991),
    (mkRat 257 83, mkRat (-137) 205),
    (mkRat 113 35, mkRat (-49) 76),
    (mkRat 427 128, mkRat (-245) 391),
    (mkRat 643 186, mkRat (-133) 219),
    (mkRat 309 86, mkRat (-280) 477),
    (mkRat 245 66, mkRat (-134) 235),
    (mkRat 841 218, mkRat (-281) 510),
    (mkRat 1379 345, mkRat (-95) 178),
    (mkRat 381 92, mkRat (-107) 207),
    (mkRat 77 18, mkRat (-128) 255),
    (mkRat 944 213, mkRat (-243) 500),
    (mkRat 1149 251, mkRat (-92) 195),
    (mkRat 607 128, mkRat (-58) 127),
    (mkRat 210 43, mkRat (-907) 2041),
    (mkRat 208 41, mkRat (-142) 331),
    (mkRat 131 25, mkRat (-97) 233),
    (mkRat 1223 226, mkRat (-145) 359),
    (mkRat 327 58, mkRat (-117) 301),
    (mkRat 238 41, mkRat (-76) 201),
    (mkRat 1175 196, mkRat (-179) 488),
    (mkRat 679 110, mkRat (-173) 485),
    (mkRat 109 17, mkRat (-32) 93),
    (mkRat 331 50, mkRat (-303) 908),
    (mkRat 832 121, mkRat (-65) 202),
    (mkRat 71 10, mkRat (-39) 125),
    (mkRat 880 119, mkRat (-3) 10),
    (mkRat 192 25, mkRat (-83) 287),
    (mkRat 6663 833, mkRat (-67) 241),
    (mkRat 381 46, mkRat (-61) 227),
    (mkRat 506 59, mkRat (-20) 77),
    (mkRat 425 48, mkRat (-37) 147),
    (mkRat 1146 125, mkRat (-116) 477),
    (mkRat 495 52, mkRat (-56) 239),
    (mkRat 517 52, mkRat (-11) 49),
    (mkRat 10 1, mkRat (-755) 3383)]

theorem certS1_ell : certS1.ell = 0 := rfl

theorem certS1_tau : (certS1.tau : ℝ) = -81 / 100 := by
  change (mkRat (-81) 100 : ℝ) = _
  rw [Rat.cast_mkRat_of_ne_zero] <;> norm_num

theorem certS1_cuts_len : certS1.cuts.length = 1 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certS1_valid : RiccatiCertValid certS1 :=
  riccatiCertValid_of_check certS1 (by decide +kernel)

def certS2 : RiccatiCert where
  ell := 0
  tau := mkRat (-2) 5
  cuts := [mkRat 1 2, mkRat 40 9]
  tailAlpha := mkRat 1 2
  knots := [
    (mkRat 0 1, mkRat (-71) 40),
    (mkRat 25 501, mkRat (-29) 16),
    (mkRat 11 61, mkRat (-119) 64),
    (mkRat 23 61, mkRat (-89) 49),
    (mkRat 1 2, mkRat (-124) 71),
    (mkRat 25 21, mkRat (-129) 101),
    (mkRat 143 93, mkRat (-57) 52),
    (mkRat 67 36, mkRat (-105) 109),
    (mkRat 59 27, mkRat (-359) 419),
    (mkRat 151 60, mkRat (-93) 121),
    (mkRat 66 23, mkRat (-9) 13),
    (mkRat 149 46, mkRat (-42) 67),
    (mkRat 131 36, mkRat (-54) 95),
    (mkRat 240 59, mkRat (-31) 60),
    (mkRat 131 30, mkRat (-17) 35),
    (mkRat 40 9, mkRat (-1359) 2840),
    (mkRat 200 41, mkRat (-41) 93),
    (mkRat 289 54, mkRat (-41) 101),
    (mkRat 317 54, mkRat (-34) 91),
    (mkRat 391 61, mkRat (-69) 200),
    (mkRat 209 30, mkRat (-39) 122),
    (mkRat 53 7, mkRat (-69) 233),
    (mkRat 157 19, mkRat (-44) 161),
    (mkRat 413 46, mkRat (-245) 968),
    (mkRat 505 52, mkRat (-147) 625),
    (mkRat 445 42, mkRat (-77) 355),
    (mkRat 251 22, mkRat (-35) 173),
    (mkRat 765 62, mkRat (-22) 117),
    (mkRat 587 44, mkRat (-29) 166),
    (mkRat 833 58, mkRat (-36) 221),
    (mkRat 823 53, mkRat (-23) 152),
    (mkRat 607 36, mkRat (-7) 50),
    (mkRat 253 14, mkRat (-27) 206),
    (mkRat 949 49, mkRat (-20) 163),
    (mkRat 649 31, mkRat (-13) 114),
    (mkRat 338 15, mkRat (-27) 254),
    (mkRat 97 4, mkRat (-11) 111),
    (mkRat 207 8, mkRat (-85) 913),
    (mkRat 1213 43, mkRat (-171) 1993),
    (mkRat 425 14, mkRat (-2) 25),
    (mkRat 689 21, mkRat (-37) 498),
    (mkRat 8961 256, mkRat (-34) 487),
    (mkRat 113 3, mkRat (-11) 169),
    (mkRat 2411 60, mkRat (-3) 49),
    (mkRat 1989 46, mkRat (-2) 35),
    (mkRat 643 14, mkRat (-38) 705),
    (mkRat 2488 51, mkRat (-3) 59),
    (mkRat 2167 42, mkRat (-4) 83),
    (mkRat 2807 51, mkRat (-13) 287),
    (mkRat 2917 48, mkRat (-5) 121),
    (mkRat 2881 46, mkRat (-16) 399),
    (mkRat 3993 59, mkRat (-5) 134),
    (mkRat 1222 17, mkRat (-5) 142),
    (mkRat 4993 64, mkRat (-3) 92),
    (mkRat 4557 55, mkRat (-2) 65),
    (mkRat 88 1, mkRat (-21047) 723800)]

theorem certS2_ell : certS2.ell = 0 := rfl

theorem certS2_tau : (certS2.tau : ℝ) = -2 / 5 := by
  change (mkRat (-2) 5 : ℝ) = _
  rw [Rat.cast_mkRat_of_ne_zero] <;> norm_num

theorem certS2_cuts_len : certS2.cuts.length = 2 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certS2_valid : RiccatiCertValid certS2 :=
  riccatiCertValid_of_check certS2 (by decide +kernel)

def certP0 : RiccatiCert where
  ell := 1
  tau := mkRat (-2) 5
  cuts := []
  tailAlpha := mkRat 5 18
  knots := [
    (mkRat 0 1, mkRat (-2) 1),
    (mkRat 6 59, mkRat (-461) 225),
    (mkRat 15 34, mkRat (-33) 17),
    (mkRat 3 2, mkRat (-31) 27)]

theorem certP0_ell : certP0.ell = 1 := rfl

theorem certP0_tau : (certP0.tau : ℝ) = -2 / 5 := by
  change (mkRat (-2) 5 : ℝ) = _
  rw [Rat.cast_mkRat_of_ne_zero] <;> norm_num

theorem certP0_cuts_len : certP0.cuts.length = 0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certP0_valid : RiccatiCertValid certP0 :=
  riccatiCertValid_of_check certP0 (by decide +kernel)

end BeIonization.RiccatiData
