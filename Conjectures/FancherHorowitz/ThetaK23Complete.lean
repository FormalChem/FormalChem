import Conjectures.FancherHorowitz.BinaryCutConjectureC
import Conjectures.FancherHorowitz.MultigraphLifting
import Mathlib.Data.Vector.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith

/-!
# Dominant tree-family mixtures on the two five-vertex theta graphs

The stationary tree flux is constant in skew along each of the three paths.
A chart consists of six symmetric pair fluxes and two nonnegative cycle
fluxes. Automorphisms reduce the six choices of signed path to one chart
for `K23` and three charts for `Theta123`.

The tables encode unit-coefficient polynomial decompositions and integer
log-rate witnesses of strict dominance. The proofs below check both in Lean.
-/

open scoped BigOperators

namespace FancherHorowitz

/-- The bidirected complete bipartite graph with parts `{0,1}` and `{2,3,4}`. -/
def K23 (u v : Fin 5) : Prop :=
  (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)

instance : DecidableRel K23 := fun u v =>
  inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)))

/-- The bidirected five-cycle with the bidirected chord between `0` and `2`. -/
def Theta123 (u v : Fin 5) : Prop :=
  u + 1 = v ∨ v + 1 = u ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

instance : DecidableRel Theta123 := fun u v =>
  inferInstanceAs (Decidable (u + 1 = v ∨ v + 1 = u ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

private abbrev Vertex := Fin 5
private abbrev Arc := Vertex × Vertex
private abbrev Rates := Vertex → Vertex → ℝ
private abbrev Parents := Vertex → Vertex
private abbrev ChartVars := Fin 8 → ℝ

private inductive ThetaGraph
  | k23
  | theta123

private def ThetaGraph.edge : ThetaGraph → Vertex → Vertex → Prop
  | .k23 => K23
  | .theta123 => Theta123

private instance (g : ThetaGraph) : DecidableRel g.edge :=
  match g with
  | .k23 => inferInstanceAs (DecidableRel K23)
  | .theta123 => inferInstanceAs (DecidableRel Theta123)

private def ThetaGraph.treeCount : ThetaGraph → ℕ
  | .k23 => 12
  | .theta123 => 11

private def ThetaGraph.familyCount : ThetaGraph → ℕ
  | .k23 => 81
  | .theta123 => 181

private def ThetaGraph.autCount : ThetaGraph → ℕ
  | .k23 => 12
  | .theta123 => 2

private def ThetaGraph.chartCount : ThetaGraph → ℕ
  | .k23 => 1
  | .theta123 => 3

-- The tree indices and log rates are columns of hexadecimal digits.
-- Family zero is the least significant digit in each column.
private def k23Parents : Vector (Vector (Vector Vertex 5) 12) 5 :=
  #v[
    #v[#v[0, 2, 0, 0, 0], #v[0, 2, 0, 0, 1], #v[0, 2, 0, 1, 0], #v[0, 2, 0, 1, 1], #v[0, 3, 0, 0, 0], #v[0, 3, 0, 0, 1], #v[0, 3, 1, 0, 0], #v[0, 3, 1, 0, 1], #v[0, 4, 0, 0, 0], #v[0, 4, 0, 1, 0], #v[0, 4, 1, 0, 0], #v[0, 4, 1, 1, 0]],
    #v[#v[2, 1, 1, 0, 0], #v[2, 1, 1, 0, 1], #v[2, 1, 1, 1, 0], #v[2, 1, 1, 1, 1], #v[3, 1, 0, 1, 0], #v[3, 1, 0, 1, 1], #v[3, 1, 1, 1, 0], #v[3, 1, 1, 1, 1], #v[4, 1, 0, 0, 1], #v[4, 1, 0, 1, 1], #v[4, 1, 1, 0, 1], #v[4, 1, 1, 1, 1]],
    #v[#v[2, 2, 2, 0, 0], #v[2, 2, 2, 0, 1], #v[2, 2, 2, 1, 0], #v[2, 2, 2, 1, 1], #v[2, 3, 2, 0, 0], #v[2, 3, 2, 0, 1], #v[2, 4, 2, 0, 0], #v[2, 4, 2, 1, 0], #v[3, 2, 2, 1, 0], #v[3, 2, 2, 1, 1], #v[4, 2, 2, 0, 1], #v[4, 2, 2, 1, 1]],
    #v[#v[2, 3, 1, 3, 0], #v[2, 3, 1, 3, 1], #v[3, 2, 0, 3, 0], #v[3, 2, 0, 3, 1], #v[3, 3, 0, 3, 0], #v[3, 3, 0, 3, 1], #v[3, 3, 1, 3, 0], #v[3, 3, 1, 3, 1], #v[3, 4, 0, 3, 0], #v[3, 4, 1, 3, 0], #v[4, 3, 0, 3, 1], #v[4, 3, 1, 3, 1]],
    #v[#v[2, 4, 1, 0, 4], #v[2, 4, 1, 1, 4], #v[3, 4, 0, 1, 4], #v[3, 4, 1, 1, 4], #v[4, 2, 0, 0, 4], #v[4, 2, 0, 1, 4], #v[4, 3, 0, 0, 4], #v[4, 3, 1, 0, 4], #v[4, 4, 0, 0, 4], #v[4, 4, 0, 1, 4], #v[4, 4, 1, 0, 4], #v[4, 4, 1, 1, 4]]
  ]

private def k23Families : Vector ℕ 5 :=
  #v[
    0xbbbbbbbbaaaaaaaaaaaaaaaa999988888888777777776666666666666666555544444444322110000,
    0xbb332222aaaa111100000000932288110000773311116666222200000000531144220000322110000,
    0xb7737722aa66661166660000777766666666955355118844442244440000555544444444322110000,
    0xbb110000b9b9919199009900a100a8818800771171716666000066006600515144004400100312200,
    0xbb11b1b1aaaa0000a0a0a0a0919188008080331100007373717170707070210062616060151004040
  ]

private def k23Logs : Vector ℕ 25 :=
  #v[
    0x0,
    0x0,
    0x2112110010121201220122122220230233002112110001121202120212122202230323112120222,
    0x100101000000100000000000000110020201212000013001300102002000300000100200,
    0x110020202121000010301030102020000030000000001000101000000010000000000000010000020,
    0x0,
    0x0,
    0x110100002200002222000000000000000000111000002200002222000000000000011111111,
    0x20010000010000000000000111100000000022011001122222211211111121111321121010000000,
    0x22011001122222212111111121111321211020010000001000000000000111100000000000100000,
    0x111111111111000000000000000000000000111111111111000000000,
    0x111211221111112211112222000000000000111211221111112211112222000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x1111111111111111000011112111000021210000000022112211002100002211000111111,
    0x111211110000000000000000111100000000001100000000111100000000010000110000111000000,
    0x0,
    0x0,
    0x0,
    0x21210000000021212121002100002121000000001111111111111111000011112111011001111,
    0x1100000000111100000000010000110000111211110000000000000000111100000000100110000,
    0x0,
    0x0,
    0x0
  ]

private def k23Automorphisms : Vector (Vector Vertex 5) 12 :=
  #v[
    #v[0, 1, 2, 3, 4],
    #v[0, 1, 2, 4, 3],
    #v[0, 1, 3, 2, 4],
    #v[0, 1, 3, 4, 2],
    #v[0, 1, 4, 2, 3],
    #v[0, 1, 4, 3, 2],
    #v[1, 0, 2, 3, 4],
    #v[1, 0, 2, 4, 3],
    #v[1, 0, 3, 2, 4],
    #v[1, 0, 3, 4, 2],
    #v[1, 0, 4, 2, 3],
    #v[1, 0, 4, 3, 2]
  ]

private def k23Terms0 : List (List (Fin 8) × List (Fin 81)) := [
  ([0, 1, 2, 4], [3]),
  ([0, 1, 2, 5], [5]),
  ([0, 1, 2, 7], [2]),
  ([0, 1, 3, 4], [7]),
  ([0, 1, 3, 5], [8]),
  ([0, 1, 3, 7], [6]),
  ([0, 1, 4, 6], [1]),
  ([0, 1, 5, 6], [4]),
  ([0, 1, 6, 7], [0]),
  ([0, 2, 3, 4], [16]),
  ([0, 2, 3, 5], [20]),
  ([0, 2, 3, 7], [15]),
  ([0, 2, 4, 5], [51]),
  ([0, 2, 4, 6], [12]),
  ([0, 2, 4, 7], [48]),
  ([0, 2, 5, 6], [18]),
  ([0, 2, 5, 7], [50]),
  ([0, 2, 6, 7], [11]),
  ([0, 2, 7, 7], [47]),
  ([0, 3, 4, 5], [56]),
  ([0, 3, 4, 6], [14]),
  ([0, 3, 4, 7], [54]),
  ([0, 3, 5, 6], [19]),
  ([0, 3, 5, 7], [55]),
  ([0, 3, 6, 7], [13]),
  ([0, 3, 7, 7], [53]),
  ([0, 4, 5, 6], [52]),
  ([0, 4, 6, 6], [10]),
  ([0, 4, 6, 7], [46]),
  ([0, 5, 6, 6], [17]),
  ([0, 5, 6, 7], [49]),
  ([0, 6, 6, 7], [9]),
  ([0, 6, 7, 7], [45]),
  ([1, 2, 3, 4], [36]),
  ([1, 2, 3, 5], [44]),
  ([1, 2, 3, 7], [35]),
  ([1, 2, 4, 5], [71]),
  ([1, 2, 4, 6], [24]),
  ([1, 2, 4, 7], [60]),
  ([1, 2, 5, 6], [38]),
  ([1, 2, 5, 7], [66]),
  ([1, 2, 6, 7], [23]),
  ([1, 2, 7, 7], [59]),
  ([1, 3, 4, 5], [80]),
  ([1, 3, 4, 6], [30]),
  ([1, 3, 4, 7], [74]),
  ([1, 3, 5, 6], [41]),
  ([1, 3, 5, 7], [77]),
  ([1, 3, 6, 7], [29]),
  ([1, 3, 7, 7], [73]),
  ([1, 4, 5, 6], [72]),
  ([1, 4, 6, 6], [22]),
  ([1, 4, 6, 7], [58]),
  ([1, 5, 6, 6], [37]),
  ([1, 5, 6, 7], [65]),
  ([1, 6, 6, 7], [21]),
  ([1, 6, 7, 7], [57]),
  ([2, 3, 4, 6], [34]),
  ([2, 3, 4, 7], [34]),
  ([2, 3, 5, 6], [43]),
  ([2, 3, 5, 7], [43]),
  ([2, 3, 6, 7], [33]),
  ([2, 3, 7, 7], [33]),
  ([2, 4, 5, 6], [69]),
  ([2, 4, 5, 7], [69]),
  ([2, 4, 6, 6], [28]),
  ([2, 4, 6, 7], [28, 64]),
  ([2, 4, 7, 7], [64]),
  ([2, 5, 6, 6], [40]),
  ([2, 5, 6, 7], [40, 68]),
  ([2, 5, 7, 7], [68]),
  ([2, 6, 6, 7], [27]),
  ([2, 6, 7, 7], [27, 63]),
  ([2, 7, 7, 7], [63]),
  ([3, 4, 5, 6], [79]),
  ([3, 4, 5, 7], [79]),
  ([3, 4, 6, 6], [32]),
  ([3, 4, 6, 7], [32, 76]),
  ([3, 4, 7, 7], [76]),
  ([3, 5, 6, 6], [42]),
  ([3, 5, 6, 7], [42, 78]),
  ([3, 5, 7, 7], [78]),
  ([3, 6, 6, 7], [31]),
  ([3, 6, 7, 7], [31, 75]),
  ([3, 7, 7, 7], [75]),
  ([4, 5, 6, 6], [70]),
  ([4, 5, 6, 7], [70]),
  ([4, 6, 6, 6], [26]),
  ([4, 6, 6, 7], [26, 62]),
  ([4, 6, 7, 7], [62]),
  ([5, 6, 6, 6], [39]),
  ([5, 6, 6, 7], [39, 67]),
  ([5, 6, 7, 7], [67]),
  ([6, 6, 6, 7], [25]),
  ([6, 6, 7, 7], [25, 61]),
  ([6, 7, 7, 7], [61])
]

private def theta123Parents : Vector (Vector (Vector Vertex 5) 11) 5 :=
  #v[
    #v[#v[0, 0, 0, 2, 0], #v[0, 0, 0, 2, 3], #v[0, 0, 0, 4, 0], #v[0, 0, 1, 2, 0], #v[0, 0, 1, 2, 3], #v[0, 0, 1, 4, 0], #v[0, 0, 3, 4, 0], #v[0, 2, 0, 2, 0], #v[0, 2, 0, 2, 3], #v[0, 2, 0, 4, 0], #v[0, 2, 3, 4, 0]],
    #v[#v[1, 1, 0, 2, 0], #v[1, 1, 0, 2, 3], #v[1, 1, 0, 4, 0], #v[1, 1, 1, 2, 0], #v[1, 1, 1, 2, 3], #v[1, 1, 1, 4, 0], #v[1, 1, 3, 4, 0], #v[2, 1, 1, 2, 0], #v[2, 1, 1, 2, 3], #v[2, 1, 1, 4, 0], #v[4, 1, 1, 2, 3]],
    #v[#v[1, 2, 2, 2, 0], #v[1, 2, 2, 2, 3], #v[1, 2, 2, 4, 0], #v[2, 0, 2, 2, 0], #v[2, 0, 2, 2, 3], #v[2, 0, 2, 4, 0], #v[2, 2, 2, 2, 0], #v[2, 2, 2, 2, 3], #v[2, 2, 2, 4, 0], #v[4, 0, 2, 2, 3], #v[4, 2, 2, 2, 3]],
    #v[#v[1, 2, 3, 3, 0], #v[1, 2, 3, 3, 3], #v[2, 0, 3, 3, 0], #v[2, 0, 3, 3, 3], #v[2, 2, 3, 3, 0], #v[2, 2, 3, 3, 3], #v[4, 0, 0, 3, 3], #v[4, 0, 1, 3, 3], #v[4, 0, 3, 3, 3], #v[4, 2, 0, 3, 3], #v[4, 2, 3, 3, 3]],
    #v[#v[1, 2, 3, 4, 4], #v[2, 0, 3, 4, 4], #v[2, 2, 3, 4, 4], #v[4, 0, 0, 2, 4], #v[4, 0, 0, 4, 4], #v[4, 0, 1, 2, 4], #v[4, 0, 1, 4, 4], #v[4, 0, 3, 4, 4], #v[4, 2, 0, 2, 4], #v[4, 2, 0, 4, 4], #v[4, 2, 3, 4, 4]]
  ]

private def theta123Families : Vector ℕ 5 :=
  #v[
    0xaaaaaaaaaaaaaaaaaaaaaaa99999999999999999888888888887777777777766666666666666666666666555555555555555555544444444444444444443333333333333332222222222222211111111111111111000000000000,
    0xa9999877666666665555433a9999555522222222aaaa8888411aa777330000a9999877666666666666666aa99999999555555555aaaaaaaa88444444444aaaa77773333333a9999222222222aaaa8888111111111aa7770000000,
    0xa8888766a22221002222100a8888222288882222aaaa7777171aa66600660095555433955554332222100a988885555955552222aaaa999974999941111aa99663399330009555595555222299994444999944441993339933300,
    0xaa544544aa100100a10010099544910095449100aa999955151a9944004400883223228832232281001007775447322773227100aa77887753887737711a787442287227006632266322610088666633886666331866228662200,
    0xaa2a22a2aa0a00a0a0a00a099292909092929090a898988202088882808280771711717717117170700706662626161661616060a5657565217565165505555525155515504414144141404073434331734343310333313333130
  ]

private def theta123Logs : Vector ℕ 25 :=
  #v[
    0x0,
    0x1111111111111100000121201011212000000001020000012011300000000101000012222222000000000021313121200000000002222211110000000022131120000010202232300000000110000113000001000224,
    0x121221200000000000000001212000012120000000011110100011200120002222222001011010000000001212121200202000000000000120000100000000131300020000222200202000000002222000011110002230000200,
    0x0,
    0x2202002012020020202002021010101000000000112100000002311010000023030030110100102020020221010000020000001011111111001111000002222000022001003202020000000022221100111100000332102200000,
    0x11111111111111111111111010000111122222000000001111012222200000011001122220001111111111111111111111111111111111111111111,
    0x0,
    0x1111111111111111222222211111222211111111111111112111111122111100000000000000000000000101111000000000000011110000100000000001100110000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x11111111122222121001122000210120000221100000000000000000000000000000000000000000000000000000000000000000000000000001111111111212111112211112222111112111221111,
    0x101001000000000222222211010222200000000000122001000020011000000000000000000000000000212222212111111211122221111211111122112211221111112110000000000000000001100000000000001000000000,
    0x0,
    0x1111122221111222111122200000000001010000110000000201000000020011111222111123221111222000000000000000000022002200102200100112020000020010010000000000000022000000220000110200002000100,
    0x0,
    0x0,
    0x0,
    0x1100000011000001100000000000000000020101200002111111111100000011000000110000011000000000000000000002010201000201001202121111121111110000000000000002010120020101200211112111111,
    0x0,
    0x221100002211000221100011211121112111211001010000000000000000002211000022110002211000111211121111211121100100010000010010000000000000000001121111211121100101000001010000000000000000,
    0x2102100021021002102100021002100210021000000000001111111211100021021000210210021021000021002100021002100000000000000000001111111111211110002100021002100000000000000000111111112111,
    0x0,
    0x0,
    0x10010000100100010010000100010001000100212121111110000000000000100100001001000100100000100010000100010021212121112121121110000000000000000010000100010021212111212121111000000000000,
    0x0
  ]

private def theta123Automorphisms : Vector (Vector Vertex 5) 2 :=
  #v[
    #v[0, 1, 2, 3, 4],
    #v[2, 1, 0, 4, 3]
  ]

private def theta123Terms0 : List (List (Fin 8) × List (Fin 181)) := [
  ([0, 1, 3, 4], [36]),
  ([0, 1, 3, 5], [3]),
  ([0, 1, 3, 7], [34]),
  ([0, 1, 4, 5], [13]),
  ([0, 1, 4, 7], [35]),
  ([0, 1, 5, 7], [2]),
  ([0, 1, 7, 7], [33]),
  ([0, 2, 3, 4], [156]),
  ([0, 2, 3, 5], [126]),
  ([0, 2, 3, 7], [154]),
  ([0, 2, 4, 5], [133]),
  ([0, 2, 4, 7], [155]),
  ([0, 2, 5, 7], [125]),
  ([0, 2, 7, 7], [153]),
  ([0, 3, 4, 6], [41]),
  ([0, 3, 5, 6], [8]),
  ([0, 3, 6, 7], [39]),
  ([0, 4, 5, 6], [21]),
  ([0, 4, 6, 7], [40]),
  ([0, 5, 6, 7], [7]),
  ([0, 6, 7, 7], [38]),
  ([1, 2, 3, 4], [80]),
  ([1, 2, 3, 5], [44]),
  ([1, 2, 3, 7], [78]),
  ([1, 2, 4, 5], [58]),
  ([1, 2, 4, 7], [79]),
  ([1, 2, 5, 7], [43]),
  ([1, 2, 7, 7], [77]),
  ([1, 3, 4, 5], [110]),
  ([1, 3, 4, 6], [84]),
  ([1, 3, 4, 7], [109]),
  ([1, 3, 5, 6], [47]),
  ([1, 3, 5, 7], [104]),
  ([1, 3, 6, 7], [82]),
  ([1, 3, 7, 7], [107]),
  ([1, 4, 5, 6], [62]),
  ([1, 4, 5, 7], [105]),
  ([1, 4, 6, 7], [83]),
  ([1, 4, 7, 7], [108]),
  ([1, 5, 6, 7], [46]),
  ([1, 5, 7, 7], [103]),
  ([1, 6, 7, 7], [81]),
  ([1, 7, 7, 7], [106]),
  ([2, 3, 4, 5], [180]),
  ([2, 3, 4, 6], [93]),
  ([2, 3, 4, 7], [179]),
  ([2, 3, 5, 6], [53]),
  ([2, 3, 5, 7], [174]),
  ([2, 3, 6, 7], [91]),
  ([2, 3, 7, 7], [177]),
  ([2, 4, 5, 6], [68]),
  ([2, 4, 5, 7], [175]),
  ([2, 4, 6, 7], [92]),
  ([2, 4, 7, 7], [178]),
  ([2, 5, 6, 7], [52]),
  ([2, 5, 7, 7], [173]),
  ([2, 6, 7, 7], [90]),
  ([2, 7, 7, 7], [176]),
  ([3, 4, 5, 6], [118]),
  ([3, 4, 6, 6], [89]),
  ([3, 4, 6, 7], [117]),
  ([3, 5, 6, 6], [51]),
  ([3, 5, 6, 7], [112]),
  ([3, 6, 6, 7], [87]),
  ([3, 6, 7, 7], [115]),
  ([4, 5, 6, 6], [67]),
  ([4, 5, 6, 7], [113]),
  ([4, 6, 6, 7], [88]),
  ([4, 6, 7, 7], [116]),
  ([5, 6, 6, 7], [50]),
  ([5, 6, 7, 7], [111]),
  ([6, 6, 7, 7], [86]),
  ([6, 7, 7, 7], [114])
]

private def theta123Terms1 : List (List (Fin 8) × List (Fin 181)) := [
  ([0, 1, 3, 4], [36]),
  ([0, 1, 3, 5], [3]),
  ([0, 1, 3, 6], [34]),
  ([0, 1, 4, 5], [13]),
  ([0, 1, 4, 6], [35]),
  ([0, 1, 5, 6], [2]),
  ([0, 1, 6, 6], [33]),
  ([0, 2, 3, 4], [156]),
  ([0, 2, 3, 5], [126]),
  ([0, 2, 3, 6], [154]),
  ([0, 2, 4, 5], [133]),
  ([0, 2, 4, 6], [155]),
  ([0, 2, 5, 6], [125]),
  ([0, 2, 6, 6], [153]),
  ([0, 3, 4, 6], [148]),
  ([0, 3, 4, 7], [148]),
  ([0, 3, 5, 6], [122]),
  ([0, 3, 5, 7], [122]),
  ([0, 3, 6, 6], [146]),
  ([0, 3, 6, 7], [146]),
  ([0, 4, 5, 6], [131]),
  ([0, 4, 5, 7], [131]),
  ([0, 4, 6, 6], [147]),
  ([0, 4, 6, 7], [147]),
  ([0, 5, 6, 6], [121]),
  ([0, 5, 6, 7], [121]),
  ([0, 6, 6, 6], [145]),
  ([0, 6, 6, 7], [145]),
  ([1, 2, 3, 4], [80]),
  ([1, 2, 3, 5], [44]),
  ([1, 2, 3, 6], [78]),
  ([1, 2, 4, 5], [58]),
  ([1, 2, 4, 6], [79]),
  ([1, 2, 5, 6], [43]),
  ([1, 2, 6, 6], [77]),
  ([1, 3, 4, 5], [110]),
  ([1, 3, 4, 6], [102]),
  ([1, 3, 4, 7], [32]),
  ([1, 3, 5, 6], [97]),
  ([1, 3, 5, 7], [1]),
  ([1, 3, 6, 6], [100]),
  ([1, 3, 6, 7], [30]),
  ([1, 4, 5, 6], [98]),
  ([1, 4, 5, 7], [12]),
  ([1, 4, 6, 6], [101]),
  ([1, 4, 6, 7], [31]),
  ([1, 5, 6, 6], [96]),
  ([1, 5, 6, 7], [0]),
  ([1, 6, 6, 6], [99]),
  ([1, 6, 6, 7], [29]),
  ([2, 3, 4, 5], [180]),
  ([2, 3, 4, 6], [164]),
  ([2, 3, 4, 7], [152]),
  ([2, 3, 5, 6], [159]),
  ([2, 3, 5, 7], [124]),
  ([2, 3, 6, 6], [162]),
  ([2, 3, 6, 7], [150]),
  ([2, 4, 5, 6], [160]),
  ([2, 4, 5, 7], [132]),
  ([2, 4, 6, 6], [163]),
  ([2, 4, 6, 7], [151]),
  ([2, 5, 6, 6], [158]),
  ([2, 5, 6, 7], [123]),
  ([2, 6, 6, 6], [161]),
  ([2, 6, 6, 7], [149]),
  ([3, 4, 5, 6], [172]),
  ([3, 4, 5, 7], [172]),
  ([3, 4, 6, 6], [171]),
  ([3, 4, 6, 7], [144, 171]),
  ([3, 4, 7, 7], [144]),
  ([3, 5, 6, 6], [166]),
  ([3, 5, 6, 7], [120, 166]),
  ([3, 5, 7, 7], [120]),
  ([3, 6, 6, 6], [169]),
  ([3, 6, 6, 7], [142, 169]),
  ([3, 6, 7, 7], [142]),
  ([4, 5, 6, 6], [167]),
  ([4, 5, 6, 7], [130, 167]),
  ([4, 5, 7, 7], [130]),
  ([4, 6, 6, 6], [170]),
  ([4, 6, 6, 7], [143, 170]),
  ([4, 6, 7, 7], [143]),
  ([5, 6, 6, 6], [165]),
  ([5, 6, 6, 7], [119, 165]),
  ([5, 6, 7, 7], [119]),
  ([6, 6, 6, 6], [168]),
  ([6, 6, 6, 7], [141, 168]),
  ([6, 6, 7, 7], [141])
]

private def theta123Terms2 : List (List (Fin 8) × List (Fin 181)) := [
  ([0, 1, 3, 4], [36]),
  ([0, 1, 3, 5], [3]),
  ([0, 1, 3, 6], [4]),
  ([0, 1, 3, 7], [4]),
  ([0, 1, 4, 5], [13]),
  ([0, 1, 4, 6], [16]),
  ([0, 1, 4, 7], [16]),
  ([0, 1, 5, 6], [14]),
  ([0, 1, 5, 7], [14]),
  ([0, 1, 6, 6], [15]),
  ([0, 1, 6, 7], [15, 15]),
  ([0, 1, 7, 7], [15]),
  ([0, 2, 3, 4], [156]),
  ([0, 2, 3, 5], [126]),
  ([0, 2, 3, 6], [127]),
  ([0, 2, 3, 7], [127]),
  ([0, 2, 4, 5], [133]),
  ([0, 2, 4, 6], [136]),
  ([0, 2, 4, 7], [136]),
  ([0, 2, 5, 6], [134]),
  ([0, 2, 5, 7], [134]),
  ([0, 2, 6, 6], [135]),
  ([0, 2, 6, 7], [135, 135]),
  ([0, 2, 7, 7], [135]),
  ([0, 3, 4, 7], [41]),
  ([0, 3, 5, 7], [8]),
  ([0, 3, 6, 7], [9]),
  ([0, 3, 7, 7], [9]),
  ([0, 4, 5, 7], [21]),
  ([0, 4, 6, 7], [24]),
  ([0, 4, 7, 7], [24]),
  ([0, 5, 6, 7], [22]),
  ([0, 5, 7, 7], [22]),
  ([0, 6, 6, 7], [23]),
  ([0, 6, 7, 7], [23, 23]),
  ([0, 7, 7, 7], [23]),
  ([1, 2, 3, 4], [80]),
  ([1, 2, 3, 5], [44]),
  ([1, 2, 3, 6], [45]),
  ([1, 2, 3, 7], [45]),
  ([1, 2, 4, 5], [58]),
  ([1, 2, 4, 6], [61]),
  ([1, 2, 4, 7], [61]),
  ([1, 2, 5, 6], [59]),
  ([1, 2, 5, 7], [59]),
  ([1, 2, 6, 6], [60]),
  ([1, 2, 6, 7], [60, 60]),
  ([1, 2, 7, 7], [60]),
  ([1, 3, 4, 5], [110]),
  ([1, 3, 4, 6], [37]),
  ([1, 3, 4, 7], [85]),
  ([1, 3, 5, 6], [6]),
  ([1, 3, 5, 7], [49]),
  ([1, 3, 6, 6], [5]),
  ([1, 3, 6, 7], [5, 48]),
  ([1, 3, 7, 7], [48]),
  ([1, 4, 5, 6], [20]),
  ([1, 4, 5, 7], [66]),
  ([1, 4, 6, 6], [18]),
  ([1, 4, 6, 7], [18, 64]),
  ([1, 4, 7, 7], [64]),
  ([1, 5, 6, 6], [19]),
  ([1, 5, 6, 7], [19, 65]),
  ([1, 5, 7, 7], [65]),
  ([1, 6, 6, 6], [17]),
  ([1, 6, 6, 7], [17, 17, 63]),
  ([1, 6, 7, 7], [17, 63, 63]),
  ([1, 7, 7, 7], [63]),
  ([2, 3, 4, 5], [180]),
  ([2, 3, 4, 6], [157]),
  ([2, 3, 4, 7], [95]),
  ([2, 3, 5, 6], [129]),
  ([2, 3, 5, 7], [57]),
  ([2, 3, 6, 6], [128]),
  ([2, 3, 6, 7], [56, 128]),
  ([2, 3, 7, 7], [56]),
  ([2, 4, 5, 6], [140]),
  ([2, 4, 5, 7], [76]),
  ([2, 4, 6, 6], [138]),
  ([2, 4, 6, 7], [74, 138]),
  ([2, 4, 7, 7], [74]),
  ([2, 5, 6, 6], [139]),
  ([2, 5, 6, 7], [75, 139]),
  ([2, 5, 7, 7], [75]),
  ([2, 6, 6, 6], [137]),
  ([2, 6, 6, 7], [73, 137, 137]),
  ([2, 6, 7, 7], [73, 73, 137]),
  ([2, 7, 7, 7], [73]),
  ([3, 4, 5, 7], [118]),
  ([3, 4, 6, 7], [42]),
  ([3, 4, 7, 7], [94]),
  ([3, 5, 6, 7], [11]),
  ([3, 5, 7, 7], [55]),
  ([3, 6, 6, 7], [10]),
  ([3, 6, 7, 7], [10, 54]),
  ([3, 7, 7, 7], [54]),
  ([4, 5, 6, 7], [28]),
  ([4, 5, 7, 7], [72]),
  ([4, 6, 6, 7], [26]),
  ([4, 6, 7, 7], [26, 70]),
  ([4, 7, 7, 7], [70]),
  ([5, 6, 6, 7], [27]),
  ([5, 6, 7, 7], [27, 71]),
  ([5, 7, 7, 7], [71]),
  ([6, 6, 6, 7], [25]),
  ([6, 6, 7, 7], [25, 25, 69]),
  ([6, 7, 7, 7], [25, 69, 69]),
  ([7, 7, 7, 7], [69])
]

private def ThetaGraph.parentRow :
    (g : ThetaGraph) → Vertex → Fin g.treeCount → Vector Vertex 5
  | .k23, r, i => k23Parents.get r |>.get i
  | .theta123, r, i => theta123Parents.get r |>.get i

private abbrev ThetaGraph.parents (g : ThetaGraph) (r : Vertex) (i : Fin g.treeCount) : Parents :=
  (g.parentRow r i).get

private def hexDigit (column index : ℕ) : ℕ :=
  column / 16 ^ index % 16

private def ThetaGraph.familyRow :
    (g : ThetaGraph) → Fin g.familyCount → Vertex → Fin g.treeCount
  | .k23, i, r => Fin.ofNat 12 (hexDigit (k23Families.get r) i.val)
  | .theta123, i, r => Fin.ofNat 11 (hexDigit (theta123Families.get r) i.val)

private def arcKey (e : Arc) : Fin 25 :=
  ⟨5 * e.1.val + e.2.val, by omega⟩

private def ThetaGraph.logRate : (g : ThetaGraph) → Fin g.familyCount → Arc → ℕ
  | .k23, i, e => hexDigit (k23Logs.get (arcKey e)) i.val
  | .theta123, i, e => hexDigit (theta123Logs.get (arcKey e)) i.val

private def ThetaGraph.automorphism : (g : ThetaGraph) → Fin g.autCount → Vertex → Vertex
  | .k23, i => (k23Automorphisms.get i).get
  | .theta123, i => (theta123Automorphisms.get i).get

private def ThetaGraph.terms :
    (g : ThetaGraph) → Fin g.chartCount → List (List (Fin 8) × List (Fin g.familyCount))
  | .k23, _ => k23Terms0
  | .theta123, k => ![theta123Terms0, theta123Terms1, theta123Terms2] k

private abbrev ValidParents (g : ThetaGraph) (r : Vertex) (p : Parents) : Prop :=
  p r = r ∧ (∀ v, v ≠ r → g.edge v (p v)) ∧ (∀ v, (p^[5]) v = r)

private theorem parents_valid (g : ThetaGraph) : ∀ r i, ValidParents g r (g.parents r i) := by
  cases g <;> decide +kernel

private def indexedTree (g : ThetaGraph) (r : Vertex) (i : Fin g.treeCount) :
    RootedTree g.edge r :=
  ⟨g.parents r i, (parents_valid g r i).1, (parents_valid g r i).2.1,
    (parents_valid g r i).2.2⟩

private def parentChoices (g : ThetaGraph) (r u : Vertex) : List Vertex :=
  (List.finRange 5).filter fun v => if u = r then decide (v = r) else decide (g.edge u v)

private def searchParents (g : ThetaGraph) (r : Vertex) : List (Vector Vertex 5) :=
  let choices := parentChoices g r
  let candidates := (choices 0).flatMap fun a => (choices 1).flatMap fun b =>
    (choices 2).flatMap fun c => (choices 3).flatMap fun d => (choices 4).map fun e =>
      #v[a, b, c, d, e]
  candidates.filter fun row => decide (∀ v, (row.get^[5]) v = r)

private theorem parentRows_complete (g : ThetaGraph) : ∀ r,
    searchParents g r = List.ofFn (g.parentRow r) := by
  cases g <;> decide +kernel

private theorem parents_injective (g : ThetaGraph) :
    ∀ r (i j : Fin g.treeCount), (∀ v, g.parents r i v = g.parents r j v) → i = j := by
  cases g <;> decide +kernel

private noncomputable def treeEquiv (g : ThetaGraph) (r : Vertex) :
    Fin g.treeCount ≃ RootedTree g.edge r :=
  Equiv.ofBijective (indexedTree g r) ⟨
    fun i j h => parents_injective g r i j (congrFun (congrArg RootedTree.parent h)),
    fun T => by
      let row := #v[T.parent 0, T.parent 1, T.parent 2, T.parent 3, T.parent 4]
      have he : row.get = T.parent := by
        funext v
        fin_cases v <;> rfl
      have hm (u : Vertex) : T.parent u ∈ parentChoices g r u := by
        simp only [parentChoices, List.mem_filter, List.mem_finRange, true_and]
        by_cases h : u = r
        · subst u
          simp [T.root_fixed]
        · simp [h, T.valid_edge u h]
      have hv : row ∈ searchParents g r := by
        simp only [searchParents, List.mem_filter, List.mem_flatMap, List.mem_map,
          decide_eq_true_eq, he]
        exact ⟨⟨_, hm 0, _, hm 1, _, hm 2, _, hm 3, _, hm 4, rfl⟩, T.reaches_root⟩
      rw [parentRows_complete, List.mem_ofFn] at hv
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, RootedTree.ext ((congrArg (fun p : Vector Vertex 5 => p.get) hi).trans he)⟩⟩

private def treeArc (g : ThetaGraph) (r : Vertex) (i : Fin g.treeCount) (j : Fin 4) : Arc :=
  (r.succAbove j, g.parents r i (r.succAbove j))

private abbrev arcRate (q : Rates) (e : Arc) : ℝ := q e.1 e.2

private theorem indexedTree_weight (g : ThetaGraph) (W : Rates) (r : Vertex) (i : Fin g.treeCount) :
    treeWeight W (indexedTree g r i) =
      arcRate W (treeArc g r i 0) * arcRate W (treeArc g r i 1) *
        arcRate W (treeArc g r i 2) * arcRate W (treeArc g r i 3) := by
  unfold treeWeight
  have h : (∏ v ∈ Finset.univ.erase r, W v ((indexedTree g r i).parent v)) =
      ∏ j : Fin 4, arcRate W (treeArc g r i j) := by
    symm
    apply Finset.prod_bij (fun j _ => r.succAbove j)
    · intro j _
      simp
    · intro a _ b _ hab
      exact Fin.succAbove_right_injective hab
    · intro v hv
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hv).1
      exact ⟨j, Finset.mem_univ _, rfl⟩
    · intros
      rfl
  rw [h, Fin.prod_univ_four]

-- Each edge is oriented from the first terminal to the second along its path.
private def ThetaGraph.pair : ThetaGraph → Fin 6 → Arc
  | .k23 => ![(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1)]
  | .theta123 => ![(0, 2), (0, 1), (1, 2), (0, 4), (4, 3), (3, 2)]

private def ThetaGraph.path : ThetaGraph → Fin 6 → Fin 3
  | .k23 => ![0, 0, 1, 1, 2, 2]
  | .theta123 => ![0, 1, 1, 2, 2, 2]

private def ThetaGraph.firstPair : ThetaGraph → Fin 3 → Fin 6
  | .k23 => ![0, 2, 4]
  | .theta123 => ![0, 1, 3]

private def ThetaGraph.singled : (g : ThetaGraph) → Fin g.chartCount → Fin 3
  | .k23, _ => 0
  | .theta123, k => k

private def otherPath (k : Fin 3) (l : Fin 2) : Fin 3 :=
  k + (if l = 0 then 1 else 2)

private theorem otherPath_ne : ∀ (k : Fin 3) (l : Fin 2), otherPath k l ≠ k := by
  decide +kernel

private theorem otherPath_complete : ∀ (k p : Fin 3), p ≠ k → ∃ l, p = otherPath k l := by
  decide +kernel

private def directedPair (g : ThetaGraph) (j : Fin 6) (rev : Bool) : Arc :=
  if rev then (g.pair j).swap else g.pair j

private theorem edge_iff_pair (g : ThetaGraph) : ∀ e : Arc,
    g.edge e.1 e.2 ↔ ∃ j rev, e = directedPair g j rev := by
  cases g <;> decide +kernel

-- A table inverse to directedPair for quick reduction in polynomial checks.
private def pairAt (g : ThetaGraph) (e : Arc) : Option (Fin 6 × Bool) :=
  let off : Option (Fin 6 × Bool) := none
  let fwd (j : Fin 6) : Option (Fin 6 × Bool) := some (j, false)
  let rev (j : Fin 6) : Option (Fin 6 × Bool) := some (j, true)
  (match g with
  | .k23 => #v[
    #v[off, off, fwd 0, fwd 2, fwd 4],
    #v[off, off, rev 1, rev 3, rev 5],
    #v[rev 0, fwd 1, off, off, off],
    #v[rev 2, fwd 3, off, off, off],
    #v[rev 4, fwd 5, off, off, off]]
  | .theta123 => #v[
    #v[off, fwd 1, fwd 0, off, fwd 3],
    #v[rev 1, off, fwd 2, off, off],
    #v[rev 0, rev 2, off, rev 5, off],
    #v[off, off, fwd 5, off, rev 4],
    #v[rev 3, off, off, fwd 4, off]]).get e.1 |>.get e.2

private theorem pairAt_directedPair (g : ThetaGraph) :
    ∀ j rev, pairAt g (directedPair g j rev) = some (j, rev) := by
  cases g <;> decide +kernel

private abbrev cycleVar (l : Fin 2) : Fin 8 := Fin.natAdd 6 l

private def chartArcs (g : ThetaGraph) (k : Fin g.chartCount) (e : Arc) : List (Fin 8) :=
  match pairAt g e with
  | none => []
  | some (j, rev) =>
    let p := g.path j
    let s := g.singled k
    j.castAdd 2 :: (if rev then
      if p = s then [] else if p = otherPath s 0 then [cycleVar 0] else [cycleVar 1]
    else if p = s then [cycleVar 0, cycleVar 1] else [])

private noncomputable def chartRate (g : ThetaGraph) (k : Fin g.chartCount) (x : ChartVars) :
    Rates := fun u v => ((chartArcs g k (u, v)).map x).sum

private theorem automorphism_injective (g : ThetaGraph) :
    ∀ i u v, g.automorphism i u = g.automorphism i v → u = v := by
  cases g <;> decide +kernel

private theorem automorphism_edge (g : ThetaGraph) :
    ∀ i u v, g.edge (g.automorphism i u) (g.automorphism i v) ↔ g.edge u v := by
  cases g <;> decide +kernel

private noncomputable def autoPerm (g : ThetaGraph) (i : Fin g.autCount) : Equiv.Perm Vertex :=
  Equiv.ofBijective (g.automorphism i)
    ⟨fun _ _ => automorphism_injective g i _ _, Finite.surjective_of_injective
      (fun _ _ => automorphism_injective g i _ _)⟩

private def mapArc (π : Vertex → Vertex) (e : Arc) : Arc := (π e.1, π e.2)

private theorem chamber_coverage (g : ThetaGraph) : ∀ (p : Fin 3) (rev : Bool),
    ∃ (i : Fin g.autCount) (k : Fin g.chartCount), ∀ l : Fin 2, ∃ j : Fin 6,
      g.path j ≠ p ∧
        mapArc (g.automorphism i) (g.pair (g.firstPair (otherPath (g.singled k) l))) =
          directedPair g j rev := by
  cases g <;> decide +kernel

private abbrev arcSkew (q : Rates) (e : Arc) : ℝ :=
  arcRate q e - arcRate q e.swap

private abbrev pathNet (g : ThetaGraph) (q : Rates) (p : Fin 3) : ℝ :=
  arcSkew q (g.pair (g.firstPair p))

private theorem path_nets (g : ThetaGraph) (q : Rates)
    (hzero : ∀ u v, ¬ g.edge u v → q u v = 0)
    (hbal : ∀ u, ∑ v, q u v = ∑ v, q v u) :
    (∀ j, arcSkew q (g.pair j) = pathNet g q (g.path j)) ∧
      (∑ p, pathNet g q p) = 0 := by
  cases g with
  | k23 =>
    have h0 := hbal 0
    have h2 := hbal 2
    have h3 := hbal 3
    have h4 := hbal 4
    simp only [Fin.sum_univ_five, hzero 0 1 (by decide), hzero 1 0 (by decide),
      hzero 2 3 (by decide), hzero 3 2 (by decide), hzero 2 4 (by decide),
      hzero 4 2 (by decide), hzero 3 4 (by decide), hzero 4 3 (by decide),
      add_zero] at h0 h2 h3 h4
    constructor
    · intro j
      fin_cases j <;> try rfl
      · change q 2 1 - q 1 2 = q 0 2 - q 2 0
        linarith
      · change q 3 1 - q 1 3 = q 0 3 - q 3 0
        linarith
      · change q 4 1 - q 1 4 = q 0 4 - q 4 0
        linarith
    · rw [Fin.sum_univ_three]
      change q 0 2 - q 2 0 + (q 0 3 - q 3 0) + (q 0 4 - q 4 0) = 0
      linarith
  | theta123 =>
    have h0 := hbal 0
    have h1 := hbal 1
    have h3 := hbal 3
    have h4 := hbal 4
    simp only [Fin.sum_univ_five, hzero 0 3 (by decide), hzero 3 0 (by decide),
      hzero 1 3 (by decide), hzero 3 1 (by decide), hzero 1 4 (by decide),
      hzero 4 1 (by decide), hzero 2 4 (by decide), hzero 4 2 (by decide),
      add_zero, zero_add] at h0 h1 h3 h4
    constructor
    · intro j
      fin_cases j <;> try rfl
      · change q 1 2 - q 2 1 = q 0 1 - q 1 0
        linarith
      · change q 4 3 - q 3 4 = q 0 4 - q 4 0
        linarith
      · change q 3 2 - q 2 3 = q 0 4 - q 4 0
        linarith
    · rw [Fin.sum_univ_three]
      change q 0 2 - q 2 0 + (q 0 1 - q 1 0) + (q 0 4 - q 4 0) = 0
      linarith

private theorem two_same_sign (p : Fin 3 → ℝ) :
    ∃ (k : Fin 3) (rev : Bool), ∀ j, j ≠ k → if rev then 0 ≤ p j else p j ≤ 0 := by
  by_cases h0 : p 0 ≤ 0 <;> by_cases h1 : p 1 ≤ 0 <;> by_cases h2 : p 2 ≤ 0
  all_goals
    first
    | (refine ⟨2, false, ?_⟩; intro j hj; fin_cases j <;>
        first | exact h0 | exact h1 | exact (hj rfl).elim)
    | (refine ⟨1, false, ?_⟩; intro j hj; fin_cases j <;>
        first | exact h0 | exact h2 | exact (hj rfl).elim)
    | (refine ⟨0, false, ?_⟩; intro j hj; fin_cases j <;>
        first | exact h1 | exact h2 | exact (hj rfl).elim)
    | (refine ⟨2, true, ?_⟩; intro j hj; fin_cases j <;>
        first | exact (le_of_not_ge h0) | exact (le_of_not_ge h1) | exact (hj rfl).elim)
    | (refine ⟨1, true, ?_⟩; intro j hj; fin_cases j <;>
        first | exact (le_of_not_ge h0) | exact (le_of_not_ge h2) | exact (hj rfl).elim)
    | (refine ⟨0, true, ?_⟩; intro j hj; fin_cases j <;>
        first | exact (le_of_not_ge h1) | exact (le_of_not_ge h2) | exact (hj rfl).elim)

private theorem sum_paths (f : Fin 3 → ℝ) (k : Fin 3) :
    ∑ p, f p = f k + (f (otherPath k 0) + f (otherPath k 1)) := by
  rw [Fin.sum_univ_three]
  fin_cases k
  · change f 0 + f 1 + f 2 = f 0 + (f 1 + f 2)
    ring
  · change f 0 + f 1 + f 2 = f 1 + (f 2 + f 0)
    ring
  · change f 0 + f 1 + f 2 = f 2 + (f 0 + f 1)
    ring

private theorem split_pair (p q x y : ℝ) (h : p - q = x - y) (hz : x = 0 ∨ y = 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p = min p q + x ∧ q = min p q + y := by
  rcases hz with rfl | rfl
  · rw [min_eq_left (show p ≤ q by linarith)]
    constructor <;> linarith
  · rw [min_eq_right (show q ≤ p by linarith)]
    constructor <;> linarith

private theorem otherPath_distinct : ∀ k, otherPath k 1 ≠ otherPath k 0 := by
  decide +kernel

private theorem chart_representation (g : ThetaGraph) (q : Rates)
    (hzero : ∀ u v, ¬ g.edge u v → q u v = 0)
    (hn : ∀ u v, g.edge u v → 0 ≤ q u v)
    (hb : ∀ u, ∑ v, q u v = ∑ v, q v u) :
    ∃ (i : Fin g.autCount) (k : Fin g.chartCount) (x : ChartVars), (∀ j, 0 ≤ x j) ∧
      ∀ u v, g.edge u v →
        q (autoPerm g i u) (autoPerm g i v) = chartRate g k x u v := by
  obtain ⟨p, rev, hsign⟩ := two_same_sign (pathNet g q)
  obtain ⟨i, k, hcover⟩ := chamber_coverage g p rev
  let π := autoPerm g i
  let Q (u v : Vertex) := q (π u) (π v)
  have hq (u v : Vertex) : g.edge (π u) (π v) ↔ g.edge u v :=
    automorphism_edge g i u v
  have hbal (u : Vertex) : ∑ v, Q u v = ∑ v, Q v u :=
    (Equiv.sum_comp π (fun v => q (π u) v)).trans
      ((hb (π u)).trans (Equiv.sum_comp π (fun v => q v (π u))).symm)
  obtain ⟨hskew, hsum⟩ := path_nets g Q (fun u v h => hzero _ _ (mt (hq u v).mp h)) hbal
  have hqPath := (path_nets g q hzero hb).1
  let s (j : Fin 6) := min (arcRate Q (g.pair j)) (arcRate Q (g.pair j).swap)
  let a (l : Fin 2) := -pathNet g Q (otherPath (g.singled k) l)
  have ha (l : Fin 2) : 0 ≤ a l := by
    obtain ⟨j, hj, he⟩ := hcover l
    have h := hsign (g.path j) hj
    change 0 ≤ -arcSkew q (mapArc (g.automorphism i) (g.pair (g.firstPair (otherPath (g.singled k) l))))
    rw [he]
    cases rev
    · change pathNet g q (g.path j) ≤ 0 at h
      change 0 ≤ -arcSkew q (g.pair j)
      rw [hqPath j]
      linarith
    · change 0 ≤ pathNet g q (g.path j) at h
      have h' := hqPath j
      change 0 ≤ -(arcRate q (g.pair j).swap - arcRate q (g.pair j))
      linarith
  have hs (j : Fin 6) : 0 ≤ s j := by
    apply le_min <;> apply hn <;> apply (hq _ _).mpr
    · exact (edge_iff_pair g _).mpr ⟨j, false, rfl⟩
    · exact (edge_iff_pair g _).mpr ⟨j, true, rfl⟩
  have hsingle : pathNet g Q (g.singled k) = a 0 + a 1 := by
    rw [sum_paths _ (g.singled k)] at hsum
    dsimp only [a]
    linarith
  let x : ChartVars := fun j => Fin.addCases (m := 6) (n := 2) (motive := fun _ => ℝ) s a j
  refine ⟨i, k, x, ?_, ?_⟩
  · intro j
    refine Fin.addCases (m := 6) (n := 2) (motive := fun j => 0 ≤ x j)
      (fun j => ?_) (fun j => ?_) j
    · simpa [x] using hs j
    · simpa [x] using ha j
  · intro u v he
    obtain ⟨j, b, h⟩ := (edge_iff_pair g (u, v)).mp he
    change arcRate Q (u, v) = arcRate (chartRate g k x) (u, v)
    rw [h]
    have hforward : chartArcs g k (directedPair g j false) =
        j.castAdd 2 :: (if g.path j = g.singled k then [cycleVar 0, cycleVar 1] else []) := by
      simp only [chartArcs, pairAt_directedPair, Bool.false_eq_true, ite_false]
    have hreverse : chartArcs g k (directedPair g j true) =
        j.castAdd 2 :: (if g.path j = g.singled k then [] else
          if g.path j = otherPath (g.singled k) 0 then [cycleVar 0] else [cycleVar 1]) := by
      simp only [chartArcs, pairAt_directedPair, ite_true]
    by_cases hj : g.path j = g.singled k
    · have hsplit := split_pair (arcRate Q (g.pair j)) (arcRate Q (g.pair j).swap) (a 0 + a 1) 0
        (by
          change arcSkew Q (g.pair j) = (a 0 + a 1) - 0
          rw [sub_zero, hskew j, hj]
          exact hsingle)
        (Or.inr rfl) (add_nonneg (ha 0) (ha 1)) le_rfl
      cases b
      · change arcRate Q (g.pair j) = ((chartArcs g k (directedPair g j false)).map x).sum
        rw [hforward, ite_eq_left hj]
        simpa only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, x, Fin.addCases_left, cycleVar, Fin.addCases_right, add_zero, s]
          using hsplit.1
      · change arcRate Q (g.pair j).swap = ((chartArcs g k (directedPair g j true)).map x).sum
        rw [hreverse, ite_eq_left hj]
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, x,
          Fin.addCases_left, add_zero, s] using hsplit.2
    · obtain ⟨l, hl⟩ := otherPath_complete _ _ hj
      have hsplit := split_pair (arcRate Q (g.pair j)) (arcRate Q (g.pair j).swap) 0 (a l)
        (by
          change arcSkew Q (g.pair j) = 0 - a l
          rw [zero_sub, hskew j, hl]
          simp [a])
        (Or.inl rfl) le_rfl (ha l)
      cases b
      · change arcRate Q (g.pair j) = ((chartArcs g k (directedPair g j false)).map x).sum
        rw [hforward, ite_eq_right hj]
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, x,
          Fin.addCases_left, add_zero, s] using hsplit.1
      · change arcRate Q (g.pair j).swap = ((chartArcs g k (directedPair g j true)).map x).sum
        rw [hreverse, ite_eq_right hj]
        have hlcases : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide +kernel
        obtain rfl | rfl := hlcases l
        · rw [hl, ite_eq_left rfl]
          simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, x,
            Fin.addCases_left, cycleVar, Fin.addCases_right, add_zero, s] using hsplit.2
        · rw [hl, ite_eq_right (otherPath_distinct _)]
          simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, x,
            Fin.addCases_left, cycleVar,
            Fin.addCases_right, add_zero, s] using hsplit.2

private abbrev FamilyIndex (g : ThetaGraph) := Fin g.familyCount
private abbrev Monomial := List (Fin 8)
private abbrev Polynomial := List Monomial
private abbrev CertificateTerm (g : ThetaGraph) := FamilyIndex g × Monomial

private def certificateFamily (g : ThetaGraph) (i : FamilyIndex g) : TreeFamily g.edge :=
  fun r => indexedTree g r (g.familyRow i r)

private def logScore (g : ThetaGraph) (i : FamilyIndex g) (r : Vertex) (j : Fin g.treeCount) : ℕ :=
  g.logRate i (treeArc g r j 0) + g.logRate i (treeArc g r j 1) +
    g.logRate i (treeArc g r j 2) + g.logRate i (treeArc g r j 3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem logScore_strict (g : ThetaGraph) : ∀ r i j,
    j ≠ g.familyRow i r → logScore g i r j < logScore g i r (g.familyRow i r) := by
  cases g <;> intro r <;> fin_cases r <;> decide +kernel

private theorem certificateFamily_dominant (g : ThetaGraph) (i : FamilyIndex g) :
    IsDominant g.edge (certificateFamily g i) := by
  let W (u v : Vertex) : ℝ := 2 ^ g.logRate i (u, v)
  refine ⟨W, fun _ _ _ => pow_pos (by norm_num) _, ?_⟩
  intro r T hT
  obtain ⟨j, rfl⟩ := (treeEquiv g r).surjective T
  have hj : j ≠ g.familyRow i r := fun h => hT (congrArg (indexedTree g r) h)
  have hweight (j : Fin g.treeCount) :
      treeWeight W (indexedTree g r j) = (2 : ℝ) ^ logScore g i r j := by
    rw [indexedTree_weight]
    simp only [W, logScore, treeArc, pow_add]
  change treeWeight W (indexedTree g r j) < treeWeight W (indexedTree g r (g.familyRow i r))
  rw [hweight, hweight]
  exact pow_lt_pow_right₀ (by norm_num) (logScore_strict g r i j hj)

private def certificateTerms (g : ThetaGraph) (k : Fin g.chartCount) : List (CertificateTerm g) :=
  (g.terms k).flatMap fun (m, indices) => indices.map fun i => (i, m)

private def selectTerms {g : ThetaGraph} (terms : List (CertificateTerm g))
    (p : FamilyIndex g → Bool) : Polynomial :=
  terms.filterMap fun (i, m) => if p i then some m else none

private def treeSelected (g : ThetaGraph) (r : Vertex) (j : Fin g.treeCount) (e : Option Arc) :
    Bool :=
  match e with
  | none => true
  | some (u, v) => decide (u ≠ r ∧ g.parents r j u = v)

private def familySelected (g : ThetaGraph) (r : Vertex) (e : Option Arc) (i : FamilyIndex g) :
    Bool :=
  treeSelected g r (g.familyRow i r) e

private def expandQuartic (a b c d : List (Fin 8)) : Polynomial :=
  a.flatMap fun i => b.flatMap fun j => c.flatMap fun k => d.map fun l => [i, j, k, l]

private def treeExpansion (g : ThetaGraph) (k : Fin g.chartCount) (r : Vertex)
    (j : Fin g.treeCount) : Polynomial :=
  let vars (a : Fin 4) := chartArcs g k (treeArc g r j a)
  expandQuartic (vars 0) (vars 1) (vars 2) (vars 3)

private def chartExpansion (g : ThetaGraph) (k : Fin g.chartCount) (r : Vertex) (e : Option Arc) :
    Polynomial :=
  (List.finRange g.treeCount).flatMap fun j =>
    if treeSelected g r j e then treeExpansion g k r j else []

-- Permuting lists of normalized monomials preserves all multiplicities.
private def normalizePolynomial (terms : Polynomial) : Polynomial :=
  terms.map fun m => m.insertionSort (fun a b => a.val ≤ b.val)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem chart_coefficients (g : ThetaGraph) (k : Fin g.chartCount) (r : Vertex)
    (e : Option Arc) :
    (normalizePolynomial (selectTerms (certificateTerms g k) (familySelected g r e))).Perm
      (normalizePolynomial (chartExpansion g k r e)) := by
  revert e
  have h : (∀ u v : Vertex,
      (normalizePolynomial (selectTerms (certificateTerms g k) (familySelected g r (some (u, v))))).Perm
        (normalizePolynomial (chartExpansion g k r (some (u, v))))) ∧
      (normalizePolynomial (selectTerms (certificateTerms g k) (familySelected g r none))).Perm
        (normalizePolynomial (chartExpansion g k r none)) := by
    cases g <;> fin_cases k <;> fin_cases r <;> decide +kernel
  rintro (_ | ⟨u, v⟩)
  · exact h.2
  · exact h.1 u v

noncomputable section

private def evalMonomial (x : ChartVars) (m : Monomial) : ℝ := (m.map x).prod

private def evalPolynomial (x : ChartVars) (terms : Polynomial) : ℝ :=
  (terms.map (evalMonomial x)).sum

private theorem eval_normalizePolynomial (x : ChartVars) (terms : Polynomial) :
    evalPolynomial x (normalizePolynomial terms) = evalPolynomial x terms := by
  unfold evalPolynomial normalizePolynomial
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  exact ((List.perm_insertionSort _ m).map x).prod_eq

private theorem sum_flatMap {ι : Type} (l : List ι) (f : ι → List ℝ) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.sum_append, ih]

private theorem eval_selected {g : ThetaGraph} (x : ChartVars) (terms : List (CertificateTerm g))
    (p : FamilyIndex g → Bool) :
    evalPolynomial x (selectTerms terms p) =
      (terms.map fun (i, m) => if p i then evalMonomial x m else 0).sum := by
  induction terms with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨i, m⟩ := a
    cases hp : p i <;> simp [selectTerms, evalPolynomial, hp, ← ih]

private def thetaNumerator {g : ThetaGraph} (k : Fin g.chartCount) (x : ChartVars)
    (i : FamilyIndex g) : ℝ :=
  evalPolynomial x (selectTerms (certificateTerms g k) (fun j => decide (j = i)))

private theorem thetaNumerator_nonneg {g : ThetaGraph} (k : Fin g.chartCount) (x : ChartVars)
    (hx : ∀ j, 0 ≤ x j) (i : FamilyIndex g) : 0 ≤ thetaNumerator k x i := by
  have hm (m : Monomial) : 0 ≤ evalMonomial x m := by
    induction m with
    | nil => exact zero_le_one
    | cons a m ih => exact mul_nonneg (hx a) ih
  unfold thetaNumerator evalPolynomial
  generalize selectTerms (certificateTerms g k) (fun j => decide (j = i)) = terms
  induction terms with
  | nil => exact le_rfl
  | cons a ts ih => exact add_nonneg (hm a) ih

private theorem sum_families {g : ThetaGraph} (k : Fin g.chartCount) (x : ChartVars)
    (p : FamilyIndex g → Bool) :
    (∑ i, thetaNumerator k x i * (if p i then 1 else 0)) =
      evalPolynomial x (selectTerms (certificateTerms g k) p) := by
  simp only [thetaNumerator, eval_selected, decide_eq_true_eq]
  generalize certificateTerms g k = ts
  induction ts with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨i, m⟩ := a
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    have h (j : FamilyIndex g) :
        (if i = j then evalMonomial x m else 0) * (if p j then 1 else 0) =
          if j = i then (if p i then evalMonomial x m else 0) else 0 := by
      by_cases hj : j = i
      · subst j
        cases p i <;> simp
      · simp [hj, Ne.symm hj]
    simp [h]

private theorem eval_expandQuartic (x : ChartVars) (a b c d : List (Fin 8)) :
    evalPolynomial x (expandQuartic a b c d) =
      (a.map x).sum * (b.map x).sum * (c.map x).sum * (d.map x).sum := by
  simp only [evalPolynomial, expandQuartic, List.map_flatMap, sum_flatMap, List.map_map,
    Function.comp_def, evalMonomial, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.sum_map_mul_left, List.sum_map_mul_right, mul_assoc]

private theorem eval_treeExpansion (g : ThetaGraph) (k : Fin g.chartCount) (x : ChartVars)
    (r : Vertex) (j : Fin g.treeCount) :
    evalPolynomial x (treeExpansion g k r j) = treeWeight (chartRate g k x) (indexedTree g r j) := by
  rw [treeExpansion, eval_expandQuartic, indexedTree_weight]
  rfl

private theorem eval_chartExpansion (g : ThetaGraph) (k : Fin g.chartCount) (x : ChartVars)
    (r : Vertex) (e : Option Arc) :
    evalPolynomial x (chartExpansion g k r e) =
      ∑ j : Fin g.treeCount,
        if treeSelected g r j e then treeWeight (chartRate g k x) (indexedTree g r j) else 0 := by
  unfold evalPolynomial chartExpansion
  rw [List.map_flatMap, sum_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  split
  · exact eval_treeExpansion g k x r j
  · rfl

private theorem chart_identity (g : ThetaGraph) (k : Fin g.chartCount) (x : ChartVars)
    (r : Vertex) (e : Option Arc) :
    (∑ i, thetaNumerator k x i * (if familySelected g r e i then 1 else 0)) =
      ∑ T : RootedTree g.edge r,
        if e.elim true T.usesEdge then treeWeight (chartRate g k x) T else 0 := by
  have h := ((chart_coefficients g k r e).map (evalMonomial x)).sum_eq
  change evalPolynomial x (normalizePolynomial _) = evalPolynomial x (normalizePolynomial _) at h
  rw [eval_normalizePolynomial, eval_normalizePolynomial] at h
  rw [sum_families, h, eval_chartExpansion, ← (treeEquiv g r).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  cases e <;> rfl

private theorem chart_mass (g : ThetaGraph) (k : Fin g.chartCount) (x : ChartVars)
    (r : Vertex) :
    (∑ i, thetaNumerator k x i) = treeSum g.edge (chartRate g k x) r := by
  simpa [familySelected, treeSelected, treeSum] using chart_identity g k x r none

private theorem chart_marginal (g : ThetaGraph) (k : Fin g.chartCount) (x : ChartVars)
    (r : Vertex) (e : Arc) :
    (∑ i, thetaNumerator k x i * M_mat (certificateFamily g i) r e) =
      ∑ T : RootedTree g.edge r, if T.usesEdge e then treeWeight (chartRate g k x) T else 0 :=
  chart_identity g k x r (some e)

private theorem treeSum_positive {G : Vertex → Vertex → Prop} [DecidableRel G]
    {W : Rates} (hW : ∀ u v, G u v → 0 < W u v) {r : Vertex}
    (hT : Nonempty (RootedTree G r)) : 0 < treeSum G W r := by
  obtain ⟨T⟩ := hT
  exact Finset.sum_pos
    (fun U _ => Finset.prod_pos fun u hu => hW u _ (U.valid_edge u (Finset.mem_erase.mp hu).1))
    ⟨T, Finset.mem_univ _⟩

private theorem graph_treeSum_pos (g : ThetaGraph) {W : Rates}
    (hW : ∀ u v, g.edge u v → 0 < W u v) (r : Vertex) : 0 < treeSum g.edge W r := by
  cases g
  · exact treeSum_positive hW ⟨indexedTree .k23 r (0 : Fin 12)⟩
  · exact treeSum_positive hW ⟨indexedTree .theta123 r (0 : Fin 11)⟩

private theorem dom_mixture {G : Vertex → Vertex → Prop} [DecidableRel G]
    {I : Type} [Fintype I] {W : Rates} (F : I → TreeFamily G) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hd : ∀ i, w i ≠ 0 → IsDominant G (F i))
    (hm : ∀ r e, P_mat G W r e = ∑ i, w i * M_mat (F i) r e) : ConjectureADom G W := by
  classical
  let θ (α : TreeFamily G) := ∑ i, if F i = α then w i else 0
  have hsum (f : TreeFamily G → ℝ) : (∑ α, θ α * f α) = ∑ i, w i * f (F i) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨θ, fun α => Finset.sum_nonneg fun i _ => by split <;> simp [hn], ?_, ?_, ?_⟩
  · intro α hα
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : F i = α
    · have : w i = 0 := Classical.byContradiction fun hw => hα (h ▸ hd i hw)
      simp [h, this]
    · simp [h]
  · simpa only [mul_one, ht] using hsum (fun _ => 1)
  · intro r e
    exact (hm r e).trans (hsum fun α => M_mat α r e).symm

private theorem certificate_correct (g : ThetaGraph) (k : Fin g.chartCount) (x : ChartVars)
    (hx : ∀ j, 0 ≤ x j) (hp : ∀ u v, g.edge u v → 0 < chartRate g k x u v) :
    ConjectureADom g.edge (chartRate g k x) := by
  let A := ∑ i, thetaNumerator k x i
  have hA : 0 < A := by
    rw [show A = treeSum g.edge (chartRate g k x) 0 from chart_mass g k x 0]
    exact graph_treeSum_pos g hp 0
  let w (i : FamilyIndex g) := thetaNumerator k x i / A
  have hmass : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hA.ne'
  refine dom_mixture (certificateFamily g) w
    (fun i => div_nonneg (thetaNumerator_nonneg k x hx i) hA.le) hmass
    (fun i _ => certificateFamily_dominant g i) ?_
  intro r e
  rw [P_mat, ← chart_marginal, ← chart_mass]
  simp only [w, div_mul_eq_mul_div, Finset.sum_div, A]

private theorem treeWeight_scale {G : Vertex → Vertex → Prop} {r : Vertex}
    (W : Rates) (τ : Vertex → ℝ) (T : RootedTree G r) :
    treeWeight (fun u v => τ u * W u v) T =
      (∏ u ∈ Finset.univ.erase r, τ u) * treeWeight W T := by
  simp [treeWeight, Finset.prod_mul_distrib]

private theorem treeSum_scale (G : Vertex → Vertex → Prop) [DecidableRel G]
    (W : Rates) (τ : Vertex → ℝ) (r : Vertex) :
    treeSum G (fun u v => τ u * W u v) r =
      (∏ u ∈ Finset.univ.erase r, τ u) * treeSum G W r := by
  simp only [treeSum, treeWeight_scale, Finset.mul_sum]

private theorem P_mat_scale (G : Vertex → Vertex → Prop) [DecidableRel G]
    (W : Rates) (τ : Vertex → ℝ) (hτ : ∀ u, 0 < τ u) (r : Vertex) (e : Arc) :
    P_mat G (fun u v => τ u * W u v) r e = P_mat G W r e := by
  rw [P_mat, treeSum_scale, P_mat]
  let c := ∏ u ∈ Finset.univ.erase r, τ u
  have h (T : RootedTree G r) :
      (if T.usesEdge e then treeWeight (fun u v => τ u * W u v) T else 0) =
        c * (if T.usesEdge e then treeWeight W T else 0) := by
    split <;> simp [*, c, treeWeight_scale]
  simp only [h, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt (Finset.prod_pos (fun u _ => hτ u)))

private theorem P_mat_congr {G : Vertex → Vertex → Prop} [DecidableRel G]
    {U W : Rates} (h : ∀ u v, G u v → U u v = W u v) (r : Vertex) (e : Arc) :
    P_mat G U r e = P_mat G W r e := by
  have hw (T : RootedTree G r) : treeWeight U T = treeWeight W T := by
    apply Finset.prod_congr rfl
    intro u hu
    exact h u _ (T.valid_edge u (Finset.mem_erase.mp hu).1)
  simp only [P_mat, treeSum, hw]

private theorem iterate_conjugate (π : Equiv.Perm Vertex) (p : Parents) (u : Vertex) :
    ((fun v => π (p (π.symm v)))^[5]) u = π ((p^[5]) (π.symm u)) := by
  have h : Function.Semiconj π p (fun v => π (p (π.symm v))) := by
    intro v
    simp
  simpa only [Equiv.apply_symm_apply] using (h.iterate_right 5 (π.symm u)).symm

private def relabelTree {G : Vertex → Vertex → Prop} (π : Equiv.Perm Vertex)
    (hπ : ∀ u v, G (π u) (π v) ↔ G u v) (r : Vertex) :
    RootedTree G (π.symm r) ≃ RootedTree G r where
  toFun T := ⟨fun u => π (T.parent (π.symm u)),
    by simp [T.root_fixed],
    fun u hu => by
      have h := T.valid_edge (π.symm u) (π.symm.injective.ne hu)
      simpa only [Equiv.apply_symm_apply] using (hπ _ _).mpr h,
    fun u => by simp [iterate_conjugate, T.reaches_root]⟩
  invFun T := ⟨fun u => π.symm (T.parent (π u)),
    by simp [T.root_fixed],
    fun u hu => by
      have h := T.valid_edge (π u) (by simpa using π.injective.ne hu)
      apply (hπ _ _).mp
      simpa only [Equiv.apply_symm_apply] using h,
    fun u => (iterate_conjugate π.symm T.parent u).trans
      (congrArg π.symm (T.reaches_root (π u)))⟩
  left_inv T := RootedTree.ext (by funext u; simp)
  right_inv T := RootedTree.ext (by funext u; simp)

private theorem relabelTree_usesEdge {G : Vertex → Vertex → Prop} (π : Equiv.Perm Vertex)
    (hπ : ∀ u v, G (π u) (π v) ↔ G u v) {r : Vertex}
    (T : RootedTree G (π.symm r)) (u v : Vertex) :
    ((relabelTree π hπ r) T).usesEdge (u, v) = T.usesEdge (π.symm u, π.symm v) := by
  simp only [RootedTree.usesEdge, relabelTree, Equiv.coe_fn_mk, π.symm.injective.ne_iff]
  congr 1
  rw [← π.eq_symm_apply]

private theorem relabelTree_weight {G : Vertex → Vertex → Prop} (π : Equiv.Perm Vertex)
    (hπ : ∀ u v, G (π u) (π v) ↔ G u v) {r : Vertex}
    (T : RootedTree G (π.symm r)) (W : Rates) :
    treeWeight W ((relabelTree π hπ r) T) = treeWeight (fun u v => W (π u) (π v)) T := by
  unfold treeWeight
  refine Finset.prod_equiv π.symm (fun u => ?_) (fun u _ => ?_)
  · simp [π.symm.injective.ne_iff]
  · simp [relabelTree]

private def relabelFamily {G : Vertex → Vertex → Prop} (π : Equiv.Perm Vertex)
    (hπ : ∀ u v, G (π u) (π v) ↔ G u v) (α : TreeFamily G) :
    TreeFamily G := fun r => relabelTree π hπ r (α (π.symm r))

private theorem relabelFamily_dominant {G : Vertex → Vertex → Prop} (π : Equiv.Perm Vertex)
    (hπ : ∀ u v, G (π u) (π v) ↔ G u v) {α : TreeFamily G}
    (h : IsDominant G α) : IsDominant G (relabelFamily π hπ α) := by
  obtain ⟨W, hp, hm⟩ := h
  refine ⟨fun u v => W (π.symm u) (π.symm v), fun u v huv => hp _ _ ((hπ _ _).mp ?_), ?_⟩
  · simpa only [Equiv.apply_symm_apply] using huv
  · intro r T hT
    obtain ⟨U, rfl⟩ := (relabelTree π hπ r).surjective T
    have hne : U ≠ α (π.symm r) := fun h => hT (congrArg (relabelTree π hπ r) h)
    simpa only [relabelFamily, relabelTree_weight, Equiv.symm_apply_apply] using hm (π.symm r) U hne

private theorem P_mat_relabel {G : Vertex → Vertex → Prop} [DecidableRel G] (π : Equiv.Perm Vertex)
    (hπ : ∀ u v, G (π u) (π v) ↔ G u v) (W : Rates) (r u v : Vertex) :
    P_mat G W r (u, v) =
      P_mat G (fun a b => W (π a) (π b)) (π.symm r) (π.symm u, π.symm v) := by
  unfold P_mat treeSum
  rw [← (relabelTree π hπ r).sum_comp, ← (relabelTree π hπ r).sum_comp]
  simp only [relabelTree_usesEdge, relabelTree_weight]

private theorem conjectureADom_theta (g : ThetaGraph) (W : Rates)
    (hW : ∀ u v, g.edge u v → 0 < W u v) : ConjectureADom g.edge W := by
  let q := balFlux g.edge W
  have hpos (u v : Vertex) (h : g.edge u v) : 0 < q u v := by
    simpa only [q, balFlux, ite_eq_left h] using mul_pos (graph_treeSum_pos g hW u) (hW u v h)
  obtain ⟨i, k, x, hx, hchart⟩ := chart_representation g q
    (fun u v h => ite_eq_right h) (fun u v h => (hpos u v h).le)
    (fun u => (balFlux_stationary g.edge W u).symm)
  let π := autoPerm g i
  have hπ (u v : Vertex) : g.edge (π u) (π v) ↔ g.edge u v := automorphism_edge g i u v
  have hp (u v : Vertex) (h : g.edge u v) : 0 < chartRate g k x u v := by
    rw [← hchart u v h]
    exact hpos _ _ ((hπ u v).mpr h)
  obtain ⟨θ, hn, hs, ht, hm⟩ := certificate_correct g k x hx hp
  refine dom_mixture (relabelFamily π hπ) θ hn ht ?_ ?_
  · intro α hα
    exact relabelFamily_dominant π hπ (Classical.byContradiction fun hd => hα (hs α hd))
  · rintro r ⟨u, v⟩
    rw [← P_mat_scale g.edge W (treeSum g.edge W) (graph_treeSum_pos g hW),
      P_mat_congr (W := q) (fun a b h => (ite_eq_left h).symm),
      P_mat_relabel π hπ q r u v, P_mat_congr hchart, hm]
    simp only [M_mat, relabelFamily, relabelTree_usesEdge]

/-- Positive rates on `K23` give a mixture of strictly dominant families. -/
theorem conjectureADom_K23 (W : Fin 5 → Fin 5 → ℝ)
    (hW : ∀ u v, K23 u v → 0 < W u v) : ConjectureADom K23 W :=
  conjectureADom_theta .k23 W hW

/-- Positive rates on `Theta123` give a mixture of strictly dominant families. -/
theorem conjectureADom_Theta123 (W : Fin 5 → Fin 5 → ℝ)
    (hW : ∀ u v, Theta123 u v → 0 < W u v) : ConjectureADom Theta123 W :=
  conjectureADom_theta .theta123 W hW

private theorem conjectures_of_A {G : Vertex → Vertex → Prop} [DecidableRel G]
    {W : Rates} (hA : ConjectureA G W) (hτ : ∀ r, 0 < treeSum G W r) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
  have hB := (conjectureA_iff_conjectureB hτ).mp hA
  exact ⟨hA, hB, fun d => by obtain ⟨θ, hθ, h⟩ := hB; exact ⟨θ, hθ, h d⟩⟩

/-- Conjectures A, B, and C hold on the bidirected complete bipartite graph. -/
theorem conjectures_K23 (W : Fin 5 → Fin 5 → ℝ) (hW : ∀ u v, K23 u v → 0 < W u v) :
    ConjectureA K23 W ∧ ConjectureB K23 W ∧ ∀ d, ConjectureC K23 W d :=
  conjectures_of_A (conjectureADom_K23 W hW).toConjectureA (graph_treeSum_pos .k23 hW)

/-- Conjectures A, B, and C hold on the bidirected five-cycle with the chord. -/
theorem conjectures_Theta123 (W : Fin 5 → Fin 5 → ℝ)
    (hW : ∀ u v, Theta123 u v → 0 < W u v) :
    ConjectureA Theta123 W ∧ ConjectureB Theta123 W ∧ ∀ d, ConjectureC Theta123 W d :=
  conjectures_of_A (conjectureADom_Theta123 W hW).toConjectureA (graph_treeSum_pos .theta123 hW)

private theorem conjectures_spanning_subgraph {G H : Vertex → Vertex → Prop}
    [DecidableRel G] [DecidableRel H]
    (hSub : ∀ u v, H u v → G u v) (hc : ∀ u v, Relation.ReflTransGen H u v)
    (hG : ∀ W : Rates, (∀ u v, G u v → 0 < W u v) → ConjectureA G W)
    (W : Rates) (hW : ∀ u v, H u v → 0 < W u v) :
    ConjectureA H W ∧ ConjectureB H W ∧ ∀ d, ConjectureC H W d := by
  have hTree := trees_of_strongly_connected hc
  exact conjectures_of_A (conjectureA_of_spanning_supergraph hSub hTree hG W hW)
    (fun r => treeSum_positive hW (hTree r))

theorem conjectures_K23_spanning_subgraph (G : Fin 5 → Fin 5 → Prop) [DecidableRel G]
    (hSub : ∀ u v, G u v → K23 u v) (hc : ∀ u v, Relation.ReflTransGen G u v)
    (W : Fin 5 → Fin 5 → ℝ) (hW : ∀ u v, G u v → 0 < W u v) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d :=
  conjectures_spanning_subgraph hSub hc (fun V hV => (conjectures_K23 V hV).1) W hW

theorem conjectures_Theta123_spanning_subgraph (G : Fin 5 → Fin 5 → Prop) [DecidableRel G]
    (hSub : ∀ u v, G u v → Theta123 u v) (hc : ∀ u v, Relation.ReflTransGen G u v)
    (W : Fin 5 → Fin 5 → ℝ) (hW : ∀ u v, G u v → 0 < W u v) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d :=
  conjectures_spanning_subgraph hSub hc (fun V hV => (conjectures_Theta123 V hV).1) W hW

theorem multiConjectures_K23_all_multigraphs {C : Type*} [Fintype C] [DecidableEq C]
    (M : MultiDigraph 5 C) (hSub : ∀ u v, M.underlying u v → K23 u v)
    (hc : ∀ u v, Relation.ReflTransGen M.underlying u v) (W : C → ℝ) (hW : ∀ c, 0 < W c) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW (conjectures_K23_spanning_subgraph M.underlying hSub hc
    (M.aggRate W) (fun _ _ => M.aggRate_pos hW)).1

theorem multiConjectures_Theta123_all_multigraphs {C : Type*} [Fintype C] [DecidableEq C]
    (M : MultiDigraph 5 C) (hSub : ∀ u v, M.underlying u v → Theta123 u v)
    (hc : ∀ u v, Relation.ReflTransGen M.underlying u v) (W : C → ℝ) (hW : ∀ c, 0 < W c) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW (conjectures_Theta123_spanning_subgraph M.underlying hSub hc
    (M.aggRate W) (fun _ _ => M.aggRate_pos hW)).1

end

end FancherHorowitz
