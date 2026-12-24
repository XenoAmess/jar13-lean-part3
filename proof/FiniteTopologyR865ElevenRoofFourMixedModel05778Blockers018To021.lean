module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[27, 6358, 6368, 135373, 135392, 264416, 393440, 135328, 45, 264352, 54, 393376, 792, 1352, 814, 34184, 1381, 34213, 234757, 492805, 2309, 771, 25344, 6600, 71776, 4488, 106032, 105472, 27141, 200800, 160261, 27176, 135686, 160296, 2355, 72768, 24600, 150016, 1638, 34470, 103424, 24622, 5312, 164000, 196768, 29384, 94792, 3168, 196704, 163936, 198995, 34443, 199744, 4747, 24579, 196694, 163926, 3158, 26184, 59016, 2566, 41032, 166912, 6864, 199248, 1616, 166480, 151760, 82000, 49232, 150608, 139269, 147462, 147504, 50688, 168960, 49296, 2344, 149088, 71766, 152064, 139315, 72008, 135728, 2334, 140899, 69960, 49992, 49254, 141827, 49227, 142419, 41043, 31120, 141568, 149763, 166227, 1363, 1611, 34448, 135464, 72272, 492840, 281088, 88576, 55936, 41808, 493104, 280582, 88070, 280835, 88323, 55683, 55430, 493099, 278736, 493062, 135723, 6611, 72019, 112896, 47488, 41872, 3149, 6349, 41096, 2589, 113176, 51853, 49291, 112645, 47237, 71757, 120861, 42240, 43360, 44037, 41061, 52272, 394950, 280624, 393366, 297056, 139304, 166216, 149784, 147485, 163917, 821, 4838, 41830, 198984, 142408, 150603, 4581, 69989, 73864, 50021, 139294, 141848, 143896, 2608, 393357, 143616, 135454, 401555, 135429, 409744, 151832, 2603, 148821, 148229, 475976, 82760, 149069, 166280, 26213, 166539, 25936, 25958, 24629, 140038, 168523, 26928, 164686, 143560, 166475, 197461, 402384, 74576, 164693, 6304, 26886]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 19) fixedMasks 131168 0 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 12 (.pivot 7 (.leaf 2) (.pivot 16 (.leaf 24) (.pivot 3 (.pivot 8 (.leaf 77) (.pivot 9 (.pivot 14 (.leaf 37) (.pivot 4 (.leaf 83) (.pivot 15 (.leaf 49) (.leaf 76)))) (.pivot 15 (.leaf 49) (.pivot 13 (.leaf 143) (.pivot 14 (.pivot 4 (.leaf 73) (.leaf 122)) (.leaf 22)))))) (.pivot 15 (.leaf 49) (.pivot 9 (.pivot 14 (.leaf 37) (.pivot 4 (.leaf 83) (.leaf 76))) (.pivot 13 (.pivot 8 (.leaf 94) (.pivot 4 (.pivot 10 (.leaf 47) (.leaf 15)) (.leaf 12))) (.leaf 125))))))) (.pivot 15 (.leaf 49) (.pivot 4 (.pivot 14 (.leaf 73) (.pivot 10 (.leaf 47) (.pivot 9 (.leaf 161) (.leaf 74)))) (.pivot 3 (.pivot 10 (.leaf 47) (.pivot 7 (.pivot 18 (.leaf 5) (.pivot 16 (.leaf 44) (.leaf 40))) (.pivot 9 (.pivot 14 (.leaf 37) (.leaf 76)) (.leaf 99)))) (.pivot 7 (.pivot 18 (.leaf 5) (.pivot 10 (.leaf 47) (.pivot 16 (.leaf 44) (.leaf 40)))) (.pivot 10 (.leaf 47) (.pivot 8 (.pivot 14 (.pivot 9 (.leaf 37) (.leaf 99)) (.leaf 76)) (.leaf 15)))))))) (.pivot 12 (.pivot 7 (.leaf 4) (.pivot 9 (.pivot 14 (.leaf 80) (.pivot 3 (.pivot 8 (.leaf 100) (.pivot 1 (.pivot 0 (.leaf 117) (.pivot 2 (.leaf 32) (.leaf 20))) (.pivot 13 (.leaf 143) (.pivot 15 (.leaf 49) (.pivot 0 (.pivot 2 (.leaf 8) (.leaf 192)) (.leaf 54)))))) (.pivot 4 (.leaf 83) (.pivot 15 (.leaf 49) (.leaf 76))))) (.pivot 15 (.leaf 49) (.pivot 3 (.pivot 8 (.leaf 100) (.pivot 14 (.pivot 4 (.leaf 73) (.pivot 13 (.leaf 143) (.leaf 122))) (.pivot 13 (.leaf 143) (.leaf 22)))) (.pivot 14 (.pivot 4 (.leaf 73) (.pivot 8 (.pivot 13 (.leaf 163) (.leaf 125)) (.leaf 12))) (.pivot 13 (.pivot 0 (.pivot 2 (.leaf 71) (.pivot 4 (.pivot 1 (.leaf 81) (.leaf 60)) (.leaf 76))) (.pivot 1 (.pivot 4 (.pivot 2 (.leaf 10) (.leaf 128)) (.leaf 76)) (.leaf 129))) (.leaf 125))))))) (.pivot 15 (.leaf 49) (.pivot 14 (.pivot 4 (.leaf 73) (.pivot 13 (.pivot 3 (.leaf 143) (.pivot 9 (.pivot 10 (.leaf 78) (.pivot 16 (.leaf 48) (.leaf 27))) (.pivot 7 (.pivot 16 (.leaf 44) (.pivot 2 (.pivot 0 (.leaf 71) (.pivot 1 (.leaf 72) (.leaf 0))) (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 60)) (.leaf 126)))) (.pivot 8 (.pivot 0 (.pivot 2 (.leaf 71) (.pivot 1 (.leaf 54) (.leaf 60))) (.pivot 1 (.pivot 2 (.leaf 72) (.leaf 126)) (.leaf 0))) (.leaf 12))))) (.pivot 7 (.pivot 16 (.leaf 44) (.pivot 10 (.pivot 2 (.pivot 9 (.leaf 78) (.pivot 3 (.pivot 8 (.leaf 13) (.leaf 120)) (.leaf 127))) (.pivot 9 (.leaf 78) (.pivot 3 (.pivot 8 (.leaf 13) (.leaf 120)) (.leaf 127)))) (.leaf 27))) (.pivot 8 (.pivot 3 (.pivot 10 (.leaf 13) (.pivot 16 (.leaf 48) (.leaf 27))) (.leaf 125)) (.leaf 121))))) (.pivot 7 (.pivot 16 (.leaf 44) (.pivot 9 (.pivot 10 (.pivot 1 (.pivot 2 (.leaf 38) (.pivot 0 (.pivot 4 (.leaf 65) (.pivot 3 (.leaf 98) (.pivot 13 (.leaf 85) (.leaf 36)))) (.pivot 8 (.pivot 3 (.leaf 13) (.pivot 4 (.leaf 65) (.leaf 133))) (.leaf 20)))) (.pivot 2 (.pivot 0 (.pivot 3 (.leaf 8) (.pivot 4 (.leaf 65) (.pivot 13 (.leaf 71) (.leaf 36)))) (.pivot 8 (.pivot 3 (.leaf 13) (.pivot 4 (.leaf 65) (.leaf 0))) (.leaf 111))) (.leaf 109))) (.leaf 27)) (.leaf 104))) (.pivot 9 (.pivot 8 (.pivot 2 (.pivot 4 (.pivot 1 (.leaf 10) (.pivot 0 (.leaf 148) (.pivot 3 (.leaf 12) (.leaf 129)))) (.leaf 76)) (.pivot 1 (.pivot 0 (.leaf 21) (.pivot 13 (.pivot 4 (.pivot 16 (.leaf 48) (.pivot 10 (.leaf 65) (.leaf 27))) (.leaf 76)) (.leaf 131))) (.leaf 113))) (.pivot 13 (.pivot 1 (.pivot 3 (.leaf 143) (.leaf 25)) (.pivot 0 (.pivot 2 (.leaf 71) (.leaf 113)) (.leaf 112))) (.leaf 121))) (.leaf 105))))))) 131168 0 (by decide +kernel)
theorem forces_000304 : MaskForcesClause (m := 19) fixedMasks 131104 64 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 3 (.pivot 14 (.leaf 73) (.pivot 9 (.pivot 12 (.leaf 83) (.pivot 11 (.leaf 161) (.pivot 7 (.pivot 13 (.leaf 143) (.pivot 15 (.leaf 43) (.pivot 16 (.leaf 44) (.pivot 8 (.leaf 12) (.leaf 120))))) (.pivot 1 (.pivot 2 (.leaf 10) (.pivot 0 (.leaf 0) (.pivot 8 (.leaf 12) (.leaf 20)))) (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 8 (.leaf 12) (.pivot 13 (.leaf 143) (.leaf 54)))) (.pivot 8 (.leaf 12) (.pivot 13 (.leaf 143) (.leaf 192)))))))) (.pivot 7 (.pivot 13 (.leaf 143) (.pivot 8 (.pivot 11 (.leaf 77) (.pivot 12 (.leaf 7) (.pivot 16 (.leaf 44) (.leaf 104)))) (.leaf 22))) (.pivot 11 (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 143) (.leaf 22))) (.pivot 12 (.pivot 13 (.leaf 143) (.pivot 8 (.leaf 100) (.leaf 22))) (.pivot 1 (.pivot 13 (.leaf 143) (.pivot 15 (.pivot 0 (.leaf 0) (.pivot 2 (.leaf 10) (.leaf 28))) (.leaf 105))) (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 8 (.pivot 10 (.pivot 13 (.leaf 143) (.leaf 54)) (.leaf 42)) (.leaf 21))) (.leaf 60)))))))) (.pivot 7 (.pivot 14 (.leaf 73) (.pivot 9 (.pivot 12 (.leaf 7) (.pivot 11 (.leaf 161) (.pivot 16 (.leaf 44) (.pivot 8 (.pivot 15 (.leaf 43) (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 0 (.leaf 148) (.leaf 90))) (.pivot 0 (.pivot 1 (.leaf 21) (.leaf 109)) (.leaf 132)))) (.leaf 82))))) (.pivot 8 (.pivot 11 (.pivot 13 (.leaf 94) (.pivot 15 (.leaf 43) (.leaf 61))) (.pivot 12 (.leaf 7) (.pivot 16 (.leaf 44) (.leaf 104)))) (.pivot 15 (.leaf 43) (.leaf 87))))) (.pivot 12 (.pivot 9 (.leaf 83) (.pivot 14 (.leaf 73) (.pivot 13 (.pivot 8 (.leaf 163) (.pivot 15 (.pivot 10 (.leaf 75) (.leaf 13)) (.leaf 87))) (.pivot 15 (.pivot 10 (.leaf 75) (.leaf 58)) (.leaf 61))))) (.pivot 11 (.pivot 14 (.leaf 73) (.pivot 13 (.pivot 8 (.leaf 94) (.leaf 25)) (.pivot 9 (.leaf 161) (.leaf 45)))) (.pivot 8 (.pivot 14 (.leaf 73) (.pivot 9 (.pivot 2 (.pivot 13 (.pivot 0 (.leaf 71) (.pivot 1 (.leaf 10) (.pivot 15 (.pivot 10 (.leaf 134) (.leaf 42)) (.leaf 90)))) (.pivot 15 (.pivot 0 (.leaf 148) (.pivot 1 (.leaf 10) (.leaf 54))) (.leaf 61))) (.pivot 0 (.pivot 1 (.leaf 21) (.pivot 15 (.pivot 10 (.pivot 16 (.pivot 18 (.leaf 107) (.leaf 108)) (.leaf 109)) (.leaf 42)) (.leaf 113))) (.leaf 124))) (.pivot 13 (.pivot 0 (.pivot 10 (.pivot 2 (.leaf 71) (.pivot 1 (.leaf 81) (.leaf 60))) (.leaf 42)) (.pivot 1 (.pivot 2 (.leaf 10) (.leaf 124)) (.leaf 53))) (.leaf 45)))) (.leaf 23)))))) (.pivot 7 (.pivot 3 (.pivot 12 (.leaf 7) (.pivot 15 (.leaf 43) (.pivot 16 (.leaf 44) (.pivot 11 (.pivot 14 (.pivot 9 (.leaf 37) (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 143) (.leaf 106)))) (.leaf 68)) (.pivot 10 (.pivot 14 (.pivot 13 (.leaf 143) (.pivot 2 (.pivot 8 (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 72) (.leaf 92))) (.leaf 120)) (.pivot 8 (.pivot 1 (.pivot 0 (.pivot 9 (.leaf 21) (.leaf 101)) (.leaf 130)) (.leaf 79)) (.leaf 120)))) (.leaf 68)) (.leaf 27)))))) (.pivot 12 (.leaf 7) (.pivot 16 (.leaf 44) (.pivot 11 (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 37) (.pivot 15 (.leaf 43) (.pivot 1 (.pivot 13 (.leaf 94) (.leaf 61)) (.pivot 0 (.pivot 13 (.leaf 94) (.leaf 61)) (.leaf 0))))) (.leaf 86)) (.leaf 68)) (.pivot 8 (.pivot 14 (.pivot 10 (.pivot 9 (.pivot 15 (.leaf 43) (.pivot 13 (.leaf 22) (.leaf 61))) (.leaf 101)) (.leaf 35)) (.leaf 68)) (.leaf 82)))))) (.pivot 3 (.pivot 14 (.pivot 9 (.pivot 11 (.leaf 37) (.pivot 12 (.leaf 80) (.pivot 2 (.pivot 13 (.leaf 143) (.pivot 10 (.pivot 1 (.leaf 72) (.pivot 0 (.leaf 8) (.pivot 15 (.leaf 74) (.leaf 92)))) (.leaf 42))) (.pivot 10 (.pivot 13 (.leaf 143) (.pivot 15 (.leaf 74) (.pivot 0 (.pivot 1 (.pivot 8 (.leaf 21) (.leaf 121)) (.leaf 1)) (.leaf 131)))) (.leaf 42))))) (.pivot 8 (.pivot 11 (.leaf 77) (.pivot 12 (.leaf 100) (.leaf 63))) (.pivot 13 (.leaf 143) (.pivot 15 (.pivot 10 (.pivot 11 (.leaf 62) (.pivot 12 (.leaf 75) (.leaf 63))) (.leaf 65)) (.leaf 106))))) (.pivot 15 (.pivot 11 (.pivot 8 (.leaf 77) (.pivot 10 (.leaf 62) (.pivot 13 (.leaf 143) (.leaf 178)))) (.pivot 12 (.pivot 8 (.leaf 100) (.pivot 13 (.leaf 143) (.pivot 9 (.pivot 1 (.pivot 10 (.leaf 75) (.leaf 178)) (.pivot 10 (.leaf 75) (.leaf 178))) (.leaf 22)))) (.pivot 9 (.pivot 1 (.pivot 8 (.pivot 10 (.pivot 13 (.leaf 134) (.pivot 16 (.pivot 18 (.leaf 102) (.leaf 115)) (.leaf 68))) (.leaf 42)) (.pivot 13 (.leaf 143) (.leaf 93))) (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 8 (.pivot 13 (.leaf 143) (.leaf 54)) (.leaf 118))) (.leaf 1))) (.leaf 63)))) (.leaf 69))) (.pivot 14 (.pivot 9 (.pivot 11 (.leaf 37) (.pivot 12 (.leaf 80) (.pivot 8 (.pivot 13 (.leaf 22) (.pivot 15 (.pivot 2 (.pivot 10 (.leaf 74) (.leaf 42)) (.pivot 10 (.leaf 74) (.leaf 42))) (.leaf 61))) (.leaf 23)))) (.pivot 8 (.pivot 11 (.pivot 13 (.leaf 94) (.pivot 15 (.pivot 10 (.leaf 62) (.leaf 65)) (.leaf 61))) (.pivot 12 (.pivot 10 (.pivot 13 (.leaf 163) (.pivot 15 (.leaf 75) (.leaf 61))) (.leaf 65)) (.leaf 63))) (.leaf 12))) (.pivot 15 (.pivot 8 (.pivot 13 (.pivot 11 (.leaf 94) (.pivot 12 (.leaf 163) (.pivot 9 (.pivot 2 (.pivot 10 (.leaf 134) (.leaf 42)) (.pivot 1 (.pivot 0 (.leaf 21) (.leaf 124)) (.leaf 1))) (.leaf 63)))) (.leaf 36)) (.pivot 12 (.pivot 10 (.leaf 75) (.leaf 13)) (.leaf 25))) (.leaf 69)))))) 131104 64 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 19) fixedMasks 131104 0 := by
  exact mask_tree_join 6 forces_000003 forces_000304
theorem forces_000747 : MaskForcesClause (m := 19) fixedMasks 149504 32 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.leaf 37) (.pivot 8 (.pivot 3 (.pivot 6 (.pivot 4 (.leaf 145) (.pivot 15 (.leaf 144) (.pivot 12 (.pivot 16 (.leaf 82) (.pivot 7 (.leaf 23) (.pivot 2 (.pivot 0 (.leaf 20) (.pivot 13 (.leaf 94) (.pivot 10 (.leaf 13) (.leaf 99)))) (.pivot 10 (.leaf 13) (.leaf 99))))) (.pivot 10 (.leaf 13) (.pivot 1 (.pivot 0 (.leaf 95) (.pivot 16 (.leaf 151) (.leaf 40))) (.pivot 2 (.pivot 16 (.leaf 151) (.leaf 40)) (.leaf 10))))))) (.pivot 4 (.leaf 145) (.pivot 13 (.leaf 94) (.pivot 1 (.pivot 0 (.leaf 95) (.pivot 10 (.pivot 15 (.leaf 62) (.pivot 2 (.leaf 72) (.leaf 137))) (.leaf 65))) (.pivot 10 (.pivot 15 (.leaf 62) (.pivot 2 (.pivot 0 (.leaf 20) (.leaf 92)) (.leaf 10))) (.leaf 65)))))) (.pivot 1 (.pivot 0 (.leaf 95) (.pivot 2 (.leaf 72) (.leaf 8))) (.pivot 13 (.leaf 94) (.pivot 6 (.pivot 4 (.pivot 7 (.pivot 10 (.leaf 70) (.pivot 15 (.leaf 69) (.pivot 18 (.leaf 115) (.pivot 12 (.leaf 67) (.pivot 16 (.leaf 68) (.leaf 40)))))) (.pivot 10 (.leaf 70) (.pivot 15 (.leaf 69) (.leaf 125)))) (.pivot 0 (.pivot 2 (.leaf 20) (.leaf 10)) (.leaf 0))) (.pivot 15 (.pivot 10 (.leaf 62) (.pivot 0 (.pivot 2 (.leaf 20) (.leaf 38)) (.leaf 98))) (.leaf 61)))))) (.pivot 4 (.pivot 6 (.pivot 10 (.leaf 70) (.pivot 15 (.leaf 69) (.pivot 7 (.pivot 2 (.pivot 1 (.leaf 72) (.pivot 0 (.pivot 3 (.leaf 146) (.pivot 13 (.leaf 71) (.leaf 134))) (.leaf 21))) (.pivot 13 (.pivot 3 (.leaf 36) (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 14)) (.leaf 8))) (.leaf 134))) (.pivot 3 (.pivot 2 (.pivot 1 (.leaf 72) (.pivot 0 (.leaf 146) (.leaf 21))) (.pivot 0 (.pivot 1 (.leaf 0) (.leaf 39)) (.leaf 17))) (.leaf 15))))) (.pivot 2 (.pivot 1 (.leaf 72) (.pivot 3 (.pivot 0 (.leaf 146) (.leaf 21)) (.pivot 10 (.pivot 15 (.leaf 62) (.pivot 13 (.pivot 0 (.leaf 71) (.leaf 21)) (.leaf 61))) (.leaf 13)))) (.pivot 3 (.pivot 15 (.pivot 7 (.leaf 76) (.pivot 10 (.leaf 62) (.pivot 0 (.pivot 1 (.leaf 0) (.leaf 38)) (.leaf 16)))) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 13 (.leaf 36) (.leaf 150))) (.pivot 10 (.pivot 13 (.leaf 36) (.leaf 137)) (.leaf 16)))) (.pivot 10 (.pivot 15 (.leaf 62) (.pivot 13 (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 14)) (.leaf 8)) (.leaf 61))) (.leaf 13))))) (.pivot 2 (.pivot 10 (.pivot 15 (.leaf 62) (.pivot 3 (.pivot 6 (.pivot 0 (.leaf 123) (.pivot 1 (.leaf 72) (.leaf 21))) (.pivot 13 (.pivot 1 (.leaf 72) (.pivot 0 (.leaf 71) (.leaf 21))) (.leaf 106))) (.leaf 12))) (.pivot 3 (.pivot 1 (.leaf 72) (.pivot 6 (.pivot 0 (.pivot 15 (.leaf 147) (.pivot 7 (.pivot 12 (.leaf 3) (.pivot 13 (.leaf 71) (.leaf 134))) (.leaf 99))) (.leaf 21)) (.leaf 65))) (.leaf 12))) (.pivot 10 (.pivot 3 (.pivot 15 (.leaf 62) (.pivot 6 (.pivot 0 (.pivot 1 (.leaf 153) (.leaf 10)) (.leaf 148)) (.pivot 13 (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 10)) (.leaf 148)) (.leaf 106)))) (.leaf 12)) (.pivot 6 (.pivot 3 (.pivot 15 (.pivot 0 (.pivot 1 (.leaf 90) (.leaf 10)) (.leaf 148)) (.pivot 7 (.pivot 13 (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 10)) (.leaf 148)) (.leaf 134)) (.leaf 99))) (.leaf 12)) (.leaf 65))))))) 149504 32 (by decide +kernel)
theorem forces_001010 : MaskForcesClause (m := 19) fixedMasks 133120 16416 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 3 (.pivot 8 (.pivot 15 (.leaf 144) (.pivot 12 (.pivot 16 (.leaf 82) (.pivot 7 (.leaf 23) (.pivot 4 (.pivot 13 (.leaf 94) (.pivot 1 (.pivot 2 (.leaf 84) (.pivot 9 (.leaf 12) (.pivot 10 (.leaf 13) (.leaf 74)))) (.pivot 0 (.pivot 2 (.leaf 20) (.pivot 9 (.leaf 12) (.pivot 10 (.leaf 13) (.leaf 39)))) (.leaf 54)))) (.leaf 76)))) (.pivot 10 (.leaf 13) (.pivot 9 (.pivot 4 (.leaf 12) (.pivot 13 (.leaf 94) (.pivot 0 (.pivot 2 (.leaf 20) (.pivot 1 (.leaf 21) (.leaf 10))) (.pivot 1 (.pivot 2 (.leaf 60) (.leaf 180)) (.leaf 54))))) (.leaf 74))))) (.pivot 13 (.pivot 15 (.leaf 61) (.pivot 10 (.leaf 152) (.pivot 9 (.pivot 4 (.leaf 159) (.pivot 7 (.pivot 2 (.pivot 0 (.leaf 71) (.pivot 12 (.leaf 185) (.pivot 16 (.leaf 156) (.leaf 40)))) (.pivot 1 (.pivot 12 (.leaf 185) (.pivot 16 (.leaf 156) (.leaf 40))) (.leaf 10))) (.leaf 76))) (.leaf 74)))) (.pivot 9 (.pivot 10 (.pivot 4 (.leaf 65) (.pivot 0 (.pivot 15 (.leaf 62) (.pivot 2 (.leaf 123) (.pivot 1 (.leaf 98) (.leaf 10)))) (.pivot 15 (.leaf 62) (.pivot 1 (.pivot 2 (.leaf 60) (.leaf 180)) (.leaf 54))))) (.pivot 4 (.pivot 15 (.leaf 66) (.leaf 134)) (.pivot 2 (.pivot 15 (.pivot 0 (.leaf 147) (.pivot 1 (.leaf 60) (.leaf 54))) (.leaf 134)) (.pivot 15 (.pivot 0 (.pivot 1 (.leaf 186) (.leaf 10)) (.leaf 180)) (.leaf 134))))) (.leaf 22)))) (.pivot 4 (.pivot 9 (.pivot 10 (.leaf 65) (.pivot 8 (.pivot 13 (.leaf 94) (.pivot 1 (.pivot 2 (.leaf 60) (.pivot 0 (.leaf 21) (.leaf 8))) (.pivot 0 (.pivot 2 (.leaf 20) (.leaf 41)) (.leaf 54)))) (.pivot 15 (.leaf 66) (.pivot 7 (.pivot 2 (.pivot 1 (.leaf 60) (.pivot 12 (.leaf 63) (.pivot 13 (.pivot 16 (.leaf 64) (.leaf 40)) (.leaf 134)))) (.pivot 13 (.pivot 12 (.leaf 63) (.pivot 16 (.leaf 64) (.leaf 40))) (.leaf 134))) (.leaf 15))))) (.pivot 10 (.pivot 1 (.pivot 2 (.leaf 57) (.pivot 0 (.pivot 8 (.leaf 97) (.pivot 13 (.leaf 91) (.leaf 22))) (.leaf 8))) (.pivot 13 (.pivot 8 (.leaf 94) (.pivot 0 (.pivot 2 (.leaf 71) (.leaf 14)) (.leaf 21))) (.pivot 0 (.pivot 8 (.pivot 2 (.leaf 20) (.leaf 41)) (.leaf 22)) (.leaf 54)))) (.pivot 8 (.pivot 13 (.leaf 94) (.pivot 1 (.pivot 15 (.pivot 2 (.leaf 56) (.pivot 0 (.leaf 96) (.leaf 8))) (.leaf 74)) (.pivot 0 (.pivot 2 (.leaf 20) (.leaf 41)) (.leaf 54)))) (.pivot 15 (.pivot 1 (.pivot 2 (.leaf 56) (.pivot 13 (.pivot 0 (.leaf 92) (.leaf 8)) (.leaf 22))) (.pivot 0 (.pivot 13 (.pivot 2 (.leaf 71) (.leaf 14)) (.leaf 22)) (.leaf 21))) (.leaf 74))))) (.pivot 13 (.pivot 8 (.leaf 94) (.pivot 9 (.pivot 2 (.pivot 1 (.leaf 60) (.pivot 0 (.leaf 71) (.leaf 0))) (.pivot 10 (.pivot 15 (.leaf 62) (.pivot 0 (.pivot 1 (.leaf 89) (.leaf 10)) (.leaf 8))) (.pivot 0 (.pivot 1 (.leaf 89) (.leaf 10)) (.leaf 8)))) (.leaf 12))) (.leaf 36)))) (.pivot 13 (.pivot 8 (.leaf 94) (.pivot 3 (.pivot 4 (.pivot 9 (.leaf 159) (.pivot 2 (.pivot 0 (.leaf 71) (.pivot 1 (.leaf 158) (.leaf 21))) (.pivot 15 (.pivot 10 (.leaf 62) (.pivot 0 (.pivot 1 (.leaf 0) (.leaf 38)) (.leaf 16))) (.pivot 0 (.pivot 1 (.leaf 0) (.leaf 88)) (.leaf 157))))) (.pivot 15 (.pivot 10 (.leaf 62) (.pivot 7 (.leaf 125) (.pivot 2 (.pivot 0 (.leaf 71) (.pivot 1 (.pivot 9 (.leaf 60) (.leaf 65)) (.leaf 97))) (.pivot 0 (.pivot 1 (.pivot 9 (.leaf 89) (.leaf 65)) (.leaf 10)) (.leaf 16))))) (.leaf 69))) (.pivot 10 (.pivot 15 (.leaf 62) (.pivot 9 (.pivot 1 (.pivot 2 (.leaf 60) (.pivot 0 (.leaf 89) (.leaf 8))) (.pivot 0 (.pivot 4 (.pivot 2 (.leaf 71) (.leaf 88)) (.leaf 69)) (.leaf 90))) (.leaf 87))) (.leaf 13)))) (.pivot 15 (.pivot 10 (.leaf 62) (.pivot 3 (.pivot 8 (.pivot 4 (.pivot 1 (.pivot 2 (.leaf 84) (.pivot 0 (.leaf 0) (.pivot 7 (.leaf 175) (.pivot 9 (.leaf 12) (.leaf 176))))) (.pivot 0 (.pivot 2 (.leaf 20) (.pivot 7 (.leaf 175) (.pivot 9 (.leaf 12) (.leaf 38)))) (.leaf 54))) (.pivot 7 (.leaf 175) (.pivot 2 (.pivot 0 (.leaf 20) (.pivot 1 (.pivot 9 (.leaf 60) (.leaf 65)) (.leaf 54))) (.pivot 1 (.pivot 0 (.pivot 9 (.leaf 21) (.leaf 65)) (.leaf 180)) (.leaf 10))))) (.pivot 4 (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 2 (.pivot 9 (.leaf 126) (.leaf 22)) (.leaf 179))) (.pivot 2 (.pivot 1 (.pivot 9 (.leaf 60) (.leaf 22)) (.leaf 54)) (.leaf 16))) (.leaf 178))) (.pivot 9 (.pivot 8 (.pivot 2 (.pivot 1 (.leaf 60) (.pivot 0 (.leaf 20) (.leaf 54))) (.pivot 4 (.pivot 0 (.pivot 1 (.leaf 21) (.leaf 41)) (.leaf 8)) (.leaf 36))) (.leaf 13)) (.leaf 58)))) (.pivot 3 (.pivot 4 (.pivot 2 (.pivot 8 (.pivot 1 (.leaf 84) (.pivot 0 (.leaf 20) (.leaf 54))) (.pivot 9 (.pivot 1 (.leaf 60) (.pivot 0 (.leaf 126) (.leaf 54))) (.leaf 22))) (.pivot 0 (.pivot 1 (.leaf 0) (.leaf 88)) (.leaf 137))) (.leaf 69)) (.leaf 61))))) 133120 16416 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000304
#print axioms forces_000002
#print axioms forces_000747
#print axioms forces_001010

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000746 : MaskForcesClause (m := 19) fixedMasks 133120 32 := by
  exact mask_tree_join 14 forces_000747 forces_001010
theorem forces_001414 : MaskForcesClause (m := 19) fixedMasks 131136 2080 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 14 (.pivot 3 (.pivot 7 (.pivot 13 (.leaf 36) (.pivot 15 (.leaf 69) (.pivot 12 (.leaf 67) (.pivot 16 (.leaf 68) (.pivot 10 (.pivot 8 (.leaf 13) (.leaf 120)) (.leaf 27)))))) (.pivot 8 (.pivot 9 (.leaf 12) (.pivot 12 (.leaf 168) (.leaf 191))) (.pivot 15 (.leaf 69) (.pivot 13 (.leaf 36) (.pivot 12 (.pivot 2 (.pivot 1 (.leaf 72) (.pivot 9 (.leaf 80) (.pivot 0 (.leaf 146) (.leaf 21)))) (.pivot 0 (.pivot 9 (.leaf 80) (.pivot 1 (.leaf 0) (.leaf 60))) (.leaf 20))) (.leaf 121)))))) (.pivot 7 (.pivot 15 (.leaf 69) (.pivot 8 (.pivot 9 (.pivot 12 (.leaf 67) (.pivot 13 (.leaf 22) (.pivot 2 (.pivot 1 (.leaf 72) (.pivot 10 (.leaf 65) (.pivot 16 (.leaf 68) (.leaf 27)))) (.pivot 0 (.pivot 10 (.leaf 65) (.pivot 16 (.leaf 68) (.leaf 27))) (.leaf 8))))) (.pivot 2 (.pivot 1 (.leaf 72) (.pivot 12 (.leaf 67) (.pivot 0 (.pivot 10 (.leaf 170) (.pivot 16 (.leaf 68) (.leaf 27))) (.leaf 169)))) (.pivot 12 (.leaf 67) (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 97) (.pivot 16 (.leaf 68) (.leaf 27))) (.leaf 60)) (.leaf 8))))) (.leaf 77))) (.pivot 8 (.pivot 13 (.pivot 9 (.leaf 22) (.pivot 1 (.pivot 0 (.leaf 54) (.pivot 2 (.leaf 72) (.leaf 8))) (.pivot 0 (.pivot 2 (.leaf 71) (.leaf 60)) (.leaf 169)))) (.pivot 15 (.leaf 69) (.leaf 125))) (.leaf 77)))) (.pivot 9 (.pivot 8 (.pivot 3 (.leaf 12) (.pivot 13 (.pivot 15 (.leaf 106) (.pivot 2 (.pivot 1 (.leaf 181) (.pivot 12 (.leaf 163) (.pivot 7 (.pivot 16 (.leaf 189) (.pivot 10 (.leaf 65) (.leaf 27))) (.leaf 191)))) (.pivot 12 (.leaf 163) (.pivot 7 (.pivot 16 (.leaf 189) (.pivot 10 (.leaf 65) (.leaf 27))) (.leaf 191))))) (.pivot 2 (.pivot 1 (.pivot 7 (.pivot 10 (.leaf 65) (.pivot 0 (.leaf 21) (.pivot 12 (.leaf 32) (.pivot 15 (.leaf 56) (.pivot 16 (.leaf 55) (.leaf 27)))))) (.pivot 15 (.leaf 56) (.leaf 125))) (.pivot 0 (.pivot 7 (.pivot 10 (.leaf 65) (.pivot 12 (.leaf 166) (.pivot 15 (.leaf 190) (.pivot 16 (.leaf 187) (.leaf 27))))) (.pivot 15 (.leaf 190) (.leaf 125))) (.leaf 54))) (.pivot 1 (.pivot 0 (.leaf 21) (.leaf 8)) (.leaf 41))))) (.pivot 3 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 2 (.pivot 12 (.leaf 32) (.pivot 15 (.leaf 56) (.pivot 7 (.pivot 10 (.leaf 65) (.pivot 16 (.leaf 55) (.leaf 27))) (.leaf 191)))) (.leaf 20))) (.pivot 13 (.pivot 12 (.leaf 160) (.pivot 7 (.pivot 15 (.leaf 61) (.pivot 16 (.leaf 156) (.pivot 10 (.leaf 65) (.leaf 27)))) (.leaf 191))) (.pivot 0 (.pivot 2 (.pivot 7 (.pivot 10 (.leaf 65) (.pivot 15 (.leaf 147) (.leaf 134))) (.pivot 15 (.leaf 147) (.pivot 12 (.pivot 10 (.leaf 65) (.leaf 134)) (.leaf 121)))) (.leaf 192)) (.leaf 54)))) (.leaf 77))) (.pivot 3 (.pivot 12 (.pivot 8 (.pivot 13 (.leaf 163) (.pivot 2 (.pivot 0 (.leaf 166) (.pivot 1 (.leaf 164) (.leaf 54))) (.pivot 10 (.leaf 13) (.pivot 1 (.pivot 0 (.leaf 0) (.leaf 28)) (.leaf 60))))) (.pivot 13 (.pivot 7 (.leaf 185) (.pivot 1 (.pivot 15 (.leaf 61) (.pivot 2 (.leaf 158) (.pivot 0 (.leaf 0) (.leaf 20)))) (.pivot 2 (.pivot 0 (.leaf 71) (.leaf 21)) (.leaf 60)))) (.leaf 22))) (.pivot 15 (.pivot 1 (.pivot 13 (.leaf 61) (.pivot 2 (.leaf 56) (.pivot 0 (.leaf 0) (.leaf 28)))) (.pivot 13 (.leaf 61) (.pivot 2 (.pivot 0 (.leaf 147) (.leaf 54)) (.leaf 60)))) (.pivot 7 (.pivot 16 (.pivot 1 (.pivot 2 (.leaf 55) (.pivot 0 (.leaf 0) (.pivot 13 (.leaf 156) (.leaf 28)))) (.pivot 13 (.leaf 156) (.pivot 8 (.pivot 2 (.pivot 10 (.leaf 13) (.leaf 74)) (.leaf 60)) (.leaf 22)))) (.leaf 104)) (.leaf 105)))) (.pivot 1 (.pivot 13 (.pivot 12 (.pivot 8 (.leaf 163) (.leaf 77)) (.pivot 7 (.pivot 2 (.pivot 15 (.leaf 56) (.pivot 16 (.leaf 55) (.leaf 104))) (.pivot 0 (.pivot 15 (.leaf 92) (.pivot 10 (.pivot 8 (.leaf 97) (.leaf 77)) (.leaf 74))) (.leaf 8))) (.leaf 191))) (.leaf 31)) (.pivot 2 (.pivot 0 (.pivot 13 (.leaf 71) (.leaf 31)) (.leaf 169)) (.leaf 60)))))) (.pivot 9 (.pivot 14 (.pivot 3 (.pivot 12 (.leaf 80) (.pivot 8 (.pivot 15 (.leaf 87) (.pivot 10 (.leaf 13) (.pivot 16 (.leaf 173) (.leaf 27)))) (.pivot 15 (.pivot 0 (.pivot 1 (.leaf 90) (.pivot 2 (.leaf 147) (.leaf 10))) (.pivot 7 (.pivot 13 (.leaf 61) (.pivot 1 (.pivot 2 (.leaf 72) (.leaf 20)) (.leaf 34))) (.leaf 191))) (.pivot 13 (.pivot 0 (.pivot 10 (.leaf 58) (.pivot 16 (.pivot 7 (.leaf 156) (.leaf 191)) (.leaf 27))) (.pivot 2 (.pivot 1 (.leaf 72) (.leaf 34)) (.leaf 20))) (.pivot 7 (.pivot 10 (.pivot 2 (.pivot 0 (.leaf 174) (.pivot 1 (.leaf 72) (.leaf 34))) (.pivot 0 (.pivot 1 (.leaf 98) (.leaf 10)) (.leaf 20))) (.leaf 134)) (.leaf 121)))))) (.pivot 8 (.pivot 12 (.leaf 80) (.pivot 2 (.pivot 13 (.leaf 22) (.pivot 7 (.pivot 1 (.leaf 72) (.pivot 0 (.leaf 171) (.leaf 0))) (.leaf 191))) (.pivot 0 (.pivot 1 (.leaf 21) (.leaf 10)) (.leaf 8)))) (.leaf 77))) (.pivot 8 (.pivot 3 (.pivot 12 (.pivot 7 (.leaf 25) (.pivot 15 (.pivot 2 (.pivot 0 (.leaf 147) (.pivot 13 (.leaf 61) (.pivot 1 (.leaf 32) (.leaf 54)))) (.pivot 10 (.leaf 13) (.pivot 1 (.pivot 0 (.leaf 21) (.pivot 13 (.leaf 61) (.leaf 180))) (.leaf 10)))) (.leaf 76))) (.pivot 15 (.pivot 13 (.leaf 61) (.pivot 1 (.pivot 0 (.leaf 21) (.pivot 2 (.leaf 184) (.leaf 180))) (.pivot 2 (.pivot 0 (.leaf 147) (.leaf 54)) (.leaf 10)))) (.pivot 10 (.leaf 13) (.leaf 138)))) (.pivot 13 (.pivot 2 (.pivot 12 (.leaf 163) (.pivot 1 (.leaf 181) (.pivot 0 (.leaf 71) (.leaf 0)))) (.pivot 1 (.pivot 12 (.leaf 163) (.pivot 0 (.leaf 21) (.leaf 8))) (.leaf 10))) (.leaf 36))) (.pivot 13 (.pivot 3 (.pivot 7 (.pivot 15 (.leaf 61) (.pivot 12 (.leaf 185) (.pivot 0 (.pivot 2 (.leaf 71) (.pivot 1 (.pivot 10 (.leaf 98) (.leaf 138)) (.leaf 10))) (.pivot 1 (.pivot 10 (.pivot 2 (.pivot 18 (.leaf 139) (.leaf 140)) (.leaf 20)) (.leaf 138)) (.leaf 34))))) (.pivot 15 (.leaf 61) (.leaf 76))) (.leaf 77)) (.leaf 183)))) (.leaf 161))) 131136 2080 (by decide +kernel)
theorem forces_001905 : MaskForcesClause (m := 19) fixedMasks 131072 2144 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 8 (.pivot 9 (.pivot 14 (.leaf 80) (.pivot 4 (.pivot 3 (.leaf 12) (.pivot 13 (.leaf 163) (.pivot 15 (.pivot 10 (.leaf 75) (.leaf 47)) (.leaf 61)))) (.pivot 15 (.pivot 10 (.leaf 75) (.leaf 47)) (.leaf 69)))) (.pivot 4 (.pivot 3 (.pivot 14 (.leaf 168) (.pivot 2 (.pivot 7 (.leaf 25) (.pivot 18 (.pivot 10 (.pivot 0 (.leaf 166) (.pivot 13 (.leaf 163) (.pivot 1 (.leaf 164) (.leaf 54)))) (.leaf 47)) (.leaf 5))) (.pivot 10 (.pivot 15 (.leaf 75) (.pivot 18 (.pivot 1 (.pivot 13 (.leaf 163) (.pivot 0 (.leaf 0) (.leaf 28))) (.leaf 60)) (.leaf 103))) (.leaf 47)))) (.pivot 13 (.leaf 163) (.pivot 14 (.pivot 15 (.pivot 10 (.leaf 75) (.leaf 47)) (.leaf 61)) (.leaf 31)))) (.leaf 161))) (.pivot 9 (.pivot 14 (.leaf 80) (.pivot 4 (.pivot 3 (.pivot 13 (.leaf 160) (.pivot 15 (.pivot 10 (.leaf 75) (.leaf 47)) (.leaf 135))) (.leaf 77)) (.pivot 15 (.pivot 10 (.leaf 75) (.leaf 47)) (.leaf 69)))) (.pivot 4 (.pivot 3 (.pivot 2 (.pivot 14 (.pivot 13 (.leaf 36) (.pivot 15 (.pivot 7 (.leaf 76) (.pivot 10 (.leaf 75) (.leaf 47))) (.leaf 135))) (.pivot 13 (.pivot 18 (.pivot 0 (.leaf 71) (.pivot 1 (.leaf 158) (.leaf 21))) (.leaf 103)) (.leaf 22))) (.pivot 15 (.pivot 10 (.leaf 75) (.leaf 47)) (.pivot 13 (.pivot 1 (.pivot 0 (.leaf 0) (.leaf 20)) (.leaf 60)) (.leaf 135)))) (.leaf 77)) (.leaf 161)))) (.pivot 7 (.pivot 4 (.pivot 3 (.pivot 15 (.pivot 14 (.leaf 76) (.pivot 13 (.leaf 125) (.pivot 9 (.pivot 10 (.leaf 99) (.leaf 47)) (.pivot 2 (.pivot 16 (.pivot 18 (.pivot 0 (.leaf 162) (.pivot 1 (.leaf 141) (.leaf 54))) (.leaf 103)) (.leaf 24)) (.pivot 1 (.pivot 0 (.leaf 0) (.leaf 28)) (.leaf 60)))))) (.pivot 16 (.pivot 13 (.leaf 156) (.pivot 2 (.pivot 18 (.pivot 14 (.leaf 167) (.pivot 8 (.pivot 0 (.leaf 162) (.pivot 1 (.leaf 141) (.leaf 54))) (.leaf 135))) (.leaf 142)) (.pivot 8 (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 9 (.leaf 12) (.leaf 60))) (.leaf 137)) (.leaf 135)))) (.leaf 24))) (.pivot 8 (.pivot 14 (.pivot 15 (.leaf 76) (.pivot 2 (.pivot 1 (.leaf 72) (.pivot 10 (.pivot 13 (.pivot 0 (.leaf 71) (.pivot 9 (.leaf 22) (.leaf 169))) (.leaf 61)) (.leaf 47))) (.pivot 0 (.pivot 10 (.pivot 13 (.pivot 1 (.leaf 54) (.pivot 9 (.leaf 22) (.leaf 60))) (.leaf 61)) (.leaf 47)) (.leaf 8)))) (.pivot 9 (.pivot 15 (.pivot 10 (.leaf 99) (.leaf 47)) (.pivot 2 (.pivot 10 (.pivot 1 (.pivot 13 (.leaf 181) (.leaf 61)) (.pivot 0 (.pivot 13 (.leaf 71) (.leaf 61)) (.leaf 90))) (.leaf 47)) (.pivot 0 (.pivot 1 (.leaf 21) (.leaf 88)) (.leaf 8)))) (.pivot 13 (.pivot 10 (.pivot 2 (.pivot 18 (.pivot 0 (.leaf 71) (.pivot 1 (.leaf 141) (.leaf 169))) (.leaf 103)) (.pivot 1 (.pivot 16 (.pivot 18 (.pivot 0 (.leaf 165) (.leaf 8)) (.leaf 103)) (.leaf 24)) (.leaf 60))) (.leaf 47)) (.leaf 31)))) (.leaf 77))) (.pivot 16 (.pivot 3 (.pivot 13 (.leaf 156) (.pivot 14 (.pivot 10 (.pivot 15 (.pivot 9 (.leaf 74) (.leaf 161)) (.pivot 2 (.pivot 8 (.pivot 0 (.pivot 9 (.leaf 171) (.leaf 161)) (.pivot 1 (.leaf 72) (.leaf 92))) (.leaf 135)) (.pivot 8 (.pivot 1 (.pivot 0 (.pivot 9 (.leaf 21) (.leaf 161)) (.leaf 137)) (.leaf 10)) (.leaf 135)))) (.leaf 47)) (.pivot 8 (.pivot 15 (.pivot 10 (.leaf 15) (.leaf 47)) (.leaf 69)) (.leaf 183)))) (.pivot 8 (.pivot 9 (.pivot 14 (.pivot 2 (.pivot 13 (.leaf 22) (.pivot 15 (.pivot 10 (.leaf 74) (.leaf 47)) (.leaf 61))) (.pivot 0 (.pivot 1 (.leaf 21) (.leaf 10)) (.leaf 8))) (.pivot 15 (.pivot 2 (.pivot 13 (.pivot 10 (.leaf 134) (.leaf 47)) (.leaf 36)) (.pivot 1 (.pivot 0 (.leaf 21) (.leaf 8)) (.leaf 10))) (.leaf 69))) (.leaf 161)) (.leaf 77))) (.leaf 24))) (.leaf 2))) 131072 2144 (by decide +kernel)
theorem forces_001413 : MaskForcesClause (m := 19) fixedMasks 131072 2080 := by
  exact mask_tree_join 6 forces_001414 forces_001905
theorem forces_000745 : MaskForcesClause (m := 19) fixedMasks 131072 32 := by
  exact mask_tree_join 11 forces_000746 forces_001413

#print axioms forces_000746
#print axioms forces_001414
#print axioms forces_001905
#print axioms forces_001413
#print axioms forces_000745

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000001 : MaskForcesClause (m := 19) fixedMasks 131072 0 := by
  exact mask_tree_join 5 forces_000002 forces_000745
theorem forces_002215 : MaskForcesClause (m := 19) fixedMasks 2144 131072 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 7 (.leaf 2) (.pivot 4 (.pivot 16 (.leaf 24) (.pivot 3 (.pivot 8 (.leaf 77) (.pivot 9 (.leaf 161) (.pivot 14 (.pivot 15 (.leaf 69) (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 0 (.leaf 8) (.leaf 21))) (.pivot 13 (.leaf 36) (.pivot 10 (.leaf 47) (.leaf 134))))) (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 10) (.leaf 21))) (.pivot 13 (.pivot 15 (.leaf 61) (.pivot 10 (.leaf 47) (.leaf 74))) (.leaf 22)))))) (.pivot 13 (.pivot 14 (.pivot 8 (.leaf 183) (.pivot 15 (.leaf 69) (.pivot 10 (.leaf 47) (.leaf 15)))) (.pivot 10 (.leaf 47) (.pivot 15 (.pivot 2 (.pivot 8 (.leaf 135) (.pivot 1 (.leaf 10) (.pivot 0 (.leaf 137) (.pivot 9 (.leaf 161) (.leaf 21))))) (.pivot 8 (.leaf 135) (.pivot 0 (.pivot 1 (.leaf 92) (.leaf 72)) (.pivot 9 (.leaf 161) (.leaf 171))))) (.pivot 9 (.leaf 161) (.leaf 74))))) (.leaf 156)))) (.pivot 3 (.pivot 8 (.leaf 77) (.pivot 14 (.pivot 9 (.pivot 13 (.leaf 31) (.pivot 10 (.leaf 47) (.pivot 2 (.pivot 1 (.leaf 60) (.pivot 16 (.leaf 24) (.pivot 18 (.leaf 103) (.pivot 0 (.leaf 8) (.leaf 165))))) (.pivot 18 (.leaf 103) (.pivot 0 (.pivot 1 (.leaf 169) (.leaf 141)) (.leaf 71)))))) (.pivot 15 (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 88) (.leaf 21))) (.pivot 10 (.leaf 47) (.pivot 1 (.pivot 0 (.leaf 90) (.pivot 13 (.leaf 61) (.leaf 71))) (.pivot 13 (.leaf 61) (.leaf 181))))) (.pivot 10 (.leaf 47) (.leaf 99)))) (.pivot 15 (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 10 (.leaf 47) (.pivot 13 (.leaf 61) (.pivot 1 (.pivot 9 (.leaf 60) (.leaf 22)) (.leaf 54))))) (.pivot 1 (.pivot 10 (.leaf 47) (.pivot 13 (.leaf 61) (.pivot 0 (.pivot 9 (.leaf 169) (.leaf 22)) (.leaf 71)))) (.leaf 72))) (.leaf 76)))) (.pivot 15 (.pivot 16 (.leaf 24) (.pivot 13 (.pivot 2 (.pivot 8 (.leaf 135) (.pivot 0 (.leaf 137) (.pivot 1 (.pivot 9 (.leaf 60) (.leaf 12)) (.leaf 0)))) (.pivot 18 (.leaf 142) (.pivot 14 (.pivot 8 (.leaf 135) (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 141)) (.leaf 162))) (.leaf 167)))) (.leaf 156))) (.pivot 14 (.pivot 13 (.pivot 9 (.pivot 2 (.pivot 1 (.leaf 60) (.pivot 0 (.leaf 28) (.leaf 0))) (.pivot 16 (.leaf 24) (.pivot 18 (.leaf 103) (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 141)) (.leaf 162))))) (.pivot 10 (.leaf 47) (.leaf 99))) (.leaf 125)) (.leaf 76)))))) (.pivot 8 (.pivot 9 (.pivot 4 (.leaf 161) (.pivot 3 (.leaf 77) (.pivot 2 (.pivot 15 (.pivot 13 (.leaf 135) (.pivot 1 (.leaf 60) (.pivot 0 (.leaf 20) (.leaf 0)))) (.pivot 10 (.leaf 47) (.leaf 75))) (.pivot 14 (.pivot 13 (.leaf 22) (.pivot 18 (.leaf 103) (.pivot 0 (.pivot 1 (.leaf 21) (.leaf 158)) (.leaf 71)))) (.pivot 13 (.pivot 15 (.leaf 135) (.pivot 7 (.pivot 10 (.leaf 47) (.leaf 75)) (.leaf 76))) (.leaf 36)))))) (.pivot 14 (.pivot 4 (.pivot 15 (.leaf 69) (.pivot 10 (.leaf 47) (.leaf 75))) (.pivot 3 (.leaf 77) (.pivot 13 (.pivot 15 (.leaf 135) (.pivot 10 (.leaf 47) (.leaf 75))) (.leaf 160)))) (.leaf 80))) (.pivot 9 (.pivot 4 (.leaf 161) (.pivot 3 (.pivot 13 (.pivot 14 (.leaf 31) (.pivot 15 (.leaf 61) (.pivot 10 (.leaf 47) (.leaf 75)))) (.leaf 163)) (.pivot 14 (.pivot 2 (.pivot 10 (.leaf 47) (.pivot 15 (.pivot 18 (.leaf 103) (.pivot 1 (.leaf 60) (.pivot 13 (.pivot 0 (.leaf 28) (.leaf 0)) (.leaf 163)))) (.leaf 75))) (.pivot 7 (.pivot 18 (.leaf 5) (.pivot 10 (.leaf 47) (.pivot 0 (.pivot 13 (.pivot 1 (.leaf 54) (.leaf 164)) (.leaf 163)) (.leaf 166)))) (.leaf 25))) (.leaf 168)))) (.pivot 14 (.pivot 4 (.pivot 15 (.leaf 69) (.pivot 10 (.leaf 47) (.leaf 75))) (.pivot 3 (.pivot 13 (.pivot 15 (.leaf 61) (.pivot 10 (.leaf 47) (.leaf 75))) (.leaf 163)) (.leaf 12))) (.leaf 80))))) 2144 131072 (by decide +kernel)
theorem forces_002522 : MaskForcesClause (m := 19) fixedMasks 2080 131136 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 9 (.leaf 161) (.pivot 14 (.pivot 8 (.pivot 13 (.leaf 183) (.pivot 3 (.leaf 77) (.pivot 7 (.pivot 15 (.leaf 76) (.leaf 61)) (.pivot 15 (.pivot 12 (.pivot 0 (.pivot 1 (.leaf 34) (.pivot 10 (.leaf 138) (.pivot 2 (.leaf 20) (.pivot 18 (.leaf 140) (.leaf 139))))) (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 10 (.leaf 138) (.leaf 98))) (.leaf 71))) (.leaf 185)) (.leaf 61))))) (.pivot 3 (.pivot 13 (.leaf 36) (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 12 (.pivot 0 (.leaf 8) (.leaf 21)) (.leaf 163))) (.pivot 12 (.pivot 1 (.pivot 0 (.leaf 0) (.leaf 71)) (.leaf 181)) (.leaf 163)))) (.pivot 12 (.pivot 15 (.pivot 10 (.leaf 138) (.leaf 13)) (.pivot 13 (.pivot 1 (.pivot 2 (.leaf 10) (.pivot 0 (.leaf 54) (.leaf 147))) (.pivot 0 (.pivot 2 (.leaf 180) (.leaf 184)) (.leaf 21))) (.leaf 61))) (.pivot 7 (.pivot 15 (.leaf 76) (.pivot 2 (.pivot 10 (.pivot 1 (.leaf 10) (.pivot 0 (.pivot 13 (.leaf 180) (.leaf 61)) (.leaf 21))) (.leaf 13)) (.pivot 0 (.pivot 13 (.pivot 1 (.leaf 54) (.leaf 32)) (.leaf 61)) (.leaf 147)))) (.leaf 25))))) (.pivot 3 (.pivot 8 (.leaf 77) (.pivot 12 (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 10) (.leaf 21))) (.pivot 13 (.pivot 7 (.leaf 191) (.pivot 1 (.pivot 0 (.leaf 0) (.leaf 171)) (.leaf 72))) (.leaf 22))) (.leaf 80))) (.pivot 12 (.pivot 8 (.pivot 15 (.pivot 13 (.pivot 7 (.leaf 121) (.pivot 10 (.leaf 134) (.pivot 2 (.pivot 0 (.leaf 20) (.pivot 1 (.leaf 10) (.leaf 98))) (.pivot 0 (.pivot 1 (.leaf 34) (.leaf 72)) (.leaf 174))))) (.pivot 0 (.pivot 2 (.leaf 20) (.pivot 1 (.leaf 34) (.leaf 72))) (.pivot 10 (.pivot 16 (.leaf 27) (.pivot 7 (.leaf 191) (.leaf 156))) (.leaf 58)))) (.pivot 0 (.pivot 7 (.leaf 191) (.pivot 13 (.pivot 1 (.leaf 34) (.pivot 2 (.leaf 20) (.leaf 72))) (.leaf 61))) (.pivot 1 (.pivot 2 (.leaf 10) (.leaf 147)) (.leaf 90)))) (.pivot 15 (.pivot 10 (.pivot 16 (.leaf 27) (.leaf 173)) (.leaf 13)) (.leaf 87))) (.leaf 80))))) (.pivot 14 (.pivot 9 (.pivot 3 (.pivot 1 (.pivot 2 (.leaf 60) (.pivot 0 (.leaf 169) (.pivot 13 (.leaf 31) (.leaf 71)))) (.pivot 13 (.leaf 31) (.pivot 12 (.pivot 7 (.leaf 191) (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 15 (.pivot 10 (.leaf 74) (.pivot 8 (.leaf 77) (.leaf 97))) (.leaf 92))) (.pivot 15 (.pivot 16 (.leaf 104) (.leaf 55)) (.leaf 56)))) (.pivot 8 (.leaf 77) (.leaf 163))))) (.pivot 12 (.pivot 15 (.pivot 7 (.leaf 105) (.pivot 16 (.leaf 104) (.pivot 1 (.pivot 13 (.pivot 8 (.leaf 22) (.pivot 2 (.leaf 60) (.pivot 10 (.leaf 74) (.leaf 13)))) (.leaf 156)) (.pivot 2 (.pivot 0 (.pivot 13 (.leaf 28) (.leaf 156)) (.leaf 0)) (.leaf 55))))) (.pivot 1 (.pivot 13 (.pivot 2 (.leaf 60) (.pivot 0 (.leaf 54) (.leaf 147))) (.leaf 61)) (.pivot 13 (.pivot 2 (.pivot 0 (.leaf 28) (.leaf 0)) (.leaf 56)) (.leaf 61)))) (.pivot 8 (.pivot 13 (.leaf 22) (.pivot 7 (.pivot 1 (.pivot 2 (.leaf 60) (.pivot 0 (.leaf 21) (.leaf 71))) (.pivot 15 (.pivot 2 (.pivot 0 (.leaf 20) (.leaf 0)) (.leaf 158)) (.leaf 61))) (.leaf 185))) (.pivot 13 (.pivot 2 (.pivot 10 (.pivot 1 (.leaf 60) (.pivot 0 (.leaf 28) (.leaf 0))) (.leaf 13)) (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 164)) (.leaf 166))) (.leaf 163))))) (.pivot 8 (.pivot 3 (.leaf 77) (.pivot 1 (.pivot 13 (.pivot 0 (.leaf 54) (.pivot 2 (.leaf 192) (.pivot 7 (.pivot 15 (.pivot 12 (.leaf 121) (.pivot 10 (.leaf 134) (.leaf 65))) (.leaf 147)) (.pivot 10 (.pivot 15 (.leaf 134) (.leaf 147)) (.leaf 65))))) (.pivot 12 (.pivot 7 (.leaf 191) (.pivot 15 (.pivot 16 (.pivot 10 (.leaf 27) (.leaf 65)) (.leaf 156)) (.leaf 61))) (.leaf 160))) (.pivot 0 (.pivot 2 (.leaf 20) (.pivot 12 (.pivot 15 (.pivot 7 (.leaf 191) (.pivot 10 (.pivot 16 (.leaf 27) (.leaf 55)) (.leaf 65))) (.leaf 56)) (.leaf 32))) (.leaf 0)))) (.pivot 3 (.pivot 13 (.pivot 2 (.pivot 1 (.leaf 41) (.pivot 0 (.leaf 8) (.leaf 21))) (.pivot 1 (.pivot 0 (.leaf 54) (.pivot 7 (.pivot 15 (.leaf 125) (.leaf 190)) (.pivot 10 (.pivot 12 (.pivot 15 (.pivot 16 (.leaf 27) (.leaf 187)) (.leaf 190)) (.leaf 166)) (.leaf 65)))) (.pivot 7 (.pivot 15 (.leaf 125) (.leaf 56)) (.pivot 10 (.pivot 0 (.pivot 12 (.pivot 15 (.pivot 16 (.leaf 27) (.leaf 55)) (.leaf 56)) (.leaf 32)) (.leaf 21)) (.leaf 65))))) (.pivot 15 (.pivot 2 (.pivot 12 (.pivot 7 (.leaf 191) (.pivot 16 (.pivot 10 (.leaf 27) (.leaf 65)) (.leaf 189))) (.leaf 163)) (.pivot 1 (.pivot 12 (.pivot 7 (.leaf 191) (.pivot 16 (.pivot 10 (.leaf 27) (.leaf 65)) (.leaf 189))) (.leaf 163)) (.leaf 181))) (.leaf 106))) (.leaf 12)))) (.pivot 3 (.pivot 7 (.pivot 8 (.leaf 77) (.pivot 13 (.pivot 15 (.leaf 125) (.leaf 69)) (.pivot 9 (.pivot 1 (.pivot 0 (.leaf 169) (.pivot 2 (.leaf 60) (.leaf 71))) (.pivot 0 (.pivot 2 (.leaf 8) (.leaf 72)) (.leaf 54))) (.leaf 22)))) (.pivot 15 (.pivot 8 (.leaf 77) (.pivot 9 (.pivot 2 (.pivot 12 (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 60) (.pivot 10 (.pivot 16 (.leaf 27) (.leaf 68)) (.leaf 97)))) (.leaf 67)) (.pivot 1 (.pivot 12 (.pivot 0 (.leaf 169) (.pivot 10 (.pivot 16 (.leaf 27) (.leaf 68)) (.leaf 170))) (.leaf 67)) (.leaf 72))) (.pivot 12 (.pivot 13 (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 10 (.pivot 16 (.leaf 27) (.leaf 68)) (.leaf 65))) (.pivot 1 (.pivot 10 (.pivot 16 (.leaf 27) (.leaf 68)) (.leaf 65)) (.leaf 72))) (.leaf 22)) (.leaf 67)))) (.leaf 69))) (.pivot 7 (.pivot 8 (.pivot 15 (.pivot 13 (.pivot 12 (.leaf 121) (.pivot 2 (.pivot 0 (.leaf 20) (.pivot 9 (.pivot 1 (.leaf 60) (.leaf 0)) (.leaf 80))) (.pivot 1 (.pivot 9 (.pivot 0 (.leaf 21) (.leaf 146)) (.leaf 80)) (.leaf 72)))) (.leaf 36)) (.leaf 69)) (.pivot 9 (.pivot 12 (.leaf 191) (.leaf 168)) (.leaf 12))) (.pivot 13 (.pivot 15 (.pivot 12 (.pivot 16 (.pivot 10 (.leaf 27) (.pivot 8 (.leaf 120) (.leaf 13))) (.leaf 68)) (.leaf 67)) (.leaf 69)) (.leaf 36)))))) 2080 131136 (by decide +kernel)
theorem forces_002214 : MaskForcesClause (m := 19) fixedMasks 2080 131072 := by
  exact mask_tree_join 6 forces_002215 forces_002522
theorem forces_003014 : MaskForcesClause (m := 19) fixedMasks 16416 133120 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 13 (.pivot 15 (.pivot 3 (.leaf 61) (.pivot 4 (.leaf 69) (.pivot 2 (.pivot 0 (.leaf 137) (.pivot 1 (.leaf 88) (.leaf 0))) (.pivot 8 (.pivot 9 (.leaf 22) (.pivot 1 (.pivot 0 (.leaf 54) (.leaf 126)) (.leaf 60))) (.pivot 1 (.pivot 0 (.leaf 54) (.leaf 20)) (.leaf 84)))))) (.pivot 10 (.pivot 3 (.pivot 9 (.leaf 58) (.pivot 8 (.leaf 13) (.pivot 2 (.pivot 4 (.leaf 36) (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 41) (.leaf 21)))) (.pivot 1 (.pivot 0 (.leaf 54) (.leaf 20)) (.leaf 60))))) (.pivot 8 (.pivot 4 (.leaf 178) (.pivot 0 (.pivot 2 (.leaf 16) (.pivot 1 (.leaf 54) (.pivot 9 (.leaf 22) (.leaf 60)))) (.pivot 1 (.pivot 2 (.leaf 179) (.pivot 9 (.leaf 22) (.leaf 126))) (.leaf 0)))) (.pivot 4 (.pivot 7 (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 0 (.leaf 180) (.pivot 9 (.leaf 65) (.leaf 21)))) (.pivot 0 (.pivot 1 (.leaf 54) (.pivot 9 (.leaf 65) (.leaf 60))) (.leaf 20))) (.leaf 175)) (.pivot 1 (.pivot 0 (.leaf 54) (.pivot 2 (.pivot 7 (.pivot 9 (.leaf 38) (.leaf 12)) (.leaf 175)) (.leaf 20))) (.pivot 2 (.pivot 0 (.pivot 7 (.pivot 9 (.leaf 176) (.leaf 12)) (.leaf 175)) (.leaf 0)) (.leaf 84)))))) (.leaf 62))) (.pivot 8 (.pivot 3 (.pivot 10 (.leaf 13) (.pivot 15 (.pivot 9 (.leaf 87) (.pivot 1 (.pivot 0 (.leaf 90) (.pivot 4 (.leaf 69) (.pivot 2 (.leaf 88) (.leaf 71)))) (.pivot 2 (.pivot 0 (.leaf 8) (.leaf 89)) (.leaf 60)))) (.leaf 62))) (.pivot 4 (.pivot 15 (.leaf 69) (.pivot 10 (.pivot 7 (.pivot 2 (.pivot 0 (.leaf 16) (.pivot 1 (.leaf 10) (.pivot 9 (.leaf 65) (.leaf 89)))) (.pivot 0 (.pivot 1 (.leaf 97) (.pivot 9 (.leaf 65) (.leaf 60))) (.leaf 71))) (.leaf 125)) (.leaf 62))) (.pivot 9 (.pivot 2 (.pivot 15 (.pivot 0 (.leaf 157) (.pivot 1 (.leaf 88) (.leaf 0))) (.pivot 10 (.pivot 0 (.leaf 16) (.pivot 1 (.leaf 38) (.leaf 0))) (.leaf 62))) (.pivot 0 (.pivot 1 (.leaf 21) (.leaf 158)) (.leaf 71))) (.leaf 159)))) (.leaf 94))) (.pivot 3 (.pivot 4 (.pivot 13 (.leaf 36) (.pivot 8 (.pivot 9 (.leaf 12) (.pivot 2 (.pivot 10 (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 10) (.leaf 89))) (.pivot 15 (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 10) (.leaf 89))) (.leaf 62))) (.pivot 1 (.pivot 0 (.leaf 0) (.leaf 71)) (.leaf 60)))) (.leaf 94))) (.pivot 9 (.pivot 10 (.pivot 8 (.pivot 15 (.leaf 74) (.pivot 1 (.pivot 0 (.leaf 21) (.pivot 13 (.leaf 22) (.pivot 2 (.leaf 14) (.leaf 71)))) (.pivot 2 (.pivot 13 (.leaf 22) (.pivot 0 (.leaf 8) (.leaf 92))) (.leaf 56)))) (.pivot 13 (.pivot 1 (.pivot 0 (.leaf 54) (.pivot 2 (.leaf 41) (.leaf 20))) (.pivot 15 (.leaf 74) (.pivot 2 (.pivot 0 (.leaf 8) (.leaf 96)) (.leaf 56)))) (.leaf 94))) (.pivot 1 (.pivot 13 (.pivot 0 (.leaf 54) (.pivot 8 (.leaf 22) (.pivot 2 (.leaf 41) (.leaf 20)))) (.pivot 8 (.pivot 0 (.leaf 21) (.pivot 2 (.leaf 14) (.leaf 71))) (.leaf 94))) (.pivot 2 (.pivot 0 (.leaf 8) (.pivot 8 (.pivot 13 (.leaf 22) (.leaf 91)) (.leaf 97))) (.leaf 57)))) (.pivot 10 (.pivot 8 (.pivot 15 (.pivot 7 (.leaf 15) (.pivot 2 (.pivot 13 (.leaf 134) (.pivot 12 (.pivot 16 (.leaf 40) (.leaf 64)) (.leaf 63))) (.pivot 1 (.pivot 12 (.pivot 13 (.leaf 134) (.pivot 16 (.leaf 40) (.leaf 64))) (.leaf 63)) (.leaf 60)))) (.leaf 66)) (.pivot 13 (.pivot 1 (.pivot 0 (.leaf 54) (.pivot 2 (.leaf 41) (.leaf 20))) (.pivot 2 (.pivot 0 (.leaf 8) (.leaf 21)) (.leaf 60))) (.leaf 94))) (.leaf 65)))) (.pivot 8 (.pivot 13 (.pivot 9 (.leaf 22) (.pivot 10 (.pivot 4 (.pivot 2 (.pivot 15 (.leaf 134) (.pivot 0 (.leaf 180) (.pivot 1 (.leaf 10) (.leaf 186)))) (.pivot 15 (.leaf 134) (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 60)) (.leaf 147)))) (.pivot 15 (.leaf 134) (.leaf 66))) (.pivot 4 (.pivot 0 (.pivot 15 (.pivot 1 (.leaf 54) (.pivot 2 (.leaf 180) (.leaf 60))) (.leaf 62)) (.pivot 15 (.pivot 2 (.pivot 1 (.leaf 10) (.leaf 98)) (.leaf 123)) (.leaf 62))) (.leaf 65)))) (.pivot 15 (.pivot 10 (.pivot 9 (.leaf 74) (.pivot 4 (.pivot 7 (.leaf 76) (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 12 (.pivot 16 (.leaf 40) (.leaf 156)) (.leaf 185))) (.pivot 0 (.pivot 12 (.pivot 16 (.leaf 40) (.leaf 156)) (.leaf 185)) (.leaf 71)))) (.leaf 159))) (.leaf 152)) (.leaf 61))) (.pivot 15 (.pivot 12 (.pivot 10 (.pivot 9 (.leaf 74) (.pivot 4 (.pivot 13 (.pivot 0 (.pivot 1 (.leaf 54) (.pivot 2 (.leaf 180) (.leaf 60))) (.pivot 2 (.pivot 1 (.leaf 10) (.leaf 21)) (.leaf 20))) (.leaf 94)) (.leaf 12))) (.leaf 13)) (.pivot 16 (.pivot 7 (.pivot 4 (.leaf 76) (.pivot 13 (.pivot 1 (.pivot 0 (.leaf 54) (.pivot 2 (.pivot 9 (.pivot 10 (.leaf 39) (.leaf 13)) (.leaf 12)) (.leaf 20))) (.pivot 2 (.pivot 9 (.pivot 10 (.leaf 74) (.leaf 13)) (.leaf 12)) (.leaf 84))) (.leaf 94))) (.leaf 23)) (.leaf 82))) (.leaf 144))))) 16416 133120 (by decide +kernel)

#print axioms forces_000001
#print axioms forces_002215
#print axioms forces_002522
#print axioms forces_002214
#print axioms forces_003014

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003417 : MaskForcesClause (m := 19) fixedMasks 32 149504 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 8 (.pivot 4 (.pivot 2 (.pivot 10 (.pivot 6 (.leaf 65) (.pivot 3 (.leaf 12) (.pivot 15 (.pivot 7 (.leaf 99) (.pivot 13 (.leaf 134) (.pivot 0 (.leaf 148) (.pivot 1 (.leaf 10) (.leaf 54))))) (.pivot 0 (.leaf 148) (.pivot 1 (.leaf 10) (.leaf 90)))))) (.pivot 3 (.leaf 12) (.pivot 15 (.pivot 6 (.pivot 13 (.leaf 106) (.pivot 0 (.leaf 148) (.pivot 1 (.leaf 10) (.leaf 54)))) (.pivot 0 (.leaf 148) (.pivot 1 (.leaf 10) (.leaf 153)))) (.leaf 62)))) (.pivot 10 (.pivot 3 (.leaf 12) (.pivot 1 (.pivot 6 (.leaf 65) (.pivot 0 (.leaf 21) (.pivot 15 (.pivot 7 (.leaf 99) (.pivot 12 (.pivot 13 (.leaf 134) (.leaf 71)) (.leaf 3))) (.leaf 147)))) (.leaf 72))) (.pivot 15 (.pivot 3 (.leaf 12) (.pivot 6 (.pivot 13 (.leaf 106) (.pivot 1 (.pivot 0 (.leaf 21) (.leaf 71)) (.leaf 72))) (.pivot 0 (.pivot 1 (.leaf 21) (.leaf 72)) (.leaf 123)))) (.leaf 62)))) (.pivot 6 (.pivot 2 (.pivot 3 (.pivot 10 (.leaf 13) (.pivot 15 (.pivot 13 (.leaf 61) (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 14) (.leaf 54)))) (.leaf 62))) (.pivot 15 (.pivot 0 (.pivot 10 (.leaf 16) (.pivot 13 (.leaf 137) (.leaf 36))) (.pivot 1 (.pivot 13 (.leaf 150) (.leaf 36)) (.leaf 0))) (.pivot 7 (.pivot 10 (.pivot 0 (.leaf 16) (.pivot 1 (.leaf 38) (.leaf 0))) (.leaf 62)) (.leaf 76)))) (.pivot 1 (.pivot 3 (.pivot 10 (.leaf 13) (.pivot 15 (.pivot 13 (.leaf 61) (.pivot 0 (.leaf 21) (.leaf 71))) (.leaf 62))) (.pivot 0 (.leaf 21) (.leaf 146))) (.leaf 72))) (.pivot 10 (.pivot 15 (.pivot 7 (.pivot 3 (.leaf 15) (.pivot 2 (.pivot 0 (.leaf 17) (.pivot 1 (.leaf 39) (.leaf 0))) (.pivot 1 (.pivot 0 (.leaf 21) (.leaf 146)) (.leaf 72)))) (.pivot 2 (.pivot 13 (.leaf 134) (.pivot 3 (.pivot 0 (.leaf 8) (.pivot 1 (.leaf 14) (.leaf 54))) (.leaf 36))) (.pivot 1 (.pivot 0 (.leaf 21) (.pivot 3 (.pivot 13 (.leaf 134) (.leaf 71)) (.leaf 146))) (.leaf 72)))) (.leaf 69)) (.leaf 70)))) (.pivot 3 (.pivot 1 (.pivot 13 (.pivot 6 (.pivot 15 (.leaf 61) (.pivot 10 (.pivot 0 (.leaf 98) (.pivot 2 (.leaf 38) (.leaf 20))) (.leaf 62))) (.pivot 4 (.pivot 0 (.leaf 0) (.pivot 2 (.leaf 10) (.leaf 20))) (.pivot 7 (.pivot 10 (.pivot 15 (.leaf 125) (.leaf 69)) (.leaf 70)) (.pivot 10 (.pivot 15 (.pivot 18 (.pivot 12 (.pivot 16 (.leaf 40) (.leaf 68)) (.leaf 67)) (.leaf 115)) (.leaf 69)) (.leaf 70))))) (.leaf 94)) (.pivot 0 (.pivot 2 (.leaf 8) (.leaf 72)) (.leaf 95))) (.pivot 6 (.pivot 4 (.pivot 13 (.pivot 1 (.pivot 10 (.leaf 65) (.pivot 15 (.pivot 2 (.leaf 10) (.pivot 0 (.leaf 92) (.leaf 20))) (.leaf 62))) (.pivot 0 (.pivot 10 (.leaf 65) (.pivot 15 (.pivot 2 (.leaf 137) (.leaf 72)) (.leaf 62))) (.leaf 95))) (.leaf 94)) (.leaf 145)) (.pivot 4 (.pivot 15 (.pivot 12 (.pivot 10 (.pivot 1 (.pivot 2 (.leaf 10) (.pivot 16 (.leaf 40) (.leaf 151))) (.pivot 0 (.pivot 16 (.leaf 40) (.leaf 151)) (.leaf 95))) (.leaf 13)) (.pivot 16 (.pivot 7 (.pivot 2 (.pivot 10 (.leaf 99) (.leaf 13)) (.pivot 0 (.pivot 13 (.pivot 10 (.leaf 99) (.leaf 13)) (.leaf 94)) (.leaf 20))) (.leaf 23)) (.leaf 82))) (.leaf 144)) (.leaf 145))))) (.leaf 37)) 32 149504 (by decide +kernel)
theorem forces_003013 : MaskForcesClause (m := 19) fixedMasks 32 133120 := by
  exact mask_tree_join 14 forces_003014 forces_003417
theorem forces_002213 : MaskForcesClause (m := 19) fixedMasks 32 131072 := by
  exact mask_tree_join 11 forces_002214 forces_003013
theorem forces_003681 : MaskForcesClause (m := 19) fixedMasks 64 131104 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 7 (.pivot 3 (.pivot 14 (.pivot 15 (.leaf 69) (.pivot 8 (.pivot 12 (.leaf 25) (.pivot 10 (.leaf 13) (.leaf 75))) (.pivot 13 (.leaf 36) (.pivot 11 (.pivot 12 (.pivot 9 (.leaf 63) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 0 (.leaf 124) (.leaf 21))) (.pivot 10 (.leaf 42) (.leaf 134)))) (.leaf 163)) (.leaf 94))))) (.pivot 9 (.pivot 8 (.leaf 12) (.pivot 11 (.pivot 12 (.leaf 63) (.pivot 10 (.leaf 65) (.pivot 13 (.pivot 15 (.leaf 61) (.leaf 75)) (.leaf 163)))) (.pivot 13 (.pivot 15 (.leaf 61) (.pivot 10 (.leaf 65) (.leaf 62))) (.leaf 94)))) (.pivot 11 (.pivot 12 (.pivot 8 (.leaf 23) (.pivot 13 (.pivot 15 (.leaf 61) (.pivot 2 (.pivot 10 (.leaf 42) (.leaf 74)) (.pivot 10 (.leaf 42) (.leaf 74)))) (.leaf 22))) (.leaf 80)) (.leaf 37)))) (.pivot 14 (.pivot 15 (.leaf 69) (.pivot 11 (.pivot 12 (.pivot 9 (.leaf 63) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 8 (.leaf 118) (.pivot 13 (.leaf 54) (.leaf 143))) (.leaf 8))) (.pivot 8 (.pivot 13 (.leaf 93) (.leaf 143)) (.pivot 10 (.leaf 42) (.pivot 13 (.pivot 16 (.leaf 68) (.pivot 18 (.leaf 115) (.leaf 102))) (.leaf 134)))))) (.pivot 8 (.pivot 13 (.pivot 9 (.leaf 22) (.pivot 1 (.pivot 10 (.leaf 178) (.leaf 75)) (.pivot 10 (.leaf 178) (.leaf 75)))) (.leaf 143)) (.leaf 100))) (.pivot 8 (.pivot 10 (.pivot 13 (.leaf 178) (.leaf 143)) (.leaf 62)) (.leaf 77)))) (.pivot 9 (.pivot 8 (.pivot 13 (.pivot 15 (.leaf 106) (.pivot 10 (.leaf 65) (.pivot 11 (.pivot 12 (.leaf 63) (.leaf 75)) (.leaf 62)))) (.leaf 143)) (.pivot 11 (.pivot 12 (.leaf 63) (.leaf 100)) (.leaf 77))) (.pivot 11 (.pivot 12 (.pivot 2 (.pivot 10 (.leaf 42) (.pivot 13 (.pivot 15 (.pivot 0 (.leaf 131) (.pivot 1 (.leaf 1) (.pivot 8 (.leaf 121) (.leaf 21)))) (.leaf 74)) (.leaf 143))) (.pivot 13 (.pivot 10 (.leaf 42) (.pivot 1 (.pivot 0 (.pivot 15 (.leaf 92) (.leaf 74)) (.leaf 8)) (.leaf 72))) (.leaf 143))) (.leaf 80)) (.leaf 37))))) (.pivot 3 (.pivot 12 (.pivot 16 (.pivot 11 (.pivot 8 (.leaf 82) (.pivot 14 (.leaf 68) (.pivot 10 (.leaf 35) (.pivot 9 (.leaf 101) (.pivot 15 (.pivot 13 (.leaf 61) (.leaf 22)) (.leaf 43)))))) (.pivot 14 (.leaf 68) (.pivot 8 (.leaf 86) (.pivot 9 (.pivot 15 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 13 (.leaf 61) (.leaf 94))) (.pivot 13 (.leaf 61) (.leaf 94))) (.leaf 43)) (.leaf 37))))) (.leaf 44)) (.leaf 7)) (.pivot 12 (.pivot 15 (.pivot 16 (.pivot 11 (.pivot 10 (.leaf 27) (.pivot 14 (.leaf 68) (.pivot 13 (.pivot 2 (.pivot 8 (.leaf 120) (.pivot 1 (.leaf 79) (.pivot 0 (.leaf 130) (.pivot 9 (.leaf 101) (.leaf 21))))) (.pivot 8 (.leaf 120) (.pivot 0 (.pivot 1 (.leaf 92) (.leaf 72)) (.leaf 8)))) (.leaf 143)))) (.pivot 14 (.leaf 68) (.pivot 9 (.pivot 8 (.pivot 13 (.leaf 106) (.leaf 143)) (.leaf 77)) (.leaf 37)))) (.leaf 44)) (.leaf 43)) (.leaf 7)))) (.pivot 3 (.pivot 7 (.pivot 12 (.pivot 11 (.pivot 8 (.leaf 23) (.pivot 14 (.pivot 9 (.pivot 13 (.leaf 45) (.pivot 0 (.pivot 1 (.leaf 53) (.pivot 2 (.leaf 124) (.leaf 10))) (.pivot 10 (.leaf 42) (.pivot 2 (.pivot 1 (.leaf 60) (.leaf 81)) (.leaf 71))))) (.pivot 2 (.pivot 0 (.leaf 124) (.pivot 1 (.pivot 15 (.leaf 113) (.pivot 10 (.leaf 42) (.pivot 16 (.leaf 109) (.pivot 18 (.leaf 108) (.leaf 107))))) (.leaf 21))) (.pivot 13 (.pivot 15 (.leaf 61) (.pivot 0 (.pivot 1 (.leaf 54) (.leaf 10)) (.leaf 148))) (.pivot 0 (.pivot 1 (.pivot 15 (.leaf 90) (.pivot 10 (.leaf 42) (.leaf 134))) (.leaf 10)) (.leaf 71))))) (.leaf 73))) (.pivot 14 (.pivot 13 (.pivot 9 (.leaf 45) (.leaf 161)) (.pivot 8 (.leaf 25) (.leaf 94))) (.leaf 73))) (.pivot 9 (.pivot 14 (.pivot 13 (.pivot 15 (.leaf 61) (.pivot 10 (.leaf 58) (.leaf 75))) (.pivot 8 (.pivot 15 (.leaf 87) (.pivot 10 (.leaf 13) (.leaf 75))) (.leaf 163))) (.leaf 73)) (.leaf 83))) (.pivot 14 (.pivot 9 (.pivot 8 (.pivot 15 (.leaf 87) (.leaf 43)) (.pivot 11 (.pivot 12 (.pivot 16 (.leaf 104) (.leaf 44)) (.leaf 7)) (.pivot 13 (.pivot 15 (.leaf 61) (.leaf 43)) (.leaf 94)))) (.pivot 12 (.pivot 11 (.pivot 16 (.pivot 8 (.leaf 82) (.pivot 15 (.pivot 2 (.pivot 0 (.leaf 132) (.pivot 1 (.leaf 109) (.leaf 21))) (.pivot 1 (.pivot 0 (.leaf 90) (.leaf 148)) (.leaf 10))) (.leaf 43))) (.leaf 44)) (.leaf 161)) (.leaf 7))) (.leaf 73))) (.pivot 14 (.pivot 9 (.pivot 7 (.pivot 11 (.pivot 12 (.pivot 1 (.pivot 2 (.leaf 60) (.pivot 0 (.pivot 8 (.leaf 21) (.pivot 10 (.leaf 42) (.pivot 13 (.leaf 54) (.leaf 143)))) (.leaf 8))) (.pivot 13 (.pivot 15 (.leaf 105) (.pivot 0 (.pivot 2 (.leaf 28) (.leaf 10)) (.leaf 0))) (.leaf 143))) (.pivot 13 (.pivot 8 (.leaf 22) (.leaf 100)) (.leaf 143))) (.pivot 8 (.pivot 13 (.leaf 22) (.leaf 143)) (.leaf 77))) (.pivot 13 (.pivot 8 (.leaf 22) (.pivot 11 (.pivot 12 (.pivot 16 (.leaf 104) (.leaf 44)) (.leaf 7)) (.leaf 77))) (.leaf 143))) (.pivot 12 (.pivot 11 (.pivot 7 (.pivot 1 (.pivot 2 (.pivot 8 (.pivot 13 (.leaf 192) (.leaf 143)) (.leaf 12)) (.pivot 0 (.pivot 8 (.pivot 13 (.leaf 54) (.leaf 143)) (.leaf 12)) (.leaf 8))) (.pivot 2 (.pivot 0 (.pivot 8 (.leaf 20) (.leaf 12)) (.leaf 0)) (.leaf 10))) (.pivot 13 (.pivot 15 (.pivot 16 (.pivot 8 (.leaf 120) (.leaf 12)) (.leaf 44)) (.leaf 43)) (.leaf 143))) (.leaf 161)) (.leaf 83))) (.leaf 73)))) 64 131104 (by decide +kernel)
theorem forces_004122 : MaskForcesClause (m := 19) fixedMasks 0 131168 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 12 (.pivot 15 (.pivot 14 (.pivot 7 (.pivot 9 (.leaf 105) (.pivot 8 (.pivot 13 (.leaf 121) (.pivot 1 (.pivot 0 (.leaf 112) (.pivot 2 (.leaf 113) (.leaf 71))) (.pivot 3 (.leaf 25) (.leaf 143)))) (.pivot 2 (.pivot 1 (.leaf 113) (.pivot 0 (.pivot 13 (.leaf 131) (.pivot 4 (.leaf 76) (.pivot 16 (.pivot 10 (.leaf 27) (.leaf 65)) (.leaf 48)))) (.leaf 21))) (.pivot 4 (.leaf 76) (.pivot 1 (.pivot 0 (.pivot 3 (.leaf 129) (.leaf 12)) (.leaf 148)) (.leaf 10)))))) (.pivot 16 (.pivot 9 (.leaf 104) (.pivot 10 (.leaf 27) (.pivot 1 (.pivot 2 (.leaf 109) (.pivot 0 (.pivot 8 (.leaf 111) (.pivot 3 (.pivot 4 (.leaf 0) (.leaf 65)) (.leaf 13))) (.pivot 3 (.pivot 4 (.pivot 13 (.leaf 36) (.leaf 71)) (.leaf 65)) (.leaf 8)))) (.pivot 2 (.pivot 0 (.pivot 8 (.leaf 20) (.pivot 3 (.pivot 4 (.leaf 133) (.leaf 65)) (.leaf 13))) (.pivot 4 (.pivot 3 (.pivot 13 (.leaf 36) (.leaf 85)) (.leaf 98)) (.leaf 65))) (.leaf 38))))) (.leaf 44))) (.pivot 4 (.pivot 13 (.pivot 7 (.pivot 8 (.leaf 121) (.pivot 3 (.leaf 125) (.pivot 10 (.pivot 16 (.leaf 27) (.leaf 48)) (.leaf 13)))) (.pivot 16 (.pivot 10 (.leaf 27) (.pivot 2 (.pivot 9 (.pivot 3 (.leaf 127) (.pivot 8 (.leaf 120) (.leaf 13))) (.leaf 78)) (.pivot 9 (.pivot 3 (.leaf 127) (.pivot 8 (.leaf 120) (.leaf 13))) (.leaf 78)))) (.leaf 44))) (.pivot 3 (.pivot 9 (.pivot 7 (.pivot 8 (.leaf 12) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 2 (.leaf 126) (.leaf 72))) (.pivot 2 (.pivot 1 (.leaf 60) (.leaf 54)) (.leaf 71)))) (.pivot 16 (.pivot 2 (.pivot 0 (.leaf 126) (.pivot 1 (.leaf 60) (.leaf 54))) (.pivot 0 (.pivot 1 (.leaf 0) (.leaf 72)) (.leaf 71))) (.leaf 44))) (.pivot 10 (.pivot 16 (.leaf 27) (.leaf 48)) (.leaf 78))) (.leaf 143))) (.leaf 73))) (.leaf 49)) (.pivot 7 (.pivot 9 (.pivot 15 (.pivot 3 (.pivot 14 (.pivot 13 (.leaf 125) (.pivot 0 (.pivot 1 (.leaf 129) (.pivot 4 (.leaf 76) (.pivot 2 (.leaf 128) (.leaf 10)))) (.pivot 2 (.pivot 4 (.leaf 76) (.pivot 1 (.leaf 60) (.leaf 81))) (.leaf 71)))) (.pivot 4 (.pivot 8 (.leaf 12) (.pivot 13 (.leaf 125) (.leaf 163))) (.leaf 73))) (.pivot 8 (.pivot 14 (.pivot 13 (.leaf 22) (.leaf 143)) (.pivot 4 (.pivot 13 (.leaf 122) (.leaf 143)) (.leaf 73))) (.leaf 100))) (.leaf 49)) (.pivot 14 (.pivot 3 (.pivot 4 (.pivot 15 (.leaf 76) (.leaf 49)) (.leaf 83)) (.pivot 8 (.pivot 1 (.pivot 13 (.pivot 15 (.pivot 0 (.leaf 54) (.pivot 2 (.leaf 192) (.leaf 8))) (.leaf 49)) (.leaf 143)) (.pivot 0 (.pivot 2 (.leaf 20) (.leaf 32)) (.leaf 117))) (.leaf 100))) (.leaf 80))) (.leaf 4))) (.pivot 12 (.pivot 15 (.pivot 4 (.pivot 3 (.pivot 7 (.pivot 10 (.pivot 8 (.leaf 15) (.pivot 14 (.leaf 76) (.pivot 9 (.leaf 99) (.leaf 37)))) (.leaf 47)) (.pivot 18 (.pivot 10 (.pivot 16 (.leaf 40) (.leaf 44)) (.leaf 47)) (.leaf 5))) (.pivot 10 (.pivot 7 (.pivot 9 (.leaf 99) (.pivot 14 (.leaf 76) (.leaf 37))) (.pivot 18 (.pivot 16 (.leaf 40) (.leaf 44)) (.leaf 5))) (.leaf 47))) (.pivot 14 (.pivot 10 (.pivot 9 (.leaf 74) (.leaf 161)) (.leaf 47)) (.leaf 73))) (.leaf 49)) (.pivot 7 (.pivot 16 (.pivot 3 (.pivot 15 (.pivot 9 (.pivot 13 (.leaf 125) (.pivot 8 (.pivot 4 (.leaf 12) (.pivot 10 (.leaf 15) (.leaf 47))) (.leaf 94))) (.pivot 14 (.pivot 4 (.leaf 76) (.leaf 83)) (.leaf 37))) (.leaf 49)) (.pivot 8 (.pivot 9 (.pivot 15 (.pivot 13 (.pivot 14 (.leaf 22) (.pivot 4 (.leaf 122) (.leaf 73))) (.leaf 143)) (.leaf 49)) (.pivot 14 (.pivot 4 (.pivot 15 (.leaf 76) (.leaf 49)) (.leaf 83)) (.leaf 37))) (.leaf 77))) (.leaf 24)) (.leaf 2)))) 0 131168 (by decide +kernel)

#print axioms forces_003417
#print axioms forces_003013
#print axioms forces_002213
#print axioms forces_003681
#print axioms forces_004122

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003680 : MaskForcesClause (m := 19) fixedMasks 0 131104 := by
  exact mask_tree_join 6 forces_003681 forces_004122
theorem forces_002212 : MaskForcesClause (m := 19) fixedMasks 0 131072 := by
  exact mask_tree_join 5 forces_002213 forces_003680
theorem forces_000000 : MaskForcesClause (m := 19) fixedMasks 0 0 := by
  exact mask_tree_join 17 forces_000001 forces_002212

#print axioms forces_003680
#print axioms forces_002212
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1824, 1984, 1888, 1280, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 136, 257, 258, 264, 292, 304, 513, 514, 516, 584, 592, 1025, 1026, 1060, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [36, 272, 288, 1032, 1040, 1056, 1088], [130], [257], [513], [260, 272, 288], [258], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨6358, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6368, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135373, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135392, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264416, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393440, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135328, ⟨[(3,6), (4,6), (3,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨45, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨264352, ⟨[(3,6), (4,6), (3,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨54, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨393376, ⟨[(3,6), (4,6), (3,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨792, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1352, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨814, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨34184, ⟨[(2,5), (4,5), (0,8), (4,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1381, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨34213, ⟨[(2,5), (4,5), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨234757, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨492805, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2309, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨25344, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨6600, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨71776, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4488, ⟨[(0,8), (4,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106032, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨105472, ⟨[(2,5), (4,5), (3,6), (4,6), (2,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27141, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨200800, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨160261, ⟨[(3,6), (4,6), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨27176, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨135686, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨160296, ⟨[(3,6), (4,6), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2355, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨72768, ⟨[(2,5), (4,5), (3,6), (4,6), (2,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24600, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨150016, ⟨[(1,9), (3,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1638, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨34470, ⟨[(2,5), (4,5), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103424, ⟨[(2,5), (4,5), (2,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24622, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨5312, ⟨[(2,5), (4,5), (2,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164000, ⟨[(2,5), (4,5), (3,8), (4,8), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196768, ⟨[(3,8), (4,8), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨29384, ⟨[(2,5), (4,5), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨94792, ⟨[(2,5), (4,5), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3168, ⟨[(2,8), (3,8), (2,9), (3,9)], [260, 272, 288]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196704, ⟨[(2,5), (4,5), (2,8), (3,8), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163936, ⟨[(2,8), (3,8), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198995, ⟨[(2,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34443, ⟨[(2,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨199744, ⟨[(2,5), (4,5), (2,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4747, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24579, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨196694, ⟨[(2,5), (4,5), (1,7), (3,7), (1,8), (2,8), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163926, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3158, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨26184, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨59016, ⟨[(2,5), (4,5), (0,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2566, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨41032, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨166912, ⟨[(2,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6864, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199248, ⟨[(2,5), (4,5), (1,8), (2,8), (1,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨166480, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨151760, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨82000, ⟨[(2,5), (4,5), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨49232, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨150608, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨139269, ⟨[(0,7), (3,7), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147462, ⟨[(1,7), (3,7), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨147504, ⟨[(1,8), (3,8), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50688, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨168960, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49296, ⟨[(2,5), (4,5), (1,8), (4,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2344, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨149088, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨71766, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨152064, ⟨[(3,6), (4,6), (1,9), (4,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨139315, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨72008, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135728, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2334, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨140899, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨69960, ⟨[(2,5), (4,5), (0,8), (2,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49992, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49254, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨141827, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49227, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨142419, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41043, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨31120, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨141568, ⟨[(0,9), (3,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨149763, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166227, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1363, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1611, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨34448, ⟨[(2,5), (4,5), (1,8), (4,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨135464, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨72272, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨492840, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨281088, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨88576, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨55936, ⟨[(2,5), (4,5), (3,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41808, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨493104, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨280582, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨88070, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨280835, ⟨[(3,6), (4,6), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨88323, ⟨[(3,6), (4,6), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55683, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨55430, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨493099, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨278736, ⟨[(2,5), (4,5), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨493062, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135723, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨6611, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨72019, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨112896, ⟨[(2,5), (4,5), (3,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨47488, ⟨[(2,5), (4,5), (3,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41872, ⟨[(2,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨3149, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨6349, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41096, ⟨[(2,5), (4,5), (0,8), (4,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2589, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨113176, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51853, ⟨[(2,5), (4,5), (0,7), (3,7), (0,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨49291, ⟨[(2,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨112645, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨47237, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨71757, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨120861, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨42240, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨43360, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260, 272, 288]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44037, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨41061, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨52272, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨394950, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨280624, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393366, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297056, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨139304, ⟨[(0,8), (3,8), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166216, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨149784, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨147485, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163917, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨821, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨4838, ⟨[(2,5), (4,5), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41830, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨198984, ⟨[(2,5), (4,5), (0,8), (2,8), (0,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨142408, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨150603, ⟨[(0,7), (1,7), (0,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4581, ⟨[(2,5), (4,5), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨69989, ⟨[(2,5), (4,5), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨73864, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨50021, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨139294, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨141848, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨143896, ⟨[(3,6), (4,6), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2608, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨393357, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨143616, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135454, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨401555, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨135429, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨409744, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨151832, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2603, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨148821, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨148229, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨475976, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨82760, ⟨[(2,5), (4,5), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨149069, ⟨[(0,7), (3,7), (0,8), (2,8), (1,9), (2,9), (1,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨166280, ⟨[(2,5), (4,5), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26213, ⟨[(0,7), (3,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨166539, ⟨[(2,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25936, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨25958, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨24629, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨140038, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨168523, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26928, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164686, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨143560, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨166475, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197461, ⟨[(2,5), (4,5), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨402384, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨74576, ⟨[(2,5), (4,5), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨164693, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6304, ⟨[(3,6), (4,6), (3,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26886, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AikjALpLAEwNABXXAAuZAAHPAAAEAAJhAAAwAAdHAAMRAACaAAUTAAPdAABKAARJAACmAATfAABiAACYAAWfAABiAAYbAAEeAAcdAAbJAACSAAD0AAAsAAffAABiAAlTAAidAABKAAkJAACmAACYAAtbAAoRAAC8AAsJAArVAABeAAAeAAAYAAD6AAwfAABiAA4JAAzdAACSAA1VAABeAA3TAAFCAACUABGHAA7VAABeABBPAA-lAAAKABAhAABYAABQABFTABEdAABKAACYAADGABOPABJlAAAKABLVAABeABNhAABYAABQABQVAABeABWRABVdABUTAABKAADGAACYAAAeACbZABaPAAAIAB0TABddAACgABvHABgRAADIABmDABjBAADqABlFAABAAAAoABobAAEeABqfAABiABuBABtFAAAQAAGAAABsABxJAACmABzfAABiAACYAB2fAABiACCHAB5RAADIAB_dAB8JAACSAB-bAAEeAAD0ACBbAAEeAAAsACKdACFJAACSACJRACIbAAFGAAD6AAAYACabACTBACOFAACOACSJACRDAACiAAB4AACYACZDACYJACXFAAAUAAEAAACYAAECAAD6ACdfAABiADhdACgJAACSADEbACjHAAEeACpTACmVAACcACohAABgAAA2AC3PACshAABYACyFACvBAACOACxDAACQAAAAAC2BAC1DAABsAAB4AAD8ADDRAC-BAC7FAACOAC9DAABsAAB4ADCDADBFAACQAAD8AAAAAAAYADYPADHhAABYADXVADQFADLTAACcADPHADORAAAaAADwAAD-ADSTAACcADWHADVRAAAaAADwAAD-AAA2ADgRADfHADcVAAAaADehAABgAAA2AAD6AADyAELPADkhAABYAEKTAEJVAD4DADpFAABMADxBADsJAACCADuHAADEADwbAACqAABIAD3RAD0HAAAaAD2JAACCAAEKAAAoAEIFAEBBAD8HAAAQAD-JAACCAEAbAACOAABIAEHRAEEHAAAaAEGJAACCAAAAAADeAADaAAA2AADQAEvTAEkRAEXFAEWJAERDAAAUAETBAAEoAEVHAAAYAAECAACYAEjDAEaBAAAqAEibAEhJAEehAABgAEgVAACCAAA2AACYAAEGAADiAEubAEpDAEoHAAEeAAAyAEtBAEsFAACOAADiAADgAADyAADSAH8JAGFHAE0dAACSAFYTAE3ZAACmAE5XAAFCAFDPAE8bAAEeAE-fAABWAFAhAABYAFCRAAAYAADwAFLDAFGFAAAUAFIBAAAAAFKRAAAYAAAoAFTFAFOBAAAQAFQRAAAYAFSbAAEeAABsAFVRAAAYAFXbAAEeAAGAAFkPAFbbAAEeAFjRAFeXAACaAFgZAAAOAFihAABYAADQAAAsAFqXAFnRAACaAFpbAAEeAAAsAFwZAFtbAAEeAFvRAADIAAAsAF6DAFzbAAEeAF5fAF2BAAAAAF4FAAAUAAA4AADSAGEFAF9BAAAQAGDRAGCVAGBbAAEeAABsAABUAAAqAAB4AGtPAGIdAACSAGeTAGLZAAAOAGNXAAFCAGPhAABYAGdRAGSfAABWAGYFAGVDAAAUAGXBAAEoAAC0AGcBAGbDAAAqAADaAAEIAACkAGqRAGlXAGibAAC8AGkfAABWAAB6AGnZAAAOAGphAABYAADQAGsfAABWAACuAG_ZAGwTAACmAGydAACSAG6bAG1RAAFGAG5fAG4VAACWAAAaAACuAG-fAG9VAACWAAB0AAB6AHJXAHCdAACSAHGbAHFRAAC8AAAyAHITAAFCAABaAH7RAHMdAACSAHsTAHfFAHYbAHRBAACOAHTDAAAUAHXfAHWVAAEMAABUAAC0AHefAHbBAAEoAHdDAAAUAABsAAB6AHrBAHiDAAAqAHqfAHpVAHohAHnlAADWAADYAADaAABUAADiAAD4AH6bAH1BAH0VAHxFAACOAHzDAACiAAB4AABUAH5DAH4FAAAUAAD4AABqAABaAAAuAJIPAIlHAIAZAAAOAICfAABWAIEhAABYAIOXAINdAIITAABKAIKRAACaAIMbAAEeAADUAACIAIkVAIjdAISbAAEeAIaFAIZRAIWBAAAQAIYDAACQAAC4AADwAIiRAIhDAIgBAIfTAAAqAADKAAEEAACeAADwAACIAAA2AInZAAAOAIphAABYAI7XAI6dAI5RAIuTAABKAIwfAABWAI0DAIzbAAC8AAB6AI4BAI3bAAC8AAB6AAAAAACsAACIAJHRAJGdAJFVAJETAJBfAABWAJDbAAAsAAB6AADKAABGAACIAACkAKqHAJ5dAJoTAJNXAABKAJPZAACgAJbFAJSbAAEeAJaVAJVDAACQAJXBAAAQAJZfAACUAAC4AABUAJnVAJebAAEeAJgfAACUAJmBAJlDAJkRAAAqAADyAAACAAEGAABUAJuRAJrXAACaAJtZAADIAAB-AJwbAAEeAJ4fAJ3VAJ0XAAB8AJ2ZAACWAAB-AACCAADUAKpfAKCXAJ9RAACaAJ_VAAB8AKBbAAEeAAFkAKQZAKFRAADIAKHbAAEeAKPTAKMDAKLVAACWAAFkAKOVAACWAAFkAAAsAKoTAKfDAKcRAKbVAKWbAAEMAKahAKZlAADMAADmAACIAABUAKebAAEeAAC6AKnFAKiBAAAQAKmRAKlbAAEeAABsAADsAAACAAB-AACKALQdAK9TAKuXAABKAKwZAACgAK8RAKzbAAAsAK7fAK4FAK3VAACUAABUAK6VAACUAABUAAB6AAAuALPRALGXALBbAAC8ALFfALEVAAB8AACCAAB6ALOZALNVALKbAAFGALMfAACWAAB6AACCAAB-AAAYALofALjRALibALVXAAC8ALXZAAFGALhTALcFALbVAAEMAABUALgDALfBAAAqAAD4AAACAAB-AABIALnZALmVAACWAAAaAAAyAACKAWFXAPydALtTAABKANRRAMoHAMRNALyJAAEiAL0fAAEgAMEZAL3hAACkAL5PAAAuAMBFAL8BAAAoAL-bAAC8AMAVAAAaAADGAMDVAAAaAADGAMGVAAAaAMMDAMJBAAC-AMLhAAEuAABQAMQFAMPhAAEuAABQAAAUAMTJAAEiAMVbAAC8AMfDAMYBAAC-AMeVAMbfAAB8AMdFAACQAAESAACCAMnVAMifAAB8AMmFAMlBAAAoAAC4AAAUAACCAMuDAMrBAAC-AMtFAACQAAAQAMwbAAC8ANINANDJAM-PAM1VAACMAM3fAACKAM5lAADmAM7ZAACGAM9hAACIAABQANAVAACMANCfAACKAAD6ANHBANGFAAAoAAAUAAAAANQfANLVAAB8ANPBANOFAAAoAABMAADEAAB6AOpJAN4NANVVAACMANXfAACKANrPANiFANbDAACQANhBANeHAAEkANgbAACOAAEMAAAqANqbANlHAABIANpBANoDAABsAAAcAAAQAAEMAN3HANyFANvDAACQANxBAAEkAAAqAN2BAN1DAAAAAABOAAAiAAAeAOIFAN7DAACQAN_HAN-BAAEkAAAqAOHVAOCfAAB8AOGbAOFBAACOAAAqAAB6AAAaAOeHAOTfAOMPAACYAOOVAAB8AOSBAORDAAAAAABMAAAgAOZBAOWDAAAAAOYbAABIAAEsAOdVAOcbAABIAAESAAAgAOoVAOhfAAB8AOnbAOmBAOlDAABsAAAcAAAQAAB6AAAaAPNFAO8VAOtfAAB8AO7HAO0NAOxBAAD2AOzDAACQAAAqAO6bAO3DAACQAO5BAACOAAAqAADUAAAYAPMHAO_DAACQAPLNAPKBAPDfAAEmAPJPAPGZAAAGAPIbAACOAAEMAADGAAAqAACCAAAYAPfVAPeHAPRfAAB8APXNAPWBAPVDAAEyAAAUAAEoAPdbAPcBAPbDAABsAAAUAAEoAADUAAAYAPxNAPwHAPnfAPmBAPlDAAC0AAAUAAEoAPvPAPubAPtBAPsDAABsAAAUAAEoAAEMAADGAAAYAACCATgNARlHAQkRAP3fAAEgAQRZAP6hAACkAP8PAAAuAQQJAP_bAAC8AQHDAQCFAACoAQETAAAYAQGVAAAaAACUAQPBAQKFAAAoAQMTAAAYAQOVAAAaAABOAABsAACYAQTVAAAaAQjTAQWJAAAYAQYbAAC8AQeBAQbFAAAoAQdDAAAqAAAUAQiDAQhFAAB4AAFoAABsAACUAQ-bAQnfAAB6AQpVAAEwAQ9TAQsJAAE-AQ8PAQ1FAQwBAACOAQyZAAFyAQ0hAAE4AABQAQ7DAQ4ZAAFyAQ6hAAE4AABQAAAUAACYAACUARkTARRVARCJAACCARKBARFfAAB8ARHFAAD2ARJDAADEAAAUARMfAAB8ARQDARPFAAB4AAFoAABsARVJARUfAACEAAEMARdFARcfARZBAAEmARbDAAB4AABsAAEMARjfARiBARhDAAF0AAAUAAFoAAEMAAAsATHJASMTARpVAACCAR3RARsbAAC8ARyDARvFAAB4ARxBAAAqAAAQAR2BAR1FAAAoAABSAABsAR5fAACEASLPASEFAR9DAAB4AR_ZAAB-ASDbASChAACAAABQAAEMASKbASHZAAB-ASJhAACAAABQAAEMAAAeASmVASXDASQFAAByASWBASTRAADCASVbAAC2AAAsAAAQASfbASaRAAC8ASeBASdFAACOAAAcAAAqASlBASkRASjFAAAoAABSAAAsAABsAS2RASpbAAC8ASxDASwfAStFAABwASvBAADAAAAQAACUAS1BAS0FAAAoAABSAABsATGfAS_DAS6FAABwAS-bAS9BAAC4AAAQAAAsATFBATEbATDFAACOAAAcAAAsAAAqAACUATfbATKRAAC8ATeTATRFATODAAB4ATQBAACOAAAAATZVATUfAAB8ATYBATXDAACyAAAUAAAQATdBATcDAACyAAAUAAAQAAAYAABIAUibATjRAAC8AUPHAT6JATnTAAE-ATtFATqBAACOATsDAAE8AAAqAT1fATwVAAB8AT0BATzDAAAAAABMAAAgAT5BAT4DAAAAAACwAAE6AUOfAT9VAAB8AT_PAAD6AUHFAUCBAACOAUGDAUFTAAB4AACCAADCAUNBAUMDAULTAACyAACCAAAUAAAgAACKAUhVAUSfAAB8AUgTAUZDAUWFAAB4AUYBAACyAAAQAUfBAUeJAUdFAACOAACwAACKAAC0AACuAAAaAVufAUlVAAB8AVdHAVMRAU7JAUyDAUrFAACoAUtBAAAAAUvPAAFeAUxTAAAYAAFgAU6BAU1FAAAoAU3PAAFeAU5TAAAYAABMAABsAU9PAAFeAVFFAVABAAAoAVEDAVDTAAB4AACCAABsAVLDAVKBAVJTAAAqAACCAAFoAAAUAVcJAVVBAVQDAAAAAVUFAVTTAAD8AAAsAAFmAVbFAVaDAVZTAAB4AAAsAABsAAAgAAFkAVtTAVsRAVlFAViDAAB4AVkBAAAoAABsAVrJAVqBAVpDAAAqAABSAAAQAABIAAAaAAB0AWEHAWDJAV-FAV3RAV0DAACoAV2BAAAoAABsAV9TAV6DAAB4AV8BAAD8AABsAAAsAWCBAWBDAAAAAACwAAESAACKAAB6AdxNAbMJAX1dAWyHAWXPAWMbAABIAWOfAACKAWQZAACGAWShAACIAWWVAWVRAAAaAADwAAA2AWdRAWaTAAAYAWcZAAFQAAF-AWffAACKAWhbAABIAWxZAWqFAWlDAACQAWnTAACgAWpBAAEkAAAqAWwBAWtTAACgAWvDAAAAAAB4AAAoAADyAXiPAW1fAACKAXhRAXKTAW5ZAACGAW7bAAAsAXDFAW-DAACQAXAVAACCAXChAACIAAA2AXJBAXGVAACCAXIhAACIAAA2AAAQAXWFAXNDAACQAXPZAACGAXVBAXSVAAFUAXUhAACIAAA2AAFSAXYZAACGAXgBAXfDAXcVAADCAXehAACIAAA2AAB4AAAQAACaAX0RAXxbAXmTAAAsAXsDAXpBAABsAXrFAACQAAAQAXwBAXvFAACOAAB4AAFSAXzfAACKAAD6AACaAZlTAY2RAX5HAAAYAYRbAX8fAADUAYIFAX_DAAFqAYBZAAFGAYHPAYEhAAF6AYGVAACCAAA2AAF-AYKZAAFGAYQPAYNhAAF6AYPVAACCAAA2AAF-AYxFAYiDAYfPAYWVAACCAYYBAAAqAYaZAABAAYcfAABwAYehAABuAAA2AYhfAABwAAD6AYwBAYtPAYmVAACCAYoZAAFMAYqfAAF8AYshAAF2AAA2AYvfAAF8AAD6AABsAY1DAY0BAAAqAAAQAABSAZkHAZHDAY6BAAAAAZGFAY9ZAABAAY_fAABwAZFPAZCVAACCAZEhAABuAAA2AAF-AAAoAZTbAZKZAAFAAZSPAZNfAAB6AZPhAAE4AZRVAACCAAA2AAF-AZjBAZiFAZbPAZYVAACCAZafAAEmAAEMAZdfAAEmAZhZAZgVAACCAAEMAADyAAGAAABsAACaAatHAaIZAZ3RAZqbAAFGAZwFAZtBAAFMAZvDAAFIAABsAZyVAAAaAZ2DAZ1BAAAAAAA4AAB4AaHbAZ6PAAFyAaCDAZ9fAAB6AZ_FAAE8AaBBAAAAAAAoAaGFAaFBAACOAAAqAAB4AAAsAaYfAaRDAaMbAAB6AaOFAABwAaQBAAAAAAA4AaTbAAB6AaXFAaWBAAEmAABsAAB4AasPAarhAaiDAadFAABuAafBAAAAAahbAAE4AAA4AakbAAE4AaqRAapFAaoVAAAaAACUAAB4AAAsAADQAADSAbFDAbEbAazZAayRAAFGAACaAbDPAa6FAa3fAABwAa5hAABuAADQAbCBAa9fAAC4AbBVAbARAADCAACaAACUAAAQAAF-AAA-AbLFAbKBAbJbAACOAAA-AAFSAAB4AdwTAcZdAcGHAbRZAACgAbZRAbUfAACuAbWVAAAaAbYhAAFaAAA2AbpfAbgBAbdDAAC0AbfFAAEmAAAUAboPAbjbAAB6AbnDAbmFAACQAAAoAABEAAF-Ab3bAbyBAbtVAAB0AbxhAbwPAAE4AAF-AAA2Ab2FAb1DAACQAABEAAAoAcFPAcEVAb_FAb8BAAFcAb-DAACQAABEAcDBAcCDAADEAAAUAAAoAAEMAADyAcYRAcJZAACgAcTFAcMbAAAsAcSPAcPDAACQAcRBAAFWAAAAAAF-AcXBAcWDAAAqAAAUAAAQAACaAdTRAdCHAcxZAcePAAAyAcwfAcnFAciBAAEmAckbAAB6AcmDAABAAABsAcpVAAAaAcvDAcsBAAAqAcubAAB6AAFoAAAUAACYAc_fAc0bAAB6Ac6DAc3BAAAqAc5FAAFwAAFoAc-FAc9BAAEmAABsAAAUAdBVAAAaAAEUAdSbAdLFAdGZAAFGAdIDAAFqAdKBAACOAAAAAdRDAdOZAAFGAdQBAAAqAAAQAAAUAABIAdvbAduHAdrPAdYfAAB6AdaZAAFyAdiBAddFAACOAdhDAdgVAADEAAEUAAAUAdqDAdpVAdoFAdnlAAEWAAEYAAAoAAEUAABEAdtfAAB6AACYAACaAAFuAAFCAfjZAeuRAeFTAd2dAACgAeAJAd5HAAAYAd7bAAFGAd_fAd-VAACWAABeAAB6AeEfAeDVAACWAABeAACKAetJAekHAeJdAAFQAeXFAeMPAAAyAeWlAeVVAeQBAAFMAeSbAAFGAeUDAAFIAABsAABeAAAKAejVAeafAACWAeilAehDAeebAAFGAegBAAAAAAA4AAB4AADOAABeAembAAFGAesdAerfAeqVAACWAABeAAB6AAA-AAFCAfATAexdAACgAe7JAe6HAe1bAAFAAe5fAe4VAACWAABeAAEOAACaAe_fAe-VAACWAABeAACKAfiJAfhHAfWFAfNdAfGbAABIAfMfAfJPAACYAfLVAACWAABeAAEOAfVbAfUlAfRBAACOAfTDAAE8AAAqAADOAAAsAfafAfZVAACWAABeAfgbAffDAfeBAAAAAAAoAAB4AAEOAACaAAFCAijPAheJAgXHAf-fAfpdAACYAfrbAAD6AfvTAfuVAADGAABeAf5FAf4hAf3lAf0BAAFEAf2DAAEaAABsAADOAAAwAf9DAf8BAAAAAAA4AAB4AgWhAgBbAAE4AgNFAgMlAgFdAAFOAgLRAgIBAAFEAgKDAAEaAABsAAEOAAEcAgVRAgUBAgRDAAAAAgTTAAAYAAB4AAESAAEOAAAwAhdRAgydAgbfAACYAgnFAgeDAACQAgmVAglbAgiBAACOAgkTAAAsAAFSAAB6AABeAgxBAgwVAgvbAgsDAABsAguTAAAsAAB4AAB6AABeAAAQAhITAg3fAg2VAADGAABeAhDFAhCVAg9DAg8bAAFqAAB6AhBBAhAbAACOAAB6AAC0AABeAhHBAhGDAAAqAACwAAAQAhcbAhbVAhSFAhRlAhOBAACOAhQDAAEaAAFSAADOAhaDAhZhAhYlAhXBAAFKAAAQAADOAAAwAAB4AABeAAA-AACaAiihAiDHAhibAAE4Ah8dAh7VAhofAhnTAACUAAFCAhyFAhxRAhuBAhtTAAFWAAFCAhwDAACQAAC4AAEOAh6RAh5DAh4BAh3TAAAqAAFCAAESAAAUAAEOAABeAiCRAiBfAiAVAAAeAABeAACKAAFuAihRAigTAiTdAiOFAiJbAAAsAiNfAiMVAACUAABeAAB6AiSBAiRDAAAqAAAUAAAQAiffAiaFAiZbAiYVAAEMAABeAABIAieDAidBAAAqAAAQAAAUAACKAAFCAACaAAAwAAAEA5gLAvFXAnaNAlpZAiqPAAAEAjwJAithAAAwAjNHAiwRAACaAiyTAAFCAjAdAi1fAACKAi7FAi4DAAAUAi6BAAAQAAAqAi9bAABIAi_VAABeAAEMAjGFAjDBAAAQAjFDAAAUAAAqAjMbAjJfAAB6AjLVAABeAACUAAAsAjvbAjWdAjRRAAFuAjTfAACKAjVVAABeAAAeAjYVAABeAjsfAjjFAjcRAAEOAjeDAAAUAjgBAAESAjiTAAFCAAAqAjlRAAEOAjpBAjoDAAC4AACQAjrTAAFCAAFWAjuTAAFCAACUAAE4Ak4HAjzRAACaAkfdAkKTAj3bAAA-Aj5VAABeAkDFAj8DAAB4Aj-hAAAwAkAlAADOAkCBAAAQAAFKAkFlAADOAkJBAkIDAAFSAAEaAACOAkcfAkRFAkOBAAAQAkQDAACwAAAqAkTVAABeAkZDAkWBAAC0AkYbAAB6AACOAkbbAAB6AAFqAkeVAABeAADGAk3fAksFAkjBAAAQAklVAABeAknbAAB6AkrDAkqTAAB4AAAsAABsAk2DAkvVAABeAkxbAAB6Ak1BAk0TAAFSAAAsAACOAACQAACYAlSfAk7hAAAwAlRbAlGFAk_RAAEOAlBBAAESAlFDAlETAAB4AAAYAAAAAlIlAAEcAlQdAlLRAAEOAlPBAlODAABsAAEaAAFEAAFOAAE4AlodAlnbAlkTAlbFAlYDAAB4AlaBAAA4AAAAAldhAAAwAlflAADOAljBAliDAABsAAEaAAFEAlmVAABeAADGAAD6AACYAmfRAmOTAltJAAFCAlvHAACaAl7FAl4fAlzbAAEOAl1DAAB4Al3BAAAoAAAAAl6VAABeAACWAmFdAl-bAAAsAmAlAADOAmEBAmDDAAAqAAE8AACOAmNbAmIfAAEOAmMPAmLVAABeAACWAACYAABIAmedAmVJAmSfAACKAmUVAABeAACWAmXHAACaAmdbAmafAAEOAmcVAABeAACWAAFAAACgAnJTAmiJAAFCAmsHAmrbAmmdAAA-AmofAAB6AmqVAABeAACWAAFGAnIdAm7FAmwVAABeAm6fAmzlAADOAm1DAAB4Am5bAm4BAAA4AAAAAAFGAACWAnHPAm-lAAAKAnAVAABeAnGBAnFbAnEDAABsAAFIAAFGAAFMAAAyAAFQAnZdAnQJAnNfAACKAnPVAABeAACWAnYHAnXbAnUfAAB6AnWVAABeAACWAAFGAAAYAACgAqAJAndTAAFCAo1dAn8RAnhbAAFuAnjHAACaAnnPAnmfAACYAAB6An7fAn6ZAnzBAnsDAABEAnuVAAEUAnwFAAAoAnylAAEYAAEWAn5FAn2DAAAUAn4VAAEUAADEAACOAAFyAAB6AoOHAn_bAABIAoHFAoCDAAAUAoGZAoFBAAAQAAAqAAFGAoNZAoMDAoLBAAAAAACOAAFqAAFGAogZAoTfAoSVAAEUAAAaAofbAoaDAoXFAAAUAoZBAABsAAEmAoeBAodFAAFoAAFwAAAqAAB6Ao0PAojfAACYAotFAosVAonDAAAUAorBAoqbAAFoAAB6AAAqAAAaAozBAoybAoxDAABsAABAAAB6AAEmAAAyApJHAo4RAACaApIZAo_FAo8BAAAQAo-DAAAUAAAqApHbApCPAAF-ApGDApFBAAAAAAFWAACQAAAsAACgAp_ZAp4RAppfApcbApPPAADyApRVAAEMApXFApUBAAAoApWDAAAUAADEApbBApaDAABEAACQAAFcApiBApfFAAAoAphDAABEAACQApoVAplhAAA2ApnPAAF-AAE4AAB0ApzBApsPAAF-ApybApvDAABEApxFAAAoAACQAAB6Ap3DAp2FAAAUAAEmAAC0Ap-fAp9VAp8hAAA2AAFaAAAaAACuAACgAtYdArpTAqiHAqLDAqGFAAB4AqIBAAFSAqKbAAA-AACOAqNbAAA-AqfZAqQPAAF-AqaFAqTBAAAQAqZfAqWVAACUAqYRAACaAADCAAC4AqefAqdhAADQAABuAABwAqhRAACaAAFGArIZAq5fAqmPAADSAqohAADQAqyDAqxbAqsRAAAsAquFAAB4AqwVAACUAAAaAAE4Aq4FAq3BAq2bAAA4AAE4AAAAAABuArBDArAbAq9FAAB4Aq_BAABsAAEmAAB6ArHbArGFArFBAAA4AAAAAABwAAB6AraRArLbAAAsArZPArSDArPFAAB4ArRBAAAqAACOArYfArXFArWBAAAoAAAAAAE8AAB6AAFyArobArjFAriVArfDAAB4ArhBAAA4AAAAAAAaArnBArmDAABsAAFIAAFMAAFGAsZRArsHAACaAsKDAr_bArwBAABsAryFAAGAAr6PAr5fAr2ZAADyAr4VAAEMAACCAAEmAr-VAr9fAAEMAAEmAACCAsJZAsCPAAF-AsIfAsHhAsGVAAA2AACCAAE4AAB6AAFAAsYBAsNFAAAoAsXZAsWfAsRPAAF-AsVVAsUhAAA2AABuAACCAABwAABAAAAAAtXHAtAbAshFAseDAABSAsgBAAAQAAAqAsxDAskBAABsAsoPAsnfAAD6AAF8AswVAsvZAsufAsthAAA2AAF2AAF8AAFMAACCAs1PAs0fAAD6AABwAs_VAs-BAs9ZAs8fAs7hAAA2AABuAABwAABAAAAqAACCAtWfAtLFAtKZAtFPAAF-AtJhAtIVAAA2AACCAAF6AAFGAtVDAtUZAtPPAAF-AtThAtSVAAA2AACCAAF6AAFGAAFqAADUAAAYAucHAttPAtcRAACaAtgbAtffAAD6AACKAtsTAtnDAtkBAAFSAtmFAAB4AACOAtrBAtqFAAAQAACQAABsAAAsAubfAtwRAACaAuITAt9FAt8ZAt1BAAAQAt3DAAB4At7VAt6hAAA2AACIAADCAACGAuHDAuGZAuBBAAFSAuFVAuEhAAA2AACIAAFUAACGAACQAuaZAuZbAuSFAuNBAAAQAuRVAuQhAAA2AACIAACCAuYDAuXVAuWhAAA2AACIAACCAACQAAAsAACGAACKAu4PAuzRAuyfAuxbAuiZAADyAuqFAulBAAAoAupTAuoDAAB4AAAAAACgAuwDAuvTAuuBAAAqAAEkAACgAACQAABIAACKAu3TAu2ZAAF-AAFQAAAYAvEbAvDfAvCZAvBhAu-VAAA2AvARAADwAAAaAACIAACGAACKAABIA1ZdAxsNAwrbAvgfAvLHAAB6AvNJAACKAvTFAvQBAAESAvSDAACwAAAAAvbRAvWTAAAsAvaDAvZBAABsAAD8AAB4AvfDAveBAABsAAAoAACoAwqVAvzHAvkTAAB0AvmRAAAaAvuFAvpJAABIAvrBAAAQAvtDAABSAAAqAvyDAvxBAABsAAAoAAB4AwFRAv2JAAFkAv-BAv5FAAAgAv7DAABsAv9TAAAsAAB4AwEDAwBFAAFmAwDTAAAsAAD8AAAAAwXJAwWPAwPFAwKDAAAUAwMBAAFoAwOTAACCAAAqAwVBAwSDAABsAwUTAACCAAB4AAAoAAFeAwhDAwaBAABsAwgFAwfPAweTAABMAAAYAAFeAAAoAwpFAwoBAwnPAwmTAAFgAAAYAAFeAAAAAACoAAB8AxrRAxAHAwvVAAAaAw_fAwyTAACuAw6DAw1BAAC0Aw3JAACKAw5FAACwAACOAw-FAw9BAAAQAACyAAB4AAB8AxWJAxDfAACKAxVVAxUPAxNFAxIBAAAgAxKDAAAUAxMTAACCAACyAxTBAxQDAADCAxSTAACCAAB4AACOAAD6AAB8AxqTAxlFAxefAxbBAAE6AxdDAACwAAAAAxkVAxhBAAAgAxjDAABMAAAAAAB8AxpBAxoDAAAqAAE8AACOAAE-AAC8AzoHAyHJAxwbAABIAyGRAxzTAAAYAyBFAx6VAx3BAAAQAx5DAAAUAACyAyAfAx9BAAAQAx_DAAAUAACyAAB8AyFDAyEBAAAAAACOAAB4AAC8AzDTAyqVAybRAyMfAACUAyUDAyPBAAAqAyRbAAAsAyTFAAAcAACOAyaFAyXbAAAsAyZBAAAQAAC4AABwAypbAyiDAyfBAABsAyhFAABSAAAoAykfAACUAyoFAynBAAAQAADAAABwAAC8Ay6DAyzbAyuBAABsAywRAAAsAyyFAABSAAAoAy5RAy2BAAAqAy4FAAAcAACOAAC8AzCFAy9BAAAQAzBRAzAbAAAsAAC2AADCAAByAznVAzaRAzZfAzIPAAAeAzQFAzLbAAEMAzPZAzOhAABQAACAAAB-AzYDAzXZAzUbAAEMAzWhAABQAACAAAB-AAB4AACEAzmbAzhDAzeBAABsAzgFAABSAAAoAzlFAzkBAAAQAAAqAAB4AAC8AACCA0qRA0RbAzsTAAAsA0AVAz9JAz2FAzxfAAEMAzzBAAFoAz1DAAAUAAF0Az4fAAEMAz8BAz7DAABsAAB4AAEmAz_fAAEMAACEA0QJA0JBA0IfA0FDAABsA0HFAAFoAAB4AAB8A0PfA0OFA0NDAAAUAADEAAD2AAB8AACCA0pfA0oVA0VTAACUA0nJA0YPAACYA0gFA0bDAAAUA0fZA0ehAABQAAE4AAFyA0mBA0lZA0khAABQAAE4AAFyAACOAAE-AAEwAAB6A1YfA0_ZA0-VA0vTAACUA09JA08bA03BA00DAABsA02FAAFoAAB4A07FA06DAAAUAAAqAAAoAAC8AAAYAAAaA1XhA1WPA1DJAACYA1VbA1ODA1HBAABsA1NFA1MTA1LVAABOAAAaAAAYAAAoA1UFA1TTA1SVAACUAAAaAAAYAACoAAC8AAAuAACkAAEgA5fTA38RA2lJA2CFA1xVA1gNAACCA1iHAAAYA1sfA1lPAADGA1nbAAEMA1pBAAEoA1rDAAAUAABsA1uBAAEoA1wDAAAUAAC0A1zHAAAYA2BfA18NA13bAADUA15BAAEoA17DAAAUAABsA1-BAAEoA2ADAAAUAAEyAAB8A2UVA2FHAAAYA2TDA2INAACCA2KBAAAqA2SfA2NPAADGA2RZA2QbAAEMAACOAAAGAAEmAACQA2kfA2XHAAAYA2fNA2abAADUA2eDA2dBAAAqAACOAACQA2jBA2iDAAAqAACQAAD2AAB8A3XNA3IFA2zHA2qVAAAaA2yfA2tbAAB6A2vBAAAQA2xDAAAcAABsAAB8A2_fA26BA23VAAAgA25bAAESAABIA2-DA29bAAEsAABIAAAAA3HPA3GVA3DBAAAgA3FDAABMAAAAAAB8AACYA3WDA3THA3MVAAAaA3SfA3PbAAB6A3RBAAAqAACOAAB8A3VBAAAqAAEkAACQA37VA36fA3nPA3cHAAAeA3iFA3fBAAAiA3hDAABOAAAAA3mDA3lBAAAqAAEkAACQA3xFA3qbAAEMA3wHA3tBAAAQA3vDAAAcAABsAABIA35DA30BAAAqA34HA33bAAEMAACOAAEkAACQAACKAACMA4mHA4hDA4gbA4JNA4CfAAB6A4IVA4FBAADEA4HFAABMAAAoAAB8A4PJA4MBAAAAA4OFAAAUAAAoA4VPA4UVA4TfAAD6AACKAACMA4fVA4efA4dlA4cZA4bhAABQAACIAACGAADmAACKAACMAAC8A4lBA4kFAAAQAACQAAC-A4-NA49JA48bA4zDA4sVAACCA4yfA4vFAAAUA4xBAAC4AAAoAAB8A47BA42VAACCA46fA45FAAESAACQAAB8AAC-AAC8AAEiA5eJA5dfA5OZA5NVA5IDA5FFAAAUA5HhAABQAAEuA5MBA5LhAABQAAEuAAC-AAAaA5chA5bPA5UFA5TVAADGAAAaA5aBA5ZbA5YVAADGAAAaAAC8AAAoAAAuAACkAAEgAAEiAABKBAaNA9PJA8EPA6jHA5-dA5nfAACKA5tRA5qZAAAyA5sVAAAaAACWA5vbAABIA59XA58ZA5zTAAB-A55FA52DAAACA54BAAD4AAAqA57VAABUAAEMAAFGAAC8A6STA6BRAAAYA6LXA6EZAAB-A6GVAACCA6KbA6JfAAB6AACWAAFGA6RbA6OfAAB6A6QVAACCAAB8AAC8A6iXA6hZA6WRAAAuA6gbA6ZfAAB6A6dFA6cVAABUAACUA6fVAABUAACUAAAsAACgAABKA7VdA6mfAACKA7OXA7BZA6qTAAB-A60DA6tFAAACA6zBA6wRAADsA6ybAABsAAEeAAAQA64RA63bAAC6AAEeA66VAABUA7AbA69hAACIA6_lAADmAADMAAEMA7NRA7MbA7FTAAAsA7JDA7IVAAFkAACWA7LVAAFkAACWAAEeAADIA7URA7TVA7SbAAFkAAEeAAB8AACaA7nTA7iRA7hbA7afAADUA7cVAACCA7gXA7fZAAB-AACWAAB8AAEeA7mXA7lZAAB-AADIAACaA8DXA8CZA73FA7sVAABUA72bA71fA7wBAAEGA7yDAAACA70RAADyAAAqAACUAAEeA8BbA76VAABUA8ADA7_BA7-fAAC4AACUAAAQAACQAAEeAACgAABKA8oHA8nZA8mhA8VXA8KRAACkA8MdAACIA8OVAABGA8QTAADKA8UfA8TbAAB6AAAsAABWA8XdAACIA8ZRAACsA8lTA8kfA8hDA8eBAAAAA8gbAAB6AAC8A8jbAAB6AAC8AABWAABKAABYAAAOA9OZA9NfA9MhA9DXA8uVAAA2A8wdAACIA9CbA87FA80RAADwA82DAACeA84BAAEEA86TAADKAAAqA89RAADwA9BBA9ADAAC4AACQAAAQAAEeA9FdAACIA9LTA9KRA9JbAADUAAEeAACaAABKAABYAABWAAAOA_HHA-gPA-PZA-GXA9VRAAAuA-FdA9mTA9ZbAABaA9fBA9cDAABqA9eFAAD4AAAUA9hVAABUA9lFA9kDAAB4AACiAACOA90FA9pBAAD4A9zDA9sfAADiA9uVAABUA9whAADaA9ylAADYAADWAAAqA98bA93fAAB6A97BA96DAABsAAAUAAEoA-EBA-DDA-AfAAC0A-CVAABUAAEMAAAUAACOAACSA-OdA-LbA-KTAABaAAFCA-NRAAAyAAC8AACSA-fTA-edA-XbA-UfAAB6A-WVAAB0AACWA-dRA-afAACuA-cVAAAaAACWAAFGAACSAACmA_GdA-xTA-mRA-lfAACuAABWA-sXA-rZA-qhAADQAABYAAAOA-wbA-vfAAB6AABWAAC8A_FZA_EXA_DhA-2RAACkA_CfA-9FA-6BAAEIA-8DAADaAAAqA_BDA_ABAAC0AAEoAAAUAABWAABYAAFCAAAOAACSBAZdA_2TA_rPA_mXA_hZA_YDA_PFAAB4A_XBA_SRAAAqA_UVAABUA_WbAABsAAEeAAAQA_gbA_bfAADSA_fBA_eFAAA4AAAUAAAAAAEeA_lbA_kRAAAsAADIAAEeA_qRA_pbAAAsAAEeAACaA_1bA_uRAAAsA_0XA_zZA_yhAADQAABYAAAOAACaAAEeBAYZBAXXBAOPBAHDBAAFA__RA_-bAAGAAAEeAAAYBAGBBAFRBAEbAABsAAEeAAAYAAAQBANFBAMBBALRAAAoAAAYAAAAAAAUBAWbBAVfBAUhBATRAADwAAAYAABYAABWAAEeAAFCAACmAACSBD0XBCxZBCwfBBtdBBEPBAhTAADSBAtRBAkbAADyBAqDBAnBAADgBApFAADiAACOBAsHAAAyAAEeBA7FBAwDAADiBA6BBAzbAAEGBA1JAACYBA5hBA4VAAA2AACCAABgAAAqBA9JAACYBBDDBBCBBBBHAAECAAAYAAEoAAAUBBshBBHTAADQBBJVAAA2BBbDBBMFAADaBBUBBBPRAADeBBTHBBSJAAAAAACCAAAaBBaHBBZJBBYbAABIAACOAACCAAAQBBrFBBkBBBfRAAAoBBjHBBiJAAEKAACCAAAaBBqJBBpHBBobAABIAACqAADEAACCAABMAABYBCvJBCMbBB5PBByRAADyBB0HAAD6BB4VBB3hAAA2AABgAAAaBCLhBB8VAAA2BCEFBCDTBCAHAAD-BCCRAADwAAAaAACcBCKTBCHHAAD-BCJRAADwAAAaAACcAABYBCuHBCpTBCcPBCRRAAAYBCXBBCUDAAAABCWFAAD8AACQBCbFBCaDAAB4AABsAACOBCohBCjFBCgBAAD8BCiDAAB4AABsBCnBBCmDAAAAAACQAACOAABYBCtVBCshAAA2AABgAACcAAEeAACSAABiBDzPBDaTBDZfBDOHBDHdBC4bAAD6BDABBC7DAAECBC9JAACYBC_FAAEAAAAUBDGFBDDJAACYBDFDAAB4AACiAACOBDNJBDKRAAAYBDMbAAD6AAFGAACSBDYRBDTdBDSbAAAsAAEeBDXJBDWbAAD0AAEeAACSAADIAABiBDydBDhHBDgJBDffAACYAABiAACmBDxRBDsDBDrbBDqfBDnBAABsBDpFAAGAAAAQAABiAAEeBDwBBDvFAAAoAABAAADqAADIAACgAAAIBEeZBEdfBEWJBEJHBECPBEBVBD8RAAAeBD-dAACYBEATAADGAABKAABeBEIlBEHVBEGhAABQAABYAABeAAAKBEVVBEQPBENTAADGBEPdAACYAABKBEUlBEThAABQAABYAAAKAABeBEcdBEbVBEaTAACUAAFCAABeAACSAABiBFGPBFFhBEyHBExfBEsTBElbAAD6BErRBEoJAAAYBEqVAAAeAABeAAC8BEwdBEvJAACYAACmAABKAABiBFERBE9TBE8fBE7bBE4dAAAsBE6JAAD0AACSAAEeAABiBFDdBFCJBFBfAACYAABiAACmAABKAACaAAAwAAAE"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 5, 8), (2, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 8), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_003
#print axioms checked_004
#print axioms checked_005

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_006
#print axioms checked_007
#print axioms checked_008

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_015
#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05778
