module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[796, 99, 202, 169, 920, 16668, 16792, 858, 3168, 3929, 19801, 16730, 22872, 293, 8732, 602, 3075, 3673, 5129, 664, 6744, 24604, 28696, 155660, 788, 138056, 147786, 153928, 17952, 655657, 3634, 197504, 213376, 197248, 12672, 6154, 9539, 98496, 169992, 10560, 10634, 10531, 108928, 169064, 163945, 107907, 9221, 9745, 304131, 327692, 393228, 5509, 17669, 262676, 262726, 594, 5315, 339968, 393608, 396, 131976, 12300, 143880, 9504, 6336, 12928, 5420, 65940, 393236, 5280, 28882, 117120, 313344, 5226, 65746, 104448, 25714, 20748, 131658, 170388, 25625, 20864, 17731, 24596, 98314, 170161, 12453, 65713, 21120, 295232, 569, 8741, 10246, 182272, 280582, 163858, 294918, 172550, 26650, 10787, 326, 26745, 131625, 98409, 140809, 108105, 6534, 6249, 108556, 10816, 817, 107084, 107628, 6033, 8774, 9318, 137800, 98467, 295203, 21066, 20504, 151560, 103520, 19008, 21033, 209408, 9388, 262796, 8844, 3921, 3397, 25784, 3242, 9760, 10890, 9865, 101536, 101385, 3273, 26840, 304224, 337056, 3366, 304329, 336905, 561, 71472, 217088, 348160, 70673, 312323, 305152, 26642, 25617, 295459, 28849, 6307, 166929, 117376, 16697, 328064, 12486, 5944, 12824, 337930, 18723, 18694, 295306, 18826, 68817, 147753, 221349, 10341, 279557, 300229, 282789, 295013]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 20) fixedMasks 536 0 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 2 (.leaf 14) (.pivot 12 (.leaf 163) (.pivot 0 (.pivot 5 (.leaf 90) (.pivot 10 (.leaf 47) (.pivot 7 (.leaf 19) (.leaf 69)))) (.pivot 1 (.pivot 6 (.leaf 15) (.pivot 7 (.leaf 19) (.pivot 11 (.pivot 14 (.leaf 98) (.pivot 10 (.pivot 5 (.leaf 30) (.pivot 18 (.pivot 16 (.leaf 164) (.pivot 8 (.pivot 15 (.leaf 151) (.leaf 37)) (.leaf 13))) (.leaf 175))) (.pivot 8 (.pivot 18 (.pivot 15 (.leaf 151) (.pivot 16 (.leaf 164) (.leaf 37))) (.leaf 173)) (.leaf 51)))) (.leaf 64)))) (.pivot 7 (.leaf 19) (.pivot 11 (.pivot 6 (.leaf 109) (.pivot 10 (.pivot 5 (.leaf 133) (.leaf 1)) (.leaf 56))) (.pivot 8 (.pivot 5 (.pivot 10 (.leaf 63) (.leaf 16)) (.leaf 156)) (.leaf 106)))))))) (.pivot 8 (.pivot 7 (.leaf 4) (.pivot 2 (.leaf 0) (.pivot 6 (.pivot 1 (.leaf 7) (.pivot 0 (.pivot 5 (.leaf 90) (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 10 (.leaf 9) (.leaf 69))) (.leaf 92))) (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 5 (.pivot 10 (.leaf 8) (.leaf 46)) (.leaf 86))) (.leaf 92)))) (.pivot 5 (.pivot 0 (.leaf 90) (.pivot 12 (.pivot 10 (.leaf 162) (.leaf 46)) (.pivot 1 (.pivot 10 (.pivot 11 (.leaf 30) (.leaf 64)) (.leaf 46)) (.leaf 161)))) (.pivot 12 (.pivot 11 (.pivot 15 (.pivot 1 (.leaf 35) (.pivot 14 (.leaf 120) (.pivot 0 (.pivot 10 (.leaf 18) (.leaf 115)) (.leaf 1)))) (.pivot 0 (.pivot 10 (.leaf 18) (.pivot 1 (.leaf 35) (.leaf 115))) (.pivot 1 (.leaf 35) (.leaf 1)))) (.pivot 10 (.pivot 0 (.leaf 18) (.leaf 172)) (.leaf 8))) (.pivot 0 (.pivot 11 (.pivot 10 (.pivot 1 (.leaf 16) (.leaf 161)) (.leaf 69)) (.leaf 64)) (.leaf 86))))))) (.pivot 6 (.pivot 1 (.leaf 15) (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 7 (.leaf 19) (.leaf 34))) (.pivot 0 (.pivot 5 (.leaf 90) (.pivot 2 (.pivot 18 (.leaf 53) (.pivot 7 (.leaf 19) (.pivot 12 (.pivot 16 (.pivot 10 (.leaf 18) (.leaf 63)) (.leaf 160)) (.leaf 34)))) (.leaf 92))) (.pivot 2 (.pivot 18 (.leaf 53) (.pivot 7 (.leaf 19) (.pivot 15 (.pivot 12 (.pivot 5 (.pivot 10 (.pivot 14 (.leaf 28) (.pivot 16 (.leaf 122) (.leaf 160))) (.leaf 16)) (.leaf 41)) (.leaf 34)) (.leaf 151)))) (.leaf 92))))) (.pivot 7 (.leaf 19) (.pivot 12 (.pivot 0 (.pivot 5 (.leaf 90) (.pivot 10 (.leaf 18) (.leaf 63))) (.pivot 11 (.pivot 1 (.leaf 35) (.pivot 2 (.pivot 18 (.leaf 53) (.pivot 15 (.pivot 14 (.leaf 120) (.pivot 10 (.pivot 16 (.leaf 75) (.leaf 160)) (.leaf 36))) (.leaf 89))) (.leaf 100))) (.leaf 39))) (.leaf 34)))))) 536 0 (by decide +kernel)
theorem forces_000211 : MaskForcesClause (m := 20) fixedMasks 648 16 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 12 (.leaf 65) (.pivot 2 (.leaf 128) (.pivot 11 (.pivot 1 (.leaf 134) (.pivot 6 (.leaf 109) (.pivot 8 (.pivot 17 (.leaf 60) (.pivot 15 (.pivot 16 (.leaf 42) (.pivot 18 (.leaf 151) (.leaf 68))) (.leaf 95))) (.leaf 100)))) (.pivot 17 (.pivot 8 (.leaf 60) (.pivot 0 (.pivot 5 (.leaf 3) (.pivot 10 (.leaf 104) (.pivot 1 (.pivot 6 (.leaf 2) (.leaf 8)) (.leaf 142)))) (.pivot 1 (.pivot 6 (.leaf 2) (.pivot 10 (.pivot 5 (.leaf 133) (.leaf 13)) (.leaf 130))) (.pivot 10 (.pivot 5 (.leaf 133) (.leaf 13)) (.leaf 16))))) (.pivot 10 (.pivot 15 (.pivot 5 (.leaf 133) (.pivot 0 (.leaf 135) (.pivot 1 (.pivot 16 (.leaf 84) (.pivot 18 (.pivot 8 (.leaf 167) (.leaf 13)) (.leaf 68))) (.pivot 8 (.pivot 18 (.pivot 6 (.leaf 89) (.leaf 1)) (.leaf 68)) (.leaf 13))))) (.pivot 18 (.pivot 5 (.leaf 133) (.pivot 0 (.leaf 135) (.pivot 1 (.pivot 16 (.pivot 8 (.leaf 160) (.leaf 13)) (.leaf 75)) (.leaf 95)))) (.leaf 68))) (.pivot 15 (.pivot 1 (.pivot 16 (.leaf 84) (.pivot 0 (.pivot 18 (.pivot 5 (.leaf 3) (.pivot 6 (.leaf 2) (.leaf 8))) (.leaf 68)) (.leaf 149))) (.pivot 0 (.pivot 5 (.leaf 3) (.pivot 8 (.pivot 18 (.pivot 6 (.leaf 89) (.leaf 8)) (.leaf 68)) (.leaf 142))) (.leaf 16))) (.pivot 0 (.pivot 1 (.pivot 6 (.leaf 2) (.pivot 5 (.leaf 3) (.leaf 8))) (.leaf 95)) (.leaf 157)))))))) (.pivot 14 (.pivot 12 (.leaf 88) (.pivot 8 (.pivot 17 (.leaf 60) (.pivot 2 (.leaf 59) (.pivot 1 (.pivot 11 (.leaf 168) (.pivot 18 (.pivot 15 (.leaf 167) (.pivot 0 (.pivot 5 (.leaf 3) (.pivot 6 (.leaf 2) (.pivot 16 (.leaf 160) (.leaf 75)))) (.pivot 10 (.pivot 16 (.leaf 160) (.leaf 75)) (.leaf 46)))) (.leaf 68))) (.pivot 15 (.pivot 11 (.pivot 16 (.leaf 71) (.pivot 18 (.leaf 72) (.leaf 57))) (.leaf 92)) (.leaf 95))))) (.pivot 11 (.pivot 6 (.leaf 123) (.pivot 18 (.pivot 2 (.leaf 127) (.pivot 5 (.pivot 0 (.leaf 3) (.pivot 10 (.leaf 28) (.leaf 46))) (.pivot 10 (.pivot 15 (.leaf 72) (.pivot 1 (.pivot 0 (.leaf 16) (.leaf 13)) (.leaf 100))) (.leaf 63)))) (.pivot 15 (.pivot 16 (.leaf 158) (.leaf 57)) (.leaf 89)))) (.pivot 6 (.pivot 1 (.leaf 2) (.pivot 2 (.pivot 18 (.leaf 127) (.pivot 15 (.pivot 16 (.leaf 37) (.leaf 57)) (.leaf 151))) (.leaf 92))) (.leaf 39))))) (.pivot 2 (.pivot 18 (.leaf 127) (.pivot 11 (.pivot 12 (.pivot 6 (.leaf 64) (.pivot 8 (.leaf 59) (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 15 (.pivot 1 (.leaf 35) (.pivot 5 (.leaf 69) (.leaf 1))) (.leaf 89))) (.pivot 1 (.leaf 35) (.pivot 0 (.pivot 5 (.leaf 3) (.leaf 63)) (.leaf 36)))))) (.pivot 16 (.pivot 8 (.leaf 59) (.pivot 10 (.pivot 15 (.pivot 0 (.leaf 137) (.pivot 1 (.leaf 84) (.pivot 5 (.leaf 136) (.pivot 6 (.leaf 37) (.leaf 1))))) (.pivot 6 (.pivot 1 (.leaf 2) (.pivot 0 (.leaf 138) (.pivot 5 (.leaf 8) (.leaf 118)))) (.leaf 89))) (.pivot 0 (.pivot 5 (.leaf 3) (.leaf 63)) (.leaf 153)))) (.leaf 57))) (.pivot 15 (.pivot 8 (.leaf 59) (.pivot 1 (.pivot 6 (.leaf 2) (.leaf 39)) (.leaf 152))) (.leaf 72)))) (.leaf 83)))) 648 16 (by decide +kernel)
theorem forces_000466 : MaskForcesClause (m := 20) fixedMasks 520 144 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 13 (.pivot 17 (.leaf 62) (.pivot 2 (.leaf 61) (.pivot 11 (.pivot 1 (.leaf 35) (.pivot 6 (.leaf 109) (.pivot 16 (.pivot 18 (.leaf 57) (.leaf 68)) (.leaf 74)))) (.pivot 10 (.pivot 5 (.leaf 133) (.pivot 16 (.pivot 18 (.leaf 57) (.leaf 68)) (.pivot 8 (.pivot 0 (.leaf 18) (.leaf 87)) (.leaf 67)))) (.pivot 16 (.pivot 18 (.leaf 57) (.leaf 68)) (.pivot 8 (.pivot 15 (.pivot 0 (.pivot 18 (.pivot 6 (.leaf 89) (.pivot 5 (.pivot 1 (.leaf 118) (.leaf 74)) (.leaf 8))) (.leaf 68)) (.pivot 6 (.pivot 18 (.leaf 89) (.leaf 68)) (.leaf 169))) (.pivot 0 (.pivot 1 (.pivot 5 (.pivot 14 (.leaf 124) (.leaf 93)) (.leaf 136)) (.leaf 95)) (.leaf 157))) (.leaf 67))))))) (.pivot 14 (.pivot 11 (.pivot 17 (.leaf 121) (.pivot 1 (.leaf 35) (.pivot 6 (.leaf 123) (.pivot 16 (.pivot 15 (.leaf 75) (.leaf 95)) (.leaf 74))))) (.pivot 0 (.pivot 5 (.leaf 124) (.pivot 10 (.leaf 18) (.pivot 6 (.pivot 1 (.leaf 119) (.pivot 2 (.pivot 16 (.pivot 18 (.leaf 49) (.pivot 17 (.leaf 121) (.pivot 8 (.leaf 77) (.leaf 63)))) (.pivot 8 (.leaf 77) (.leaf 63))) (.leaf 92))) (.leaf 8)))) (.pivot 1 (.pivot 6 (.leaf 119) (.pivot 16 (.pivot 2 (.pivot 18 (.leaf 49) (.pivot 8 (.leaf 77) (.leaf 39))) (.pivot 5 (.pivot 10 (.leaf 28) (.leaf 46)) (.leaf 172))) (.pivot 8 (.pivot 10 (.pivot 5 (.leaf 28) (.leaf 87)) (.leaf 169)) (.leaf 39)))) (.pivot 2 (.pivot 16 (.pivot 18 (.leaf 49) (.pivot 10 (.pivot 5 (.leaf 28) (.pivot 8 (.leaf 77) (.leaf 41))) (.leaf 16))) (.pivot 5 (.pivot 10 (.leaf 28) (.leaf 16)) (.leaf 87))) (.leaf 92))))) (.pivot 11 (.pivot 0 (.pivot 6 (.pivot 5 (.leaf 107) (.pivot 17 (.leaf 116) (.pivot 1 (.leaf 35) (.pivot 2 (.pivot 10 (.leaf 18) (.pivot 16 (.pivot 15 (.leaf 75) (.leaf 95)) (.pivot 8 (.pivot 15 (.pivot 18 (.leaf 89) (.leaf 141)) (.leaf 95)) (.leaf 32)))) (.leaf 83))))) (.pivot 1 (.leaf 35) (.pivot 2 (.pivot 16 (.pivot 15 (.leaf 75) (.pivot 5 (.pivot 17 (.leaf 102) (.leaf 95)) (.pivot 10 (.leaf 18) (.leaf 76)))) (.leaf 74)) (.leaf 83)))) (.pivot 2 (.pivot 1 (.leaf 35) (.pivot 10 (.pivot 16 (.pivot 15 (.leaf 75) (.pivot 17 (.pivot 6 (.leaf 116) (.pivot 18 (.leaf 49) (.pivot 5 (.pivot 8 (.leaf 66) (.leaf 89)) (.leaf 1)))) (.leaf 95))) (.pivot 6 (.pivot 17 (.leaf 116) (.pivot 5 (.leaf 8) (.leaf 87))) (.leaf 74))) (.leaf 153))) (.leaf 83))) (.pivot 1 (.pivot 15 (.pivot 2 (.pivot 6 (.pivot 18 (.leaf 54) (.pivot 5 (.pivot 0 (.leaf 1) (.pivot 10 (.leaf 73) (.leaf 153))) (.pivot 16 (.leaf 84) (.pivot 8 (.leaf 100) (.leaf 160))))) (.pivot 18 (.leaf 96) (.pivot 8 (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 5 (.leaf 66) (.pivot 16 (.leaf 84) (.leaf 87)))) (.pivot 0 (.pivot 5 (.leaf 13) (.leaf 8)) (.leaf 153))) (.leaf 39)))) (.leaf 83)) (.pivot 18 (.pivot 2 (.pivot 6 (.leaf 54) (.pivot 16 (.leaf 49) (.leaf 37))) (.leaf 83)) (.leaf 72))) (.leaf 152))))) (.pivot 13 (.pivot 6 (.pivot 2 (.pivot 1 (.leaf 114) (.pivot 0 (.pivot 5 (.leaf 91) (.pivot 10 (.leaf 46) (.leaf 69))) (.pivot 11 (.leaf 109) (.pivot 5 (.pivot 10 (.leaf 133) (.leaf 16)) (.leaf 156))))) (.pivot 11 (.leaf 109) (.pivot 8 (.pivot 5 (.pivot 10 (.leaf 63) (.pivot 0 (.pivot 17 (.leaf 102) (.pivot 15 (.pivot 18 (.leaf 89) (.leaf 68)) (.pivot 1 (.leaf 1) (.leaf 95)))) (.pivot 1 (.pivot 17 (.leaf 78) (.pivot 15 (.pivot 16 (.leaf 84) (.leaf 149)) (.leaf 157))) (.leaf 16)))) (.pivot 0 (.pivot 10 (.pivot 1 (.leaf 36) (.pivot 15 (.pivot 18 (.leaf 89) (.pivot 17 (.leaf 104) (.leaf 68))) (.pivot 17 (.leaf 104) (.leaf 95)))) (.leaf 69)) (.pivot 1 (.pivot 16 (.pivot 17 (.leaf 78) (.pivot 15 (.leaf 84) (.leaf 85))) (.leaf 87)) (.leaf 156)))) (.pivot 0 (.pivot 16 (.pivot 1 (.pivot 15 (.leaf 84) (.pivot 17 (.leaf 78) (.leaf 79))) (.leaf 106)) (.leaf 67)) (.pivot 1 (.pivot 16 (.pivot 10 (.pivot 5 (.leaf 133) (.leaf 13)) (.leaf 51)) (.leaf 67)) (.leaf 106)))))) (.pivot 16 (.pivot 2 (.pivot 11 (.pivot 1 (.leaf 92) (.pivot 0 (.pivot 10 (.leaf 46) (.pivot 5 (.leaf 91) (.leaf 69))) (.pivot 15 (.leaf 108) (.pivot 10 (.pivot 5 (.leaf 133) (.leaf 1)) (.leaf 56))))) (.leaf 64)) (.pivot 10 (.pivot 5 (.leaf 133) (.pivot 0 (.pivot 11 (.pivot 15 (.leaf 137) (.pivot 1 (.leaf 16) (.pivot 18 (.leaf 144) (.leaf 96)))) (.leaf 64)) (.pivot 1 (.pivot 15 (.leaf 84) (.pivot 18 (.pivot 11 (.leaf 164) (.leaf 64)) (.leaf 176))) (.leaf 1)))) (.pivot 0 (.pivot 11 (.pivot 1 (.pivot 5 (.leaf 99) (.leaf 69)) (.pivot 15 (.pivot 18 (.leaf 151) (.pivot 17 (.pivot 5 (.leaf 102) (.leaf 69)) (.leaf 68))) (.pivot 8 (.pivot 17 (.pivot 5 (.leaf 102) (.leaf 69)) (.leaf 95)) (.leaf 100)))) (.leaf 64)) (.pivot 1 (.pivot 11 (.pivot 18 (.leaf 164) (.pivot 15 (.leaf 84) (.leaf 174))) (.leaf 64)) (.leaf 56))))) (.pivot 0 (.pivot 5 (.pivot 8 (.pivot 2 (.leaf 13) (.pivot 17 (.leaf 102) (.pivot 1 (.pivot 11 (.leaf 41) (.leaf 64)) (.leaf 74)))) (.pivot 2 (.leaf 91) (.leaf 67))) (.pivot 10 (.pivot 2 (.leaf 46) (.pivot 8 (.pivot 15 (.pivot 11 (.pivot 18 (.leaf 151) (.pivot 17 (.leaf 104) (.leaf 68))) (.leaf 64)) (.leaf 37)) (.leaf 67))) (.leaf 69))) (.pivot 10 (.pivot 5 (.leaf 133) (.leaf 87)) (.leaf 149))))) (.pivot 8 (.pivot 0 (.pivot 1 (.pivot 5 (.pivot 6 (.leaf 1) (.pivot 14 (.pivot 11 (.leaf 165) (.leaf 64)) (.pivot 18 (.pivot 15 (.leaf 118) (.pivot 2 (.leaf 13) (.leaf 83))) (.pivot 16 (.pivot 11 (.pivot 2 (.leaf 13) (.leaf 83)) (.leaf 64)) (.leaf 57))))) (.pivot 6 (.pivot 2 (.leaf 100) (.pivot 14 (.pivot 10 (.leaf 82) (.leaf 69)) (.leaf 83))) (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 64)) (.leaf 69)))) (.pivot 2 (.pivot 5 (.leaf 13) (.pivot 6 (.pivot 18 (.pivot 10 (.pivot 14 (.leaf 52) (.pivot 11 (.leaf 130) (.leaf 152))) (.leaf 69)) (.pivot 11 (.pivot 10 (.leaf 130) (.leaf 69)) (.pivot 14 (.pivot 10 (.leaf 52) (.leaf 69)) (.leaf 152)))) (.pivot 16 (.pivot 10 (.pivot 14 (.leaf 52) (.leaf 70)) (.leaf 69)) (.leaf 74)))) (.pivot 6 (.pivot 14 (.pivot 11 (.leaf 123) (.leaf 92)) (.leaf 83)) (.leaf 161)))) (.pivot 1 (.pivot 2 (.pivot 6 (.leaf 100) (.pivot 16 (.pivot 11 (.pivot 14 (.leaf 166) (.pivot 5 (.pivot 10 (.leaf 142) (.leaf 153)) (.leaf 155))) (.leaf 64)) (.pivot 10 (.pivot 11 (.pivot 14 (.leaf 166) (.pivot 5 (.leaf 142) (.leaf 87))) (.leaf 64)) (.leaf 149)))) (.pivot 14 (.pivot 5 (.pivot 10 (.leaf 28) (.leaf 46)) (.leaf 86)) (.leaf 83))) (.pivot 10 (.pivot 5 (.pivot 14 (.leaf 28) (.pivot 11 (.pivot 6 (.leaf 8) (.leaf 70)) (.leaf 152))) (.pivot 2 (.pivot 16 (.pivot 11 (.pivot 14 (.pivot 6 (.leaf 123) (.leaf 1)) (.leaf 155)) (.leaf 156)) (.leaf 87)) (.leaf 86))) (.pivot 6 (.pivot 14 (.pivot 11 (.leaf 123) (.leaf 16)) (.leaf 153)) (.leaf 56))))) (.leaf 34)))) 520 144 (by decide +kernel)
theorem forces_000210 : MaskForcesClause (m := 20) fixedMasks 520 16 := by
  exact mask_tree_join 7 forces_000211 forces_000466
theorem forces_000002 : MaskForcesClause (m := 20) fixedMasks 520 0 := by
  exact mask_tree_join 4 forces_000003 forces_000210

#print axioms forces_000003
#print axioms forces_000211
#print axioms forces_000466
#print axioms forces_000210
#print axioms forces_000002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001033 : MaskForcesClause (m := 20) fixedMasks 16396 512 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 4 (.leaf 21) (.pivot 8 (.pivot 12 (.leaf 61) (.pivot 1 (.pivot 11 (.leaf 92) (.pivot 0 (.pivot 10 (.leaf 46) (.pivot 5 (.leaf 13) (.pivot 7 (.leaf 59) (.leaf 69)))) (.pivot 7 (.leaf 59) (.pivot 6 (.leaf 100) (.leaf 64))))) (.pivot 0 (.pivot 10 (.leaf 46) (.pivot 5 (.leaf 13) (.pivot 7 (.leaf 59) (.leaf 69)))) (.pivot 7 (.leaf 59) (.pivot 5 (.pivot 6 (.pivot 11 (.leaf 39) (.pivot 10 (.leaf 63) (.leaf 16))) (.leaf 55)) (.leaf 145)))))) (.pivot 0 (.pivot 18 (.pivot 10 (.leaf 46) (.pivot 12 (.leaf 61) (.pivot 11 (.pivot 15 (.leaf 72) (.pivot 1 (.leaf 92) (.pivot 17 (.leaf 23) (.leaf 95)))) (.pivot 5 (.pivot 17 (.leaf 23) (.pivot 16 (.leaf 49) (.pivot 7 (.leaf 3) (.leaf 31)))) (.pivot 16 (.leaf 49) (.leaf 146)))))) (.pivot 12 (.leaf 61) (.pivot 7 (.pivot 5 (.leaf 3) (.pivot 10 (.leaf 46) (.pivot 1 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 92) (.leaf 8))) (.pivot 6 (.pivot 16 (.pivot 15 (.leaf 37) (.pivot 17 (.leaf 23) (.leaf 95))) (.leaf 146)) (.leaf 55))))) (.pivot 16 (.pivot 6 (.pivot 5 (.pivot 15 (.leaf 103) (.pivot 1 (.leaf 1) (.pivot 17 (.leaf 23) (.leaf 95)))) (.pivot 10 (.leaf 46) (.leaf 69))) (.pivot 11 (.pivot 15 (.leaf 108) (.leaf 89)) (.leaf 64))) (.leaf 160))))) (.pivot 1 (.pivot 11 (.leaf 92) (.pivot 12 (.leaf 61) (.pivot 5 (.pivot 10 (.pivot 7 (.leaf 126) (.pivot 16 (.pivot 6 (.leaf 115) (.leaf 64)) (.pivot 17 (.leaf 23) (.leaf 31)))) (.pivot 16 (.pivot 6 (.pivot 7 (.leaf 2) (.leaf 113)) (.leaf 129)) (.leaf 149))) (.leaf 110)))) (.pivot 5 (.pivot 17 (.leaf 23) (.pivot 16 (.pivot 15 (.pivot 11 (.leaf 108) (.pivot 10 (.pivot 6 (.leaf 112) (.leaf 55)) (.leaf 16))) (.leaf 95)) (.pivot 7 (.pivot 10 (.leaf 126) (.pivot 11 (.pivot 12 (.leaf 61) (.leaf 149)) (.leaf 16))) (.leaf 31)))) (.leaf 110)))))) (.pivot 8 (.pivot 12 (.leaf 77) (.pivot 7 (.leaf 59) (.leaf 65))) (.pivot 12 (.pivot 11 (.pivot 18 (.pivot 17 (.leaf 50) (.pivot 1 (.leaf 35) (.pivot 16 (.leaf 49) (.pivot 7 (.pivot 0 (.pivot 5 (.leaf 3) (.pivot 10 (.leaf 18) (.leaf 63))) (.pivot 4 (.leaf 120) (.pivot 5 (.pivot 6 (.leaf 64) (.leaf 55)) (.leaf 110)))) (.leaf 31))))) (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 5 (.pivot 6 (.leaf 8) (.pivot 15 (.pivot 17 (.leaf 38) (.pivot 7 (.leaf 69) (.pivot 16 (.leaf 75) (.leaf 31)))) (.leaf 89))) (.pivot 4 (.leaf 120) (.leaf 110)))) (.pivot 5 (.pivot 17 (.leaf 121) (.pivot 7 (.pivot 0 (.leaf 3) (.pivot 1 (.leaf 35) (.pivot 6 (.leaf 64) (.leaf 36)))) (.pivot 16 (.pivot 1 (.leaf 35) (.pivot 15 (.leaf 75) (.pivot 4 (.leaf 120) (.leaf 95)))) (.leaf 31)))) (.leaf 63)))) (.pivot 6 (.pivot 5 (.pivot 0 (.pivot 7 (.leaf 3) (.pivot 16 (.pivot 18 (.leaf 49) (.pivot 15 (.leaf 103) (.leaf 151))) (.pivot 17 (.leaf 121) (.leaf 31)))) (.pivot 16 (.pivot 18 (.leaf 49) (.pivot 15 (.pivot 10 (.leaf 122) (.pivot 1 (.leaf 84) (.leaf 16))) (.leaf 151))) (.pivot 17 (.leaf 121) (.pivot 7 (.pivot 10 (.leaf 69) (.pivot 1 (.leaf 2) (.leaf 16))) (.leaf 31))))) (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 1 (.pivot 4 (.leaf 120) (.leaf 110)) (.leaf 41))) (.leaf 63))) (.leaf 39))) (.pivot 7 (.pivot 18 (.pivot 11 (.pivot 1 (.leaf 94) (.pivot 0 (.pivot 10 (.leaf 173) (.pivot 5 (.leaf 3) (.leaf 63))) (.pivot 4 (.pivot 17 (.leaf 50) (.pivot 16 (.leaf 49) (.leaf 125))) (.pivot 5 (.pivot 10 (.pivot 15 (.leaf 72) (.pivot 17 (.leaf 50) (.leaf 95))) (.leaf 47)) (.leaf 110))))) (.pivot 6 (.pivot 0 (.pivot 5 (.leaf 3) (.pivot 10 (.leaf 173) (.leaf 63))) (.pivot 1 (.leaf 2) (.pivot 5 (.pivot 16 (.leaf 49) (.pivot 17 (.leaf 50) (.leaf 125))) (.leaf 41)))) (.leaf 39))) (.pivot 5 (.pivot 6 (.pivot 16 (.pivot 0 (.leaf 3) (.pivot 15 (.leaf 37) (.pivot 1 (.leaf 2) (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 151)) (.leaf 48))))) (.leaf 57)) (.pivot 11 (.pivot 16 (.pivot 15 (.pivot 0 (.leaf 3) (.pivot 1 (.leaf 84) (.pivot 10 (.leaf 136) (.leaf 36)))) (.leaf 89)) (.leaf 57)) (.leaf 39))) (.pivot 10 (.pivot 11 (.pivot 0 (.pivot 6 (.leaf 138) (.pivot 15 (.pivot 16 (.leaf 137) (.leaf 57)) (.leaf 89))) (.pivot 1 (.pivot 4 (.pivot 16 (.pivot 6 (.leaf 2) (.pivot 15 (.leaf 84) (.leaf 89))) (.leaf 57)) (.leaf 110)) (.pivot 15 (.pivot 4 (.pivot 16 (.pivot 6 (.leaf 37) (.leaf 1)) (.leaf 57)) (.leaf 110)) (.leaf 118)))) (.pivot 6 (.pivot 1 (.leaf 2) (.pivot 0 (.pivot 16 (.pivot 15 (.leaf 37) (.leaf 151)) (.leaf 57)) (.leaf 41))) (.leaf 39))) (.leaf 63)))) (.leaf 34))))) 16396 512 (by decide +kernel)
theorem forces_001412 : MaskForcesClause (m := 20) fixedMasks 12 16896 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 5 (.pivot 0 (.leaf 3) (.pivot 11 (.pivot 1 (.pivot 13 (.leaf 92) (.pivot 12 (.leaf 35) (.pivot 16 (.pivot 8 (.leaf 59) (.pivot 10 (.leaf 132) (.pivot 4 (.pivot 6 (.leaf 2) (.pivot 18 (.leaf 49) (.pivot 15 (.leaf 84) (.leaf 89)))) (.leaf 47)))) (.pivot 18 (.pivot 17 (.leaf 50) (.leaf 125)) (.leaf 57))))) (.pivot 10 (.pivot 12 (.leaf 69) (.pivot 16 (.pivot 13 (.leaf 126) (.pivot 18 (.leaf 49) (.pivot 6 (.leaf 8) (.pivot 8 (.leaf 59) (.pivot 15 (.leaf 136) (.leaf 89)))))) (.pivot 13 (.leaf 126) (.pivot 17 (.pivot 18 (.leaf 50) (.leaf 57)) (.leaf 125))))) (.pivot 13 (.pivot 8 (.leaf 59) (.pivot 12 (.leaf 61) (.pivot 18 (.pivot 16 (.leaf 49) (.pivot 17 (.leaf 50) (.leaf 147))) (.pivot 16 (.pivot 15 (.leaf 108) (.leaf 150)) (.leaf 148))))) (.pivot 4 (.pivot 18 (.pivot 8 (.leaf 59) (.pivot 6 (.pivot 17 (.leaf 50) (.pivot 16 (.leaf 49) (.pivot 12 (.leaf 64) (.leaf 125)))) (.leaf 36))) (.pivot 15 (.pivot 12 (.pivot 8 (.leaf 59) (.pivot 6 (.leaf 64) (.leaf 36))) (.pivot 16 (.pivot 8 (.leaf 59) (.pivot 6 (.leaf 37) (.leaf 36))) (.leaf 57))) (.leaf 48))) (.leaf 47))))) (.pivot 6 (.pivot 1 (.leaf 2) (.pivot 10 (.pivot 13 (.leaf 126) (.pivot 18 (.pivot 17 (.leaf 50) (.pivot 16 (.leaf 49) (.pivot 12 (.leaf 69) (.leaf 125)))) (.pivot 15 (.pivot 12 (.leaf 69) (.pivot 16 (.leaf 37) (.leaf 57))) (.leaf 72)))) (.leaf 16))) (.leaf 123)))) (.pivot 11 (.pivot 1 (.pivot 13 (.leaf 92) (.pivot 10 (.pivot 12 (.leaf 35) (.pivot 16 (.pivot 6 (.leaf 2) (.pivot 18 (.leaf 49) (.pivot 0 (.leaf 16) (.pivot 8 (.leaf 59) (.pivot 4 (.pivot 15 (.leaf 84) (.leaf 89)) (.leaf 110)))))) (.pivot 18 (.pivot 17 (.leaf 50) (.leaf 125)) (.leaf 57)))) (.leaf 28))) (.pivot 10 (.pivot 0 (.pivot 12 (.leaf 18) (.pivot 16 (.pivot 6 (.leaf 138) (.pivot 18 (.leaf 49) (.pivot 15 (.leaf 137) (.pivot 8 (.leaf 59) (.leaf 89))))) (.pivot 17 (.pivot 18 (.leaf 50) (.leaf 148)) (.leaf 147)))) (.pivot 8 (.leaf 59) (.pivot 18 (.pivot 4 (.pivot 17 (.leaf 50) (.pivot 16 (.leaf 49) (.pivot 12 (.pivot 6 (.leaf 64) (.leaf 1)) (.leaf 147)))) (.leaf 110)) (.pivot 15 (.pivot 12 (.pivot 6 (.leaf 64) (.leaf 1)) (.pivot 16 (.pivot 4 (.pivot 6 (.leaf 37) (.leaf 1)) (.leaf 110)) (.leaf 148))) (.leaf 118))))) (.leaf 28))) (.pivot 6 (.pivot 1 (.leaf 2) (.pivot 0 (.pivot 10 (.pivot 18 (.pivot 12 (.leaf 18) (.pivot 16 (.leaf 49) (.pivot 17 (.leaf 50) (.leaf 147)))) (.pivot 12 (.leaf 18) (.pivot 16 (.pivot 15 (.leaf 37) (.leaf 72)) (.leaf 148)))) (.leaf 28)) (.pivot 8 (.leaf 59) (.leaf 165)))) (.leaf 123)))) (.pivot 12 (.pivot 11 (.pivot 16 (.pivot 13 (.leaf 61) (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 1 (.leaf 35) (.pivot 5 (.pivot 15 (.leaf 75) (.pivot 18 (.leaf 49) (.pivot 6 (.leaf 8) (.pivot 8 (.leaf 66) (.leaf 89))))) (.pivot 15 (.leaf 75) (.pivot 18 (.leaf 49) (.leaf 154)))))) (.pivot 5 (.pivot 0 (.pivot 15 (.leaf 75) (.pivot 1 (.leaf 35) (.pivot 18 (.leaf 49) (.pivot 6 (.leaf 107) (.pivot 8 (.leaf 13) (.leaf 89)))))) (.pivot 1 (.leaf 35) (.pivot 4 (.pivot 18 (.leaf 49) (.pivot 15 (.leaf 75) (.leaf 48))) (.leaf 47)))) (.leaf 28)))) (.pivot 1 (.leaf 35) (.pivot 5 (.pivot 17 (.pivot 6 (.pivot 0 (.leaf 107) (.pivot 10 (.leaf 8) (.pivot 13 (.leaf 61) (.pivot 18 (.leaf 50) (.pivot 15 (.leaf 38) (.leaf 48)))))) (.pivot 4 (.pivot 18 (.leaf 50) (.pivot 8 (.pivot 0 (.leaf 13) (.pivot 15 (.leaf 38) (.leaf 37))) (.leaf 160))) (.leaf 55))) (.leaf 33)) (.pivot 0 (.pivot 10 (.leaf 18) (.leaf 28)) (.pivot 4 (.pivot 15 (.pivot 17 (.leaf 38) (.leaf 33)) (.leaf 117)) (.leaf 87)))))) (.pivot 16 (.pivot 13 (.leaf 61) (.pivot 6 (.pivot 5 (.pivot 15 (.pivot 0 (.leaf 103) (.pivot 10 (.leaf 122) (.pivot 1 (.leaf 84) (.leaf 16)))) (.pivot 18 (.leaf 49) (.leaf 72))) (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 1 (.pivot 15 (.leaf 84) (.pivot 18 (.leaf 49) (.leaf 72))) (.leaf 99))) (.leaf 28))) (.leaf 109))) (.pivot 15 (.pivot 6 (.pivot 5 (.pivot 17 (.pivot 0 (.leaf 44) (.pivot 10 (.leaf 43) (.pivot 18 (.leaf 50) (.pivot 1 (.pivot 4 (.leaf 95) (.pivot 13 (.leaf 61) (.leaf 47))) (.leaf 16))))) (.leaf 33)) (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 8 (.pivot 4 (.pivot 1 (.leaf 100) (.pivot 13 (.leaf 61) (.leaf 99))) (.leaf 87)) (.pivot 17 (.pivot 4 (.pivot 1 (.leaf 95) (.leaf 165)) (.leaf 87)) (.leaf 31)))) (.leaf 28))) (.leaf 123)) (.leaf 158)))) (.leaf 88))) 12 16896 (by decide +kernel)
theorem forces_001032 : MaskForcesClause (m := 20) fixedMasks 12 512 := by
  exact mask_tree_join 14 forces_001033 forces_001412
theorem forces_001785 : MaskForcesClause (m := 20) fixedMasks 8 516 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 0 (.pivot 7 (.pivot 11 (.pivot 5 (.leaf 3) (.pivot 10 (.leaf 16) (.pivot 14 (.pivot 8 (.leaf 168) (.pivot 4 (.pivot 13 (.leaf 98) (.leaf 63)) (.leaf 24))) (.leaf 28)))) (.pivot 6 (.leaf 2) (.pivot 14 (.pivot 8 (.pivot 12 (.leaf 81) (.pivot 5 (.leaf 3) (.pivot 18 (.pivot 10 (.pivot 15 (.leaf 150) (.pivot 16 (.leaf 160) (.leaf 75))) (.leaf 8)) (.pivot 13 (.pivot 4 (.leaf 6) (.leaf 53)) (.leaf 109))))) (.pivot 13 (.pivot 4 (.pivot 12 (.leaf 22) (.pivot 10 (.leaf 80) (.pivot 5 (.leaf 3) (.leaf 8)))) (.leaf 24)) (.leaf 39))) (.leaf 123)))) (.pivot 12 (.pivot 11 (.leaf 35) (.pivot 14 (.pivot 4 (.leaf 120) (.pivot 16 (.pivot 18 (.leaf 148) (.leaf 53)) (.pivot 8 (.pivot 17 (.leaf 121) (.leaf 33)) (.leaf 24)))) (.pivot 16 (.pivot 6 (.pivot 15 (.leaf 84) (.pivot 10 (.leaf 18) (.pivot 5 (.leaf 1) (.leaf 28)))) (.leaf 123)) (.pivot 15 (.pivot 8 (.pivot 6 (.pivot 5 (.leaf 1) (.pivot 10 (.leaf 18) (.leaf 28))) (.leaf 123)) (.pivot 17 (.pivot 4 (.leaf 95) (.leaf 24)) (.leaf 31))) (.leaf 158))))) (.pivot 14 (.pivot 13 (.pivot 4 (.pivot 11 (.leaf 98) (.pivot 10 (.leaf 80) (.pivot 5 (.pivot 6 (.leaf 1) (.leaf 64)) (.leaf 69)))) (.pivot 8 (.pivot 5 (.pivot 11 (.leaf 41) (.pivot 6 (.leaf 1) (.leaf 64))) (.pivot 10 (.pivot 6 (.leaf 36) (.pivot 18 (.pivot 15 (.leaf 48) (.pivot 16 (.leaf 144) (.leaf 37))) (.leaf 53))) (.leaf 69))) (.leaf 24))) (.leaf 65)) (.leaf 88)))) (.pivot 4 (.pivot 14 (.pivot 12 (.leaf 120) (.pivot 13 (.pivot 11 (.leaf 98) (.pivot 7 (.pivot 8 (.leaf 6) (.pivot 6 (.leaf 2) (.pivot 5 (.pivot 10 (.leaf 131) (.leaf 130)) (.leaf 13)))) (.pivot 6 (.pivot 8 (.leaf 11) (.pivot 16 (.pivot 5 (.pivot 10 (.leaf 76) (.leaf 51)) (.leaf 13)) (.pivot 17 (.pivot 5 (.pivot 10 (.leaf 76) (.leaf 51)) (.leaf 13)) (.leaf 31)))) (.leaf 64)))) (.pivot 7 (.pivot 8 (.leaf 6) (.pivot 5 (.pivot 6 (.leaf 2) (.pivot 11 (.pivot 15 (.pivot 10 (.leaf 132) (.leaf 46)) (.pivot 10 (.leaf 132) (.leaf 46))) (.leaf 39))) (.leaf 13))) (.leaf 65)))) (.pivot 7 (.pivot 6 (.leaf 2) (.pivot 11 (.pivot 10 (.pivot 5 (.leaf 132) (.pivot 8 (.pivot 13 (.leaf 40) (.leaf 91)) (.leaf 13))) (.pivot 13 (.pivot 8 (.leaf 40) (.leaf 52)) (.leaf 46))) (.leaf 123))) (.pivot 12 (.pivot 11 (.leaf 35) (.pivot 15 (.pivot 10 (.pivot 6 (.pivot 5 (.leaf 73) (.pivot 16 (.leaf 84) (.pivot 17 (.leaf 95) (.leaf 33)))) (.leaf 123)) (.pivot 5 (.pivot 8 (.pivot 6 (.pivot 18 (.leaf 89) (.leaf 173)) (.leaf 123)) (.leaf 52)) (.leaf 28))) (.pivot 16 (.pivot 13 (.pivot 18 (.leaf 57) (.leaf 72)) (.pivot 6 (.pivot 10 (.pivot 5 (.leaf 73) (.leaf 91)) (.leaf 46)) (.leaf 109))) (.leaf 158)))) (.leaf 88)))) (.pivot 8 (.pivot 13 (.pivot 7 (.pivot 11 (.leaf 40) (.pivot 18 (.pivot 16 (.leaf 160) (.pivot 12 (.leaf 34) (.pivot 15 (.leaf 167) (.leaf 75)))) (.leaf 53))) (.pivot 18 (.pivot 16 (.pivot 12 (.leaf 57) (.pivot 11 (.leaf 164) (.pivot 5 (.pivot 6 (.pivot 15 (.leaf 84) (.pivot 14 (.pivot 10 (.leaf 63) (.pivot 17 (.leaf 26) (.leaf 157))) (.leaf 88))) (.leaf 64)) (.leaf 145)))) (.pivot 11 (.pivot 5 (.pivot 6 (.leaf 39) (.pivot 15 (.leaf 151) (.leaf 37))) (.leaf 87)) (.pivot 5 (.pivot 6 (.pivot 15 (.leaf 89) (.pivot 12 (.pivot 17 (.pivot 14 (.leaf 26) (.leaf 158)) (.leaf 33)) (.leaf 75))) (.pivot 12 (.pivot 10 (.leaf 63) (.leaf 169)) (.leaf 64))) (.leaf 87)))) (.leaf 53))) (.pivot 10 (.pivot 7 (.pivot 5 (.pivot 11 (.leaf 132) (.pivot 18 (.pivot 6 (.leaf 2) (.leaf 109)) (.leaf 53))) (.leaf 91)) (.pivot 12 (.pivot 5 (.pivot 6 (.leaf 73) (.pivot 11 (.leaf 35) (.leaf 109))) (.leaf 91)) (.leaf 65))) (.leaf 46))) (.leaf 24)))) (.pivot 13 (.pivot 8 (.pivot 18 (.pivot 7 (.pivot 12 (.leaf 34) (.pivot 16 (.leaf 160) (.pivot 11 (.pivot 6 (.leaf 39) (.pivot 4 (.pivot 14 (.leaf 6) (.pivot 5 (.pivot 17 (.leaf 58) (.leaf 147)) (.pivot 17 (.leaf 58) (.leaf 147)))) (.leaf 55))) (.pivot 5 (.pivot 0 (.leaf 3) (.pivot 10 (.leaf 63) (.leaf 16))) (.pivot 10 (.pivot 4 (.pivot 14 (.leaf 6) (.pivot 17 (.leaf 58) (.leaf 147))) (.pivot 6 (.pivot 15 (.leaf 89) (.leaf 75)) (.leaf 55))) (.pivot 6 (.pivot 4 (.pivot 14 (.leaf 6) (.leaf 28)) (.leaf 30)) (.leaf 8))))))) (.pivot 12 (.pivot 14 (.pivot 4 (.leaf 22) (.pivot 16 (.leaf 57) (.pivot 6 (.pivot 11 (.leaf 39) (.pivot 5 (.pivot 17 (.leaf 121) (.leaf 33)) (.pivot 0 (.pivot 10 (.leaf 18) (.leaf 30)) (.leaf 87)))) (.leaf 55)))) (.pivot 6 (.pivot 15 (.leaf 89) (.pivot 11 (.leaf 39) (.pivot 16 (.leaf 57) (.leaf 158)))) (.pivot 16 (.leaf 57) (.pivot 11 (.pivot 15 (.leaf 151) (.leaf 37)) (.leaf 123))))) (.pivot 6 (.pivot 11 (.leaf 39) (.pivot 5 (.pivot 15 (.leaf 89) (.pivot 14 (.pivot 0 (.pivot 4 (.leaf 159) (.pivot 17 (.leaf 170) (.leaf 95))) (.pivot 10 (.leaf 63) (.leaf 16))) (.leaf 88))) (.pivot 10 (.pivot 0 (.pivot 14 (.pivot 4 (.leaf 80) (.pivot 15 (.leaf 89) (.pivot 16 (.leaf 144) (.leaf 75)))) (.leaf 88)) (.leaf 156)) (.leaf 69)))) (.pivot 11 (.pivot 15 (.leaf 151) (.pivot 16 (.pivot 10 (.pivot 0 (.leaf 144) (.pivot 5 (.leaf 63) (.leaf 1))) (.pivot 5 (.pivot 0 (.pivot 4 (.pivot 14 (.leaf 159) (.leaf 88)) (.leaf 55)) (.leaf 56)) (.leaf 69))) (.leaf 37))) (.leaf 64))))) (.pivot 14 (.pivot 4 (.pivot 12 (.leaf 22) (.pivot 0 (.pivot 5 (.leaf 159) (.pivot 10 (.leaf 80) (.pivot 7 (.leaf 6) (.leaf 69)))) (.pivot 7 (.leaf 6) (.pivot 6 (.pivot 11 (.leaf 39) (.pivot 5 (.pivot 10 (.leaf 63) (.leaf 16)) (.leaf 156))) (.leaf 54))))) (.leaf 53)) (.pivot 11 (.pivot 6 (.leaf 39) (.leaf 54)) (.leaf 94)))) (.pivot 4 (.pivot 14 (.pivot 12 (.leaf 22) (.pivot 0 (.pivot 10 (.leaf 80) (.pivot 6 (.pivot 7 (.pivot 5 (.leaf 3) (.pivot 11 (.leaf 139) (.leaf 142))) (.pivot 11 (.pivot 5 (.leaf 101) (.leaf 69)) (.leaf 106))) (.leaf 100))) (.pivot 6 (.pivot 7 (.pivot 11 (.leaf 139) (.pivot 5 (.pivot 10 (.leaf 131) (.leaf 16)) (.leaf 13))) (.pivot 11 (.pivot 5 (.pivot 10 (.leaf 8) (.leaf 51)) (.leaf 13)) (.leaf 106))) (.leaf 100)))) (.pivot 11 (.pivot 0 (.pivot 7 (.pivot 6 (.pivot 10 (.leaf 138) (.pivot 5 (.leaf 3) (.leaf 28))) (.leaf 100)) (.pivot 12 (.pivot 16 (.pivot 10 (.leaf 18) (.pivot 15 (.leaf 75) (.pivot 18 (.leaf 57) (.leaf 96)))) (.pivot 17 (.pivot 15 (.leaf 38) (.pivot 6 (.pivot 5 (.leaf 107) (.pivot 10 (.leaf 18) (.leaf 28))) (.leaf 37))) (.leaf 31))) (.leaf 81))) (.pivot 18 (.pivot 10 (.pivot 5 (.pivot 7 (.pivot 6 (.leaf 8) (.leaf 100)) (.pivot 12 (.pivot 16 (.leaf 57) (.pivot 17 (.pivot 6 (.leaf 8) (.leaf 100)) (.leaf 31))) (.leaf 81))) (.leaf 13)) (.leaf 52)) (.pivot 6 (.pivot 10 (.pivot 5 (.leaf 8) (.leaf 13)) (.leaf 52)) (.leaf 54)))) (.leaf 166))) (.leaf 24))) (.pivot 6 (.pivot 0 (.pivot 11 (.pivot 12 (.pivot 5 (.leaf 107) (.pivot 10 (.leaf 18) (.leaf 133))) (.pivot 7 (.pivot 5 (.leaf 3) (.pivot 10 (.leaf 138) (.leaf 133))) (.leaf 65))) (.leaf 92)) (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 92)) (.leaf 46)) (.leaf 91))) (.leaf 114)))) 8 516 (by decide +kernel)
theorem forces_001031 : MaskForcesClause (m := 20) fixedMasks 8 512 := by
  exact mask_tree_join 2 forces_001032 forces_001785

#print axioms forces_001033
#print axioms forces_001412
#print axioms forces_001032
#print axioms forces_001785
#print axioms forces_001031

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000001 : MaskForcesClause (m := 20) fixedMasks 8 0 := by
  exact mask_tree_join 9 forces_000002 forces_001031
theorem forces_002378 : MaskForcesClause (m := 20) fixedMasks 516 8 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 13 (.pivot 6 (.leaf 114) (.pivot 0 (.pivot 5 (.leaf 91) (.pivot 10 (.leaf 46) (.pivot 11 (.leaf 92) (.leaf 8)))) (.pivot 11 (.leaf 92) (.pivot 12 (.pivot 7 (.leaf 65) (.pivot 5 (.pivot 10 (.leaf 133) (.leaf 138)) (.leaf 3))) (.pivot 5 (.pivot 10 (.leaf 133) (.leaf 18)) (.leaf 107)))))) (.pivot 8 (.pivot 4 (.leaf 24) (.pivot 14 (.pivot 11 (.leaf 166) (.pivot 0 (.pivot 18 (.pivot 6 (.leaf 54) (.pivot 10 (.leaf 52) (.pivot 5 (.leaf 13) (.leaf 8)))) (.pivot 10 (.leaf 52) (.pivot 5 (.leaf 13) (.pivot 7 (.pivot 12 (.leaf 81) (.pivot 16 (.pivot 17 (.leaf 31) (.pivot 6 (.leaf 100) (.leaf 8))) (.leaf 57))) (.pivot 6 (.leaf 100) (.leaf 8)))))) (.pivot 7 (.pivot 12 (.leaf 81) (.pivot 16 (.pivot 17 (.leaf 31) (.pivot 15 (.pivot 6 (.leaf 37) (.pivot 5 (.pivot 10 (.leaf 28) (.leaf 18)) (.leaf 107))) (.leaf 38))) (.pivot 10 (.pivot 15 (.pivot 18 (.leaf 96) (.leaf 57)) (.leaf 75)) (.leaf 18)))) (.pivot 6 (.leaf 100) (.pivot 10 (.pivot 5 (.leaf 28) (.leaf 3)) (.leaf 138)))))) (.pivot 12 (.pivot 0 (.pivot 6 (.leaf 100) (.pivot 7 (.pivot 11 (.leaf 106) (.pivot 5 (.leaf 13) (.pivot 10 (.leaf 51) (.leaf 8)))) (.pivot 11 (.pivot 5 (.leaf 13) (.pivot 10 (.leaf 16) (.leaf 131))) (.leaf 139)))) (.pivot 10 (.pivot 6 (.leaf 100) (.pivot 7 (.pivot 11 (.leaf 106) (.pivot 5 (.leaf 69) (.leaf 101))) (.pivot 5 (.pivot 11 (.leaf 142) (.leaf 139)) (.leaf 3)))) (.leaf 80))) (.leaf 22)))) (.pivot 18 (.pivot 14 (.pivot 11 (.leaf 94) (.pivot 6 (.leaf 54) (.leaf 39))) (.pivot 4 (.leaf 53) (.pivot 12 (.pivot 0 (.pivot 7 (.pivot 6 (.leaf 54) (.pivot 11 (.pivot 5 (.leaf 156) (.pivot 10 (.leaf 16) (.leaf 63))) (.leaf 39))) (.leaf 6)) (.pivot 5 (.pivot 10 (.pivot 7 (.leaf 69) (.leaf 6)) (.leaf 80)) (.leaf 159))) (.leaf 22)))) (.pivot 7 (.pivot 12 (.pivot 6 (.pivot 11 (.leaf 64) (.pivot 15 (.pivot 16 (.leaf 37) (.pivot 10 (.pivot 5 (.leaf 69) (.pivot 0 (.leaf 56) (.pivot 4 (.leaf 55) (.pivot 14 (.leaf 88) (.leaf 159))))) (.pivot 0 (.pivot 5 (.leaf 1) (.leaf 63)) (.leaf 144)))) (.leaf 151))) (.pivot 11 (.pivot 5 (.pivot 10 (.leaf 69) (.pivot 0 (.leaf 156) (.pivot 14 (.leaf 88) (.pivot 4 (.pivot 15 (.pivot 16 (.leaf 75) (.leaf 144)) (.leaf 89)) (.leaf 80))))) (.pivot 15 (.pivot 14 (.leaf 88) (.pivot 0 (.pivot 10 (.leaf 16) (.leaf 63)) (.pivot 4 (.pivot 17 (.leaf 95) (.leaf 170)) (.leaf 159)))) (.leaf 89))) (.leaf 39))) (.pivot 14 (.pivot 6 (.pivot 16 (.pivot 11 (.leaf 123) (.pivot 15 (.leaf 37) (.leaf 151))) (.leaf 57)) (.pivot 15 (.pivot 11 (.pivot 16 (.leaf 158) (.leaf 57)) (.leaf 39)) (.leaf 89))) (.pivot 4 (.pivot 16 (.pivot 6 (.leaf 55) (.pivot 11 (.pivot 5 (.pivot 0 (.leaf 87) (.pivot 10 (.leaf 30) (.leaf 18))) (.pivot 17 (.leaf 33) (.leaf 121))) (.leaf 39))) (.leaf 57)) (.leaf 22)))) (.pivot 12 (.pivot 16 (.pivot 11 (.pivot 5 (.pivot 10 (.pivot 6 (.leaf 8) (.pivot 4 (.leaf 30) (.pivot 14 (.leaf 28) (.leaf 6)))) (.pivot 4 (.pivot 6 (.leaf 55) (.pivot 15 (.leaf 75) (.leaf 89))) (.pivot 14 (.pivot 17 (.leaf 147) (.leaf 58)) (.leaf 6)))) (.pivot 0 (.pivot 10 (.leaf 16) (.leaf 63)) (.leaf 3))) (.pivot 6 (.pivot 4 (.leaf 55) (.pivot 14 (.pivot 5 (.pivot 17 (.leaf 147) (.leaf 58)) (.pivot 17 (.leaf 147) (.leaf 58))) (.leaf 6))) (.leaf 39))) (.leaf 160)) (.leaf 34)))))) (.pivot 0 (.pivot 4 (.pivot 8 (.leaf 24) (.pivot 13 (.pivot 10 (.leaf 46) (.pivot 7 (.pivot 12 (.leaf 65) (.pivot 5 (.leaf 91) (.pivot 6 (.pivot 11 (.leaf 109) (.leaf 35)) (.leaf 73)))) (.pivot 5 (.leaf 91) (.pivot 11 (.pivot 18 (.leaf 53) (.pivot 6 (.leaf 109) (.leaf 2))) (.leaf 132))))) (.pivot 7 (.pivot 18 (.leaf 53) (.pivot 16 (.pivot 11 (.pivot 5 (.leaf 87) (.pivot 6 (.pivot 12 (.leaf 64) (.pivot 10 (.leaf 169) (.leaf 63))) (.pivot 15 (.pivot 12 (.leaf 75) (.pivot 17 (.leaf 33) (.pivot 14 (.leaf 158) (.leaf 26)))) (.leaf 89)))) (.pivot 5 (.leaf 87) (.pivot 6 (.pivot 15 (.leaf 37) (.leaf 151)) (.leaf 39)))) (.pivot 12 (.pivot 11 (.pivot 5 (.leaf 145) (.pivot 6 (.leaf 64) (.pivot 15 (.pivot 14 (.leaf 88) (.pivot 10 (.pivot 17 (.leaf 157) (.leaf 26)) (.leaf 63))) (.leaf 84)))) (.leaf 164)) (.leaf 57)))) (.pivot 11 (.pivot 18 (.leaf 53) (.pivot 16 (.pivot 12 (.pivot 15 (.leaf 75) (.leaf 167)) (.leaf 34)) (.leaf 160))) (.leaf 40))))) (.pivot 14 (.pivot 7 (.pivot 12 (.leaf 88) (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 158) (.pivot 13 (.pivot 6 (.leaf 109) (.pivot 10 (.leaf 46) (.pivot 5 (.leaf 91) (.leaf 73)))) (.pivot 18 (.leaf 72) (.leaf 57)))) (.pivot 10 (.pivot 5 (.leaf 28) (.pivot 8 (.leaf 52) (.pivot 6 (.leaf 123) (.pivot 18 (.leaf 173) (.leaf 89))))) (.pivot 6 (.leaf 123) (.pivot 5 (.pivot 16 (.pivot 17 (.leaf 33) (.leaf 95)) (.leaf 84)) (.leaf 73))))) (.leaf 35))) (.pivot 6 (.pivot 11 (.leaf 123) (.pivot 10 (.pivot 13 (.leaf 46) (.pivot 8 (.leaf 52) (.leaf 40))) (.pivot 5 (.pivot 8 (.leaf 13) (.pivot 13 (.leaf 91) (.leaf 40))) (.leaf 132)))) (.leaf 2))) (.pivot 12 (.pivot 13 (.pivot 7 (.leaf 65) (.pivot 8 (.pivot 5 (.leaf 13) (.pivot 6 (.pivot 11 (.leaf 39) (.pivot 15 (.pivot 10 (.leaf 46) (.leaf 132)) (.pivot 10 (.leaf 46) (.leaf 132)))) (.leaf 2))) (.leaf 6))) (.pivot 11 (.pivot 7 (.pivot 6 (.leaf 64) (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 31) (.pivot 5 (.leaf 13) (.pivot 10 (.leaf 51) (.leaf 76)))) (.pivot 5 (.leaf 13) (.pivot 10 (.leaf 51) (.leaf 76)))) (.leaf 11))) (.pivot 8 (.pivot 6 (.pivot 5 (.leaf 13) (.pivot 10 (.leaf 130) (.leaf 131))) (.leaf 2)) (.leaf 6))) (.leaf 98))) (.leaf 120)))) (.pivot 7 (.pivot 12 (.pivot 14 (.leaf 88) (.pivot 13 (.leaf 65) (.pivot 4 (.pivot 8 (.leaf 24) (.pivot 5 (.pivot 10 (.leaf 69) (.pivot 6 (.pivot 18 (.leaf 53) (.pivot 15 (.pivot 16 (.leaf 37) (.leaf 144)) (.leaf 48))) (.leaf 36))) (.pivot 11 (.pivot 6 (.leaf 64) (.leaf 1)) (.leaf 41)))) (.pivot 11 (.pivot 10 (.pivot 5 (.leaf 69) (.pivot 6 (.leaf 64) (.leaf 1))) (.leaf 80)) (.leaf 98))))) (.pivot 11 (.pivot 14 (.pivot 16 (.pivot 15 (.leaf 158) (.pivot 8 (.pivot 17 (.leaf 31) (.pivot 4 (.leaf 24) (.leaf 95))) (.pivot 6 (.leaf 123) (.pivot 5 (.pivot 10 (.leaf 28) (.leaf 18)) (.leaf 1))))) (.pivot 6 (.leaf 123) (.pivot 15 (.pivot 10 (.pivot 5 (.leaf 28) (.leaf 1)) (.leaf 18)) (.leaf 84)))) (.pivot 4 (.pivot 16 (.pivot 8 (.leaf 24) (.pivot 17 (.leaf 33) (.leaf 121))) (.pivot 18 (.leaf 53) (.leaf 148))) (.leaf 120))) (.leaf 35))) (.pivot 11 (.pivot 6 (.pivot 14 (.leaf 123) (.pivot 8 (.pivot 13 (.leaf 39) (.pivot 4 (.leaf 24) (.pivot 12 (.pivot 10 (.pivot 5 (.leaf 8) (.leaf 3)) (.leaf 80)) (.leaf 22)))) (.pivot 12 (.pivot 5 (.pivot 18 (.pivot 13 (.leaf 109) (.pivot 4 (.leaf 53) (.leaf 6))) (.pivot 10 (.leaf 8) (.pivot 15 (.pivot 16 (.leaf 75) (.leaf 160)) (.leaf 150)))) (.leaf 3)) (.leaf 81)))) (.leaf 2)) (.pivot 5 (.pivot 10 (.pivot 14 (.leaf 28) (.pivot 8 (.pivot 4 (.leaf 24) (.pivot 13 (.leaf 63) (.leaf 98))) (.leaf 168))) (.leaf 16)) (.leaf 3)))))) 516 8 (by decide +kernel)
theorem forces_002970 : MaskForcesClause (m := 20) fixedMasks 16896 12 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 12 (.leaf 88) (.pivot 11 (.pivot 16 (.pivot 15 (.leaf 158) (.pivot 6 (.leaf 123) (.pivot 5 (.pivot 10 (.leaf 28) (.pivot 0 (.pivot 8 (.pivot 17 (.leaf 31) (.pivot 4 (.leaf 87) (.pivot 1 (.leaf 165) (.leaf 95)))) (.pivot 4 (.leaf 87) (.pivot 1 (.pivot 13 (.leaf 99) (.leaf 61)) (.leaf 100)))) (.leaf 18))) (.pivot 17 (.leaf 33) (.pivot 0 (.pivot 10 (.pivot 18 (.pivot 1 (.leaf 16) (.pivot 4 (.pivot 13 (.leaf 47) (.leaf 61)) (.leaf 95))) (.leaf 50)) (.leaf 43)) (.leaf 44)))))) (.pivot 13 (.pivot 6 (.leaf 109) (.pivot 5 (.pivot 10 (.leaf 28) (.pivot 0 (.pivot 1 (.leaf 99) (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 49)) (.leaf 84))) (.leaf 18))) (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 49)) (.pivot 0 (.pivot 10 (.pivot 1 (.leaf 16) (.leaf 84)) (.leaf 122)) (.leaf 103))))) (.leaf 61))) (.pivot 16 (.pivot 1 (.pivot 5 (.pivot 0 (.pivot 4 (.leaf 87) (.pivot 15 (.leaf 117) (.pivot 17 (.leaf 33) (.leaf 38)))) (.pivot 10 (.leaf 28) (.leaf 18))) (.pivot 17 (.leaf 33) (.pivot 6 (.pivot 4 (.leaf 55) (.pivot 18 (.pivot 8 (.leaf 160) (.pivot 0 (.pivot 15 (.leaf 37) (.leaf 38)) (.leaf 13))) (.leaf 50))) (.pivot 0 (.pivot 10 (.pivot 13 (.pivot 18 (.pivot 15 (.leaf 48) (.leaf 38)) (.leaf 50)) (.leaf 61)) (.leaf 8)) (.leaf 107))))) (.leaf 35)) (.pivot 13 (.pivot 10 (.pivot 5 (.leaf 28) (.pivot 0 (.pivot 1 (.pivot 4 (.leaf 47) (.pivot 18 (.pivot 15 (.leaf 48) (.leaf 75)) (.leaf 49))) (.leaf 35)) (.pivot 15 (.pivot 1 (.pivot 18 (.pivot 6 (.pivot 8 (.leaf 89) (.leaf 13)) (.leaf 107)) (.leaf 49)) (.leaf 35)) (.leaf 75)))) (.pivot 0 (.pivot 1 (.pivot 5 (.pivot 15 (.pivot 18 (.leaf 154) (.leaf 49)) (.leaf 75)) (.pivot 15 (.pivot 18 (.pivot 6 (.pivot 8 (.leaf 89) (.leaf 66)) (.leaf 8)) (.leaf 49)) (.leaf 75))) (.leaf 35)) (.leaf 18))) (.leaf 61))))) (.pivot 5 (.pivot 11 (.pivot 6 (.leaf 123) (.pivot 1 (.pivot 0 (.pivot 8 (.leaf 165) (.leaf 59)) (.pivot 10 (.leaf 28) (.pivot 18 (.pivot 12 (.pivot 16 (.leaf 148) (.pivot 15 (.leaf 72) (.leaf 37))) (.leaf 18)) (.pivot 12 (.pivot 16 (.pivot 17 (.leaf 147) (.leaf 50)) (.leaf 49)) (.leaf 18))))) (.leaf 2))) (.pivot 1 (.pivot 10 (.leaf 28) (.pivot 0 (.pivot 8 (.pivot 18 (.pivot 15 (.leaf 118) (.pivot 12 (.pivot 16 (.leaf 148) (.pivot 4 (.leaf 110) (.pivot 6 (.leaf 1) (.leaf 37)))) (.pivot 6 (.leaf 1) (.leaf 64)))) (.pivot 4 (.leaf 110) (.pivot 17 (.pivot 16 (.pivot 12 (.leaf 147) (.pivot 6 (.leaf 1) (.leaf 64))) (.leaf 49)) (.leaf 50)))) (.leaf 59)) (.pivot 12 (.pivot 16 (.pivot 17 (.leaf 147) (.pivot 18 (.leaf 148) (.leaf 50))) (.pivot 6 (.pivot 18 (.pivot 15 (.pivot 8 (.leaf 89) (.leaf 59)) (.leaf 137)) (.leaf 49)) (.leaf 138))) (.leaf 18)))) (.pivot 13 (.pivot 10 (.leaf 28) (.pivot 12 (.pivot 16 (.pivot 18 (.leaf 57) (.pivot 17 (.leaf 125) (.leaf 50))) (.pivot 6 (.pivot 18 (.pivot 0 (.pivot 8 (.pivot 4 (.leaf 110) (.pivot 15 (.leaf 89) (.leaf 84))) (.leaf 59)) (.leaf 16)) (.leaf 49)) (.leaf 2))) (.leaf 35))) (.leaf 92)))) (.pivot 0 (.pivot 11 (.pivot 6 (.leaf 123) (.pivot 1 (.pivot 10 (.leaf 16) (.pivot 13 (.pivot 18 (.pivot 15 (.leaf 72) (.pivot 12 (.pivot 16 (.leaf 57) (.leaf 37)) (.leaf 69))) (.pivot 17 (.pivot 16 (.pivot 12 (.leaf 125) (.leaf 69)) (.leaf 49)) (.leaf 50))) (.leaf 126))) (.leaf 2))) (.pivot 1 (.pivot 10 (.pivot 13 (.pivot 4 (.leaf 47) (.pivot 18 (.pivot 15 (.leaf 48) (.pivot 12 (.pivot 16 (.leaf 57) (.pivot 8 (.pivot 6 (.leaf 36) (.leaf 37)) (.leaf 59))) (.pivot 8 (.pivot 6 (.leaf 36) (.leaf 64)) (.leaf 59)))) (.pivot 8 (.pivot 6 (.leaf 36) (.pivot 17 (.pivot 16 (.pivot 12 (.leaf 125) (.leaf 64)) (.leaf 49)) (.leaf 50))) (.leaf 59)))) (.pivot 8 (.pivot 12 (.pivot 18 (.pivot 16 (.leaf 148) (.pivot 15 (.leaf 150) (.leaf 108))) (.pivot 16 (.pivot 17 (.leaf 147) (.leaf 50)) (.leaf 49))) (.leaf 61)) (.leaf 59))) (.pivot 12 (.pivot 16 (.pivot 13 (.pivot 17 (.leaf 125) (.pivot 18 (.leaf 57) (.leaf 50))) (.leaf 126)) (.pivot 13 (.pivot 18 (.pivot 6 (.pivot 8 (.pivot 15 (.leaf 89) (.leaf 136)) (.leaf 59)) (.leaf 8)) (.leaf 49)) (.leaf 126))) (.leaf 69))) (.pivot 13 (.pivot 12 (.pivot 16 (.pivot 18 (.leaf 57) (.pivot 17 (.leaf 125) (.leaf 50))) (.pivot 8 (.pivot 10 (.pivot 4 (.leaf 47) (.pivot 6 (.pivot 18 (.pivot 15 (.leaf 89) (.leaf 84)) (.leaf 49)) (.leaf 2))) (.leaf 132)) (.leaf 59))) (.leaf 35)) (.leaf 92)))) (.leaf 3)))) 16896 12 (by decide +kernel)
theorem forces_003343 : MaskForcesClause (m := 20) fixedMasks 512 16396 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 8 (.pivot 12 (.pivot 7 (.leaf 34) (.pivot 18 (.pivot 5 (.pivot 10 (.leaf 63) (.pivot 11 (.pivot 6 (.leaf 39) (.pivot 1 (.pivot 0 (.leaf 41) (.pivot 16 (.leaf 57) (.pivot 15 (.leaf 151) (.leaf 37)))) (.leaf 2))) (.pivot 0 (.pivot 1 (.pivot 15 (.leaf 118) (.pivot 4 (.leaf 110) (.pivot 16 (.leaf 57) (.pivot 6 (.leaf 1) (.leaf 37))))) (.pivot 4 (.leaf 110) (.pivot 16 (.leaf 57) (.pivot 6 (.pivot 15 (.leaf 89) (.leaf 84)) (.leaf 2))))) (.pivot 6 (.pivot 15 (.leaf 89) (.pivot 16 (.leaf 57) (.leaf 137))) (.leaf 138))))) (.pivot 6 (.pivot 11 (.leaf 39) (.pivot 16 (.leaf 57) (.pivot 15 (.leaf 89) (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 36) (.leaf 136)) (.leaf 84)) (.leaf 3))))) (.pivot 16 (.leaf 57) (.pivot 0 (.pivot 15 (.pivot 1 (.pivot 10 (.leaf 48) (.pivot 11 (.leaf 151) (.leaf 8))) (.leaf 2)) (.leaf 37)) (.leaf 3))))) (.pivot 11 (.pivot 6 (.leaf 39) (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 41) (.pivot 16 (.pivot 17 (.leaf 125) (.leaf 50)) (.leaf 49))) (.leaf 2)) (.pivot 5 (.pivot 10 (.leaf 63) (.leaf 173)) (.leaf 3)))) (.pivot 1 (.pivot 0 (.pivot 4 (.pivot 5 (.leaf 110) (.pivot 10 (.leaf 47) (.pivot 15 (.pivot 17 (.leaf 95) (.leaf 50)) (.leaf 72)))) (.pivot 17 (.pivot 16 (.leaf 125) (.leaf 49)) (.leaf 50))) (.pivot 10 (.pivot 5 (.leaf 63) (.leaf 3)) (.leaf 173))) (.leaf 94))))) (.pivot 11 (.pivot 6 (.leaf 39) (.pivot 5 (.pivot 10 (.leaf 63) (.pivot 0 (.pivot 1 (.leaf 41) (.pivot 4 (.leaf 110) (.leaf 120))) (.leaf 18))) (.pivot 0 (.pivot 16 (.pivot 17 (.pivot 7 (.leaf 31) (.pivot 10 (.pivot 1 (.leaf 16) (.leaf 2)) (.leaf 69))) (.leaf 121)) (.pivot 18 (.pivot 15 (.leaf 151) (.pivot 10 (.pivot 1 (.leaf 16) (.leaf 84)) (.leaf 122))) (.leaf 49))) (.pivot 7 (.pivot 16 (.pivot 17 (.leaf 31) (.leaf 121)) (.pivot 18 (.pivot 15 (.leaf 151) (.leaf 103)) (.leaf 49))) (.leaf 3))))) (.pivot 18 (.pivot 10 (.pivot 5 (.leaf 63) (.pivot 17 (.pivot 7 (.pivot 16 (.leaf 31) (.pivot 1 (.pivot 15 (.pivot 4 (.leaf 95) (.leaf 120)) (.leaf 75)) (.leaf 35))) (.pivot 0 (.pivot 1 (.pivot 6 (.leaf 36) (.leaf 64)) (.leaf 35)) (.leaf 3))) (.leaf 121))) (.pivot 0 (.pivot 5 (.pivot 4 (.leaf 110) (.leaf 120)) (.pivot 6 (.pivot 15 (.leaf 89) (.pivot 17 (.pivot 7 (.pivot 16 (.leaf 31) (.leaf 75)) (.leaf 69)) (.leaf 38))) (.leaf 8))) (.leaf 18))) (.pivot 17 (.pivot 1 (.pivot 16 (.pivot 7 (.leaf 31) (.pivot 0 (.pivot 4 (.pivot 5 (.leaf 110) (.pivot 6 (.leaf 55) (.leaf 64))) (.leaf 120)) (.pivot 5 (.pivot 10 (.leaf 63) (.leaf 18)) (.leaf 3)))) (.leaf 49)) (.leaf 35)) (.leaf 50))))) (.pivot 12 (.pivot 7 (.leaf 65) (.leaf 59)) (.leaf 77))) (.pivot 4 (.pivot 8 (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 110) (.pivot 17 (.pivot 16 (.pivot 7 (.leaf 31) (.pivot 10 (.pivot 11 (.leaf 16) (.pivot 12 (.leaf 149) (.leaf 61))) (.leaf 126))) (.pivot 15 (.leaf 95) (.pivot 11 (.pivot 10 (.leaf 16) (.pivot 6 (.leaf 55) (.leaf 112))) (.leaf 108)))) (.leaf 23))) (.pivot 11 (.pivot 12 (.pivot 5 (.leaf 110) (.pivot 10 (.pivot 16 (.leaf 149) (.pivot 6 (.leaf 129) (.pivot 7 (.leaf 113) (.leaf 2)))) (.pivot 7 (.pivot 16 (.pivot 17 (.leaf 31) (.leaf 23)) (.pivot 6 (.leaf 64) (.leaf 115))) (.leaf 126)))) (.leaf 61)) (.leaf 92))) (.pivot 18 (.pivot 12 (.pivot 7 (.pivot 16 (.leaf 160) (.pivot 6 (.pivot 11 (.leaf 64) (.pivot 15 (.leaf 89) (.leaf 108))) (.pivot 5 (.pivot 10 (.leaf 69) (.leaf 46)) (.pivot 15 (.pivot 1 (.pivot 17 (.leaf 95) (.leaf 23)) (.leaf 1)) (.leaf 103))))) (.pivot 5 (.pivot 10 (.pivot 1 (.pivot 6 (.leaf 55) (.pivot 16 (.leaf 146) (.pivot 15 (.pivot 17 (.leaf 95) (.leaf 23)) (.leaf 37)))) (.pivot 6 (.pivot 11 (.leaf 8) (.leaf 92)) (.leaf 2))) (.leaf 46)) (.leaf 3))) (.leaf 61)) (.pivot 10 (.pivot 12 (.pivot 11 (.pivot 5 (.pivot 16 (.leaf 146) (.leaf 49)) (.pivot 17 (.pivot 16 (.pivot 7 (.leaf 31) (.leaf 3)) (.leaf 49)) (.leaf 23))) (.pivot 15 (.pivot 1 (.pivot 17 (.leaf 95) (.leaf 23)) (.leaf 92)) (.leaf 72))) (.leaf 61)) (.leaf 46)))) (.pivot 12 (.pivot 1 (.pivot 0 (.pivot 7 (.pivot 5 (.leaf 145) (.pivot 6 (.leaf 55) (.pivot 11 (.pivot 10 (.leaf 16) (.leaf 63)) (.leaf 39)))) (.leaf 59)) (.pivot 10 (.pivot 5 (.pivot 7 (.leaf 69) (.leaf 59)) (.leaf 13)) (.leaf 46))) (.pivot 11 (.pivot 0 (.pivot 7 (.pivot 6 (.leaf 64) (.leaf 100)) (.leaf 59)) (.pivot 10 (.pivot 5 (.pivot 7 (.leaf 69) (.leaf 59)) (.leaf 13)) (.leaf 46))) (.leaf 92))) (.leaf 61))) (.leaf 21))) 512 16396 (by decide +kernel)
theorem forces_002969 : MaskForcesClause (m := 20) fixedMasks 512 12 := by
  exact mask_tree_join 14 forces_002970 forces_003343

#print axioms forces_000001
#print axioms forces_002378
#print axioms forces_002970
#print axioms forces_003343
#print axioms forces_002969

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002377 : MaskForcesClause (m := 20) fixedMasks 512 8 := by
  exact mask_tree_join 2 forces_002378 forces_002969
theorem forces_003724 : MaskForcesClause (m := 20) fixedMasks 144 520 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 13 (.pivot 8 (.leaf 34) (.pivot 0 (.pivot 1 (.pivot 10 (.pivot 6 (.leaf 56) (.pivot 14 (.leaf 153) (.pivot 11 (.leaf 16) (.leaf 123)))) (.pivot 5 (.pivot 2 (.leaf 86) (.pivot 16 (.leaf 87) (.pivot 11 (.leaf 156) (.pivot 14 (.leaf 155) (.pivot 6 (.leaf 1) (.leaf 123)))))) (.pivot 14 (.pivot 11 (.leaf 152) (.pivot 6 (.leaf 70) (.leaf 8))) (.leaf 28)))) (.pivot 2 (.pivot 14 (.leaf 83) (.pivot 5 (.leaf 86) (.pivot 10 (.leaf 46) (.leaf 28)))) (.pivot 6 (.pivot 16 (.pivot 10 (.leaf 149) (.pivot 11 (.leaf 64) (.pivot 14 (.pivot 5 (.leaf 87) (.leaf 142)) (.leaf 166)))) (.pivot 11 (.leaf 64) (.pivot 14 (.pivot 5 (.leaf 155) (.pivot 10 (.leaf 153) (.leaf 142))) (.leaf 166)))) (.leaf 100)))) (.pivot 1 (.pivot 2 (.pivot 6 (.leaf 161) (.pivot 14 (.leaf 83) (.pivot 11 (.leaf 92) (.leaf 123)))) (.pivot 5 (.pivot 6 (.pivot 16 (.leaf 74) (.pivot 10 (.leaf 69) (.pivot 14 (.leaf 70) (.leaf 52)))) (.pivot 18 (.pivot 11 (.pivot 14 (.leaf 152) (.pivot 10 (.leaf 69) (.leaf 52))) (.pivot 10 (.leaf 69) (.leaf 130))) (.pivot 10 (.leaf 69) (.pivot 14 (.pivot 11 (.leaf 152) (.leaf 130)) (.leaf 52))))) (.leaf 13))) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 69) (.pivot 11 (.leaf 64) (.leaf 16))) (.pivot 2 (.pivot 14 (.leaf 83) (.pivot 10 (.leaf 69) (.leaf 82))) (.leaf 100))) (.pivot 6 (.pivot 14 (.pivot 18 (.pivot 16 (.leaf 57) (.pivot 11 (.leaf 64) (.pivot 2 (.leaf 83) (.leaf 13)))) (.pivot 15 (.pivot 2 (.leaf 83) (.leaf 13)) (.leaf 118))) (.pivot 11 (.leaf 64) (.leaf 165))) (.leaf 1)))))) (.pivot 6 (.pivot 16 (.pivot 0 (.pivot 10 (.leaf 149) (.pivot 5 (.leaf 87) (.leaf 133))) (.pivot 5 (.pivot 10 (.leaf 69) (.pivot 2 (.pivot 8 (.leaf 67) (.pivot 15 (.leaf 37) (.pivot 11 (.leaf 64) (.pivot 18 (.pivot 17 (.leaf 68) (.leaf 104)) (.leaf 151))))) (.leaf 46))) (.pivot 8 (.pivot 2 (.leaf 67) (.leaf 91)) (.pivot 2 (.pivot 17 (.pivot 1 (.leaf 74) (.pivot 11 (.leaf 64) (.leaf 41))) (.leaf 102)) (.leaf 13))))) (.pivot 2 (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 56) (.pivot 11 (.leaf 64) (.pivot 18 (.pivot 15 (.leaf 174) (.leaf 84)) (.leaf 164)))) (.pivot 11 (.leaf 64) (.pivot 1 (.pivot 15 (.pivot 8 (.leaf 100) (.pivot 17 (.leaf 95) (.pivot 5 (.leaf 69) (.leaf 102)))) (.pivot 18 (.pivot 17 (.leaf 68) (.pivot 5 (.leaf 69) (.leaf 102))) (.leaf 151))) (.pivot 5 (.leaf 69) (.leaf 99))))) (.pivot 5 (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 15 (.pivot 18 (.leaf 176) (.pivot 11 (.leaf 64) (.leaf 164))) (.leaf 84))) (.pivot 11 (.leaf 64) (.pivot 15 (.pivot 1 (.pivot 18 (.leaf 96) (.leaf 144)) (.leaf 16)) (.leaf 137)))) (.leaf 133))) (.pivot 11 (.leaf 64) (.pivot 1 (.pivot 0 (.pivot 15 (.pivot 10 (.leaf 56) (.pivot 5 (.leaf 1) (.leaf 133))) (.leaf 108)) (.pivot 10 (.pivot 5 (.leaf 69) (.leaf 91)) (.leaf 46))) (.leaf 92))))) (.pivot 2 (.pivot 11 (.pivot 8 (.pivot 0 (.pivot 1 (.leaf 106) (.pivot 16 (.leaf 67) (.pivot 10 (.leaf 51) (.pivot 5 (.leaf 13) (.leaf 133))))) (.pivot 16 (.leaf 67) (.pivot 1 (.leaf 106) (.pivot 15 (.pivot 17 (.leaf 79) (.leaf 78)) (.leaf 84))))) (.pivot 5 (.pivot 0 (.pivot 1 (.leaf 156) (.pivot 16 (.leaf 87) (.pivot 17 (.pivot 15 (.leaf 85) (.leaf 84)) (.leaf 78)))) (.pivot 10 (.leaf 69) (.pivot 1 (.pivot 15 (.pivot 17 (.leaf 95) (.leaf 104)) (.pivot 18 (.pivot 17 (.leaf 68) (.leaf 104)) (.leaf 89))) (.leaf 36)))) (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 16) (.pivot 17 (.pivot 15 (.leaf 157) (.pivot 16 (.leaf 149) (.leaf 84))) (.leaf 78))) (.pivot 17 (.pivot 15 (.pivot 1 (.leaf 95) (.leaf 1)) (.pivot 18 (.leaf 68) (.leaf 89))) (.leaf 102))) (.leaf 63)))) (.leaf 109)) (.pivot 1 (.pivot 0 (.pivot 11 (.pivot 5 (.leaf 156) (.pivot 10 (.leaf 16) (.leaf 133))) (.leaf 109)) (.pivot 5 (.pivot 10 (.leaf 69) (.leaf 46)) (.leaf 91))) (.leaf 114))))) (.pivot 13 (.pivot 14 (.pivot 11 (.pivot 1 (.leaf 152) (.pivot 15 (.pivot 18 (.leaf 72) (.pivot 2 (.leaf 83) (.pivot 6 (.pivot 16 (.leaf 37) (.leaf 49)) (.leaf 54)))) (.pivot 2 (.leaf 83) (.pivot 6 (.pivot 18 (.pivot 8 (.leaf 39) (.pivot 10 (.pivot 0 (.leaf 153) (.pivot 5 (.leaf 8) (.leaf 13))) (.pivot 0 (.pivot 5 (.pivot 16 (.leaf 87) (.leaf 84)) (.leaf 66)) (.leaf 18)))) (.leaf 96)) (.pivot 18 (.pivot 5 (.pivot 16 (.pivot 8 (.leaf 160) (.leaf 100)) (.leaf 84)) (.pivot 0 (.pivot 10 (.leaf 153) (.leaf 73)) (.leaf 1))) (.leaf 54)))))) (.pivot 0 (.pivot 2 (.leaf 83) (.pivot 1 (.pivot 10 (.leaf 153) (.pivot 16 (.pivot 6 (.leaf 74) (.pivot 17 (.pivot 5 (.leaf 87) (.leaf 8)) (.leaf 116))) (.pivot 15 (.pivot 17 (.leaf 95) (.pivot 6 (.pivot 18 (.pivot 5 (.leaf 1) (.pivot 8 (.leaf 89) (.leaf 66))) (.leaf 49)) (.leaf 116))) (.leaf 75)))) (.leaf 35))) (.pivot 6 (.pivot 1 (.pivot 2 (.leaf 83) (.pivot 16 (.leaf 74) (.pivot 15 (.pivot 5 (.pivot 10 (.leaf 76) (.leaf 18)) (.pivot 17 (.leaf 95) (.leaf 102))) (.leaf 75)))) (.leaf 35)) (.pivot 5 (.pivot 17 (.pivot 1 (.pivot 2 (.leaf 83) (.pivot 10 (.pivot 16 (.pivot 8 (.leaf 32) (.pivot 15 (.leaf 95) (.pivot 18 (.leaf 141) (.leaf 89)))) (.pivot 15 (.leaf 95) (.leaf 75))) (.leaf 18))) (.leaf 35)) (.leaf 116)) (.leaf 107))))) (.pivot 11 (.pivot 0 (.pivot 1 (.pivot 2 (.leaf 92) (.pivot 16 (.pivot 5 (.leaf 87) (.pivot 10 (.leaf 16) (.leaf 28))) (.pivot 18 (.pivot 10 (.leaf 16) (.pivot 5 (.pivot 8 (.leaf 41) (.leaf 77)) (.leaf 28))) (.leaf 49)))) (.pivot 6 (.pivot 16 (.pivot 8 (.leaf 39) (.pivot 10 (.leaf 169) (.pivot 5 (.leaf 87) (.leaf 28)))) (.pivot 2 (.pivot 5 (.leaf 172) (.pivot 10 (.leaf 46) (.leaf 28))) (.pivot 18 (.pivot 8 (.leaf 39) (.leaf 77)) (.leaf 49)))) (.leaf 119))) (.pivot 5 (.pivot 10 (.pivot 6 (.leaf 8) (.pivot 1 (.pivot 2 (.leaf 92) (.pivot 16 (.pivot 8 (.leaf 63) (.leaf 77)) (.pivot 18 (.pivot 17 (.pivot 8 (.leaf 63) (.leaf 77)) (.leaf 121)) (.leaf 49)))) (.leaf 119))) (.leaf 18)) (.leaf 124))) (.pivot 17 (.pivot 1 (.pivot 6 (.pivot 16 (.leaf 74) (.pivot 15 (.leaf 95) (.leaf 75))) (.leaf 123)) (.leaf 35)) (.leaf 121)))) (.pivot 17 (.pivot 2 (.pivot 11 (.pivot 10 (.pivot 16 (.pivot 8 (.leaf 67) (.pivot 15 (.pivot 0 (.leaf 157) (.pivot 1 (.leaf 95) (.pivot 5 (.leaf 136) (.pivot 14 (.leaf 93) (.leaf 124))))) (.pivot 0 (.pivot 6 (.leaf 169) (.pivot 18 (.leaf 68) (.leaf 89))) (.pivot 18 (.leaf 68) (.pivot 6 (.pivot 5 (.leaf 8) (.pivot 1 (.leaf 74) (.leaf 118))) (.leaf 89)))))) (.pivot 18 (.leaf 68) (.leaf 57))) (.pivot 5 (.pivot 16 (.pivot 8 (.leaf 67) (.pivot 0 (.leaf 87) (.leaf 18))) (.pivot 18 (.leaf 68) (.leaf 57))) (.leaf 133))) (.pivot 1 (.pivot 6 (.pivot 16 (.leaf 74) (.pivot 18 (.leaf 68) (.leaf 57))) (.leaf 109)) (.leaf 35))) (.leaf 61)) (.leaf 62)))) 144 520 (by decide +kernel)
theorem forces_004289 : MaskForcesClause (m := 20) fixedMasks 16 648 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 14 (.pivot 2 (.leaf 83) (.pivot 18 (.pivot 11 (.pivot 15 (.leaf 72) (.pivot 8 (.pivot 1 (.leaf 152) (.pivot 6 (.leaf 39) (.leaf 2))) (.leaf 59))) (.pivot 12 (.pivot 16 (.leaf 57) (.pivot 8 (.pivot 10 (.pivot 0 (.leaf 153) (.pivot 5 (.leaf 63) (.leaf 3))) (.pivot 15 (.pivot 6 (.leaf 89) (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 118) (.leaf 8)) (.leaf 138)) (.leaf 2))) (.pivot 0 (.pivot 1 (.pivot 5 (.pivot 6 (.leaf 1) (.leaf 37)) (.leaf 136)) (.leaf 84)) (.leaf 137)))) (.leaf 59))) (.pivot 6 (.pivot 8 (.pivot 10 (.pivot 1 (.pivot 0 (.leaf 36) (.pivot 5 (.leaf 63) (.leaf 3))) (.leaf 35)) (.pivot 0 (.pivot 15 (.leaf 89) (.pivot 1 (.pivot 5 (.leaf 1) (.leaf 69)) (.leaf 35))) (.leaf 18))) (.leaf 59)) (.leaf 64)))) (.leaf 127))) (.pivot 12 (.pivot 8 (.pivot 11 (.pivot 6 (.leaf 39) (.pivot 1 (.pivot 2 (.leaf 92) (.pivot 18 (.pivot 15 (.leaf 151) (.pivot 16 (.leaf 57) (.leaf 37))) (.leaf 127))) (.leaf 2))) (.pivot 6 (.pivot 18 (.pivot 15 (.leaf 89) (.pivot 16 (.leaf 57) (.leaf 158))) (.pivot 2 (.pivot 5 (.pivot 10 (.leaf 63) (.pivot 15 (.pivot 1 (.leaf 100) (.pivot 0 (.leaf 13) (.leaf 16))) (.leaf 72))) (.pivot 0 (.pivot 10 (.leaf 46) (.leaf 28)) (.leaf 3))) (.leaf 127))) (.leaf 123))) (.pivot 17 (.pivot 2 (.pivot 1 (.pivot 15 (.leaf 95) (.pivot 11 (.leaf 92) (.pivot 16 (.pivot 18 (.leaf 57) (.leaf 72)) (.leaf 71)))) (.pivot 11 (.pivot 18 (.leaf 68) (.pivot 15 (.pivot 0 (.pivot 10 (.leaf 46) (.pivot 16 (.leaf 75) (.leaf 160))) (.pivot 5 (.pivot 6 (.pivot 16 (.leaf 75) (.leaf 160)) (.leaf 2)) (.leaf 3))) (.leaf 167))) (.leaf 168))) (.leaf 59)) (.leaf 60))) (.leaf 88))) (.pivot 12 (.pivot 2 (.pivot 11 (.pivot 17 (.pivot 10 (.pivot 15 (.pivot 0 (.leaf 157) (.pivot 1 (.leaf 95) (.pivot 6 (.pivot 5 (.leaf 8) (.leaf 3)) (.leaf 2)))) (.pivot 1 (.pivot 0 (.leaf 16) (.pivot 5 (.pivot 8 (.leaf 142) (.pivot 18 (.leaf 68) (.pivot 6 (.leaf 8) (.leaf 89)))) (.leaf 3))) (.pivot 16 (.pivot 0 (.leaf 149) (.pivot 18 (.leaf 68) (.pivot 5 (.pivot 6 (.leaf 8) (.leaf 2)) (.leaf 3)))) (.leaf 84)))) (.pivot 15 (.pivot 18 (.leaf 68) (.pivot 5 (.pivot 0 (.pivot 1 (.leaf 95) (.pivot 16 (.leaf 75) (.pivot 8 (.leaf 13) (.leaf 160)))) (.leaf 135)) (.leaf 133))) (.pivot 5 (.pivot 0 (.pivot 1 (.pivot 8 (.leaf 13) (.pivot 18 (.leaf 68) (.pivot 6 (.leaf 1) (.leaf 89)))) (.pivot 16 (.pivot 18 (.leaf 68) (.pivot 8 (.leaf 13) (.leaf 167))) (.leaf 84))) (.leaf 135)) (.leaf 133)))) (.pivot 8 (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 16) (.pivot 5 (.leaf 13) (.leaf 133))) (.pivot 6 (.pivot 10 (.leaf 130) (.pivot 5 (.leaf 13) (.leaf 133))) (.leaf 2))) (.pivot 5 (.pivot 10 (.pivot 1 (.leaf 142) (.pivot 6 (.leaf 8) (.leaf 2))) (.leaf 104)) (.leaf 3))) (.leaf 60))) (.pivot 1 (.pivot 6 (.pivot 8 (.leaf 100) (.pivot 17 (.pivot 15 (.leaf 95) (.pivot 16 (.pivot 18 (.leaf 68) (.leaf 151)) (.leaf 42))) (.leaf 60))) (.leaf 109)) (.leaf 134))) (.leaf 128)) (.leaf 65))) 16 648 (by decide +kernel)
theorem forces_003723 : MaskForcesClause (m := 20) fixedMasks 16 520 := by
  exact mask_tree_join 7 forces_003724 forces_004289
theorem forces_004544 : MaskForcesClause (m := 20) fixedMasks 0 536 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 8 (.pivot 6 (.pivot 7 (.pivot 12 (.leaf 34) (.pivot 0 (.pivot 11 (.leaf 39) (.pivot 1 (.pivot 2 (.leaf 100) (.pivot 18 (.pivot 15 (.leaf 89) (.pivot 14 (.pivot 10 (.leaf 36) (.pivot 16 (.leaf 160) (.leaf 75))) (.leaf 120))) (.leaf 53))) (.leaf 35))) (.pivot 5 (.pivot 10 (.leaf 63) (.leaf 18)) (.leaf 90)))) (.leaf 19)) (.pivot 1 (.pivot 11 (.pivot 0 (.pivot 2 (.leaf 92) (.pivot 18 (.pivot 7 (.pivot 15 (.leaf 151) (.pivot 12 (.leaf 34) (.pivot 5 (.leaf 41) (.pivot 10 (.leaf 16) (.pivot 14 (.pivot 16 (.leaf 160) (.leaf 122)) (.leaf 28)))))) (.leaf 19)) (.leaf 53))) (.pivot 5 (.pivot 2 (.leaf 92) (.pivot 18 (.pivot 7 (.pivot 12 (.leaf 34) (.pivot 16 (.leaf 160) (.pivot 10 (.leaf 63) (.leaf 18)))) (.leaf 19)) (.leaf 53))) (.leaf 90))) (.pivot 12 (.pivot 7 (.leaf 34) (.leaf 19)) (.leaf 20))) (.leaf 15))) (.pivot 7 (.pivot 2 (.pivot 6 (.pivot 5 (.pivot 12 (.pivot 0 (.leaf 86) (.pivot 11 (.leaf 64) (.pivot 10 (.leaf 69) (.pivot 1 (.leaf 161) (.leaf 16))))) (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 0 (.leaf 172) (.leaf 18))) (.pivot 15 (.pivot 0 (.pivot 1 (.leaf 1) (.leaf 35)) (.pivot 10 (.pivot 1 (.leaf 115) (.leaf 35)) (.leaf 18))) (.pivot 1 (.pivot 14 (.pivot 0 (.leaf 1) (.pivot 10 (.leaf 115) (.leaf 18))) (.leaf 120)) (.leaf 35))))) (.pivot 0 (.pivot 12 (.pivot 1 (.leaf 161) (.pivot 10 (.leaf 46) (.pivot 11 (.leaf 64) (.leaf 30)))) (.pivot 10 (.leaf 46) (.leaf 162))) (.leaf 90))) (.pivot 1 (.pivot 0 (.pivot 11 (.leaf 92) (.pivot 12 (.pivot 5 (.leaf 86) (.pivot 10 (.leaf 46) (.leaf 8))) (.leaf 20))) (.pivot 5 (.pivot 11 (.leaf 92) (.pivot 12 (.pivot 10 (.leaf 69) (.leaf 9)) (.leaf 20))) (.leaf 90))) (.leaf 7))) (.leaf 0)) (.leaf 4))) (.pivot 2 (.pivot 12 (.pivot 0 (.pivot 1 (.pivot 7 (.pivot 11 (.pivot 8 (.leaf 106) (.pivot 5 (.leaf 156) (.pivot 10 (.leaf 16) (.leaf 63)))) (.pivot 6 (.pivot 10 (.leaf 56) (.pivot 5 (.leaf 1) (.leaf 133))) (.leaf 109))) (.leaf 19)) (.pivot 6 (.pivot 7 (.pivot 11 (.leaf 64) (.pivot 14 (.pivot 10 (.pivot 8 (.leaf 51) (.pivot 18 (.leaf 173) (.pivot 15 (.pivot 16 (.leaf 37) (.leaf 164)) (.leaf 151)))) (.pivot 5 (.pivot 18 (.leaf 175) (.pivot 16 (.pivot 8 (.leaf 13) (.pivot 15 (.leaf 37) (.leaf 151))) (.leaf 164))) (.leaf 30))) (.leaf 98))) (.leaf 19)) (.leaf 15))) (.pivot 5 (.pivot 10 (.pivot 7 (.leaf 69) (.leaf 19)) (.leaf 47)) (.leaf 90))) (.leaf 163)) (.leaf 14))) 0 536 (by decide +kernel)

#print axioms forces_002377
#print axioms forces_003724
#print axioms forces_004289
#print axioms forces_003723
#print axioms forces_004544

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003722 : MaskForcesClause (m := 20) fixedMasks 0 520 := by
  exact mask_tree_join 4 forces_003723 forces_004544
theorem forces_002376 : MaskForcesClause (m := 20) fixedMasks 0 8 := by
  exact mask_tree_join 9 forces_002377 forces_003722
theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 3 forces_000001 forces_002376

#print axioms forces_003722
#print axioms forces_002376
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [896, 1920, 1952, 1984, 2016, 1152, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 136, 164, 176, 257, 258, 260, 328, 336, 513, 514, 516, 584, 592, 1026, 1060, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[36, 144, 160, 1032, 1040, 1056, 1088], [129], [130], [257], [260], [258], [514], [132, 144, 160]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨796, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨202, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨169, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨920, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16668, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16792, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨858, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨3929, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨19801, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16730, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨22872, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨293, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨8732, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨602, ⟨[(2,5), (4,5), (1,7), (2,7), (1,8), (4,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3075, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3673, ⟨[(2,5), (4,5), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5129, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨664, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6744, ⟨[(2,5), (4,5), (1,8), (4,8), (1,9), (2,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24604, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨28696, ⟨[(2,5), (4,5), (3,6), (4,6), (2,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨155660, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788, ⟨[(3,6), (4,6), (3,7), (4,7)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨138056, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨147786, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153928, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17952, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨655657, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3634, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197504, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨213376, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197248, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12672, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨6154, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨9539, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨98496, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨169992, ⟨[(2,5), (4,5), (1,9), (2,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨10560, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10634, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨10531, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨108928, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨169064, ⟨[(2,5), (4,5), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨163945, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨107907, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨9221, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨9745, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨304131, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327692, ⟨[(2,7), (3,7), (2,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393228, ⟨[(2,5), (4,5), (2,7), (3,7), (3,10), (4,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5509, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨17669, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨262676, ⟨[(3,6), (4,6), (3,7), (4,7)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨262726, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨594, ⟨[(1,7), (4,7), (1,8), (4,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5315, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨339968, ⟨[(2,9), (3,9), (2,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393608, ⟨[(2,5), (4,5), (2,8), (3,8), (3,10), (4,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132, 144, 160]⟩⟩,
  .edge ⟨131976, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12300, ⟨[(2,7), (3,7), (2,9), (3,9)], [132, 144, 160]⟩⟩,
  .edge ⟨143880, ⟨[(2,5), (4,5), (3,6), (4,6), (2,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9504, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6336, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨12928, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨5420, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132, 144, 160]⟩⟩,
  .edge ⟨65940, ⟨[(2,5), (4,5), (3,7), (4,7), (2,8), (3,8)], [132, 144, 160]⟩⟩,
  .edge ⟨393236, ⟨[(3,7), (4,7), (3,10), (4,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5280, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨28882, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨117120, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨313344, ⟨[(3,6), (4,6), (1,9), (4,9), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5226, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨65746, ⟨[(2,5), (4,5), (1,7), (4,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨104448, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨25714, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20748, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132, 144, 160]⟩⟩,
  .edge ⟨131658, ⟨[(2,5), (4,5), (1,7), (2,7), (1,8), (4,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨170388, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [132, 144, 160]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25625, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20864, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨17731, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨24596, ⟨[(3,6), (4,6), (3,7), (4,7)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98314, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨170161, ⟨[(0,7), (4,7), (0,8), (2,8), (1,9), (2,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨12453, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨65713, ⟨[(2,5), (4,5), (0,7), (4,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21120, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨295232, ⟨[(1,8), (3,8), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨569, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (4,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8741, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨10246, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨182272, ⟨[(1,9), (4,9), (1,10), (4,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨280582, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨163858, ⟨[(1,7), (4,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨294918, ⟨[(1,7), (3,7), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨172550, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26650, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10787, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨326, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨26745, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨131625, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (4,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98409, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨140809, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨108105, ⟨[(3,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨6534, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨6249, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨108556, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132, 144, 160]⟩⟩,
  .edge ⟨10816, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨817, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107084, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132, 144, 160]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107628, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132, 144, 160]⟩⟩,
  .edge ⟨6033, ⟨[(3,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8774, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨9318, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨137800, ⟨[(2,5), (4,5), (1,8), (4,8), (1,9), (2,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98467, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨295203, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21066, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20504, ⟨[(2,5), (4,5), (2,9), (4,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨151560, ⟨[(2,5), (4,5), (2,9), (4,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨103520, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨19008, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨21033, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨209408, ⟨[(2,5), (4,5), (3,6), (4,6), (2,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9388, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132, 144, 160]⟩⟩,
  .edge ⟨262796, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [132, 144, 160]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8844, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [132, 144, 160]⟩⟩,
  .edge ⟨3921, ⟨[(3,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3397, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨25784, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3242, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨9760, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨10890, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨9865, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101536, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨101385, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨3273, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨26840, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨304224, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨337056, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3366, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨304329, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨336905, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨71472, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨217088, ⟨[(2,5), (4,5), (2,9), (4,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨348160, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨70673, ⟨[(2,5), (4,5), (0,7), (4,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨312323, ⟨[(3,6), (4,6), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨305152, ⟨[(1,9), (3,9), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26642, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25617, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295459, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨28849, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6307, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨166929, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨117376, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨16697, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328064, ⟨[(2,8), (3,8), (2,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12486, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨5944, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12824, ⟨[(2,5), (4,5), (3,6), (4,6), (2,9), (3,9)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨337930, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18723, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨18694, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨295306, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18826, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨68817, ⟨[(2,5), (4,5), (0,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨147753, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨221349, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10341, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨279557, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨300229, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨282789, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [129]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295013, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [36, 144, 160, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AlIHAQHTADSJAA_bAAGFAAAcAAIZAAFGAAQBAALLAAC0AANVAABeAAPPAAAmAACKAAuDAATNAAAeAAVPAAAmAAtXAAYdAADEAAkVAAbLAAA8AAjlAAehAAFIAAiRAAhfAAEuAABKAAAaAAFeAAsRAArlAAofAAEuAAqhAAFIAABKAAFaAABmAACAAAwPAAAmAA4XAAzNAADaAA3VAA2LAAEKAAACAABwAA-RAA9LAA8VAAB-AAAgAAE4AADUACLRABCPAAAIABEFAAAAABaNABHDAAAOABRBABKLAAC0ABQXABNZAAAoABPVAAASAACKAAC4ABZXABUZAAAoABYLABXVAAAQAABcAACsAAC4ABoLABdBAAC0ABhZABgVAAFEAABcABnDABmVABlXAAA8AACAAABcAAFCACCZAB9XAB0fABtDAABGABvdAADwABzBAByVAAAkAADmAAACAB6BAB3VAAAkAB5DAABGAADmAB8DAABGAAACACBVACABAAAkAAFYAAAQACKBACJXACIVACHDAAAgAAFCAACKAACAAACsAC3NACODAAAeACUXACRZAAAoACTPAAAmAABEACkBACXLAAC0ACjFACalAABqACcPAAAmACiZAChhACgVAAAkAAB-AAFAAABEAAC4AC2FACnlAABqACpPAAAmAC1fAC0ZACzLACyVACvdAAA4ACxhAAD0AAFAAAAgAABSAABEAAEuAAC4AC5PAAAmADRZADABAC9LAAC0AC_VAAAkAAB-ADQXADDDAABGADPFADGlAABqADOfADJdAADwADNVADMhAACWAAFAAABIAACyAADIAABOAABEAHSPAFFbADWZAACCADYFAAEAADoXADbDAAEMADdNAADaADnRADgjAAB4ADmfADjhAABUADllAAEuAACIAAC-AADIAECjADrRAAB4AD1BADuLAAAGADwVAADQAD0DADzNAAAEAAAQAAEcAD9DAD4NAAAEAD8VAD7LAAEKAAAaAAEEAEBVAEALAAEKAAAaAAAgAEkVAEXfAEGLAAEKAEIBAAEOAEQDAELhAACoAEPlAEORAAFOAAAaAACIAEWRAEVlAEUNAACyAAACAACIAAAaAEjlAEaLAAEKAEcBAAEOAEiDAEhhAEgRAAFAAAAaAACWAAC-AACIAE8fAExDAEohAACoAEwBAEvlAEsLAAAGAEuNAAAEAAAQAACIAAEqAE7BAE0LAAAGAE6RAE5lAE4NAACyAAAQAACIAAEcAAAgAFEBAFDDAFANAAAEAFCLAAAGAAAQAAC-AAE6AGRdAFIZAACwAFqRAFLjAAB4AFNFAAB2AFhDAFQXAAFQAFglAFTfAAFOAFbBAFWLAAAGAFYNAAAEAFahAAFAAACWAFfVAFehAAFAAACWAABcAACIAFpfAFoXAFlhAACOAFnlAACQAAByAAC4AAC-AGEXAFtNAAD2AF_lAFwFAAD-AF2LAFzBAAAGAF1VAAA4AABcAF-VAF5fAACQAF9DAF8BAAAgAAAaAADIAAB-AGDfAGChAAE8AAByAACyAGQNAGHDAAAEAGPFAGKlAAD-AGOfAGNhAABKAAByAAEuAAC4AABOAHRFAGUlAAD-AHIXAGrZAGYNAACAAGaRAAB2AGkVAGdBAAAkAGjfAGgDAABGAGiLAACKAAACAACyAGmDAABGAGqBAGpLAAAGAAB-AABIAHHhAGuRAAB2AHCVAG5fAGyBAAESAG0DAACoAG2LAAEQAG4NAABKAAACAHBNAG8DAAAEAG-BAAEUAHALAAAQAADsAACyAHGBAHFLAAAGAAB-AAEyAAByAHQfAHLRAAB2AHPDAHONAAAEAABOAAEwAACQAACmALGZAINbAHWjAAB8AHYFAAB6AHiXAHbDAABGAHdNAADaAHhhAHglAAByAACIAACUAHuVAHlLAAEKAHphAHolAAByAACIAHtRAHsBAAAkAACuAACGAHyhAHxlAAByAACIAIMRAIDfAH-BAH9lAH4NAACyAH8LAH7DAADsAACUAAAQAACIAICNAIBlAACyAACIAAFSAILBAIKDAIJLAIIdAAD4AAC6AAEQAAC-AAE6AACGAJXdAIaXAIRjAADyAITDAABGAIVNAAD2AIZhAIYfAACWAAC-AACUAIwBAIdLAAD4AIfVAAAkAIvNAIiDAADuAIuFAIrhAImlAABiAIojAADyAIqRAACaAAB-AItRAACaAAB-AAC4AAAQAJGDAIzNAADuAI_hAI6FAI3lAABiAI5RAACaAABOAI-LAI9VAAA4AABcAAFYAJFRAJEVAJDLAAA4AACuAAFSAABOAJWFAJRhAJKlAABiAJQVAJNLAAA4AJPRAACaAABSAAAgAJVLAJUVAAA4AAAgAACuAAC4AKZXAJ-BAJvNAJcLAADWAJejAADoAJgDAABGAJuFAJjVAAAkAJnhAJmfAACWAAC-AJtRAJsfAJrlAACyAAEaAAC-AABAAACmAJxDAABGAJ9FAJ8hAJ1fAACWAJ5LAJ4jAADMAAC-AJ7VAAAkAACYAACUAACmAKYFAKBDAABGAKXVAKQhAKFfAACWAKPjAKINAADoAKKlAABiAKOLAKNRAACEAACyAAACAAC-AKWNAKTjAADoAKVLAAAQAACuAACUAAEyAACmALFDAK8fAK7FAKqNAKflAABsAKlLAKiBAAACAKkVAACSAAEyAKnhAACoAKpRAADIAAFAAKslAADAAK6RAK1VAKwBAAAkAKyLAACEAK0hAACoAACuAK5BAK4LAAAaAAAQAAEyAABOAACmALElALDFALANAABsALChAABiAABKAACmAACQAAEwAOGbAMbNALYFALLDAADkALRBALOLAAC2ALQVAABcAACKALTXAADaALXLALWVAAEKAAAgAAE4ALaXAADaAMIRALxLALeVAAB-ALoBALhjAADMALlfALklAACyAACIALnDAAACAAC-ALwDALrjAACcALvfALuhAACoAAEqAAE6AAAgAL_BAL-VAL1DAABIAL7fAL4lAACyAL6jAADQAACIAL9jAADQAAC-AACKAMHDAMGhAMDjAACcAMFfAACoAACqAACuAAE4AMSBAMRhAMQDAMNfAACoAMPjAACcAACeAADUAACGAMaDAMZhAMYVAMXLAAEKAAAaAABmAACGAADUANjhAMuFAMtXAMgDAAC4AMmBAMjVAABcAMlLAAC2AACKAMofAADYAMsVAMrLAAEKAAACAABwAACAANEVAMxLAAEKAM7BAM6XAM1fAAESAM3DAAAgAM5lAAEgAADAAACAANDDAM-fAACoANClANBXAAFIAACAAAFgAAACANaBANZXANKDANJLAADGAACKANSfANNlAAEuANRjANQLAADMAACKAACIANYRANXjANWLAADMAACKAAC-AADIAACAANiDANhXANelAAFIANgfAACoAAFcAACAAABwAOBBANyLANvRANoFAAAaANqjAADMANuDANtXAABSAACAAACUANxFAAC2AACGAOAVAN1FAABcAN_RAN-fAN9XAN6lAAEuAN8jAADQAACIAACAAABKAACGAACKAOFVAOELAAEKAACuAAEqAQGRAPNBAOqDAOdLAOMNAAACAOQdAOPXAAFKAACAAOWlAOTfAADsAOVFAAAaAACmAOchAObXAOaFAAAaAACmAACAAAByAOlNAOgFAADIAOkdAOjVAACkAACKAACmAOpVAOoXAAAgAACAAACKAPGFAOtLAAAaAO_NAO2lAO1VAOydAABoAO0XAAEEAAEwAACKAO6XAO5VAAEEAACKAO-dAO9VAABoAACKAAEwAPFhAPEVAPDdAABoAACMAACKAACUAPMNAPLdAPKXAAD2AAC4AACmAAFCAPrDAPkFAPRNAADIAPbhAPaXAPVdAAFMAPZLAPYVAAEcAAEyAAE2AACAAPjVAPiXAPfdAAFMAPhLAAEcAACuAACAAAEqAPqdAPpLAPoVAAA4AABcAACsAACmAP_VAP0LAPvdAAA4APzXAPyNAAAQAACMAAEwAP-FAP9hAP8XAP7dAP6NAAD2AAACAAE2AAE4AACuAACsAQFNAQEdAQDXAAD2AAAgAAEyAABwAABEAb5FAWEdASjbAQMJAAAqAQyRAQPZAAB6AQfDAQSXAAC4AQaBAQVVAABcAQXLAAAaAQZPAAB2AACKAQcPAAB2AQeNAADIAACAAQnBAQiVAABcAQkLAAAaAQmPAAB2AACKAQpPAAB2AQxLAQwNAQtXAABOAQvVAAB-AAAgAABuAAEiAR0BARLlAQ2VAABcAQ4ZAAB6ARAXAQ7fAACQAQ9DAAC4AQ_jAAAuAAC-ARILARDjAAAuARFhAABiARHPAAAGAAA-ARKhAABiAAEkARNZAAB6ARhPARQLAAAGARSVAABcARYDARVNAAAEARXXAAC4AAAQARgNARfhARcfAABKARejAAAuAAC-AAEkAABuARzhARuNARrLARmfAADOARoDAAACARqjAAAuAAC-ARtVAABcAACKARyXARxfAADYAACyAACAAAFAASMDAR3XAAC4AR5ZAAB6ASLLASEVAR9PAAD8ASBhASANAADmAACAASDjAAAuAAA-ASKhASJNASIPAAAEAADiAAECAAEqAADcASiLASPjAAAuASZhASYfASTXAADYASXVASWNAADgAABuAAAgAAC-AShPAScVAAD8ASgXASfZAAB6AAEqAAAgAAA-AADcASpRASmZAACaASoPAAB2AACCAUTZAToXATBlASujAABkASwDAABGASyhAABiATAPAS5BAS2LAAAGAS4VAAAkAAB-AS7JAADwAS_LAS-NAACAAABuAADcAAA-ATTVATEBAAAkATQLATHNAAAQATPfATKjAABMATMPAACKATOhAACWAAA-AACyATSJAADwAADcATnLATWjAADyATePATZBAAAGATbDAABGATdNAACAAABIATmhAThDAABGATjfAACWATlJAADwAAC-AAA-AAB-AUSNAUJLAT2BATtPAAAGATzhATwlAABiATyfAADOAAEuAT1jAADyAAA-AUAhAT5lAABiAT_fAT8VAAD0AT-DAACoAAAgAAEuAUCjAADyAUIPAUFVAACKAUHDAAAEAAAgAAA-AURVAUMBAAAkAUQDAUPJAADwAADcAABSAAB-AABOAWDPAU-lAUtXAUYDAAC8AUeBAUbVAAFaAUdLAAAGAAB-AUkJAUhjAABkAUjhAABiAAD6AUsLAUrVAUofAACQAUqjAABkAAC-AABeAADcAU9NAU0BAUxLAAAGAUzVAAFaAAB-AU2DAAAEAU8LAU5hAABiAU7jAABkAAD6AABSAABOAVaLAVNNAVMhAVDBAAAGAVFfAABKAVHDAAAEAVLVAVKXAAAQAAEuAABgAAByAVZXAVYhAVXfAVSBAAAGAVUDAACoAVWVAAEQAABIAACyAAByAABOAWCVAV3XAVkBAVfNAAEUAVjfAVihAAESAAByAACyAVuDAVtJAVshAVpNAAAEAVrfAACoAACyAAByAADcAV2fAV1JAV0hAVzNAABKAAACAAByAADcAADsAWBNAV6DAAAEAWABAV_hAV-fAABKAAEuAAByAABSAABOAAB-AABEAZePAX7LAWIBAAAGAXkXAWhDAWMbAAC4AWOZAABGAWchAWRRAAB2AWTVAAEIAWbJAWWNAAAEAWYlAABiAWafAACoAACyAABeAWglAWfjAABkAAD6AAByAW3VAWkZAACKAWwhAWnbAAD8AWplAABiAWrNAAAQAWtRAAB2AWvfAAEQAACyAWybAAD8AW2jAW1lAABkAAByAAD6AXHbAW6RAAB2AW8ZAAB6AXClAW_hAABiAXBjAABkAAEmAXGhAXFfAADYAAEsAAEoAXjJAXUlAXLRAAB2AXTNAXOjAABkAXQhAABiAXSZAACAAAD6AABIAXifAXbZAXYRAAB2AXaNAACAAABIAXhhAXeRAAB2AXgNAABKAABIAAByAABgAABeAX6NAXnDAAAEAX5VAXqbAAD8AXylAXtjAABkAXvhAABiAXxZAACKAAD6AX4fAX1ZAACKAX3hAABKAAByAACQAAAgAAD2AZFXAYWDAX_bAAC4AYVVAYCZAABGAYQhAYFNAAAEAYHlAABiAYJBAAAgAYLRAAB2AYPJAYOfAACoAACyAADcAYUlAYTjAABkAAD6AAByAAA4AZEVAYpBAYaZAAAkAYkhAYdNAAEUAYflAABiAYhfAAESAYjRAAB2AACyAYojAYnlAABkAAEoAAEmAYrRAAB2AY3lAY2JAYvjAABkAYxhAABiAY1ZAY0NAACAAAACAAEmAADcAZDfAY8ZAY7NAACAAAACAZChAZBJAZANAABKAAACAADcAAEoAADsAAA4AZdNAZIDAAAEAZaBAZZVAZSlAZNZAAAkAZPhAABiAZRjAABkAAEmAZUZAAAkAZYhAZXfAABKAACQAAEoAAA4AZcRAAB2AAFKAAD2Ab4ZAa1XAaOhAZjbAAB6AZ3VAZmBAAAkAZoDAABGAZyLAZrfAACWAZtlAABiAZvNAAAQAZxRAACEAACyAZ0fAACWAZ2lAABiAAE0AaNLAaEBAZ7fAACWAZ9DAABGAZ_lAABiAaBNAADWAaDRAAAaAACyAaGDAABGAaMJAaJlAABiAaLfAACWAABgAABeAAA4AaQDAABGAaqLAapjAaeNAaVBAADWAaXVAAAQAaZbAAB6AablAABkAadfAABMAABgAaoJAahlAABkAanRAakBAAAaAamfAABMAABKAAFAAABuAABCAauBAatVAAAkAAA4Aa0JAazfAayjAABMAABCAADqAACuAbRhAa4bAAB6AbQNAbFLAbCfAa9BAADOAa_VAAD0AbBDAACoAAAgAbElAABiAACQAbPVAbIBAAAkAbODAbLfAACoAbNlAABiAACQAADGAAA4AADaAb3fAb2NAbjLAbijAbXBAABYAbZVAABWAbblAABkAbhDAbeJAAC-AbgbAAB6AABeAAAgAABCAb1VAbmBAAAkAbuRAbtJAbqDAADIAbsbAAB6AADGAACuAb0jAbzJAbyDAAC-AAFKAACuAAA-AAA4AAD2AAE8AACwAgvDAd0BAcrPAcKXAb_LAAAGAcBVAAAgAcJdAcERAAFQAcIJAcHbAADEAAB-AAAwAAA4AcMNAAAEAcqdAcfRAcQZAACiAcSLAAAGAcalAcZVAcWfAAEsAcYhAAFAAACWAAAQAcebAcdJAAAMAABqAADaAcpbAcoJAcjZAAAsAclVAACgAcnLAAAGAAAQAAAwAABOAAD2AdTZAcuXAABGAc6dAcxJAADwAc1hAc0lAAEoAABqAc5RAc4jAADyAABCAAAwAdEhAdDNAc-fAACoAdAVAAAkAdCLAAACAAA4AAD2AdSfAdNRAdMNAdJLAAACAdLVAAAkAAA4AAD2AdRjAdQJAAC-AAAwAAA-AAE8AdzdAdybAdfJAdYXAADEAdaVAACgAdeLAddNAAACAACAAACKAdxRAdmLAdjXAABSAdlNAAACAACAAdwVAdpNAABIAdvlAdsfAABgAduhAAEgAABKAABqAACKAAAwAACCAACwAfeJAendAd4ZAADwAeWbAd7XAADEAeFPAd-RAAAMAeANAAAEAeELAeDVAAEGAAEEAAAaAeVNAeIRAAAWAeOhAeNLAeMVAACYAABmAAAaAeUjAeTLAeSVAACYAABmAAAaAAA-AACAAemPAeZRAAAMAelLAecNAAAEAekXAehfAegVAAEIAABcAejVAAEIAABcAABOAAAaAACCAe5PAeqNAAAEAe4XAezVAeuLAAEIAeyRAexbAABQAAC2AAAaAe3bAe2RAABQAABoAABcAAD2AfdZAe8XAABGAfQfAfHVAfGNAfBLAACSAfDhAACoAfFjAAC-AABCAAD2AfPLAfORAfNNAfMlAACyAAFaAAD2AABoAAA4AfchAfVbAfUlAAByAACQAfbNAfaVAfZLAACSAAC2AABcAADaAAE8AACwAguRAgZbAfsPAfjXAABQAfrlAfmhAAFAAfoZAABEAfqfAAFOAACWAABqAgYlAf_hAfwZAAByAfyXAAFIAf-LAf9NAf2fAACoAf8dAf5VAAB-Af7jAAA0AAE6AACwAACAAAEiAgHXAgGLAgDNAABOAgFfAAEuAABKAACuAgXLAgSNAgLfAACyAgRZAgQjAgPdAAA0AAE8AABCAACWAgWZAgVVAAB-AAFSAACAAACuAABqAgtVAgkPAgjLAgeXAAEIAgilAghNAAAEAADaAABqAAC2AgsZAgrLAgoNAACSAgqXAABGAADaAAC2AACCAABcAAAwAkvbAjQRAizlAhePAg1ZAABEAg3hAAFAAhFXAg6NAABOAhEJAg9dAAAMAhBLAhAjAAB0AAEmAhDjAAB0AAEmAABuAhLLAhIBAAAGAhKVAAB-AAAgAhXVAhSJAhPdAAAMAhRjAAB0AAEmAhWNAhVfAACyAACWAABuAhdNAhcJAhbdAAAMAAA4AAA8AAAQAiAZAhxdAhiJAAAsAhkhAAByAhwNAhnXAABOAhrLAhqjAADyAABCAhvBAhuVAAAkAAA8AACuAABuAh5NAh0fAACyAh2XAABOAh4hAAByAAE8Ah7hAAByAh_XAh-fAAEuAABKAAD2AieNAiDXAABOAiRLAiGfAACyAiQdAiNBAiKJAAE-AiMjAAFUAAC-AiPVAAB-AAAgAACwAidVAicBAibdAiWJAACgAiYfAACyAiahAAEgAACWAACwAAE4AACKAiyXAihfAAEuAixhAioVAilBAAEgAinLAAB-AAACAiwLAivBAiuJAitdAAE-AACwAABuAABwAACKAABKAACAAjLdAjKJAi3ZAAAsAi_BAi6LAAE-Ai8VAACgAi-PAAAMAACKAjBPAAAMAjJNAjEXAABOAjILAjHVAAB-AAAgAAE4AABsAABqAjPXAjONAABOAABsAAC8AkuJAj1dAjUZAAAsAjkBAjXVAACgAjjNAjePAjbLAAAGAjdXAAEWAAEcAjiXAjhLAADKAACKAADUAADIAj0NAjtPAjoXAAEWAjsLAjrVAAEGAAAgAAAaAjzXAjyLAjxVAAAQAABmAAAaAADUAADIAktXAkUBAj_PAj-NAj7VAAEUAj9LAAAGAAA4AADIAkTZAkIhAkDVAAAkAkFfAACWAkHlAAByAADAAkSjAkLfAABMAkRNAkOLAADWAkQVAAAkAAA4AABKAAA-AACiAkmlAklVAkkLAkbPAkaNAAAQAADIAkjZAkehAAByAkijAkhNAAAQAADIAAA-AACiAAAaAABoAksNAkrVAkqLAAAQAAAaAABoAABsAAFMAAAwAlHNAlABAk_XAk4ZAk1LAADWAk3VAAAkAAEKAk-PAk7LAAAGAk9VAAEUAAEKAACCAAC4AlGLAlFVAlEXAAAQAAC4AABcAAC2AADkA6KTAuZFApkDAllbAlONAADkAlWBAlRLAAC2AlTVAABcAlVXAAC4AAAQAlYXAAC4AlgZAlbPAACCAlfLAleVAAEKAAEUAAAGAlkLAljVAAEKAAAkAADWAnFRAloJAAAwAmidAlrXAAFMAmFBAl0lAlvNAABsAlxVAABoAlzLAAAaAAAQAl2VAABoAl4LAAAaAmCPAl7ZAACiAmBhAl-jAAA-AmANAADIAAAQAAByAmENAADIAAAQAmbPAmIZAACiAmUhAmLjAAA-AmTfAmONAABKAmSLAmRVAAA4AAAkAADWAABMAmaVAmZfAmYlAADAAAByAACWAAAkAmdNAADIAmhVAmgLAAA4AAAGAAEUAnEZAm1BAmmNAADIAmuPAmpXAADUAmrLAAAaAmtVAABmAAAQAm0XAmxLAAAaAmzVAAAgAAEGAAEWAnDVAm4NAADIAm-PAm7XAADUAm9LAACKAADKAnCLAnBXAAEcAAEWAAAGAACgAAAsAnjlAnMdAnJXAAC8AnLNAABsAABOAnOJAABqAniZAnbBAnaPAnTNAABsAnZXAnWLAAE4AnYVAAAgAAB-AABOAAAMAnhLAngVAnfPAACKAAAMAACgAAE-AAAsAo5PAoYZAn7NAnoXAACAAn6fAnrhAABKAn1VAnuLAACKAnwBAABwAnyJAABuAn0dAACwAAE-An5BAn4LAAACAAB-AAEgAAEuAoXXAoKLAn_VAACKAoBBAAE4AoDdAACwAoJJAoIfAoHhAACWAAEgAACyAACgAoWfAoNdAACwAoRBAoQVAAAgAAB-AoVJAoUjAAC-AAFUAAE-AACyAABOAoodAohNAoghAodXAAD2AoffAABKAAEuAAByAonfAomXAolhAAE8AAByAABOAACyAo4JAo3hAosNAABuAo2XAozLAowBAACuAoyVAAA8AAAkAo1jAABCAADyAABOAAByAAAsApjZApihApVXApQLApFVApANAAAQApCJAAA8ApEdAAA4AAAMApLJApINAABuApKfAACWAACyApPdApOjAAEmAAB0AAAMApUBApTVAAAgAAB-AAAGAphNApYJAABuApgdApdLApcjAAEmAAB0ApfjAAEmAAB0AAAMAABOAAFAAABEAsgBAq3JApoRAAAwAp-bAprVAABcAp1PApuZAACCApwLAAC2Ap0NApzXAADaAABGAACSAp3LAAC2Ap9XAp6lAABqAp8NAADaAAAEAAEIAqsPAqBlAABqAqbhAqUXAqFLAACuAqLNAqIZAACAAqKVAAFSAAB-AqTfAqOZAACWAqQjAABCAqSdAAE8AAA0AACyAqWLAACuAqaNAqZfAABKAAEuAABOAqrZAqqXAqfLAAEiAqhNAACAAqpfAqkdAACwAqoVAqnjAAE6AAA0AAB-AACoAAFIAAByAq2XAqvlAABqAq1hAq0ZAqzfAACWAAFOAABEAAFAAABQArvdArePAq7ZAACwArdXArKfAq_hAAE8ArHbArCNAADaArEVAABcArGLAAC2AACSArJlAACQAAByArUVArNLAAA4ArPRAABoArRNAAD2ArTlAAFaAACyArWNAAD2ArcLArbhArajAABCAAC-AACoAACSAABGAruNArhXAAD2ArnVArkbAABcArmRAABoAABQArtLArqRAAAaArsbAAC2AABQAAEIAAAEAsfZAsCbArzPAACCAsBRAr2LAAAaAsANAr5XAABOAr9fAr8VAABcAAEIAr_VAABcAAEIAAAEAAAMAseXAsVPAsGNAACAAsURAsPhAsKjAAA-AsMLAAAaAsOVAABmAACYAsRLAAAaAsTVAABmAACYAAAWAsdRAscNAsZLAAAaAsbVAAEEAAEGAAAEAAAMAADEAADwAtqPAtDZAskdAACwAsmbAACCAs6JAspRAAAwAs1LAssVAACKAs0NAsvlAABqAszfAsyhAABKAAEgAABgAABIAs5XAs4NAACAAAACAABSAtCXAtBVAs-LAACKAtANAACAAAACAACgAADEAtpXAtedAtVhAtIfAAE8AtORAtLjAAA-AtNJAAAwAAC-AtQNAAD2AtULAtTVAAA4AAAkAAACAtXNAAD2AtdfAtcVAtbLAAA4AAACAAAkAACoAtoJAtlhAtiRAAAwAtkjAABCAADyAtnlAABqAAEoAADwAABGAuMXAuLNAtudAAD2At6RAtxbAABOAtzJAAAwAt5ZAt4VAt3LAAAQAAAGAACgAAAsAuKZAuJLAuClAt_bAADaAuBJAABqAAAMAuEVAAAQAuIfAuHhAACWAAFAAAEsAAAGAACiAAAEAuYLAuXVAuQdAAA4AuWRAuTJAAAwAuVbAAB-AADEAAFQAAAgAAAGA0PdAw2PAudZAACwAvhXAvGhAuhfAAE8AujNAAD2Au3LAumVAAA4Au2BAuvRAuqjAAA-AusJAACuAuuDAAFKAAC-AuxJAACuAu1DAu0bAADGAAB6AADIAAAkAu5jAABCAvFBAvEVAvDlAu-DAAAgAvCJAvBbAABeAAB6AAC-AABkAABWAABYAvgbAvJNAADaAvVLAvMVAAA4AvUBAvPDAADGAvTfAvSlAACQAABiAACoAAAkAvZfAvYlAACQAABiAvfBAveVAvdDAAAgAACoAAD0AADOAAB6AwJhAwIDAvvLAvsBAvnJAACuAvpfAADqAvrjAABCAABMAvuVAAA4AAAkAvxjAABCAv9NAv0JAABuAv8lAv3RAAFAAv7BAv6fAABKAABMAAAaAABkAwHBAwGVAwFbAwElAwDfAABgAABMAABkAAB6AAAQAADWAABGAw1bAwiVAwNLAAA4AwXBAwWDAwRJAABeAwVlAwUfAABgAACWAABiAABGAwhfAwgDAwflAweNAwdRAACyAAAaAADWAABiAABGAACWAw0BAwzDAwqLAwpfAwolAAE0AABiAACWAwyfAwxlAwwNAwvRAACyAACEAAAQAABiAACWAABGAAAkAAB6AyaLAxRXAw6NAAD2AxQDAw_BAw-RAAFKAAB2AxBVAAA4AxJlAxIZAxFhAAEoAxHfAACQAABKAAAkAxPZAxOhAxNjAAEmAABkAABiAAAkAAAEAyBDAxUVAAA4AxwBAxvRAxklAxZfAADsAxhZAxchAAEoAxeJAADcAxgNAAACAABKAxjNAAACAACAAxmJAADcAxujAxthAxqZAAEmAxsNAAACAACAAABiAABkAAB2AyAZAx3hAx0jAAEmAx2lAAEoAABkAx_NAx-lAx9fAx8RAACyAAB2AAESAABiAAEUAAAkAyZbAyEVAAA4AyYZAyLhAyIlAAByAyKjAAD6AABkAyXNAyWlAyVBAyURAyRJAADcAyTfAACyAACoAAB2AAAgAABiAAAEAABGAAC4A0OBAyzXAyeNAAD2AyyDAyhVAAAgAyxbAyqlAylfAACQAypZAyohAAByAABKAACKAywjAyvhAyuZAAD6AACKAABiAABkAAD8AAAEAz3DAziVAzTbAy4JAABeAzIlAy7fAABgAzDZAy-hAAByAzCRAzBNAABIAABKAAB2AzHRAzGNAABIAACAAAB2AzSRAzLNAABIAzRjAzQhAzPZAAD6AACAAABiAABkAAB2AzhRAzgZAzblAzYhAAEoAzafAAEsAADYAzfhAzejAAEmAABkAABiAAB6AAB2Az2ZAzrhAzqbAznjAAD6AzplAAByAABkAAD8Az1bAz0lAzzNAzyRAzxfAACyAAEQAAB2AAAQAABiAAD8AACKA0NbA0MZAz_hAz8lAAByAz-jAAD6AABkA0LRA0KVA0DJAABeA0JNA0IlA0HfAACyAACoAABiAAAEAAEIAAB2AABGAAC4AAAGA3xbA3sRA2DZA0UPAABEA1alA0_LA0YVAAB-A0kXA0bNAABOA0jDA0eBAABSA0ghAAByA0ifAAEuAABKAAAEA04BA0vDA0ofAADsA0qJAADcA0shAAByA0uNAAACAABKA0xJAADcA0zhAAByA03NA02fAACyAACoAAAEA0-NA07fAACyA09hAAByAAESAAEUA1NNA1CXAABOA1EhAAByA1GfAACyA1MBA1LDA1KVAABIAAEQAACoAAAGA1PhAAByA1ZBA1YfA1XDA1UVAABgA1WXAAEuAAAQAAAEAABKAAAGA1sXA1dNAABOA1nBA1mDA1hLAABSA1lhA1kjAAD6AABkAABiAAAEA1rLA1qVAAB-AAFaAAAGA2CDA19BA14JA1xLAADcA1zVAABeA13fA12jAAC-AABkAACQA18jA17hAAD6AABiAABkA2BVA2ALAAB-AAAGAAFaAAC8A2vXA2GNAABOA2QLA2JVAAB-A2PBA2MDAABSA2OJAADcAADwAAAkA2kBA2bhA2ajA2VPAAA-A2ZVA2YDAAAgAAAEAACKAADyA2jlA2efAAEuA2iVA2hDAAAgAACoAAD0AABiA2uPA2phA2ojAAA-AADyA2tlA2sfAAEuAADOAABiAAAGA3XlA3GVA2zLAAB-A3FjA2-PA23hAAA-A29DA28fA27JAAC-AADwAACWAABGA3EBA3DDA3CNAABIAACAAABGAAAGAADyA3WBA3LLA3KJAADcAADwA3VNA3OfAACyA3UjA3TPA3ShAAA-AACWAACKAABMAAAQAAAkA3rjA3qDA3phA3cPAAA-A3kBA3jJA3gLAADcA3iNAABuAACAAADwA3oLA3nVAAB-AAAkAAAGAABiAABGAABkA3wZA3vPAACCAAB2AACaA6JJA5kRA4jBA4MDA33LAADcA4LjA4ChA37PAAA-A4BVA3-XAAAgA4AZAAEqAAB6AAD8A4EfAAC-A4KXA4HVAAAgA4JNAABuAADgAADYAAAuA4iXA4hZA4QLAADcA4YVA4ThAAEqA4VNAAECA4XPAADiAAAEA4gPA4dhA4cjAAA-AAAuA4fNAACAAADmAAD8AAB6AAC4A5NlA5MZA45PA4ohAAFAA4uNA4rXAACAA4tfAACyAADYA4yLA4xVAACKAABcA44fA43DA42jAAC-AAAuAAACAADOA5LLA5KVA5FDA4-NAABuA5AhAAEkA5EfA5DjAAC-AAAuAABKA5JNA5IXAAAQAAC4AAAEAABcAAAGAAB6A5jVA5iZA5bXA5ULA5ThAAEkAABiA5ajA5ZhA5YPAAA-AAAGAABiAAAuA5hfA5gDA5fjAAC-AAAuAAC4AACQAAB6AABcA6IZA55DA5yBA5xPA5qLAAEiA5sNAABuA5wXA5vVAAAgAAB-AABOAAB2A54VA53LA52PAACKAAB2AAAaAABcA6HXA6ABA5_PA5-NAACAAADIAAB2A6GVA6FLA6EPAACKAAB2AAAaAABcAAC4AAB6AAAqBHAJBDBPA_OZA8PbA6QRAABEA7KBA6tDA6aVA6VNAABwA6XdAAEyA6ZXAAAgAAD2A6mLA6dFAACsA6fhAACuA6hXAAE4A6jdAAE2A6lNAAACAAD2A6sdA6pXAAEwA6rNAACMAAAQAAA4A61FA6wdAACmA6yLAACsA60VAABcAAA4A7JNA7AhA65VAAEqA67XAACAA6_dA6-LAACuAAEcAAFMA7CXAACAA7IdA7FLAAE2A7HVAAEyAAEcAAFMAADIA7uDA7TFA7ONAAFCA7QdAACmA7SXAAC4AAD2A7tLA7cNA7XhAACUA7ZVAACKA7bdAACMAABoA7mlA7jXA7gdAAEwA7iVAACKAABoA7lVAACKAAEEA7oVAACKA7sdA7rXAAEwAAEEAABoAAAaA78LA71NA7yVAACKA70XAACAAAAgA77FA74dAACmA76VAACKAACkAADIA8ONA8LdA8GlA8BhAAByA8DXAACAA8FFAACmAAAaA8KfA8JFAACmAAAaAADsA8NXAACAAAFKAAACA97NA80hA8XBA8UVAAEqA8WLAACuAAEKA8nLA8aVAACKA8mFA8dRAACGA8ffAABKA8hXAACAA8llA8kjAACIAADQAAEuAABcA8rRA8qFAACGAAC2A8zFA8yjA8vDAACUA8xXAACAAABSAADMAAAaA9qFA9VVA9ABA85DAABwA87XAACAA8_lA8-fAAFcAACoAAFIA9CXAACAA9SDA9LfA9GRAADIA9IjAAC-A9KLAACKAADMA9RlA9OjAACIA9QLAACKAADMAAEuA9ULAACKAADGA9pLA9gBA9ZDAAACA9ffA9clAAFgA9eXAACAAAFIAACoA9iXAACAA9ofA9nDA9mlAADAAAEgAAAgAAESAAEKA9sXAACAA96DA91BA90fA9xVAABwA9zLAAACAAEKAADYA95VA94LAACKAAC2AABcAAC4A-_FA--XA-RRA-IBA-BDAADUA-DhAACGA-FVAABmA-HLAAAaAAEKA-KhAACGA-MDAADUA-QfA-PjAACeAACcAACoA-pLA-cBA-VDAAE4A-XhAACuA-bjA-afAACqAACoAACcA-eVAACKA-oDA-jfA-ijAAC-AADQA-nlA-mjAACIAADQAACyAABIA-9VA-0BA-tDAAAgA-zjA-wfAAE6A-yhAAEqAACoAACcA-8jA-5fA-4DAAC-AAACA-7lAACIAACyAADMAAB-AADaA_NDA_IBA_HXA_ELAAE4A_GVAAAgAAEKAADaA_MLA_LVAACKAABcAAC2AADkBCIbBA_dA_-XA_TDAAEwA_dfA_WlAACQA_YFAACmA_cNA_bhAABKAABiAABsA_fFAACmA_xNA_wlA_jRAABOA_pVA_mBAAEyA_oLAAAQAAAaA_vBA_uLA_thAACuAACoAACEAAAkAADAA_9lA_4LA_3hA_2RAAFAAADIAACoA_8BA_7VAAEyAACSAAACAABsBAaBBABFAACmBAZDBAEVAAEyBAMhBAHNAACUBALjBAKLAACuAAAQAADoBAYfBAPjAAC-BAXNBAWlBATLAAACBAVRAACyAACEAABiAADoAACWAABGBAqNBApDBAeFAACmBAghAACUBAofBAlLBAkVAACYAAAkBAnjAAC-AADMAACWAABGBA-LBA9jBA8DBAvFAACmBA7VBA4hBAzRAABABA1fAAC-BA3lAAEaAACyBA6fAAC-AACWAAAkAABGAADoAADWBB9XBBoBBBTDBBEFAAC4BBKhBBHLAACuBBJVAAAgAAA4BBSlBBNVAAAgBBRLBBQRAABSAACaAAA4AABiBBnNBBchBBXRAABOBBZVAAFSBBbLAACuAAA4BBiFBBfLAAFYBBhVAABcAAA4BBmlBBlRAABOAACaAABiAADuBB8LBB7VBBsNAAAQBB6DBBvFAAC4BBzhBByRAAB-AACaBB5lBB4jBB3RAAB-AACaAADyAABiAADuAAAkAAD4BCHjBCGDBCFNBCChAACUBCEfAAC-AACWAAD2AABGAADyBDAjBC_FBC2XBCrVBCohBCPRAACGBCZfBCSBAAE6BCUDAAC-BCWLAAEQBCYdAAC6AAD4BCfBBCcNAAFSBCelAACIAACyBChlAACIBCnNBCkLAAAQBCmDAACUAADsAACyBCqlAACIAAByBC1LBCyhBCvRAACGBCxBAACuAAAkBC0lAACIAAByAAEKBC-DBC9NBC6hAACUBC8lAACIAAByAADaAABGAAB6AAB8BFPbBEEdBDFFAACmBEDlBDQXBDJfAACQBDPRBDMDAAEwBDONAABOAAAEAAB2BDuZBDThAAByBDtRBDaVBDXBAAEyBDZLAAB-AAAGBDkfBDdNAACyBDjDBDiBBDhLAADsAAAQAAEUAAAEBDsBBDrDBDqLBDpNAAACAABKAAEQAACoAAESAAB2BECNBEBRBD4VBD3DBD0BAABIBD2LAAB-AAAGAABGBEABBD7fAACyBD_DBD-LAAACAACKAABGAAAkAAB2AACAAAD-BFOZBEtRBEUXBEJNAABOBETDBEMFAAC4BESlBEPfAAEuBERhAAByAABKAAD-AAAEBEsNBEblBEYfAACyBEahAAByAAE8BErFBEmLBEfVAAB-BElfBEiDAADIBEkBAAAaAAAgAACQBEqBBEpVAABcAAA4AAAGAAD-AAD2BFNjBFMFBE5DBEyfAAC-BE0XAAC4BE4hBE3lAAByAACQAACOBFLXBE8lAACIBFKfBFDBBFAVAABcBFChAACWAAFABFJLBFINBFHhAACWAAFAAAAEAAAGAAFOAAFQAAB2AAB4AACwBG_ZBG-FBGvXBGWjBF1VBFefBFXBAAE6BFZDAAC-BFdNBFcLAAAQAAAGAAAEBFqDBFhBAAAgBFpLBFkRAAEcBFmlAACIBFoNAAAQAACyAAAGBF0hBFtBAAEqBFvlAACIBFzLBFyNAAAQAAAEAAAGAACoBGDfBF4lAACIBGCLBGBBBF8DAAC-BF-hAACWBGARAAAaAAFAAAEOAAEKBGVLBGUBBGNDBGIRAAAaBGKlAACIBGMNAAACAACyBGThBGQlAACIBGSRAAAaAAFOAACoAAEOAAEKBGuRBGlBBGeDBGbVAAAgBGdLAAAaAAEKBGkNBGhVAAEEBGjLAAAaAAEKAAAEBGtLBGsVBGpDAAEcBGrNAAAQAAAEAADQAAAGAAB4BG9DBG8NBGzRAADIBG7jBG2fAAC-BG6hBG5lAACIAAEuAABUAAB4AADaAAEMAAEAAACCBJUbBIJRBHeNBHdPBHGZAABEBHYBBHJXAABOBHXDBHMFAADIBHWlBHPfAACyBHVdBHSVAABIBHUhAAFAAACWAADwAABqAABGBHcLBHbVAAB-AAAkAAC0AAAmBIIDBIDXBH0BBHjFAAC4BHzlBHyPBHnfAAEuBHpZAABEBHrLAABSBHtVAAAgBHxdBHwhAAFAAAD0AAA4AAAmAABqBICLBH3FAAC4BIBlBIAPBH7ZAABEBH9hAAFABH_VAAB-AAAkAAAmAABqAAC0BIHZBIGPAABEAAAmAAAoAAAeBJTPBJSFBI9NBIwLBIXZBIQBAACsBISXAACABIUVAACKBIWDAAFCAAAgBIdXBIaVAAAQBIcBAAFYAAAkBInfBIiBBIhDAAACAABGBImVBIlDAADmAABGAAAkBIvDBIudBIrBAAACBItVAADmAAAkAADwAABGBI8BBI5ZBI0DAAFCBI2VAABcBI4XAACAAAA8BI7VAABcAAFEAAC0BJRDBJIBBJBXAAC4BJHZBJELAACsBJGVAABcAAAQAAAoBJQLBJLXAAC4BJPZBJOVAACKAAASAAAoAAC0AAAOAAAAAAAIBKOFBKNZBKGBBJpDBJoPBJhXBJcRAADUBJeLAAE4BJgVAAAgAAB-BJnNBJkVAABwBJmLAAACAAEKAADaAAAmBKFNBKEPBJtXAACABKDdBJ4VBJxRAABmBJzlAAFaBJ3fBJ2hAABKAAFIAAEuBKCLBJ7lAAFeBKBhBJ-RAAAaBKAfAABKAAEuAAFIAAA8AADEAAAmAAAeBKMLBKLVBKKPAACKAAAmAABeAAC0AAFGAAAc"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 5, 7), (2, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (4, 5, 7), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04627
