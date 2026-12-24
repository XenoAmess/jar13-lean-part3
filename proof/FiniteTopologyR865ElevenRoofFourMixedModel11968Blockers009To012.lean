module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[21254, 86534, 12300, 24600, 1057546, 1056792, 817, 66066, 1052785, 1118726, 101, 12480, 278641, 25385, 279360, 20500, 270528, 25472, 90634, 326, 344582, 90787, 270501, 394, 66083, 66118, 69152, 169, 270348, 328000, 28425, 327779, 25420, 540696, 528396, 541516, 852, 21312, 204, 786444, 920, 279436, 21388, 541568, 3465, 19200, 6243, 18313, 5216, 26642, 22546, 1053580, 6540, 26144, 17952, 17524, 18450, 19014, 279077, 272390, 92672, 6150, 143704, 15689, 134417, 9225, 25216, 131377, 10537, 3360, 5125, 279557, 83459, 12618, 17989, 18057, 21029, 25129, 131412, 10572, 1056980, 10624, 3397, 21056, 279180, 1053010, 66186, 3075, 25164, 21132, 1052692, 528549, 6437, 131480, 5292, 27171, 9324, 23075, 84480, 280582, 291, 131346, 9514, 9413, 23178, 279104, 19082, 14346, 10250, 9376, 5414, 12678, 18979, 1057170, 9603, 17592, 17425, 1310740, 3857, 20696, 219136, 271252, 1057664, 10129, 6346, 215040, 279648, 3242, 6932, 24753, 11032, 20593, 5321, 12393, 278548, 1053504, 1114130, 24788, 786, 1123331, 1122467, 12453, 14136, 3174, 1132544, 333824, 1117300, 10438, 541450, 600064, 1573076, 5684, 270996, 76416, 664, 1054240, 1311372, 561, 69257, 1053221, 596, 24978, 9873, 1057408, 9784, 76312, 1057321, 1057356, 76364, 1053248, 12888, 5713, 1056945, 10403, 6464, 22936, 3634, 1573504, 14994, 79402, 79491, 6738, 78410, 71235, 10898, 280675, 78470, 71206]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 21) fixedMasks 16912 0 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 7 (.leaf 66) (.pivot 3 (.leaf 3) (.pivot 11 (.pivot 1 (.leaf 49) (.pivot 2 (.pivot 6 (.leaf 160) (.pivot 5 (.pivot 10 (.leaf 53) (.pivot 16 (.leaf 60) (.pivot 8 (.leaf 45) (.leaf 23)))) (.pivot 16 (.leaf 60) (.pivot 8 (.leaf 45) (.leaf 23))))) (.pivot 6 (.pivot 12 (.leaf 83) (.pivot 5 (.pivot 10 (.leaf 53) (.pivot 16 (.leaf 60) (.pivot 0 (.leaf 157) (.leaf 70)))) (.pivot 8 (.leaf 45) (.leaf 23)))) (.leaf 38)))) (.pivot 2 (.pivot 6 (.leaf 160) (.pivot 12 (.leaf 15) (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 157) (.pivot 10 (.leaf 116) (.leaf 48))) (.pivot 8 (.leaf 138) (.leaf 174))) (.leaf 124)))) (.pivot 6 (.pivot 12 (.leaf 83) (.pivot 5 (.pivot 0 (.leaf 157) (.pivot 10 (.leaf 53) (.leaf 70))) (.pivot 8 (.pivot 1 (.leaf 138) (.leaf 61)) (.leaf 52)))) (.leaf 38)))))) (.pivot 2 (.pivot 12 (.leaf 15) (.pivot 6 (.leaf 160) (.pivot 11 (.pivot 1 (.leaf 56) (.pivot 7 (.pivot 3 (.leaf 154) (.pivot 8 (.leaf 45) (.leaf 73))) (.leaf 11))) (.pivot 7 (.pivot 3 (.leaf 154) (.pivot 1 (.pivot 8 (.leaf 138) (.leaf 174)) (.leaf 107))) (.leaf 11))))) (.pivot 11 (.pivot 1 (.leaf 56) (.pivot 8 (.leaf 45) (.pivot 6 (.pivot 12 (.leaf 83) (.pivot 3 (.pivot 7 (.leaf 154) (.leaf 111)) (.leaf 2))) (.leaf 19)))) (.pivot 3 (.pivot 7 (.leaf 154) (.pivot 6 (.pivot 12 (.leaf 83) (.pivot 1 (.pivot 8 (.leaf 138) (.leaf 81)) (.leaf 61))) (.pivot 1 (.pivot 8 (.leaf 138) (.leaf 81)) (.leaf 147)))) (.pivot 12 (.pivot 6 (.leaf 83) (.pivot 1 (.pivot 8 (.leaf 138) (.leaf 79)) (.leaf 108))) (.leaf 2)))))) 16912 0 (by decide +kernel)
theorem forces_000137 : MaskForcesClause (m := 21) fixedMasks 25088 16 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.leaf 66) (.pivot 11 (.pivot 16 (.leaf 60) (.pivot 6 (.pivot 8 (.leaf 45) (.pivot 1 (.pivot 2 (.leaf 57) (.pivot 5 (.pivot 0 (.leaf 95) (.pivot 12 (.leaf 83) (.pivot 10 (.leaf 53) (.leaf 70)))) (.pivot 3 (.leaf 108) (.pivot 12 (.leaf 83) (.pivot 0 (.pivot 10 (.leaf 87) (.leaf 94)) (.leaf 27)))))) (.pivot 3 (.pivot 2 (.leaf 88) (.pivot 5 (.pivot 10 (.leaf 53) (.pivot 12 (.leaf 83) (.pivot 20 (.pivot 0 (.leaf 77) (.leaf 70)) (.leaf 90)))) (.pivot 12 (.leaf 83) (.pivot 0 (.pivot 20 (.pivot 10 (.leaf 65) (.leaf 110)) (.leaf 90)) (.leaf 100))))) (.leaf 23)))) (.pivot 1 (.pivot 5 (.pivot 0 (.leaf 95) (.pivot 2 (.pivot 3 (.leaf 108) (.pivot 10 (.leaf 53) (.pivot 8 (.leaf 45) (.pivot 18 (.leaf 59) (.leaf 29))))) (.pivot 3 (.leaf 108) (.leaf 38)))) (.pivot 2 (.pivot 3 (.leaf 108) (.pivot 0 (.pivot 18 (.leaf 59) (.pivot 8 (.leaf 45) (.leaf 29))) (.leaf 27))) (.pivot 3 (.leaf 108) (.leaf 38)))) (.pivot 8 (.leaf 45) (.pivot 2 (.pivot 3 (.pivot 5 (.pivot 0 (.leaf 77) (.pivot 18 (.leaf 28) (.leaf 29))) (.pivot 0 (.pivot 12 (.leaf 2) (.pivot 18 (.leaf 28) (.leaf 29))) (.leaf 100))) (.leaf 23)) (.leaf 19)))))) (.pivot 6 (.pivot 12 (.leaf 83) (.pivot 2 (.pivot 3 (.leaf 88) (.pivot 5 (.pivot 10 (.leaf 53) (.pivot 8 (.pivot 18 (.leaf 14) (.pivot 1 (.leaf 19) (.pivot 0 (.leaf 10) (.leaf 87)))) (.pivot 0 (.leaf 10) (.leaf 44)))) (.pivot 8 (.pivot 18 (.leaf 14) (.pivot 1 (.leaf 19) (.pivot 0 (.pivot 10 (.leaf 74) (.leaf 127)) (.leaf 27)))) (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 74) (.leaf 69)) (.leaf 23)) (.leaf 27))))) (.pivot 3 (.pivot 5 (.pivot 10 (.leaf 53) (.pivot 0 (.leaf 77) (.leaf 70))) (.pivot 1 (.pivot 8 (.pivot 18 (.leaf 14) (.pivot 20 (.leaf 4) (.leaf 90))) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 69)) (.leaf 92))) (.leaf 61))) (.pivot 8 (.pivot 18 (.leaf 14) (.pivot 5 (.pivot 10 (.leaf 53) (.pivot 1 (.pivot 0 (.leaf 100) (.leaf 70)) (.leaf 61))) (.pivot 19 (.pivot 10 (.pivot 20 (.pivot 0 (.pivot 1 (.pivot 16 (.leaf 72) (.leaf 145)) (.leaf 61)) (.leaf 27)) (.leaf 90)) (.leaf 94)) (.leaf 34)))) (.leaf 52))))) (.pivot 2 (.pivot 3 (.pivot 12 (.leaf 2) (.pivot 5 (.pivot 0 (.leaf 77) (.pivot 10 (.leaf 53) (.pivot 1 (.pivot 8 (.pivot 18 (.leaf 28) (.pivot 16 (.leaf 18) (.leaf 145))) (.leaf 174)) (.leaf 87)))) (.pivot 8 (.pivot 1 (.pivot 18 (.leaf 28) (.pivot 16 (.leaf 18) (.leaf 145))) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 48)) (.leaf 46))) (.leaf 174)))) (.pivot 5 (.pivot 10 (.leaf 53) (.pivot 0 (.pivot 1 (.pivot 12 (.leaf 76) (.pivot 8 (.leaf 100) (.leaf 174))) (.pivot 12 (.leaf 76) (.leaf 124))) (.pivot 8 (.pivot 1 (.pivot 12 (.leaf 0) (.leaf 132)) (.leaf 87)) (.leaf 44)))) (.pivot 1 (.pivot 12 (.pivot 8 (.leaf 0) (.pivot 0 (.pivot 10 (.leaf 70) (.leaf 69)) (.leaf 27))) (.pivot 0 (.pivot 10 (.pivot 16 (.leaf 72) (.pivot 18 (.leaf 71) (.leaf 145))) (.leaf 48)) (.leaf 27))) (.pivot 8 (.pivot 0 (.pivot 10 (.pivot 12 (.leaf 70) (.leaf 124)) (.leaf 127)) (.leaf 27)) (.leaf 23))))) (.pivot 3 (.pivot 5 (.pivot 10 (.leaf 53) (.pivot 0 (.leaf 77) (.pivot 8 (.pivot 1 (.pivot 20 (.leaf 4) (.pivot 12 (.pivot 19 (.leaf 148) (.leaf 150)) (.leaf 70))) (.leaf 87)) (.leaf 82)))) (.pivot 8 (.pivot 1 (.pivot 20 (.leaf 4) (.pivot 0 (.pivot 10 (.leaf 65) (.pivot 12 (.pivot 16 (.leaf 18) (.leaf 146)) (.leaf 48))) (.leaf 10))) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 143)) (.leaf 10))) (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 65) (.leaf 69)) (.leaf 19)) (.leaf 10)))) (.leaf 38)))))) 25088 16 (by decide +kernel)
theorem forces_000440 : MaskForcesClause (m := 21) fixedMasks 16896 8208 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 12 (.pivot 1 (.pivot 11 (.leaf 61) (.pivot 6 (.leaf 83) (.pivot 7 (.pivot 3 (.leaf 89) (.pivot 0 (.pivot 5 (.leaf 76) (.pivot 16 (.leaf 1) (.pivot 8 (.leaf 0) (.pivot 10 (.leaf 70) (.leaf 69))))) (.pivot 8 (.leaf 0) (.pivot 16 (.leaf 1) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 65)) (.leaf 68)))))) (.pivot 5 (.pivot 0 (.leaf 76) (.pivot 8 (.leaf 0) (.leaf 81))) (.pivot 8 (.leaf 0) (.leaf 81)))))) (.pivot 8 (.pivot 6 (.leaf 37) (.pivot 3 (.pivot 7 (.leaf 42) (.pivot 11 (.leaf 45) (.pivot 0 (.pivot 5 (.leaf 76) (.pivot 10 (.leaf 70) (.leaf 109))) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 87)) (.leaf 173))))) (.pivot 11 (.leaf 45) (.leaf 108)))) (.pivot 0 (.pivot 5 (.leaf 76) (.pivot 3 (.pivot 7 (.leaf 89) (.pivot 10 (.leaf 70) (.leaf 109))) (.pivot 10 (.leaf 70) (.leaf 102)))) (.pivot 7 (.pivot 3 (.leaf 89) (.pivot 11 (.pivot 16 (.leaf 98) (.pivot 20 (.pivot 5 (.pivot 6 (.leaf 83) (.pivot 10 (.leaf 54) (.leaf 65))) (.leaf 100)) (.leaf 5))) (.leaf 108))) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 114)) (.leaf 100)))))) (.pivot 6 (.pivot 1 (.pivot 11 (.leaf 57) (.pivot 8 (.leaf 19) (.pivot 0 (.pivot 18 (.leaf 105) (.pivot 16 (.leaf 25) (.leaf 145))) (.pivot 3 (.pivot 7 (.leaf 38) (.leaf 81)) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 65)) (.leaf 68)))))) (.pivot 8 (.pivot 11 (.leaf 45) (.pivot 3 (.pivot 18 (.leaf 14) (.pivot 7 (.leaf 38) (.pivot 0 (.pivot 5 (.leaf 10) (.pivot 10 (.leaf 74) (.leaf 109))) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 87)) (.leaf 173))))) (.leaf 107))) (.pivot 3 (.pivot 7 (.leaf 38) (.pivot 0 (.pivot 5 (.leaf 10) (.pivot 10 (.leaf 74) (.leaf 109))) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 114)) (.leaf 100)))) (.pivot 11 (.pivot 5 (.pivot 10 (.leaf 54) (.pivot 0 (.leaf 10) (.leaf 65))) (.pivot 0 (.pivot 10 (.leaf 74) (.leaf 102)) (.leaf 100))) (.leaf 107))))) (.pivot 11 (.pivot 7 (.pivot 3 (.pivot 1 (.leaf 106) (.pivot 8 (.leaf 45) (.pivot 16 (.leaf 98) (.pivot 18 (.leaf 84) (.leaf 29))))) (.pivot 8 (.leaf 45) (.pivot 1 (.pivot 16 (.leaf 98) (.pivot 0 (.pivot 18 (.leaf 99) (.leaf 29)) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 65)) (.leaf 133)))) (.leaf 73)))) (.leaf 11)) (.pivot 7 (.pivot 3 (.pivot 8 (.pivot 18 (.leaf 41) (.pivot 1 (.leaf 23) (.pivot 0 (.pivot 10 (.leaf 47) (.pivot 5 (.leaf 27) (.leaf 48))) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 87)) (.leaf 46))))) (.leaf 174)) (.pivot 1 (.pivot 8 (.pivot 0 (.pivot 5 (.leaf 100) (.pivot 10 (.pivot 16 (.leaf 72) (.pivot 19 (.leaf 43) (.leaf 149))) (.leaf 48))) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 65)) (.leaf 133))) (.leaf 174)) (.leaf 107))) (.leaf 11))))) (.pivot 6 (.pivot 12 (.leaf 83) (.pivot 3 (.pivot 11 (.pivot 8 (.leaf 45) (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 112) (.pivot 16 (.leaf 98) (.pivot 7 (.leaf 106) (.pivot 10 (.leaf 87) (.leaf 109))))) (.pivot 7 (.leaf 106) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 70)) (.leaf 141)))) (.pivot 7 (.pivot 16 (.leaf 98) (.pivot 20 (.pivot 5 (.pivot 10 (.leaf 54) (.pivot 0 (.leaf 27) (.leaf 70))) (.pivot 0 (.pivot 10 (.leaf 75) (.leaf 110)) (.leaf 100))) (.leaf 90))) (.leaf 111)))) (.pivot 1 (.pivot 8 (.pivot 18 (.leaf 14) (.pivot 7 (.leaf 23) (.pivot 5 (.pivot 0 (.leaf 100) (.pivot 10 (.leaf 54) (.leaf 70))) (.pivot 0 (.pivot 16 (.pivot 10 (.leaf 72) (.leaf 109)) (.leaf 145)) (.leaf 22))))) (.pivot 5 (.pivot 10 (.leaf 54) (.pivot 0 (.pivot 16 (.leaf 24) (.pivot 18 (.leaf 105) (.leaf 145))) (.leaf 70))) (.pivot 0 (.pivot 7 (.pivot 10 (.leaf 75) (.leaf 69)) (.leaf 81)) (.leaf 92)))) (.leaf 61))) (.leaf 2))) (.pivot 7 (.pivot 3 (.pivot 11 (.pivot 1 (.leaf 106) (.pivot 8 (.leaf 45) (.leaf 19))) (.pivot 8 (.pivot 1 (.leaf 23) (.pivot 0 (.pivot 10 (.leaf 47) (.pivot 5 (.leaf 27) (.leaf 143))) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 87)) (.leaf 10)))) (.pivot 1 (.pivot 0 (.pivot 16 (.leaf 86) (.pivot 5 (.leaf 27) (.pivot 10 (.leaf 75) (.leaf 69)))) (.pivot 5 (.pivot 10 (.leaf 54) (.leaf 82)) (.leaf 10))) (.leaf 19)))) (.pivot 11 (.pivot 8 (.leaf 45) (.pivot 12 (.pivot 16 (.leaf 98) (.pivot 1 (.pivot 5 (.pivot 0 (.leaf 97) (.pivot 18 (.pivot 10 (.leaf 54) (.leaf 65)) (.leaf 28))) (.pivot 18 (.pivot 0 (.pivot 10 (.leaf 87) (.leaf 96)) (.leaf 10)) (.leaf 28))) (.leaf 19))) (.leaf 2))) (.pivot 12 (.pivot 8 (.pivot 1 (.pivot 5 (.pivot 19 (.leaf 43) (.pivot 18 (.pivot 0 (.leaf 100) (.pivot 10 (.leaf 54) (.leaf 65))) (.leaf 28))) (.pivot 19 (.leaf 43) (.pivot 18 (.pivot 10 (.pivot 0 (.pivot 16 (.leaf 72) (.leaf 149)) (.leaf 10)) (.leaf 96)) (.leaf 28)))) (.leaf 108)) (.leaf 79)) (.leaf 2)))) (.pivot 3 (.pivot 11 (.pivot 5 (.pivot 8 (.leaf 45) (.pivot 1 (.pivot 16 (.leaf 98) (.pivot 0 (.leaf 112) (.pivot 10 (.leaf 54) (.leaf 103)))) (.leaf 19))) (.pivot 0 (.pivot 20 (.pivot 16 (.leaf 98) (.pivot 8 (.leaf 45) (.pivot 1 (.pivot 10 (.leaf 87) (.leaf 109)) (.leaf 19)))) (.leaf 80)) (.leaf 10))) (.pivot 1 (.pivot 5 (.pivot 8 (.pivot 20 (.pivot 0 (.leaf 100) (.pivot 10 (.leaf 54) (.leaf 103))) (.leaf 80)) (.leaf 81)) (.pivot 0 (.pivot 8 (.pivot 20 (.pivot 10 (.pivot 16 (.leaf 72) (.pivot 19 (.leaf 148) (.leaf 149))) (.leaf 109)) (.leaf 80)) (.leaf 81)) (.leaf 10))) (.leaf 147))) (.leaf 38))))) 16896 8208 (by decide +kernel)
theorem forces_000136 : MaskForcesClause (m := 21) fixedMasks 16896 16 := by
  exact mask_tree_join 13 forces_000137 forces_000440
theorem forces_000002 : MaskForcesClause (m := 21) fixedMasks 16896 0 := by
  exact mask_tree_join 4 forces_000003 forces_000136

#print axioms forces_000003
#print axioms forces_000137
#print axioms forces_000440
#print axioms forces_000136
#print axioms forces_000002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000891 : MaskForcesClause (m := 21) fixedMasks 532 16384 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.leaf 160) (.pivot 7 (.pivot 13 (.pivot 3 (.leaf 154) (.pivot 1 (.pivot 8 (.leaf 138) (.pivot 11 (.leaf 184) (.pivot 16 (.leaf 7) (.pivot 20 (.leaf 163) (.leaf 144))))) (.pivot 5 (.pivot 0 (.leaf 157) (.pivot 11 (.pivot 8 (.leaf 81) (.pivot 16 (.leaf 153) (.pivot 20 (.leaf 163) (.pivot 18 (.leaf 152) (.leaf 29))))) (.pivot 20 (.leaf 163) (.pivot 10 (.leaf 109) (.leaf 87))))) (.pivot 11 (.pivot 8 (.leaf 81) (.pivot 18 (.leaf 152) (.pivot 16 (.leaf 153) (.leaf 29)))) (.pivot 18 (.leaf 152) (.pivot 0 (.pivot 10 (.leaf 162) (.leaf 126)) (.leaf 185))))))) (.pivot 3 (.leaf 154) (.pivot 1 (.pivot 12 (.pivot 5 (.pivot 0 (.leaf 157) (.pivot 10 (.leaf 151) (.leaf 65))) (.pivot 11 (.leaf 61) (.pivot 16 (.leaf 7) (.pivot 8 (.leaf 138) (.pivot 20 (.leaf 90) (.leaf 144)))))) (.pivot 8 (.leaf 138) (.pivot 11 (.pivot 5 (.pivot 16 (.leaf 7) (.pivot 0 (.leaf 157) (.pivot 10 (.leaf 176) (.leaf 65)))) (.pivot 10 (.pivot 0 (.leaf 87) (.leaf 133)) (.leaf 48))) (.leaf 174)))) (.pivot 11 (.pivot 5 (.pivot 0 (.leaf 157) (.pivot 10 (.pivot 12 (.leaf 151) (.pivot 8 (.leaf 69) (.leaf 73))) (.leaf 65))) (.pivot 12 (.pivot 8 (.leaf 128) (.pivot 10 (.pivot 0 (.leaf 70) (.leaf 100)) (.leaf 102))) (.pivot 10 (.pivot 0 (.pivot 8 (.leaf 118) (.leaf 73)) (.leaf 133)) (.leaf 48)))) (.leaf 108))))) (.pivot 12 (.pivot 5 (.pivot 1 (.pivot 8 (.leaf 138) (.pivot 16 (.leaf 7) (.pivot 11 (.leaf 61) (.pivot 20 (.leaf 90) (.leaf 144))))) (.pivot 0 (.leaf 157) (.pivot 10 (.leaf 151) (.pivot 13 (.pivot 3 (.leaf 2) (.pivot 11 (.pivot 8 (.leaf 128) (.leaf 23)) (.leaf 87))) (.pivot 11 (.pivot 8 (.leaf 128) (.leaf 114)) (.leaf 87)))))) (.pivot 1 (.pivot 11 (.leaf 61) (.pivot 16 (.leaf 7) (.pivot 8 (.leaf 138) (.pivot 13 (.pivot 3 (.leaf 2) (.pivot 10 (.pivot 20 (.leaf 90) (.leaf 144)) (.leaf 69))) (.leaf 81))))) (.pivot 3 (.pivot 13 (.leaf 2) (.pivot 18 (.pivot 11 (.pivot 20 (.leaf 90) (.pivot 0 (.pivot 10 (.leaf 70) (.leaf 109)) (.pivot 8 (.leaf 128) (.leaf 100)))) (.pivot 0 (.pivot 10 (.leaf 70) (.leaf 109)) (.leaf 173))) (.leaf 16))) (.pivot 11 (.pivot 8 (.leaf 128) (.leaf 23)) (.pivot 0 (.pivot 10 (.leaf 70) (.leaf 127)) (.leaf 27)))))) (.pivot 13 (.pivot 11 (.pivot 3 (.pivot 1 (.leaf 108) (.pivot 5 (.pivot 0 (.leaf 157) (.pivot 16 (.leaf 165) (.pivot 18 (.leaf 28) (.pivot 8 (.leaf 130) (.leaf 29))))) (.pivot 18 (.leaf 28) (.pivot 10 (.pivot 0 (.leaf 65) (.pivot 16 (.leaf 165) (.leaf 31))) (.leaf 48))))) (.pivot 1 (.pivot 5 (.pivot 0 (.leaf 157) (.pivot 10 (.leaf 176) (.leaf 132))) (.pivot 10 (.pivot 0 (.leaf 87) (.leaf 27)) (.leaf 48))) (.pivot 5 (.pivot 8 (.pivot 0 (.leaf 6) (.pivot 10 (.leaf 69) (.leaf 132))) (.leaf 23)) (.pivot 0 (.pivot 10 (.pivot 8 (.leaf 118) (.leaf 23)) (.leaf 48)) (.leaf 27))))) (.pivot 1 (.pivot 8 (.leaf 138) (.leaf 174)) (.pivot 3 (.pivot 5 (.pivot 0 (.leaf 157) (.pivot 18 (.leaf 28) (.pivot 16 (.pivot 10 (.leaf 164) (.leaf 87)) (.leaf 145)))) (.pivot 18 (.leaf 28) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 48)) (.leaf 46)))) (.leaf 124)))) (.leaf 11))))) 532 16384 (by decide +kernel)
theorem forces_001152 : MaskForcesClause (m := 21) fixedMasks 528 16388 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 3 (.pivot 13 (.pivot 7 (.leaf 154) (.pivot 11 (.leaf 108) (.pivot 8 (.leaf 138) (.pivot 16 (.leaf 7) (.pivot 12 (.pivot 6 (.leaf 170) (.pivot 5 (.pivot 20 (.leaf 5) (.leaf 144)) (.pivot 10 (.pivot 0 (.leaf 65) (.leaf 10)) (.leaf 69)))) (.pivot 0 (.pivot 5 (.leaf 157) (.pivot 10 (.leaf 65) (.leaf 69))) (.pivot 5 (.pivot 10 (.leaf 164) (.leaf 70)) (.leaf 92)))))))) (.pivot 7 (.leaf 154) (.pivot 0 (.pivot 5 (.leaf 157) (.pivot 8 (.leaf 138) (.pivot 11 (.pivot 6 (.pivot 10 (.leaf 87) (.leaf 109)) (.pivot 10 (.leaf 87) (.leaf 109))) (.leaf 81)))) (.pivot 6 (.pivot 12 (.pivot 8 (.leaf 138) (.pivot 11 (.leaf 181) (.leaf 81))) (.pivot 5 (.pivot 16 (.leaf 7) (.pivot 11 (.pivot 10 (.leaf 176) (.leaf 70)) (.pivot 8 (.leaf 138) (.leaf 81)))) (.leaf 141))) (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 176) (.pivot 16 (.leaf 7) (.pivot 8 (.leaf 138) (.leaf 81)))) (.leaf 103)) (.leaf 10)))))) (.pivot 0 (.pivot 5 (.leaf 157) (.pivot 13 (.pivot 7 (.pivot 8 (.leaf 138) (.pivot 11 (.leaf 184) (.pivot 16 (.leaf 7) (.pivot 12 (.pivot 6 (.leaf 11) (.pivot 10 (.leaf 162) (.leaf 69))) (.pivot 6 (.pivot 18 (.leaf 16) (.leaf 145)) (.leaf 174)))))) (.pivot 12 (.pivot 6 (.pivot 8 (.leaf 138) (.pivot 16 (.leaf 7) (.pivot 11 (.leaf 181) (.pivot 10 (.leaf 171) (.leaf 69))))) (.leaf 38)) (.pivot 10 (.pivot 11 (.leaf 87) (.pivot 16 (.leaf 7) (.pivot 8 (.leaf 138) (.leaf 52)))) (.leaf 94)))) (.pivot 12 (.pivot 6 (.pivot 8 (.leaf 138) (.pivot 11 (.leaf 181) (.pivot 16 (.leaf 7) (.pivot 10 (.leaf 171) (.leaf 69))))) (.pivot 8 (.leaf 138) (.pivot 11 (.pivot 18 (.pivot 10 (.leaf 87) (.leaf 96)) (.leaf 28)) (.leaf 79)))) (.leaf 2)))) (.pivot 12 (.pivot 6 (.pivot 8 (.leaf 138) (.pivot 11 (.leaf 181) (.pivot 13 (.pivot 7 (.leaf 11) (.pivot 10 (.pivot 5 (.leaf 48) (.leaf 27)) (.leaf 44))) (.pivot 10 (.pivot 5 (.leaf 48) (.leaf 68)) (.leaf 65))))) (.pivot 7 (.pivot 13 (.pivot 11 (.leaf 178) (.pivot 20 (.leaf 163) (.pivot 16 (.leaf 7) (.leaf 144)))) (.pivot 10 (.pivot 16 (.leaf 7) (.pivot 8 (.leaf 138) (.pivot 11 (.pivot 5 (.leaf 176) (.leaf 10)) (.leaf 79)))) (.leaf 65))) (.leaf 38))) (.pivot 13 (.pivot 7 (.pivot 11 (.leaf 184) (.pivot 8 (.leaf 138) (.pivot 16 (.leaf 7) (.pivot 6 (.pivot 18 (.leaf 16) (.leaf 145)) (.leaf 174))))) (.pivot 10 (.pivot 5 (.pivot 11 (.leaf 176) (.pivot 16 (.leaf 7) (.pivot 8 (.leaf 138) (.leaf 52)))) (.leaf 27)) (.leaf 70))) (.leaf 2))))) (.pivot 11 (.pivot 3 (.pivot 13 (.pivot 8 (.leaf 130) (.pivot 7 (.leaf 154) (.pivot 5 (.pivot 10 (.leaf 164) (.pivot 0 (.leaf 157) (.pivot 6 (.pivot 12 (.leaf 170) (.leaf 70)) (.leaf 19)))) (.pivot 6 (.pivot 12 (.leaf 170) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 110)) (.leaf 100))) (.leaf 19))))) (.pivot 7 (.leaf 154) (.pivot 0 (.pivot 5 (.leaf 157) (.pivot 6 (.pivot 12 (.pivot 10 (.leaf 171) (.leaf 109)) (.pivot 8 (.pivot 10 (.leaf 118) (.leaf 109)) (.leaf 111))) (.pivot 10 (.pivot 8 (.leaf 118) (.leaf 19)) (.leaf 109)))) (.pivot 5 (.pivot 10 (.pivot 12 (.pivot 6 (.leaf 48) (.pivot 8 (.leaf 69) (.leaf 19))) (.pivot 8 (.leaf 69) (.leaf 111))) (.pivot 6 (.pivot 12 (.pivot 8 (.leaf 174) (.leaf 114)) (.leaf 70)) (.leaf 103))) (.pivot 6 (.pivot 12 (.pivot 8 (.leaf 174) (.leaf 100)) (.leaf 141)) (.leaf 10)))))) (.pivot 13 (.pivot 7 (.pivot 8 (.leaf 81) (.pivot 6 (.pivot 12 (.leaf 11) (.pivot 0 (.pivot 5 (.leaf 157) (.pivot 19 (.pivot 10 (.leaf 162) (.leaf 110)) (.leaf 34))) (.pivot 10 (.pivot 5 (.leaf 109) (.leaf 100)) (.leaf 70)))) (.leaf 19))) (.pivot 5 (.pivot 8 (.pivot 0 (.leaf 6) (.pivot 10 (.leaf 69) (.pivot 12 (.pivot 6 (.leaf 174) (.leaf 38)) (.leaf 70)))) (.leaf 23)) (.pivot 6 (.pivot 12 (.pivot 8 (.leaf 174) (.leaf 23)) (.pivot 0 (.pivot 8 (.pivot 10 (.leaf 118) (.leaf 94)) (.leaf 23)) (.leaf 27))) (.leaf 38)))) (.pivot 12 (.pivot 6 (.pivot 8 (.leaf 174) (.pivot 5 (.pivot 10 (.leaf 48) (.pivot 0 (.leaf 157) (.leaf 65))) (.pivot 0 (.pivot 10 (.leaf 171) (.leaf 102)) (.leaf 100)))) (.pivot 5 (.pivot 8 (.pivot 0 (.leaf 6) (.pivot 10 (.leaf 69) (.leaf 65))) (.leaf 19)) (.pivot 0 (.pivot 10 (.pivot 8 (.leaf 118) (.leaf 19)) (.leaf 96)) (.leaf 10)))) (.leaf 2)))) (.pivot 13 (.pivot 12 (.pivot 6 (.pivot 7 (.leaf 11) (.pivot 3 (.leaf 170) (.pivot 0 (.pivot 5 (.leaf 157) (.pivot 10 (.leaf 171) (.leaf 127))) (.pivot 10 (.pivot 5 (.leaf 48) (.leaf 27)) (.leaf 87))))) (.pivot 5 (.pivot 0 (.leaf 157) (.pivot 10 (.pivot 3 (.leaf 164) (.pivot 7 (.leaf 109) (.leaf 38))) (.leaf 87))) (.pivot 0 (.pivot 7 (.pivot 10 (.leaf 162) (.leaf 143)) (.pivot 3 (.pivot 10 (.leaf 65) (.leaf 143)) (.leaf 38))) (.leaf 10)))) (.leaf 61)) (.pivot 3 (.pivot 7 (.leaf 154) (.pivot 0 (.pivot 6 (.pivot 12 (.pivot 5 (.leaf 157) (.pivot 10 (.leaf 171) (.leaf 109))) (.leaf 61)) (.leaf 147)) (.pivot 5 (.pivot 6 (.pivot 12 (.pivot 10 (.leaf 48) (.leaf 87)) (.leaf 61)) (.leaf 147)) (.leaf 173)))) (.leaf 108))))) 528 16388 (by decide +kernel)
theorem forces_000890 : MaskForcesClause (m := 21) fixedMasks 528 16384 := by
  exact mask_tree_join 2 forces_000891 forces_001152
theorem forces_001572 : MaskForcesClause (m := 21) fixedMasks 516 16400 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 13 (.pivot 12 (.leaf 2) (.pivot 11 (.pivot 7 (.pivot 6 (.leaf 38) (.pivot 5 (.pivot 1 (.leaf 108) (.pivot 0 (.leaf 27) (.pivot 20 (.leaf 163) (.pivot 8 (.leaf 81) (.leaf 85))))) (.pivot 0 (.pivot 1 (.leaf 108) (.pivot 10 (.leaf 65) (.leaf 48))) (.leaf 131)))) (.pivot 6 (.pivot 1 (.leaf 108) (.pivot 8 (.leaf 79) (.pivot 0 (.pivot 5 (.leaf 10) (.pivot 16 (.leaf 168) (.pivot 20 (.leaf 167) (.leaf 136)))) (.pivot 5 (.pivot 10 (.leaf 96) (.leaf 116)) (.leaf 100))))) (.pivot 5 (.pivot 1 (.leaf 108) (.pivot 8 (.pivot 0 (.leaf 68) (.pivot 10 (.leaf 69) (.leaf 116))) (.pivot 16 (.pivot 10 (.leaf 26) (.pivot 0 (.pivot 20 (.leaf 166) (.leaf 85)) (.leaf 116))) (.pivot 18 (.leaf 28) (.leaf 29))))) (.pivot 0 (.pivot 1 (.leaf 108) (.pivot 10 (.leaf 65) (.leaf 48))) (.leaf 131))))) (.pivot 1 (.pivot 6 (.pivot 7 (.leaf 38) (.pivot 16 (.leaf 25) (.pivot 20 (.leaf 167) (.leaf 144)))) (.pivot 5 (.pivot 0 (.pivot 7 (.leaf 27) (.pivot 16 (.leaf 24) (.pivot 8 (.leaf 100) (.leaf 174)))) (.pivot 8 (.pivot 7 (.leaf 23) (.pivot 10 (.leaf 102) (.leaf 116))) (.leaf 174))) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 48)) (.leaf 131)))) (.leaf 50)))) (.pivot 1 (.pivot 7 (.pivot 12 (.pivot 6 (.leaf 38) (.pivot 5 (.pivot 10 (.leaf 94) (.pivot 0 (.leaf 27) (.leaf 116))) (.pivot 11 (.leaf 61) (.pivot 16 (.leaf 86) (.pivot 19 (.leaf 34) (.leaf 149)))))) (.pivot 6 (.leaf 38) (.pivot 5 (.pivot 16 (.leaf 86) (.pivot 11 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 127) (.leaf 116))) (.pivot 8 (.leaf 23) (.leaf 174)))) (.pivot 0 (.pivot 11 (.pivot 10 (.leaf 87) (.leaf 48)) (.pivot 16 (.leaf 86) (.pivot 8 (.leaf 23) (.leaf 174)))) (.leaf 131))))) (.pivot 6 (.pivot 5 (.pivot 12 (.pivot 0 (.leaf 10) (.pivot 10 (.leaf 48) (.leaf 116))) (.pivot 16 (.leaf 25) (.pivot 11 (.pivot 0 (.leaf 10) (.pivot 10 (.leaf 143) (.leaf 116))) (.pivot 8 (.leaf 19) (.leaf 81))))) (.pivot 0 (.pivot 11 (.pivot 12 (.leaf 61) (.pivot 10 (.leaf 87) (.leaf 109))) (.pivot 16 (.leaf 25) (.pivot 8 (.leaf 19) (.leaf 81)))) (.leaf 129))) (.pivot 12 (.pivot 5 (.pivot 11 (.leaf 61) (.pivot 16 (.pivot 0 (.leaf 24) (.pivot 10 (.leaf 187) (.leaf 116))) (.pivot 8 (.pivot 0 (.leaf 100) (.pivot 10 (.leaf 110) (.leaf 116))) (.leaf 81)))) (.pivot 0 (.pivot 10 (.leaf 70) (.leaf 109)) (.leaf 129))) (.leaf 11)))) (.pivot 11 (.pivot 7 (.pivot 12 (.pivot 8 (.leaf 52) (.pivot 0 (.pivot 5 (.leaf 27) (.pivot 6 (.leaf 38) (.pivot 18 (.pivot 19 (.leaf 34) (.pivot 16 (.leaf 145) (.pivot 20 (.leaf 156) (.leaf 136)))) (.pivot 10 (.leaf 70) (.leaf 126))))) (.pivot 5 (.pivot 10 (.leaf 94) (.leaf 116)) (.leaf 100)))) (.pivot 0 (.pivot 6 (.leaf 38) (.pivot 5 (.leaf 27) (.pivot 10 (.pivot 8 (.leaf 44) (.pivot 20 (.pivot 18 (.leaf 156) (.pivot 16 (.leaf 158) (.leaf 29))) (.leaf 85))) (.leaf 48)))) (.pivot 6 (.leaf 38) (.pivot 5 (.pivot 10 (.pivot 8 (.leaf 69) (.pivot 20 (.pivot 18 (.leaf 156) (.pivot 16 (.leaf 26) (.leaf 29))) (.leaf 85))) (.leaf 116)) (.leaf 131))))) (.pivot 8 (.pivot 5 (.pivot 12 (.pivot 6 (.leaf 174) (.pivot 10 (.leaf 69) (.pivot 0 (.leaf 92) (.leaf 116)))) (.pivot 6 (.pivot 10 (.leaf 69) (.pivot 0 (.leaf 10) (.leaf 116))) (.leaf 11))) (.pivot 6 (.pivot 0 (.pivot 12 (.leaf 174) (.pivot 10 (.leaf 82) (.leaf 109))) (.leaf 129)) (.pivot 0 (.pivot 12 (.pivot 10 (.leaf 70) (.leaf 109)) (.leaf 11)) (.leaf 129)))) (.leaf 161))) (.leaf 49)))) (.pivot 13 (.pivot 7 (.pivot 11 (.pivot 1 (.pivot 12 (.leaf 61) (.pivot 6 (.leaf 147) (.pivot 5 (.pivot 0 (.leaf 173) (.pivot 10 (.leaf 109) (.leaf 116))) (.pivot 0 (.pivot 10 (.leaf 87) (.leaf 48)) (.leaf 131))))) (.pivot 8 (.leaf 81) (.pivot 5 (.pivot 0 (.pivot 12 (.leaf 141) (.pivot 6 (.leaf 10) (.pivot 16 (.leaf 153) (.pivot 20 (.leaf 163) (.leaf 85))))) (.pivot 10 (.leaf 109) (.leaf 116))) (.pivot 0 (.pivot 6 (.pivot 20 (.leaf 163) (.pivot 16 (.leaf 153) (.leaf 136))) (.pivot 16 (.leaf 153) (.pivot 20 (.leaf 163) (.leaf 136)))) (.leaf 100))))) (.pivot 1 (.pivot 12 (.pivot 0 (.pivot 5 (.leaf 141) (.pivot 6 (.leaf 11) (.pivot 16 (.leaf 186) (.pivot 8 (.leaf 111) (.pivot 10 (.leaf 70) (.leaf 69)))))) (.pivot 6 (.leaf 11) (.pivot 20 (.leaf 163) (.pivot 16 (.leaf 186) (.leaf 144))))) (.pivot 6 (.pivot 16 (.leaf 25) (.pivot 20 (.leaf 163) (.leaf 144))) (.pivot 5 (.pivot 16 (.pivot 0 (.leaf 24) (.pivot 10 (.leaf 109) (.leaf 116))) (.pivot 20 (.leaf 163) (.leaf 144))) (.pivot 0 (.pivot 8 (.pivot 20 (.leaf 122) (.pivot 10 (.leaf 114) (.leaf 48))) (.leaf 174)) (.leaf 131))))) (.leaf 56))) (.pivot 1 (.pivot 12 (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 61) (.pivot 16 (.leaf 187) (.pivot 20 (.leaf 155) (.leaf 144)))) (.pivot 0 (.pivot 6 (.leaf 10) (.pivot 11 (.leaf 61) (.pivot 16 (.leaf 24) (.pivot 8 (.leaf 100) (.pivot 17 (.pivot 20 (.leaf 159) (.leaf 144)) (.leaf 93)))))) (.leaf 116))) (.pivot 11 (.leaf 61) (.pivot 10 (.pivot 0 (.leaf 70) (.leaf 27)) (.leaf 115)))) (.pivot 6 (.pivot 11 (.pivot 5 (.pivot 0 (.leaf 10) (.pivot 10 (.leaf 143) (.leaf 116))) (.pivot 0 (.pivot 10 (.leaf 87) (.leaf 115)) (.leaf 27))) (.pivot 8 (.leaf 19) (.leaf 175))) (.leaf 119))) (.pivot 11 (.pivot 8 (.pivot 5 (.pivot 12 (.pivot 10 (.leaf 69) (.pivot 0 (.leaf 92) (.leaf 116))) (.pivot 10 (.leaf 69) (.pivot 6 (.pivot 0 (.leaf 10) (.leaf 116)) (.leaf 119)))) (.pivot 6 (.pivot 12 (.leaf 174) (.pivot 0 (.pivot 10 (.leaf 82) (.leaf 115)) (.leaf 27))) (.pivot 0 (.pivot 10 (.pivot 12 (.leaf 70) (.leaf 119)) (.leaf 115)) (.leaf 27)))) (.leaf 23)) (.leaf 56)))) (.leaf 3))) 516 16400 (by decide +kernel)
theorem forces_002041 : MaskForcesClause (m := 21) fixedMasks 512 16404 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 6 (.pivot 13 (.pivot 7 (.leaf 11) (.pivot 3 (.pivot 1 (.pivot 11 (.leaf 107) (.pivot 20 (.leaf 169) (.pivot 16 (.leaf 182) (.leaf 144)))) (.pivot 11 (.pivot 8 (.leaf 174) (.pivot 0 (.pivot 20 (.leaf 169) (.pivot 18 (.pivot 16 (.leaf 145) (.leaf 136)) (.leaf 117))) (.pivot 5 (.pivot 10 (.leaf 48) (.leaf 116)) (.leaf 100)))) (.leaf 56))) (.pivot 8 (.pivot 11 (.leaf 174) (.pivot 20 (.leaf 135) (.pivot 18 (.pivot 16 (.leaf 29) (.leaf 144)) (.leaf 117)))) (.pivot 1 (.pivot 10 (.pivot 5 (.leaf 48) (.pivot 0 (.pivot 16 (.leaf 183) (.pivot 11 (.leaf 87) (.pivot 20 (.leaf 169) (.leaf 144)))) (.leaf 27))) (.pivot 0 (.pivot 5 (.pivot 18 (.pivot 16 (.leaf 24) (.pivot 11 (.leaf 46) (.pivot 17 (.pivot 20 (.leaf 169) (.leaf 144)) (.leaf 93)))) (.leaf 134)) (.leaf 115)) (.leaf 116))) (.leaf 23))))) (.pivot 11 (.pivot 3 (.pivot 10 (.pivot 5 (.leaf 48) (.pivot 7 (.pivot 1 (.leaf 124) (.pivot 8 (.leaf 174) (.pivot 0 (.leaf 132) (.leaf 100)))) (.pivot 0 (.pivot 1 (.leaf 87) (.pivot 8 (.leaf 174) (.leaf 161))) (.leaf 129)))) (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 46) (.pivot 7 (.leaf 124) (.leaf 109))) (.pivot 8 (.leaf 174) (.pivot 7 (.pivot 20 (.leaf 169) (.pivot 18 (.pivot 16 (.leaf 145) (.leaf 136)) (.leaf 117))) (.leaf 161)))) (.leaf 116))) (.leaf 3)) (.pivot 1 (.pivot 3 (.pivot 20 (.leaf 169) (.pivot 16 (.pivot 0 (.pivot 5 (.leaf 24) (.pivot 7 (.leaf 86) (.pivot 10 (.leaf 183) (.leaf 109)))) (.pivot 7 (.leaf 86) (.pivot 5 (.pivot 18 (.pivot 8 (.leaf 29) (.leaf 81)) (.leaf 117)) (.leaf 129)))) (.leaf 144))) (.leaf 3)) (.leaf 49)))) (.pivot 13 (.pivot 11 (.pivot 7 (.pivot 8 (.leaf 81) (.pivot 1 (.pivot 3 (.leaf 107) (.pivot 18 (.pivot 16 (.leaf 145) (.pivot 5 (.pivot 10 (.leaf 109) (.pivot 0 (.leaf 173) (.leaf 116))) (.pivot 0 (.pivot 10 (.leaf 87) (.leaf 55)) (.leaf 10)))) (.leaf 134))) (.leaf 19))) (.pivot 3 (.pivot 1 (.leaf 107) (.pivot 5 (.pivot 8 (.pivot 10 (.leaf 69) (.pivot 0 (.leaf 68) (.leaf 116))) (.leaf 19)) (.pivot 0 (.pivot 18 (.pivot 8 (.pivot 10 (.leaf 65) (.leaf 55)) (.leaf 19)) (.leaf 134)) (.leaf 10)))) (.leaf 38))) (.pivot 1 (.pivot 10 (.pivot 7 (.pivot 20 (.leaf 163) (.pivot 16 (.pivot 0 (.leaf 180) (.pivot 5 (.leaf 109) (.leaf 10))) (.leaf 144))) (.pivot 3 (.pivot 5 (.pivot 20 (.leaf 155) (.pivot 16 (.leaf 179) (.leaf 144))) (.pivot 0 (.leaf 65) (.leaf 10))) (.leaf 38))) (.pivot 5 (.pivot 0 (.pivot 20 (.pivot 7 (.leaf 163) (.pivot 3 (.leaf 166) (.leaf 38))) (.pivot 16 (.leaf 24) (.leaf 144))) (.leaf 116)) (.leaf 55))) (.leaf 56))) (.pivot 7 (.pivot 3 (.pivot 1 (.pivot 5 (.pivot 0 (.leaf 27) (.pivot 10 (.pivot 11 (.leaf 127) (.pivot 16 (.leaf 86) (.pivot 20 (.leaf 155) (.leaf 144)))) (.leaf 116))) (.pivot 10 (.pivot 0 (.pivot 11 (.leaf 87) (.pivot 16 (.leaf 86) (.pivot 8 (.leaf 23) (.pivot 18 (.pivot 17 (.pivot 19 (.pivot 20 (.leaf 177) (.leaf 144)) (.leaf 149)) (.leaf 78)) (.leaf 29))))) (.leaf 10)) (.leaf 55))) (.pivot 11 (.pivot 5 (.pivot 8 (.pivot 10 (.leaf 69) (.pivot 0 (.leaf 27) (.leaf 116))) (.leaf 19)) (.pivot 0 (.pivot 8 (.pivot 10 (.leaf 44) (.leaf 55)) (.leaf 19)) (.leaf 10))) (.leaf 49))) (.leaf 3)) (.leaf 137)))) (.leaf 15)) 512 16404 (by decide +kernel)

#print axioms forces_000891
#print axioms forces_001152
#print axioms forces_000890
#print axioms forces_001572
#print axioms forces_002041

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001571 : MaskForcesClause (m := 21) fixedMasks 512 16400 := by
  exact mask_tree_join 2 forces_001572 forces_002041
theorem forces_000889 : MaskForcesClause (m := 21) fixedMasks 512 16384 := by
  exact mask_tree_join 4 forces_000890 forces_001571
theorem forces_000001 : MaskForcesClause (m := 21) fixedMasks 512 0 := by
  exact mask_tree_join 14 forces_000002 forces_000889
theorem forces_002315 : MaskForcesClause (m := 21) fixedMasks 16404 512 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.leaf 15) (.pivot 6 (.pivot 13 (.pivot 7 (.leaf 137) (.pivot 3 (.leaf 3) (.pivot 1 (.pivot 11 (.leaf 49) (.pivot 5 (.pivot 0 (.leaf 10) (.pivot 8 (.leaf 19) (.pivot 10 (.leaf 55) (.leaf 44)))) (.pivot 8 (.leaf 19) (.pivot 10 (.pivot 0 (.leaf 116) (.leaf 27)) (.leaf 69))))) (.pivot 5 (.pivot 10 (.leaf 55) (.pivot 0 (.leaf 10) (.pivot 11 (.pivot 16 (.pivot 8 (.pivot 18 (.leaf 29) (.pivot 17 (.leaf 78) (.pivot 19 (.leaf 149) (.pivot 20 (.leaf 144) (.leaf 177))))) (.leaf 23)) (.leaf 86)) (.leaf 87)))) (.pivot 0 (.pivot 10 (.leaf 116) (.pivot 11 (.pivot 16 (.pivot 20 (.leaf 144) (.leaf 155)) (.leaf 86)) (.leaf 127))) (.leaf 27)))))) (.pivot 11 (.pivot 1 (.leaf 56) (.pivot 10 (.pivot 5 (.leaf 55) (.pivot 0 (.leaf 116) (.pivot 20 (.pivot 16 (.leaf 144) (.leaf 24)) (.pivot 7 (.pivot 3 (.leaf 38) (.leaf 166)) (.leaf 163))))) (.pivot 7 (.pivot 3 (.leaf 38) (.pivot 5 (.pivot 0 (.leaf 10) (.leaf 65)) (.pivot 20 (.pivot 16 (.leaf 144) (.leaf 179)) (.leaf 155)))) (.pivot 20 (.pivot 16 (.leaf 144) (.pivot 0 (.pivot 5 (.leaf 10) (.leaf 109)) (.leaf 180))) (.leaf 163))))) (.pivot 7 (.pivot 3 (.leaf 38) (.pivot 1 (.pivot 5 (.pivot 0 (.leaf 10) (.pivot 18 (.leaf 134) (.pivot 8 (.leaf 19) (.pivot 10 (.leaf 55) (.leaf 65))))) (.pivot 8 (.leaf 19) (.pivot 10 (.pivot 0 (.leaf 116) (.leaf 68)) (.leaf 69)))) (.leaf 107))) (.pivot 8 (.pivot 1 (.leaf 19) (.pivot 3 (.pivot 18 (.leaf 134) (.pivot 16 (.pivot 5 (.pivot 0 (.leaf 10) (.pivot 10 (.leaf 55) (.leaf 87))) (.pivot 10 (.pivot 0 (.leaf 116) (.leaf 173)) (.leaf 109))) (.leaf 145))) (.leaf 107))) (.leaf 81))))) (.pivot 13 (.pivot 11 (.pivot 1 (.leaf 49) (.pivot 3 (.leaf 3) (.pivot 20 (.pivot 16 (.leaf 144) (.pivot 0 (.pivot 7 (.pivot 5 (.leaf 129) (.pivot 18 (.leaf 117) (.pivot 8 (.leaf 81) (.leaf 29)))) (.leaf 86)) (.pivot 5 (.pivot 7 (.pivot 10 (.leaf 109) (.leaf 183)) (.leaf 86)) (.leaf 24)))) (.leaf 169)))) (.pivot 3 (.leaf 3) (.pivot 10 (.pivot 0 (.leaf 116) (.pivot 1 (.pivot 8 (.pivot 7 (.leaf 161) (.pivot 20 (.pivot 18 (.leaf 117) (.pivot 16 (.leaf 136) (.leaf 145))) (.leaf 169))) (.leaf 174)) (.pivot 5 (.pivot 7 (.leaf 109) (.leaf 124)) (.leaf 46)))) (.pivot 5 (.pivot 7 (.pivot 0 (.leaf 129) (.pivot 1 (.pivot 8 (.leaf 161) (.leaf 174)) (.leaf 87))) (.pivot 1 (.pivot 8 (.pivot 0 (.leaf 100) (.leaf 132)) (.leaf 174)) (.leaf 124))) (.leaf 48))))) (.pivot 7 (.pivot 3 (.pivot 8 (.pivot 1 (.leaf 23) (.pivot 10 (.pivot 0 (.leaf 116) (.pivot 5 (.leaf 115) (.pivot 18 (.leaf 134) (.pivot 16 (.pivot 11 (.pivot 17 (.leaf 93) (.pivot 20 (.leaf 144) (.leaf 169))) (.leaf 46)) (.leaf 24))))) (.pivot 5 (.pivot 0 (.leaf 27) (.pivot 16 (.pivot 11 (.pivot 20 (.leaf 144) (.leaf 169)) (.leaf 87)) (.leaf 183))) (.leaf 48)))) (.pivot 11 (.pivot 20 (.pivot 18 (.leaf 117) (.pivot 16 (.leaf 144) (.leaf 29))) (.leaf 135)) (.leaf 174))) (.pivot 1 (.pivot 11 (.leaf 56) (.pivot 8 (.pivot 0 (.pivot 5 (.leaf 100) (.pivot 10 (.leaf 116) (.leaf 48))) (.pivot 20 (.pivot 18 (.leaf 117) (.pivot 16 (.leaf 136) (.leaf 145))) (.leaf 169))) (.leaf 174))) (.pivot 11 (.pivot 20 (.pivot 16 (.leaf 144) (.leaf 182)) (.leaf 169)) (.leaf 107)))) (.leaf 11))))) 16404 512 (by decide +kernel)
theorem forces_002586 : MaskForcesClause (m := 21) fixedMasks 16400 516 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 13 (.leaf 3) (.pivot 7 (.pivot 1 (.pivot 11 (.leaf 56) (.pivot 8 (.leaf 23) (.pivot 5 (.pivot 6 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 115) (.pivot 12 (.leaf 119) (.leaf 70)))) (.pivot 12 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 115) (.leaf 82))) (.leaf 174))) (.pivot 12 (.pivot 10 (.pivot 6 (.leaf 119) (.pivot 0 (.leaf 116) (.leaf 10))) (.leaf 69)) (.pivot 10 (.pivot 0 (.leaf 116) (.leaf 92)) (.leaf 69)))))) (.pivot 12 (.pivot 6 (.leaf 119) (.pivot 11 (.pivot 8 (.leaf 175) (.leaf 19)) (.pivot 5 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 115) (.leaf 87))) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 143)) (.leaf 10))))) (.pivot 5 (.pivot 11 (.pivot 10 (.leaf 115) (.pivot 0 (.leaf 27) (.leaf 70))) (.leaf 61)) (.pivot 10 (.pivot 0 (.leaf 116) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 93) (.pivot 20 (.leaf 144) (.leaf 159))) (.leaf 100)) (.leaf 24)) (.leaf 61)) (.leaf 10))) (.pivot 11 (.pivot 16 (.pivot 20 (.leaf 144) (.leaf 155)) (.leaf 187)) (.leaf 61)))))) (.pivot 11 (.pivot 1 (.leaf 56) (.pivot 12 (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 131) (.pivot 8 (.leaf 174) (.pivot 20 (.pivot 10 (.leaf 48) (.leaf 114)) (.leaf 122)))) (.pivot 16 (.pivot 20 (.leaf 144) (.leaf 163)) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 109)) (.leaf 24)))) (.pivot 16 (.pivot 20 (.leaf 144) (.leaf 163)) (.leaf 25))) (.pivot 0 (.pivot 6 (.pivot 20 (.pivot 16 (.leaf 144) (.leaf 186)) (.leaf 163)) (.leaf 11)) (.pivot 5 (.pivot 6 (.pivot 16 (.pivot 8 (.pivot 10 (.leaf 69) (.leaf 70)) (.leaf 111)) (.leaf 186)) (.leaf 11)) (.leaf 141))))) (.pivot 1 (.pivot 8 (.pivot 5 (.pivot 0 (.leaf 100) (.pivot 6 (.pivot 16 (.pivot 20 (.leaf 136) (.leaf 163)) (.leaf 153)) (.pivot 20 (.pivot 16 (.leaf 136) (.leaf 153)) (.leaf 163)))) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 109)) (.pivot 12 (.pivot 6 (.pivot 16 (.pivot 20 (.leaf 85) (.leaf 163)) (.leaf 153)) (.leaf 10)) (.leaf 141)))) (.leaf 81)) (.pivot 12 (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 131) (.pivot 10 (.leaf 48) (.leaf 87))) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 109)) (.leaf 173))) (.leaf 147)) (.leaf 61)))))) (.pivot 13 (.pivot 1 (.pivot 11 (.leaf 49) (.pivot 7 (.pivot 8 (.leaf 161) (.pivot 5 (.pivot 6 (.pivot 0 (.leaf 129) (.pivot 12 (.leaf 11) (.pivot 10 (.leaf 109) (.leaf 70)))) (.pivot 0 (.leaf 129) (.pivot 12 (.pivot 10 (.leaf 109) (.leaf 82)) (.leaf 174)))) (.pivot 12 (.pivot 6 (.leaf 11) (.pivot 10 (.pivot 0 (.leaf 116) (.leaf 10)) (.leaf 69))) (.pivot 6 (.pivot 10 (.pivot 0 (.leaf 116) (.leaf 92)) (.leaf 69)) (.leaf 174))))) (.pivot 12 (.pivot 0 (.pivot 6 (.pivot 5 (.leaf 131) (.pivot 10 (.leaf 116) (.pivot 8 (.pivot 20 (.leaf 85) (.pivot 18 (.pivot 16 (.leaf 29) (.leaf 26)) (.leaf 156))) (.leaf 69)))) (.leaf 38)) (.pivot 6 (.pivot 5 (.pivot 10 (.leaf 48) (.pivot 8 (.pivot 20 (.leaf 85) (.pivot 18 (.pivot 16 (.leaf 29) (.leaf 158)) (.leaf 156))) (.leaf 44))) (.leaf 27)) (.leaf 38))) (.pivot 8 (.pivot 0 (.pivot 5 (.leaf 100) (.pivot 10 (.leaf 116) (.leaf 94))) (.pivot 5 (.pivot 6 (.pivot 18 (.pivot 10 (.leaf 126) (.leaf 70)) (.pivot 19 (.pivot 16 (.pivot 20 (.leaf 136) (.leaf 156)) (.leaf 145)) (.leaf 34))) (.leaf 38)) (.leaf 27))) (.leaf 52))))) (.pivot 7 (.pivot 6 (.pivot 12 (.leaf 11) (.pivot 5 (.pivot 0 (.leaf 129) (.pivot 10 (.leaf 109) (.leaf 70))) (.pivot 11 (.pivot 16 (.pivot 8 (.leaf 81) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 110)) (.leaf 100))) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 187)) (.leaf 24))) (.leaf 61)))) (.pivot 5 (.pivot 0 (.leaf 129) (.pivot 11 (.pivot 16 (.pivot 8 (.leaf 81) (.leaf 19)) (.leaf 25)) (.pivot 12 (.pivot 10 (.leaf 109) (.leaf 87)) (.leaf 61)))) (.pivot 12 (.pivot 16 (.pivot 11 (.pivot 8 (.leaf 81) (.leaf 19)) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 143)) (.leaf 10))) (.leaf 25)) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 48)) (.leaf 10))))) (.pivot 12 (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 131) (.pivot 11 (.pivot 16 (.pivot 8 (.leaf 174) (.leaf 23)) (.leaf 86)) (.pivot 10 (.leaf 48) (.leaf 87)))) (.pivot 16 (.pivot 11 (.pivot 8 (.leaf 174) (.leaf 23)) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 127)) (.leaf 27))) (.leaf 86))) (.leaf 38)) (.pivot 6 (.pivot 5 (.pivot 11 (.pivot 16 (.pivot 19 (.leaf 149) (.leaf 34)) (.leaf 86)) (.leaf 61)) (.pivot 10 (.pivot 0 (.leaf 116) (.leaf 27)) (.leaf 94))) (.leaf 38))))) (.pivot 12 (.pivot 11 (.pivot 1 (.leaf 50) (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 131) (.pivot 10 (.leaf 48) (.leaf 65))) (.pivot 0 (.pivot 8 (.leaf 174) (.pivot 7 (.pivot 10 (.leaf 116) (.leaf 102)) (.leaf 23))) (.pivot 7 (.pivot 16 (.pivot 8 (.leaf 174) (.leaf 100)) (.leaf 24)) (.leaf 27)))) (.pivot 7 (.pivot 16 (.pivot 20 (.leaf 144) (.leaf 167)) (.leaf 25)) (.leaf 38)))) (.pivot 7 (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 131) (.pivot 1 (.pivot 10 (.leaf 48) (.leaf 65)) (.leaf 108))) (.pivot 1 (.pivot 8 (.pivot 16 (.pivot 18 (.leaf 29) (.leaf 28)) (.pivot 10 (.pivot 0 (.leaf 116) (.pivot 20 (.leaf 85) (.leaf 166))) (.leaf 26))) (.pivot 0 (.pivot 10 (.leaf 116) (.leaf 69)) (.leaf 68))) (.leaf 108))) (.pivot 1 (.pivot 8 (.pivot 0 (.pivot 5 (.leaf 100) (.pivot 10 (.leaf 116) (.leaf 96))) (.pivot 5 (.pivot 16 (.pivot 20 (.leaf 136) (.leaf 167)) (.leaf 168)) (.leaf 10))) (.leaf 79)) (.leaf 108))) (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 131) (.pivot 1 (.pivot 10 (.leaf 48) (.leaf 65)) (.leaf 108))) (.pivot 1 (.pivot 0 (.pivot 20 (.pivot 8 (.leaf 85) (.leaf 81)) (.leaf 163)) (.leaf 27)) (.leaf 108))) (.leaf 38)))) (.leaf 2)))) 16400 516 (by decide +kernel)

#print axioms forces_001571
#print axioms forces_000889
#print axioms forces_000001
#print axioms forces_002315
#print axioms forces_002586

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002314 : MaskForcesClause (m := 21) fixedMasks 16400 512 := by
  exact mask_tree_join 2 forces_002315 forces_002586
theorem forces_003056 : MaskForcesClause (m := 21) fixedMasks 16388 528 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 11 (.pivot 13 (.pivot 3 (.leaf 108) (.pivot 7 (.pivot 0 (.pivot 5 (.leaf 173) (.pivot 6 (.leaf 147) (.pivot 12 (.leaf 61) (.pivot 10 (.leaf 87) (.leaf 48))))) (.pivot 6 (.leaf 147) (.pivot 12 (.leaf 61) (.pivot 5 (.pivot 10 (.leaf 109) (.leaf 171)) (.leaf 157))))) (.leaf 154))) (.pivot 12 (.leaf 61) (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 10) (.pivot 7 (.pivot 3 (.leaf 38) (.pivot 10 (.leaf 143) (.leaf 65))) (.pivot 10 (.leaf 143) (.leaf 162)))) (.pivot 0 (.pivot 10 (.leaf 87) (.pivot 3 (.pivot 7 (.leaf 38) (.leaf 109)) (.leaf 164))) (.leaf 157))) (.pivot 7 (.pivot 3 (.pivot 0 (.pivot 10 (.leaf 87) (.pivot 5 (.leaf 27) (.leaf 48))) (.pivot 5 (.pivot 10 (.leaf 127) (.leaf 171)) (.leaf 157))) (.leaf 170)) (.leaf 11))))) (.pivot 3 (.pivot 13 (.pivot 12 (.leaf 2) (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 10) (.pivot 10 (.leaf 96) (.pivot 8 (.leaf 19) (.leaf 118)))) (.pivot 8 (.leaf 19) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 69)) (.leaf 6)))) (.pivot 8 (.pivot 5 (.pivot 0 (.leaf 100) (.pivot 10 (.leaf 102) (.leaf 171))) (.pivot 10 (.pivot 0 (.leaf 65) (.leaf 157)) (.leaf 48))) (.leaf 174)))) (.pivot 7 (.pivot 5 (.pivot 6 (.leaf 38) (.pivot 12 (.pivot 0 (.leaf 27) (.pivot 8 (.leaf 23) (.pivot 10 (.leaf 94) (.leaf 118)))) (.pivot 8 (.leaf 23) (.leaf 174)))) (.pivot 8 (.leaf 23) (.pivot 0 (.pivot 10 (.pivot 12 (.leaf 70) (.pivot 6 (.leaf 38) (.leaf 174))) (.leaf 69)) (.leaf 6)))) (.pivot 8 (.pivot 6 (.leaf 19) (.pivot 12 (.pivot 0 (.pivot 10 (.leaf 70) (.pivot 5 (.leaf 100) (.leaf 109))) (.pivot 5 (.pivot 19 (.leaf 34) (.pivot 10 (.leaf 110) (.leaf 162))) (.leaf 157))) (.leaf 11))) (.leaf 81)))) (.pivot 13 (.pivot 7 (.pivot 0 (.pivot 5 (.pivot 6 (.leaf 10) (.pivot 12 (.leaf 141) (.pivot 8 (.leaf 100) (.leaf 174)))) (.pivot 10 (.pivot 6 (.leaf 103) (.pivot 12 (.leaf 70) (.pivot 8 (.leaf 114) (.leaf 174)))) (.pivot 12 (.pivot 8 (.leaf 111) (.leaf 69)) (.pivot 6 (.pivot 8 (.leaf 19) (.leaf 69)) (.leaf 48))))) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 109) (.pivot 8 (.leaf 19) (.leaf 118))) (.pivot 12 (.pivot 8 (.leaf 111) (.pivot 10 (.leaf 109) (.leaf 118))) (.pivot 10 (.leaf 109) (.leaf 171)))) (.leaf 157))) (.leaf 154)) (.pivot 8 (.pivot 7 (.pivot 5 (.pivot 6 (.leaf 19) (.pivot 12 (.pivot 0 (.leaf 100) (.pivot 10 (.leaf 110) (.leaf 65))) (.leaf 170))) (.pivot 10 (.pivot 0 (.pivot 6 (.leaf 19) (.pivot 12 (.leaf 70) (.leaf 170))) (.leaf 157)) (.leaf 164))) (.leaf 154)) (.leaf 130))))) (.pivot 3 (.pivot 0 (.pivot 12 (.pivot 13 (.leaf 2) (.pivot 7 (.pivot 10 (.leaf 70) (.pivot 5 (.leaf 27) (.pivot 11 (.pivot 16 (.pivot 8 (.leaf 52) (.leaf 138)) (.leaf 7)) (.leaf 176)))) (.pivot 11 (.pivot 8 (.pivot 16 (.pivot 6 (.leaf 174) (.pivot 18 (.leaf 145) (.leaf 16))) (.leaf 7)) (.leaf 138)) (.leaf 184)))) (.pivot 6 (.pivot 7 (.leaf 38) (.pivot 13 (.pivot 10 (.leaf 65) (.pivot 16 (.pivot 8 (.pivot 11 (.leaf 79) (.pivot 5 (.leaf 10) (.leaf 176))) (.leaf 138)) (.leaf 7))) (.pivot 11 (.pivot 20 (.pivot 16 (.leaf 144) (.leaf 7)) (.leaf 163)) (.leaf 178)))) (.pivot 8 (.pivot 11 (.pivot 13 (.pivot 10 (.leaf 65) (.pivot 5 (.leaf 68) (.leaf 48))) (.pivot 7 (.pivot 10 (.leaf 44) (.pivot 5 (.leaf 27) (.leaf 48))) (.leaf 11))) (.leaf 181)) (.leaf 138)))) (.pivot 5 (.pivot 13 (.pivot 12 (.leaf 2) (.pivot 6 (.pivot 8 (.pivot 11 (.leaf 79) (.pivot 18 (.leaf 28) (.pivot 10 (.leaf 96) (.leaf 87)))) (.leaf 138)) (.pivot 8 (.pivot 11 (.pivot 16 (.pivot 10 (.leaf 69) (.leaf 171)) (.leaf 7)) (.leaf 181)) (.leaf 138)))) (.pivot 7 (.pivot 12 (.pivot 10 (.leaf 94) (.pivot 11 (.pivot 16 (.pivot 8 (.leaf 52) (.leaf 138)) (.leaf 7)) (.leaf 87))) (.pivot 6 (.leaf 38) (.pivot 8 (.pivot 16 (.pivot 11 (.pivot 10 (.leaf 69) (.leaf 171)) (.leaf 181)) (.leaf 7)) (.leaf 138)))) (.pivot 8 (.pivot 11 (.pivot 16 (.pivot 12 (.pivot 6 (.leaf 174) (.pivot 18 (.leaf 145) (.leaf 16))) (.pivot 6 (.pivot 10 (.leaf 69) (.leaf 162)) (.leaf 11))) (.leaf 7)) (.leaf 184)) (.leaf 138)))) (.leaf 157))) (.pivot 13 (.pivot 7 (.pivot 0 (.pivot 6 (.pivot 5 (.leaf 10) (.pivot 10 (.leaf 103) (.pivot 11 (.pivot 16 (.pivot 8 (.leaf 81) (.leaf 138)) (.leaf 7)) (.leaf 176)))) (.pivot 12 (.pivot 5 (.leaf 141) (.pivot 16 (.pivot 11 (.pivot 8 (.leaf 81) (.leaf 138)) (.pivot 10 (.leaf 70) (.leaf 176))) (.leaf 7))) (.pivot 8 (.pivot 11 (.leaf 81) (.leaf 181)) (.leaf 138)))) (.pivot 5 (.pivot 8 (.pivot 11 (.leaf 81) (.pivot 6 (.pivot 10 (.leaf 109) (.leaf 87)) (.pivot 10 (.leaf 109) (.leaf 87)))) (.leaf 138)) (.leaf 157))) (.leaf 154)) (.pivot 7 (.pivot 11 (.pivot 8 (.pivot 16 (.pivot 12 (.pivot 0 (.pivot 5 (.leaf 92) (.pivot 10 (.leaf 70) (.leaf 164))) (.pivot 5 (.pivot 10 (.leaf 69) (.leaf 65)) (.leaf 157))) (.pivot 6 (.pivot 5 (.pivot 10 (.leaf 69) (.pivot 0 (.leaf 10) (.leaf 65))) (.pivot 20 (.leaf 144) (.leaf 5))) (.leaf 170))) (.leaf 7)) (.leaf 138)) (.leaf 108)) (.leaf 154))))) 16388 528 (by decide +kernel)
theorem forces_003475 : MaskForcesClause (m := 21) fixedMasks 16384 532 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 7 (.pivot 12 (.pivot 13 (.leaf 11) (.pivot 11 (.pivot 1 (.pivot 3 (.leaf 124) (.pivot 5 (.pivot 18 (.pivot 0 (.leaf 46) (.pivot 10 (.leaf 48) (.leaf 65))) (.leaf 28)) (.pivot 0 (.pivot 18 (.pivot 16 (.leaf 145) (.pivot 10 (.leaf 87) (.leaf 164))) (.leaf 28)) (.leaf 157)))) (.pivot 8 (.leaf 174) (.leaf 138))) (.pivot 3 (.pivot 1 (.pivot 5 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 48) (.pivot 8 (.leaf 23) (.leaf 118)))) (.pivot 8 (.leaf 23) (.pivot 0 (.pivot 10 (.leaf 132) (.leaf 69)) (.leaf 6)))) (.pivot 5 (.pivot 10 (.leaf 48) (.pivot 0 (.leaf 27) (.leaf 87))) (.pivot 0 (.pivot 10 (.leaf 132) (.leaf 176)) (.leaf 157)))) (.pivot 1 (.pivot 5 (.pivot 18 (.pivot 10 (.leaf 48) (.pivot 0 (.pivot 16 (.leaf 31) (.leaf 165)) (.leaf 65))) (.leaf 28)) (.pivot 0 (.pivot 16 (.pivot 18 (.pivot 8 (.leaf 29) (.leaf 130)) (.leaf 28)) (.leaf 165)) (.leaf 157))) (.leaf 108))))) (.pivot 5 (.pivot 1 (.pivot 3 (.pivot 11 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 127) (.leaf 70))) (.pivot 8 (.leaf 23) (.leaf 128))) (.pivot 13 (.pivot 18 (.leaf 16) (.pivot 11 (.pivot 0 (.leaf 173) (.pivot 10 (.leaf 109) (.leaf 70))) (.pivot 20 (.pivot 0 (.pivot 8 (.leaf 100) (.leaf 128)) (.pivot 10 (.leaf 109) (.leaf 70))) (.leaf 90)))) (.leaf 2))) (.pivot 11 (.pivot 16 (.pivot 8 (.pivot 13 (.leaf 81) (.pivot 3 (.pivot 10 (.leaf 69) (.pivot 20 (.leaf 144) (.leaf 90))) (.leaf 2))) (.leaf 138)) (.leaf 7)) (.leaf 61))) (.pivot 1 (.pivot 0 (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 87) (.pivot 8 (.leaf 114) (.leaf 128))) (.pivot 3 (.pivot 11 (.leaf 87) (.pivot 8 (.leaf 23) (.leaf 128))) (.leaf 2))) (.leaf 151)) (.leaf 157)) (.pivot 8 (.pivot 16 (.pivot 11 (.pivot 20 (.leaf 144) (.leaf 90)) (.leaf 61)) (.leaf 7)) (.leaf 138))))) (.pivot 13 (.pivot 3 (.pivot 1 (.pivot 11 (.leaf 108) (.pivot 5 (.pivot 12 (.pivot 10 (.leaf 48) (.pivot 0 (.leaf 133) (.pivot 8 (.leaf 73) (.leaf 118)))) (.pivot 8 (.pivot 10 (.leaf 102) (.pivot 0 (.leaf 100) (.leaf 70))) (.leaf 128))) (.pivot 0 (.pivot 10 (.leaf 65) (.pivot 12 (.pivot 8 (.leaf 73) (.leaf 69)) (.leaf 151))) (.leaf 157)))) (.pivot 12 (.pivot 8 (.pivot 11 (.leaf 174) (.pivot 5 (.pivot 10 (.leaf 48) (.pivot 0 (.leaf 133) (.leaf 87))) (.pivot 16 (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 176)) (.leaf 157)) (.leaf 7)))) (.leaf 138)) (.pivot 5 (.pivot 11 (.pivot 16 (.pivot 8 (.pivot 20 (.leaf 144) (.leaf 90)) (.leaf 138)) (.leaf 7)) (.leaf 61)) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 151)) (.leaf 157))))) (.leaf 154)) (.pivot 3 (.pivot 1 (.pivot 5 (.pivot 11 (.pivot 18 (.pivot 0 (.leaf 185) (.pivot 10 (.leaf 126) (.leaf 162))) (.leaf 152)) (.pivot 8 (.pivot 18 (.pivot 16 (.leaf 29) (.leaf 153)) (.leaf 152)) (.leaf 81))) (.pivot 0 (.pivot 11 (.pivot 20 (.pivot 10 (.leaf 87) (.leaf 109)) (.leaf 163)) (.pivot 8 (.pivot 16 (.pivot 20 (.pivot 18 (.leaf 29) (.leaf 152)) (.leaf 163)) (.leaf 153)) (.leaf 81))) (.leaf 157))) (.pivot 8 (.pivot 11 (.pivot 16 (.pivot 20 (.leaf 144) (.leaf 163)) (.leaf 7)) (.leaf 184)) (.leaf 138))) (.leaf 154)))) (.leaf 160)) 16384 532 (by decide +kernel)
theorem forces_003055 : MaskForcesClause (m := 21) fixedMasks 16384 528 := by
  exact mask_tree_join 2 forces_003056 forces_003475
theorem forces_002313 : MaskForcesClause (m := 21) fixedMasks 16384 512 := by
  exact mask_tree_join 4 forces_002314 forces_003055

#print axioms forces_002314
#print axioms forces_003056
#print axioms forces_003475
#print axioms forces_003055
#print axioms forces_002313

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003738 : MaskForcesClause (m := 21) fixedMasks 8208 16896 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 6 (.pivot 7 (.pivot 3 (.leaf 38) (.pivot 11 (.pivot 1 (.leaf 147) (.pivot 5 (.pivot 0 (.leaf 10) (.pivot 8 (.leaf 81) (.pivot 20 (.leaf 80) (.pivot 10 (.leaf 109) (.pivot 16 (.pivot 19 (.leaf 149) (.leaf 148)) (.leaf 72)))))) (.pivot 8 (.leaf 81) (.pivot 20 (.leaf 80) (.pivot 0 (.pivot 10 (.leaf 103) (.leaf 54)) (.leaf 100)))))) (.pivot 5 (.pivot 0 (.leaf 10) (.pivot 20 (.leaf 80) (.pivot 16 (.pivot 8 (.pivot 1 (.leaf 19) (.pivot 10 (.leaf 109) (.leaf 87))) (.leaf 45)) (.leaf 98)))) (.pivot 8 (.pivot 1 (.leaf 19) (.pivot 16 (.pivot 0 (.pivot 10 (.leaf 103) (.leaf 54)) (.leaf 112)) (.leaf 98))) (.leaf 45))))) (.pivot 3 (.pivot 11 (.pivot 12 (.leaf 2) (.pivot 8 (.leaf 79) (.pivot 1 (.leaf 108) (.pivot 5 (.pivot 19 (.pivot 18 (.leaf 28) (.pivot 10 (.leaf 96) (.pivot 0 (.leaf 10) (.pivot 16 (.leaf 149) (.leaf 72))))) (.leaf 43)) (.pivot 19 (.pivot 18 (.leaf 28) (.pivot 0 (.pivot 10 (.leaf 65) (.leaf 54)) (.leaf 100))) (.leaf 43)))))) (.pivot 8 (.pivot 12 (.leaf 2) (.pivot 16 (.pivot 1 (.leaf 19) (.pivot 5 (.pivot 18 (.leaf 28) (.pivot 0 (.leaf 10) (.pivot 10 (.leaf 96) (.leaf 87)))) (.pivot 0 (.pivot 18 (.leaf 28) (.pivot 10 (.leaf 65) (.leaf 54))) (.leaf 97)))) (.leaf 98))) (.leaf 45))) (.pivot 11 (.pivot 8 (.pivot 1 (.leaf 19) (.pivot 0 (.pivot 5 (.leaf 10) (.pivot 10 (.leaf 82) (.leaf 54))) (.pivot 16 (.pivot 5 (.pivot 10 (.leaf 69) (.leaf 75)) (.leaf 27)) (.leaf 86)))) (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 10) (.pivot 10 (.leaf 87) (.leaf 54))) (.pivot 10 (.pivot 5 (.leaf 143) (.leaf 27)) (.leaf 47))) (.leaf 23))) (.pivot 1 (.pivot 8 (.leaf 19) (.leaf 45)) (.leaf 106))))) (.pivot 12 (.pivot 3 (.leaf 2) (.pivot 11 (.pivot 1 (.leaf 61) (.pivot 8 (.pivot 5 (.pivot 0 (.leaf 92) (.pivot 7 (.leaf 81) (.pivot 10 (.leaf 69) (.leaf 75)))) (.pivot 10 (.pivot 0 (.leaf 70) (.pivot 16 (.pivot 18 (.leaf 145) (.leaf 105)) (.leaf 24))) (.leaf 54))) (.pivot 18 (.pivot 7 (.pivot 5 (.pivot 0 (.leaf 22) (.pivot 16 (.leaf 145) (.pivot 10 (.leaf 109) (.leaf 72)))) (.pivot 0 (.pivot 10 (.leaf 70) (.leaf 54)) (.leaf 100))) (.leaf 23)) (.leaf 14)))) (.pivot 8 (.pivot 1 (.pivot 7 (.leaf 111) (.pivot 16 (.pivot 20 (.leaf 90) (.pivot 5 (.pivot 0 (.leaf 100) (.pivot 10 (.leaf 110) (.leaf 75))) (.pivot 10 (.pivot 0 (.leaf 70) (.leaf 27)) (.leaf 54)))) (.leaf 98))) (.pivot 0 (.pivot 7 (.pivot 5 (.leaf 141) (.pivot 10 (.leaf 70) (.leaf 54))) (.leaf 106)) (.pivot 5 (.pivot 16 (.pivot 7 (.pivot 10 (.leaf 109) (.leaf 87)) (.leaf 106)) (.leaf 98)) (.leaf 112)))) (.leaf 45)))) (.leaf 83))) (.pivot 12 (.pivot 6 (.pivot 11 (.pivot 7 (.leaf 11) (.pivot 3 (.pivot 1 (.leaf 107) (.pivot 8 (.leaf 174) (.pivot 0 (.pivot 5 (.leaf 133) (.pivot 10 (.leaf 65) (.leaf 54))) (.pivot 5 (.pivot 10 (.leaf 48) (.pivot 16 (.pivot 19 (.leaf 149) (.leaf 43)) (.leaf 72))) (.leaf 100))))) (.pivot 8 (.leaf 174) (.pivot 18 (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 46) (.pivot 10 (.leaf 87) (.leaf 54))) (.pivot 10 (.pivot 5 (.leaf 48) (.leaf 27)) (.leaf 47))) (.leaf 23)) (.leaf 41))))) (.pivot 7 (.leaf 11) (.pivot 3 (.pivot 8 (.pivot 1 (.leaf 73) (.pivot 16 (.pivot 0 (.pivot 5 (.leaf 133) (.pivot 10 (.leaf 65) (.leaf 54))) (.pivot 18 (.leaf 29) (.leaf 99))) (.leaf 98))) (.leaf 45)) (.pivot 1 (.pivot 8 (.pivot 16 (.pivot 18 (.leaf 29) (.leaf 84)) (.leaf 98)) (.leaf 45)) (.leaf 106))))) (.pivot 1 (.pivot 8 (.pivot 3 (.pivot 11 (.leaf 107) (.pivot 5 (.pivot 0 (.leaf 100) (.pivot 10 (.leaf 102) (.leaf 74))) (.pivot 10 (.pivot 0 (.leaf 65) (.leaf 10)) (.leaf 54)))) (.pivot 7 (.pivot 0 (.pivot 5 (.leaf 100) (.pivot 10 (.leaf 114) (.leaf 54))) (.pivot 5 (.pivot 10 (.leaf 109) (.leaf 74)) (.leaf 10))) (.leaf 38))) (.pivot 11 (.pivot 3 (.leaf 107) (.pivot 18 (.pivot 7 (.pivot 0 (.pivot 5 (.leaf 173) (.pivot 10 (.leaf 87) (.leaf 54))) (.pivot 5 (.pivot 10 (.leaf 109) (.leaf 74)) (.leaf 10))) (.leaf 38)) (.leaf 14))) (.leaf 45))) (.pivot 11 (.pivot 8 (.pivot 0 (.pivot 3 (.pivot 5 (.leaf 68) (.pivot 10 (.leaf 65) (.leaf 54))) (.pivot 7 (.leaf 81) (.leaf 38))) (.pivot 18 (.pivot 16 (.leaf 145) (.leaf 25)) (.leaf 105))) (.leaf 19)) (.leaf 57)))) (.pivot 1 (.pivot 8 (.pivot 0 (.pivot 7 (.pivot 5 (.leaf 100) (.pivot 10 (.leaf 114) (.leaf 54))) (.pivot 3 (.pivot 11 (.leaf 108) (.pivot 16 (.pivot 20 (.leaf 5) (.pivot 5 (.leaf 100) (.pivot 6 (.pivot 10 (.leaf 65) (.leaf 54)) (.leaf 83)))) (.leaf 98))) (.leaf 89))) (.pivot 5 (.pivot 3 (.pivot 10 (.leaf 102) (.leaf 70)) (.pivot 7 (.pivot 10 (.leaf 109) (.leaf 70)) (.leaf 89))) (.leaf 76))) (.pivot 6 (.pivot 3 (.pivot 11 (.leaf 108) (.leaf 45)) (.pivot 7 (.pivot 11 (.pivot 0 (.pivot 5 (.leaf 173) (.pivot 10 (.leaf 87) (.leaf 54))) (.pivot 5 (.pivot 10 (.leaf 109) (.leaf 70)) (.leaf 76))) (.leaf 45)) (.leaf 42))) (.leaf 37))) (.pivot 11 (.pivot 6 (.pivot 7 (.pivot 5 (.pivot 8 (.leaf 81) (.leaf 0)) (.pivot 0 (.pivot 8 (.leaf 81) (.leaf 0)) (.leaf 76))) (.pivot 3 (.pivot 0 (.pivot 8 (.pivot 16 (.pivot 5 (.leaf 68) (.pivot 10 (.leaf 65) (.leaf 54))) (.leaf 1)) (.leaf 0)) (.pivot 5 (.pivot 16 (.pivot 8 (.pivot 10 (.leaf 69) (.leaf 70)) (.leaf 0)) (.leaf 1)) (.leaf 76))) (.leaf 89))) (.leaf 83)) (.leaf 61))))) 8208 16896 (by decide +kernel)
theorem forces_004187 : MaskForcesClause (m := 21) fixedMasks 16 25088 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 11 (.pivot 6 (.pivot 2 (.pivot 3 (.leaf 38) (.pivot 5 (.pivot 8 (.pivot 0 (.leaf 10) (.pivot 1 (.leaf 19) (.pivot 10 (.leaf 69) (.leaf 65)))) (.pivot 1 (.pivot 0 (.leaf 10) (.pivot 10 (.leaf 143) (.leaf 65))) (.pivot 20 (.pivot 0 (.leaf 10) (.pivot 10 (.pivot 12 (.leaf 48) (.pivot 16 (.leaf 146) (.leaf 18))) (.leaf 65))) (.leaf 4)))) (.pivot 10 (.pivot 0 (.pivot 8 (.leaf 82) (.pivot 1 (.leaf 87) (.pivot 20 (.pivot 12 (.leaf 70) (.pivot 19 (.leaf 150) (.leaf 148))) (.leaf 4)))) (.leaf 77)) (.leaf 53)))) (.pivot 3 (.pivot 5 (.pivot 1 (.pivot 8 (.leaf 23) (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 127) (.pivot 12 (.leaf 124) (.leaf 70))))) (.pivot 12 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 48) (.pivot 16 (.pivot 18 (.leaf 145) (.leaf 71)) (.leaf 72)))) (.pivot 8 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 69) (.leaf 70))) (.leaf 0)))) (.pivot 10 (.pivot 0 (.pivot 8 (.leaf 44) (.pivot 1 (.leaf 87) (.pivot 12 (.leaf 132) (.leaf 0)))) (.pivot 1 (.pivot 12 (.leaf 124) (.leaf 76)) (.pivot 12 (.pivot 8 (.leaf 174) (.leaf 100)) (.leaf 76)))) (.leaf 53))) (.pivot 12 (.pivot 5 (.pivot 8 (.leaf 174) (.pivot 1 (.pivot 0 (.leaf 46) (.pivot 10 (.leaf 48) (.leaf 65))) (.pivot 18 (.pivot 16 (.leaf 145) (.leaf 18)) (.leaf 28)))) (.pivot 0 (.pivot 10 (.pivot 1 (.leaf 87) (.pivot 8 (.leaf 174) (.pivot 18 (.pivot 16 (.leaf 145) (.leaf 18)) (.leaf 28)))) (.leaf 53)) (.leaf 77))) (.leaf 2)))) (.pivot 12 (.pivot 2 (.pivot 3 (.pivot 8 (.leaf 52) (.pivot 18 (.pivot 5 (.pivot 19 (.leaf 34) (.pivot 10 (.leaf 94) (.pivot 20 (.leaf 90) (.pivot 0 (.leaf 27) (.pivot 1 (.leaf 61) (.pivot 16 (.leaf 145) (.leaf 72))))))) (.pivot 10 (.pivot 1 (.leaf 61) (.pivot 0 (.leaf 70) (.leaf 100))) (.leaf 53))) (.leaf 14))) (.pivot 5 (.pivot 1 (.leaf 61) (.pivot 8 (.pivot 0 (.leaf 92) (.pivot 10 (.leaf 69) (.leaf 65))) (.pivot 18 (.pivot 20 (.leaf 90) (.leaf 4)) (.leaf 14)))) (.pivot 10 (.pivot 0 (.leaf 70) (.leaf 77)) (.leaf 53)))) (.pivot 3 (.pivot 5 (.pivot 8 (.pivot 0 (.leaf 27) (.pivot 1 (.leaf 23) (.pivot 10 (.leaf 69) (.leaf 74)))) (.pivot 18 (.pivot 1 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 127) (.leaf 74))) (.leaf 19)) (.leaf 14))) (.pivot 10 (.pivot 8 (.pivot 0 (.leaf 44) (.leaf 10)) (.pivot 18 (.pivot 1 (.pivot 0 (.leaf 87) (.leaf 10)) (.leaf 19)) (.leaf 14))) (.leaf 53))) (.leaf 88))) (.leaf 83))) (.pivot 16 (.pivot 6 (.pivot 1 (.pivot 8 (.pivot 2 (.leaf 19) (.pivot 3 (.leaf 23) (.pivot 5 (.pivot 0 (.leaf 100) (.pivot 12 (.pivot 18 (.leaf 29) (.leaf 28)) (.leaf 2))) (.pivot 0 (.pivot 18 (.leaf 29) (.leaf 28)) (.leaf 77))))) (.leaf 45)) (.pivot 5 (.pivot 2 (.pivot 3 (.leaf 38) (.leaf 108)) (.pivot 3 (.pivot 0 (.leaf 27) (.pivot 18 (.pivot 8 (.leaf 29) (.leaf 45)) (.leaf 59))) (.leaf 108))) (.pivot 0 (.pivot 2 (.pivot 3 (.leaf 38) (.leaf 108)) (.pivot 3 (.pivot 10 (.pivot 8 (.pivot 18 (.leaf 29) (.leaf 59)) (.leaf 45)) (.leaf 53)) (.leaf 108))) (.leaf 95)))) (.pivot 8 (.pivot 1 (.pivot 3 (.leaf 23) (.pivot 2 (.pivot 5 (.pivot 12 (.pivot 0 (.leaf 100) (.pivot 20 (.leaf 90) (.pivot 10 (.leaf 110) (.leaf 65)))) (.leaf 83)) (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 90) (.pivot 0 (.leaf 70) (.leaf 77))) (.leaf 83)) (.leaf 53))) (.leaf 88))) (.pivot 2 (.pivot 5 (.pivot 3 (.pivot 12 (.pivot 0 (.leaf 27) (.pivot 10 (.leaf 94) (.leaf 87))) (.leaf 83)) (.leaf 108)) (.pivot 0 (.pivot 12 (.pivot 10 (.leaf 70) (.leaf 53)) (.leaf 83)) (.leaf 95))) (.leaf 57))) (.leaf 45))) (.leaf 60))) (.leaf 66)) 16 25088 (by decide +kernel)
theorem forces_003737 : MaskForcesClause (m := 21) fixedMasks 16 16896 := by
  exact mask_tree_join 13 forces_003738 forces_004187
theorem forces_004490 : MaskForcesClause (m := 21) fixedMasks 0 16912 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 2 (.pivot 11 (.pivot 3 (.pivot 12 (.leaf 2) (.pivot 6 (.pivot 1 (.leaf 108) (.pivot 8 (.leaf 79) (.leaf 138))) (.leaf 83))) (.pivot 7 (.pivot 6 (.pivot 1 (.leaf 147) (.pivot 8 (.leaf 81) (.leaf 138))) (.pivot 12 (.pivot 1 (.leaf 61) (.pivot 8 (.leaf 81) (.leaf 138))) (.leaf 83))) (.leaf 154))) (.pivot 1 (.pivot 8 (.pivot 6 (.leaf 19) (.pivot 12 (.pivot 3 (.leaf 2) (.pivot 7 (.leaf 111) (.leaf 154))) (.leaf 83))) (.leaf 45)) (.leaf 56))) (.pivot 12 (.pivot 6 (.pivot 11 (.pivot 7 (.leaf 11) (.pivot 3 (.pivot 1 (.leaf 107) (.pivot 8 (.leaf 174) (.leaf 138))) (.leaf 154))) (.pivot 1 (.pivot 7 (.leaf 11) (.pivot 3 (.pivot 8 (.leaf 73) (.leaf 45)) (.leaf 154))) (.leaf 56))) (.leaf 160)) (.leaf 15))) (.pivot 7 (.pivot 3 (.pivot 11 (.pivot 2 (.pivot 6 (.leaf 38) (.pivot 12 (.pivot 5 (.pivot 8 (.leaf 52) (.pivot 1 (.leaf 61) (.leaf 138))) (.pivot 0 (.pivot 10 (.leaf 70) (.leaf 53)) (.leaf 157))) (.leaf 83))) (.pivot 6 (.pivot 12 (.pivot 1 (.leaf 124) (.pivot 0 (.pivot 8 (.leaf 174) (.leaf 138)) (.pivot 5 (.pivot 10 (.leaf 48) (.leaf 116)) (.leaf 157)))) (.leaf 15)) (.leaf 160))) (.pivot 1 (.pivot 2 (.pivot 6 (.leaf 38) (.pivot 12 (.pivot 5 (.pivot 8 (.leaf 23) (.leaf 45)) (.pivot 10 (.pivot 16 (.pivot 0 (.leaf 70) (.leaf 157)) (.leaf 60)) (.leaf 53))) (.leaf 83))) (.pivot 6 (.pivot 5 (.pivot 16 (.pivot 8 (.leaf 23) (.leaf 45)) (.leaf 60)) (.pivot 10 (.pivot 16 (.pivot 8 (.leaf 23) (.leaf 45)) (.leaf 60)) (.leaf 53))) (.leaf 160))) (.leaf 49))) (.leaf 3)) (.leaf 66))) 0 16912 (by decide +kernel)
theorem forces_003736 : MaskForcesClause (m := 21) fixedMasks 0 16896 := by
  exact mask_tree_join 4 forces_003737 forces_004490

#print axioms forces_003738
#print axioms forces_004187
#print axioms forces_003737
#print axioms forces_004490
#print axioms forces_003736

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002312 : MaskForcesClause (m := 21) fixedMasks 0 512 := by
  exact mask_tree_join 14 forces_002313 forces_003736
theorem forces_000000 : MaskForcesClause (m := 21) fixedMasks 0 0 := by
  exact mask_tree_join 9 forces_000001 forces_002312

#print axioms forces_002312
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1952, 1984, 1984, 2016, 1280, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 257, 260, 264, 290, 304, 513, 514, 580, 584, 592, 1025, 1058, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[34, 272, 288, 1028, 1032, 1040, 1056, 1088], [68, 520, 528, 576, 1028], [72, 520, 1032], [129], [130], [257], [132], [258, 272, 288]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21254, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (2,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨86534, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (2,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12300, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨24600, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 520, 1032]⟩⟩,
  .edge ⟨1057546, ⟨[(1,5), (4,5), (3,6), (4,6), (1,7), (3,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1056792, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 520, 1032]⟩⟩,
  .edge ⟨817, ⟨[(1,5), (4,5), (0,7), (4,7), (0,8), (1,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨66066, ⟨[(1,5), (4,5), (1,7), (4,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052785, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨1118726, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (2,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨12480, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨278641, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨25385, ⟨[(1,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨279360, ⟨[(1,5), (4,5), (2,6), (4,6), (1,8), (2,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20500, ⟨[(2,6), (4,6), (2,7), (4,7)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨270528, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨25472, ⟨[(1,5), (4,5), (3,6), (4,6), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨90634, ⟨[(1,5), (4,5), (3,6), (4,6), (1,7), (3,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨326, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨344582, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (2,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨90787, ⟨[(1,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨270501, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨394, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66083, ⟨[(1,5), (4,5), (0,7), (1,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨66118, ⟨[(1,5), (4,5), (1,7), (2,7), (2,8), (4,8)], [130]⟩⟩,
  .edge ⟨69152, ⟨[(1,5), (4,5), (0,8), (4,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨169, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨270348, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨328000, ⟨[(1,8), (2,8), (1,10), (2,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨28425, ⟨[(1,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327779, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25420, ⟨[(1,5), (4,5), (3,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540696, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 520, 1032]⟩⟩,
  .edge ⟨528396, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨541516, ⟨[(1,5), (4,5), (3,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨852, ⟨[(1,5), (4,5), (2,7), (4,7), (1,8), (2,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21312, ⟨[(1,5), (4,5), (2,6), (4,6), (1,8), (2,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨204, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨786444, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨920, ⟨[(1,5), (4,5), (3,7), (4,7), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨279436, ⟨[(1,5), (4,5), (2,6), (4,6), (2,7), (3,7), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21388, ⟨[(1,5), (4,5), (2,6), (4,6), (2,7), (3,7), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541568, ⟨[(1,5), (4,5), (3,6), (4,6), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3465, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨19200, ⟨[(1,5), (4,5), (1,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6243, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨18313, ⟨[(1,5), (4,5), (0,7), (3,7), (1,8), (3,8), (0,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5216, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨26642, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨22546, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨1053580, ⟨[(1,5), (4,5), (2,6), (4,6), (2,7), (3,7), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6540, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨26144, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17952, ⟨[(0,8), (4,8), (0,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17524, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18450, ⟨[(1,7), (4,7), (1,9), (4,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨19014, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨279077, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨272390, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨92672, ⟨[(1,5), (4,5), (3,6), (4,6), (1,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6150, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨143704, ⟨[(1,5), (4,5), (2,6), (3,6), (3,7), (4,7), (1,8), (2,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨15689, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨134417, ⟨[(1,5), (4,5), (0,7), (4,7), (0,9), (1,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9225, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨25216, ⟨[(3,6), (4,6), (3,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨131377, ⟨[(1,5), (4,5), (0,7), (4,7), (0,8), (1,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10537, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨3360, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨5125, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨279557, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83459, ⟨[(1,5), (4,5), (0,7), (1,7), (0,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12618, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨17989, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18057, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21029, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25129, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨131412, ⟨[(1,5), (4,5), (2,7), (4,7), (1,8), (2,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10572, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1056980, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨10624, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨3397, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨21056, ⟨[(2,6), (4,6), (2,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨279180, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053010, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨66186, ⟨[(1,5), (4,5), (1,7), (3,7), (3,8), (4,8)], [130]⟩⟩,
  .edge ⟨3075, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25164, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21132, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052692, ⟨[(2,6), (4,6), (2,7), (4,7)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨528549, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨6437, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨131480, ⟨[(1,5), (4,5), (3,7), (4,7), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5292, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨27171, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9324, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨23075, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨84480, ⟨[(1,5), (4,5), (1,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨280582, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨291, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨131346, ⟨[(1,5), (4,5), (1,7), (4,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9514, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨9413, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23178, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨279104, ⟨[(2,6), (4,6), (2,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨19082, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨14346, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨10250, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨9376, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨5414, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨12678, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18979, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1057170, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨9603, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨17592, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨17425, ⟨[(0,7), (4,7), (0,9), (4,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨1310740, ⟨[(2,6), (4,6), (2,7), (4,7)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨3857, ⟨[(1,5), (4,5), (0,7), (4,7), (0,9), (1,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20696, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219136, ⟨[(1,5), (4,5), (2,6), (4,6), (1,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨271252, ⟨[(1,5), (4,5), (2,6), (3,6), (2,7), (4,7), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1057664, ⟨[(1,5), (4,5), (3,6), (4,6), (1,8), (3,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10129, ⟨[(1,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6346, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨215040, ⟨[(1,5), (4,5), (1,9), (4,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨279648, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨3242, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6932, ⟨[(1,5), (4,5), (2,7), (4,7), (1,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24753, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨11032, ⟨[(1,5), (4,5), (3,7), (4,7), (1,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20593, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨5321, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨12393, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨278548, ⟨[(2,6), (4,6), (2,7), (4,7)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨1053504, ⟨[(1,5), (4,5), (2,6), (4,6), (1,8), (2,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114130, ⟨[(1,7), (4,7), (1,10), (4,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24788, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨786, ⟨[(1,5), (4,5), (1,7), (4,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1123331, ⟨[(3,6), (4,6), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1122467, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12453, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨14136, ⟨[(1,5), (4,5), (2,6), (3,6), (3,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3174, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1132544, ⟨[(1,9), (4,9), (1,10), (4,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨333824, ⟨[(1,9), (2,9), (1,10), (2,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1117300, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10438, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨541450, ⟨[(1,5), (4,5), (3,6), (4,6), (1,7), (3,7)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨600064, ⟨[(1,9), (3,9), (1,10), (3,10)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573076, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨5684, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨270996, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨76416, ⟨[(1,5), (4,5), (3,8), (4,8), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨664, ⟨[(3,7), (4,7), (3,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1054240, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1311372, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨69257, ⟨[(1,5), (4,5), (0,7), (3,7), (3,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1053221, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨596, ⟨[(2,7), (4,7), (2,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24978, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨9873, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1057408, ⟨[(3,6), (4,6), (3,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9784, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨76312, ⟨[(1,5), (4,5), (3,7), (4,7), (1,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1057321, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1057356, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨76364, ⟨[(1,5), (4,5), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨1053248, ⟨[(2,6), (4,6), (2,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12888, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5713, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1056945, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨10403, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨6464, ⟨[(1,8), (2,8), (1,9), (2,9)], [258, 272, 288]⟩⟩,
  .edge ⟨22936, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 576, 1028]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3634, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573504, ⟨[(3,6), (4,6), (3,8), (4,8)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨14994, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (1,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨79402, ⟨[(1,5), (4,5), (2,6), (3,6), (1,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨79491, ⟨[(1,5), (4,5), (2,6), (3,6), (0,7), (1,7), (3,8), (4,8), (0,9), (2,9)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨6738, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨78410, ⟨[(1,5), (4,5), (2,6), (3,6), (1,7), (3,7), (2,8), (4,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨71235, ⟨[(1,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10898, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [34, 272, 288, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨280675, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨78470, ⟨[(1,5), (4,5), (2,6), (3,6), (1,7), (2,7), (3,8), (4,8)], [68, 520, 528, 576, 1028]⟩⟩,
  .edge ⟨71206, ⟨[(1,5), (4,5), (1,7), (2,7), (0,8), (4,8), (0,9), (2,9)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AkITAN5dACIJABJbAAGPAACEAAIHAAAGAAqXAALDAABiAAbFAAONAAFAAAWLAARVAABqAAThAAB4AAVRAABaAAAuAAYhAAB4AAaRAABaAAAuAApNAAeZAACmAAmLAAhVAABqAAjhAAB4AAlBAAE6AACMAAoRAABaAAAuAABMAA6FAAtNAAFAAAvZAAAeAA5DAA2BAAzLAAE6AA1VAADoAABgAA4RAAEUAAFcAAD4ABINAA9ZAACmABDLABABAAE6ABCVAABqAACMABHRABGDAAEUAAB6AABoAABMABhFABMZAAAeABONAAFAABYXABRDAABwABXPABUHAAE0ABWRAABaAACSAAAWABgPABbHAAE0ABfDABeRAAEUAAFcAADWAAAWABvXABkDAABwABmRAABaABuNABpZAACmABtHABsPAAE0AADeAAAEAAAmAB_HAByPAAE0AB6NAB1ZAACmAB5DAB4RAAEUAACiAAB6AB-DAB9RAAEUAACiAAEmACHZACCNAACmACGDACFRAAEUAACeAADYAAAEAG4bACLPAACEADtXACOhAAB4AC8NACRRAABaAClDACUFAAByACcLACXBAAC-ACZZAACmACbVAABqAACMACeHAADYACgZAACmACkBACjVAACuAAC8AAA2AC7HACoFAACwACyLACrVAABqACtZAACmACxpACwBAACaAACMAAC0AC0ZAACmAC6BAC5pAC4VAACCAADcAAC0AADIAAAuADaDADNLADABAAC-ADKFADDHAADYADFVAABqADHRAABaADJlAAB2AAA6ADMHAADYAABMADXFADQHAADYADWBADTlAAB2ADVRAABaAAA6AAA2ADZHAADYAABMADcRAABaADsFADrHADkLADhBAACaADjlAAA4AAA6ADqBADnZAAAEADplAAA4AAA6AADIAAAuAAAmAE_NADwZAACmAESFADzHAACwAEBLAD2VAABqAD-RAD5lAAAcAD7DAAAmAD9BAAAUAACuAEABAAAUAABYAELRAEElAAAcAEGDAAAmAEKBAEJVAACUAAD-AAA2AERBAEQDAEPVAACUAACKAAAuAAA2AEmHAEZLAEWVAABqAEYBAACaAACMAElDAEgRAEdlAAAcAEfpAAAIAAC0AEkBAEjVAACCAACKAAC4AAB6AE-RAEplAAAcAExLAEsVAABqAEwDAEvBAADIAACMAAB6AE9nAE8VAE7pAE6BAE5DAE4hAACQAAEiAAB6AAA2AAC0AAC8AABEAABoAGNFAFeHAFDZAAAEAFRLAFGBAACaAFIVAABqAFQDAFPRAFMlAAA4AFOhAAAkAAEiAAFcAACuAFdRAFYDAFVlAAA4AFXhAAAkAAEiAFcBAFbVAACCAABgAABcAAFcAFyLAFhVAABqAFrBAFoDAFlZAACYAFnRAADIAAFcAFqZAACYAAD4AFxRAFwDAFvZAAAAAAEIAACuAABYAGEDAF7ZAF2RAAAAAF6BAF5VAACMAACKAAA2AGDBAGCVAF_hAACQAGBlAACOAAEiAABgAAA2AGMRAGLBAGKVAGJZAACMAAD4AAD-AAA2AAAuAG3HAGeLAGRVAABqAGTBAACaAGdRAGcDAGXpAAAIAGbZAGanAAEoAAEsAACMAACuAACkAGwRAGrDAGipAAAIAGqBAGlVAACCAGpZAGohAAAkAAEkAABgAAAUAGvBAGuVAACCAAEeAAAUAG2BAG1DAG0VAACCAACKAAAmAAAUAABMAKcFAIVZAHeDAG9XAAB6AG_NAACmAHVPAHCHAACyAHMBAHFLAACYAHHhAAACAHJRAAAAAHLVAACMAACKAHORAAAAAHQhAAACAHULAHTVAABsAACCAACIAHbLAHYBAACYAHaRAAAAAACiAHdRAAAAAACiAH0RAHhNAABKAHxHAHkPAABUAHmXAABaAHsBAHpLAACYAHrVAACMAADaAHwLAHvVAABsAACuAAFaAHzXAABaAADYAIABAH3LAACYAH9HAH6PAACyAH8VAACMAADaAH_VAACMAADMAIQPAIDHAACyAIPXAIGhAADEAIOpAINLAIKNAACmAIMVAABsAACCAADIAAAKAADYAIULAITVAABsAADkAADIAJZNAIqDAIZXAAByAIbRAAAmAIhBAIelAADSAIghAAAyAAEiAIlHAIkPAABMAACiAIpLAIoVAABsAACCAACIAI-RAItXAABaAI9HAIwlAAAcAIyPAABMAI4BAI1LAAAUAI3VAACUAADaAI8LAI7VAABsAACuAAFaAADWAJMHAJBPAABMAJHBAJELAAAUAJGVAACUAADaAJLLAJKVAABsAADkAADIAJYXAJTLAJQVAABsAJSBAAAUAACCAJXBAJWVAACUAADMAADIAADWAJ1XAJ0PAJlHAJeDAADUAJgRAABaAJihAADEAJklAACoAAA6AJnRAABaAJzDAJqhAADEAJuBAJtlAADGAAA6AJyLAJxVAABsAACCAAEKAACSAAAWAKbPAKIHAKHRAJ6lAABSAJ8DAAAuAKCBAJ_VAABeAKBLAAA2AABgAKGLAKFVAABsAACuAABcAAFcAKaDAKZRAKUBAKNLAADIAKTVAKQhAACQAKSnAABWAAEqAABgAKYLAKXVAABsAACCAAEKAAFcAADWAAAWALsNAKfZAACmALrHALGXAKjRAABaAK1DAKuBAKnLAADgAKphAADEAKrPAADUAKtVAACuAADaAKwPAADUAK0LAKzVAABsAACMAAEaALFPAK4hAADEALEpAK_LAK8VAABsAK-BAAA2AACMALDBALCVAACWAADcAADIAAC0AADeALqDALZRALKlAAAcALMPAAAuALSLALPBAADIALRVAABsAACMALYBALXhALWVAACQAADaAAEiAAAsALjLALcVAABsALiBALfhAAAwALhlAADSAAEiAACMALpBALoPALnVAACWAACKAACiAAC4AAB6AAAEANEPAMRHAL0XALxDAADUALzRAABaAAAmAMCRAL3DAAAuAL9BAL6VAABeAL8LAAA2AAEeAMBLAMAVAABsAACuAAAUAMQDAMLBAMGhAACsAMILAAA2AMKVAACWAACKAMPLAMOVAABsAACkAAAUAAAmAMpXAMURAABaAMoZAMXhAADEAMnDAMgLAMbBAADCAMflAMeVAABsAACCAAA4AMmlAMlBAMkVAACuAADAAAAUAAA4AAAmAAAEANDZANCRANBDAM2LAMvnAABWAM1lAMyBAADIAM0VAABsAACCAAA4AM4nAABWANAlAM_VAM-BAM9hAACQAAEqAAAUAADAAAA4AADYAACeAAAEAN4HANfXANSLANJRAABaANRDANMhAADEANOBAADgANQVAABsAADOAAAmANeBANdpANWhAADEANYRAABaANcDANbVAACuAADaAAAmAACgAAAUAN3DANqLANpRANopANlBAADIANnVAABsAADOAACgAACiAN2BAN1RAN0pANzVANwhAACQANynAAEoAAEqAADaAACgAACiAAAUAAEmAABMAYjJASAFAN9NAAFAAPrPAOsbAOBHAAE0AOLDAOERAAEUAOGXAAFwAOIhAAAOAOKpAAFGAAEgAOdLAOOBAAE6AOYXAORRAACiAOThAAEyAOVpAAFGAOXlAAEwAAA6AOapAAFGAOcVAADaAACuAOlXAOgRAACiAOilAAEwAOkhAAEyAAA6AOnlAAEwAOrBAOqVAAFEAAD8AAFyAOuHAAE0APQDAO_ZAO2LAOzBAAE6AO1VAAEuAACCAO4XAAB6AO6hAAAOAO8RAAEUAO-pAAC0AAEgAPBRAAEUAPPXAPKLAPFhAAAOAPHBAAE6APJVAAFgAACCAPOVAPNBAACuAAEKAABgAAFcAPqXAPbLAPUBAAE6APaVAPXZAAEuAPZRAACKAACSAACCAPjZAPeRAAEAAPiVAPhBAACMAADIAADMAPpVAPoBAPnRAADsAACSAAEKAABgAADYAQ1ZAQILAP3DAPwRAAEUAPyhAAAOAP0XAAB6AP2pAAC0AAEgAP5BAAE6AP7VAAEuAQDbAP-HAAAEAQCXAQBRAAEAAAAuAACuAQHXAQGRAAEAAADkAACuAQYDAQLXAAB6AQNhAAAOAQPRAAEUAQXbAQSHAAAEAQWVAQVpAAC0AAEgAACKAACiAQsHAQbbAAAEAQrlAQmXAQfpAAC0AQjBAQiVAACMAADaAQlRAAEAAADIAQqBAQpVAACMAADaAAFaAAAgAQwXAQvRAAEAAAAuAQ0BAQzVAACMAAD-AAA2AR_bARoXARNHAQ6DAADYARELAQ9BAAE6AQ_hAAFKARBlAAA4ARDRAAEEAAA6ARGlAAA4ARMVARJBAACCARLhAAFKAAA-AABgARZDARULARRBAAE6ARTVAAFgAAEIARYVARXBAACuAAA2AABgARhLARgRARdBAAAMARfVAACKAAEIAAAuARnBARmVARlRAADsAAAuAABgAAA2ARsDARrRAAEUAAFcAR-HAR3LARwBAAE6ARylAAA4AR2hAR1VAAFIAACuAAEiAR5lAAA4AR9BAR8VAACCAABgAABcAAD4AAAWAVQDATPHASibASFPAAE0ASHXAADYASJRAAEUASLhAAAOASXZASONAAFUASSLASRpAAAKAAEgASWVASVBAACCAAAUAACKASdBASaLAAE6AScVAACCAACKAShLASgVAAFIAACMAAC4ASkPAAE0ASyBASnLAAE6ASpRAAEUASxXASuNAStVAACuAADaASwVAACuAADaAACiATENAS5ZAS2RAAEUAS4XAAFqAACiATDLAS8hAAAOATAXAS_VAAFgAACMATCRAAEUAACiAAEaATOLATNVATIXAAFgATKhAAAOATMRAAEUAACiAADOAAAUAUPBATSLAAE6AT6bATlPATWRAAEUATYXAAFwATahAAAOATgZATdNAAAWATfVAAFEAACKATkNATjlAAAgAAEiAAFcATxZATwNATpRAAEUATrhAAAOATtXAAFqATvVAAFWAACKAABMAT5VAT0XAACuAT2hAAAOAT4RAAEUAABoAAC8AUOZAUFNAT-RAAEUAUAXAAFqAUChAAAOAUEVAAFWAACKAUHRAAEUAUNXAUMlAULVAACuAADAAAA4AACeAAAEAU3ZAUiNAUTRAAEUAUVXAAFqAUdbAUYPAAAWAUcVAUbLAABgAAA2AABYAUhVAUgLAABgAACIAACCAU2PAUrbAUmXAAFkAUopAAFGAUqhAAAOAAEgAU1VAUuhAAAOAUwRAAEUAU0XAUzLAAFgAAAUAACeAACCAABMAVPbAVEPAU7XAAFwAU9RAAEUAU_hAAAOAVDNAVClAAAgAAEiAAFcAVOVAVNLAVIXAAFgAVKhAAAOAVMRAAEUAABoAAA2AACMAAAEAXkXAWXHAVqbAVVRAAEEAVXPAAE0AVhLAVaVAAFIAVcBAAE6AVgNAVfZAAFUAACMAAAmAVpNAVkZAAFUAVoBAVnVAACCAADcAADIAAAmAVsPAAE0AV-BAVvLAAE6AV5NAV0ZAVzVAAFWAADaAV4RAV3VAADsAADaAADeAV9VAV8RAADsAAAmAADaAWQLAWJVAWGZAWDNAABgAWFRAACKAAAmAWIRAACKAADeAWPNAWOZAWNRAAFcAADkAACMAADOAWWNAWVZAWURAAFcAADIAAEaAAAUAXFbAWsPAWbRAACiAWrNAWeZAAAWAWmBAWhLAAE6AWlnAWkVAAFEAADcAABEAWqVAWpLAADaAADIAACMAAAmAW4LAW3RAWwBAAAMAWyVAACKAW2ZAW1NAAFcAABMAACMAAAuAXENAW9ZAW8RAAFcAAAuAXDBAXCRAXBVAADsAAC8AAAuAAA2AABMAXjZAXUNAXJRAAFcAXPLAXMVAABgAXOBAAE6AACCAXTBAXSVAAFWAADMAADIAXcLAXbRAXYBAAAMAXaVAACKAACCAAAmAXiBAXhVAXgRAADsAAAmAADAAAAUAAAEAYMbAYLZAX2NAXpPAAAWAXrHAAFUAXxBAXuLAAE6AXwVAAFWAAD-AX1VAX0LAABgAAA2AACuAYALAX5BAAE6AX_VAX8HAAFIAX-PAADaAABMAACuAYKBAYFPAYEVAAFEAAEeAYJHAYIVAACCAAEeAABMAAAUAAB6AYiHAYPPAAE0AYZBAYYNAYXZAYULAAE6AYWVAAFWAADaAAB6AAEmAYhLAYgNAYfZAYeVAABgAACuAAB6AAEmAAFaAADYAf5FAdGHAaJbAYoZAAAEAZqXAY9PAYsNAABMAY2LAYvDAADYAYxBAAA2AYzpAAFGAY1RAACiAACqAY8BAY5DAADYAY7VAACCAABgAAEGAZPNAZADAADYAZCRAACeAZKBAZFLAAAUAZHhAAFQAZJpAAFOAAEQAZOLAZNVAADAAADoAADIAZjLAZSDAADYAZYRAZVBAACIAZXVAACKAADoAZghAZbVAAA0AZfBAZepAAFMAACqAADoAZilAAA4AAA6AZpBAZmDAADYAZoVAACCAABgAAEGAaIDAZzNAZuPAABMAZwhAAAyAZypAAFOAAEgAaDLAZ8BAZ3PAAA2AZ5hAAAwAZ7RAADIAAFcAaCRAZ_PAAAuAaBVAADMAADoAAFcAaHBAaGVAACCAABgAAEGAABkAbrDAa0PAabZAaONAABMAaULAaRVAAC8AaTBAAA2AADoAaWXAAB6AaYhAACsAaanAABEAAEqAadNAABMAapLAaghAACsAamXAajBAAA2AalVAAD-AADoAaoRAAAuAAFcAazBAauXAatVAACuAABgAawhAACsAayRAAAuAAFcAAEGAbUNAbHLAa8ZAa5BAAAUAa7VAABgAADoAa-hAAAyAbEXAbBBAAAUAbDVAAEeAADoAbGRAAAmAACiAbTBAbOXAbLZAAB6AbNVAACuAADaAbQhAAAyAbSRAAAmAACiAAECAbqZAblLAbYXAAB6AbehAbbBAAAwAbdVAAF2AADoAbkRAbhBAADIAbjVAADcAADoAACiAbpBAboVAACMAADaAAECAAAWAdFXAckPAcFZAbwRAABoAcABAbzLAAA2Ab1NAABMAb9lAb4nAABEAb6hAAEiAb8pAAE4AAEQAb_VAACMAAD8AcELAcDVAAC8AADoAADIAcVBAcINAABMAcKLAAA2AcUVAcNRAABYAcTpAcQlAAE4AcShAAE8AAA6AACqAABgAcXNAABMAcjLAciVAcbRAACKAchpAcelAAE4AcghAAA0AAA6AACqAADoAAEGAdERAc1LAcuZAcpNAAFcAcrVAACKActBAAC4AADoAc0NAcxVAACKAczBAAAUAADoAAAWAc9NAc8BAc5ZAAFcAc7VAACkAADaAAECAdDBAdCZAdBVAACMAADaAAAWAAECAAFCAABiAf4bAelPAd2XAdZDAdMZAAB6AdONAAEmAdULAdRBAAFaAdTVAADaAADoAdYBAdXVAACuAABgAAEGAdbRAACiAdpLAdmBAdfZAAEaAdhNAAAUAdjhAAEyAdlpAAFGAACqAdoVAADaAADoAd1BAdwNAdtpAAFGAdvhAAEyAAEQAdyhAAEyAd0pAAFGAAEQAADIAekDAeLZAeEBAd7LAAEaAd9NAAAWAd_hAAF0AeBRAADeAeDVAACMAACKAeGNAAAWAeIpAAFGAeKhAAF0AAEgAeRNAeOhAAAyAeQpAAFGAAEgAebLAeYhAeVBAAAwAeXVAADaAADoAeapAAFGAAEgAejBAeiRAefpAAD0AehVAADkAABgAAFcAAEGAABwAfXDAfGZAe_LAewVAerXAAB6AethAAF2AevpAAE2AAEgAe-BAezNAAAUAe1XAAB6Ae3hAAAwAe5RAADIAe9jAe8pAAE-AAEgAAC6AADoAfBXAAB6AfFVAfEBAACMAAA2AADmAfWNAfTXAfOLAfLBAAAUAfNVAAEeAADoAfSBAfRVAACuAADmAAA2AfVRAAAmAAFeAADuAf3XAf2RAfnLAfgZAfdVAACKAffBAAC4AADoAfiVAACKAfmNAflBAAAUAADoAADuAfvNAfqZAAFcAfuBAftVAACkAADmAAA2Af1BAf0VAfzZAACMAADuAADmAAA2AAAuAABwAAAGAkHZAiANAg_bAf-PAAAWAgYHAgHDAgCXAADWAgEpAAFSAgGhAAFsAAEgAgXXAgKRAAFcAgSBAgNpAAFSAgRlAgQhAAEiAAEQAADqAgWLAgVVAABgAADoAADIAABwAgiRAgbXAAFcAgdpAAEOAghlAgghAAA6AAEgAADqAg-DAgvVAgmLAABgAguBAgphAAFuAgrXAACuAgtpAAFSAAEgAAA2Ag9BAg8LAg7lAg0hAAAwAg2XAABcAg6jAg5pAAFSAAEgAAC6AAEMAADmAADoAAAuAhnXAhmHAhTVAhELAABgAhMPAhHDAAD4AhJRAAFcAhLBAAEIAADIAhSBAhPDAACuAhRRAAFcAAFCAAECAhlBAhaDAhXLAABcAhZPAAD4AADaAhcRAAFcAhkPAhfpAAFSAhjlAhihAAEiAAEQAADqAAFCAADoAAAGAh_DAh-HAhrpAAFSAh9hAh0BAhvLAAAwAhxPAACsAhzVAAFuAADaAh2PAACsAh8LAh7lAh6RAAA6AACiAADqAAECAAEgAAAGAABiAjSbAitXAiYPAiFRAACiAiXDAiIHAADWAiWlAiLhAAEiAiRLAiOVAADaAiQBAAFaAADoAiVBAiUVAACuAABuAAAUAAEMAAAmAisHAibDAADWAijLAiiRAifVAACKAihBAACIAADoAAAmAirBAiqlAipRAioVAACCAABuAAAmAAEMAAAUAABMAjRDAjEVAi5PAiypAAFGAi4hAi1BAAFoAi3LAADaAAAUAAEgAjDHAjALAi9pAAE2Ai_hAAFmAAEgAjCBAACCAAAUAABMAjQLAjPBAjMpAjJPAAFGAjLHAAFMAABMAjOhAAAwAAEgAADoAABuAABwAkGPAkFHAj0DAjhLAjYBAAA2AjgVAjbXAAD-AjdhAACsAjfpAAE2AAEgAADoAjzVAjyBAjlXAACuAjnhAACsAjpRAAAuAjxlAjwjAjvnAjupAAFiAAEgAAEqAACcAAA6AAAUAABuAkEXAj9LAj8RAj5VAACKAj7BAAA2AADoAAAmAkDBAkCRAkBVAABYAABuAAAmAAAUAABiAAAGAAESAAAeA6YdAvvJAoaFAkNZAAAeAmVNAlEbAkRPAAESAkTHAAAGAklDAkWXAABiAkeLAkZBAAAUAkbRAAAmAkdVAABuAABYAkgRAAAmAkkVAkjBAADoAAA2AACKAk5LAkoVAABuAkqBAAAUAk4XAk3hAk2RAkvlAAA6AkxjAACcAkznAAEqAk1pAAEgAAFiAAAuAACsAACuAlDBAk8VAADoAlCXAlBhAlApAAEgAAE2AACsAAD-AAA2AlqXAlHDAABwAlVVAlKLAABuAlMBAADoAlQpAlPhAAEgAAAwAlUPAlTHAABMAAFMAAFGAlhPAlYHAABMAlcLAlbBAAAUAACCAlgpAlfhAAEgAAFmAAE2AlppAlkhAAEgAloBAlnLAAAUAADaAAFoAAFGAmAPAltHAABMAl_DAl4LAlxBAAAUAlzlAAEMAl1RAAAmAl3VAABuAACCAl6RAAAmAl-VAl9BAADoAACIAACKAADWAmURAmDDAAAmAmTHAmGlAAEMAmShAmNLAmKBAAAUAmMVAABuAACuAmRVAmQBAADoAAFaAADaAAEiAADWAACiAnXbAmwXAmZDAABiAmbHAAAGAmvpAmehAAEgAmoBAmnPAmiLAAECAmklAADqAmmRAACiAAA6AACsAmuLAmtPAmsVAADaAAFuAACsAAAwAAFSAmyHAAAGAnGVAm1BAADoAnBDAnARAm5PAAFCAm_pAm8lAADqAm-hAAEQAAEiAAFSAAFcAnFLAnEPAADaAAD4AABcAnWLAnPPAnKBAAECAnODAnNRAAFCAAFcAACuAnVDAnURAnTBAADIAAEIAAFcAAD4AABgAoZPAoAHAn3RAncDAAAuAnsVAnfBAADoAnhLAADmAnjlAAEMAnrhAnqXAnnjAAC6AnppAAEgAAFSAABcAAAwAn2LAnvBAAA2An1hAn0XAnzpAAEgAAFSAACuAAFuAABgAn_XAn-pAn7lAADqAn9hAAEgAAA6AAEOAAFcAoSDAoDXAABwAoRRAoKBAoHLAADIAoJVAADoAABgAoQpAoNlAADqAoPhAAEQAAEiAAFSAAFcAoYXAoXpAoWhAAEgAAFsAAFSAADWAAAWArOHAodbAAAGApxPApADAohXAABwAojRAAAuAozLAosNAonBAAA2AopVAADmAorZAADuAACMAoyZAovBAAA2AoxVAADmAACkAAFcAo7ZAo6VAo3NAADuAo5BAADoAAAUAACKAo_VAo-BAADoAAC4AACKApSZApDNAADuApHXApGRAAFeAAAmApNLApKBAAA2ApMVAADmAACuApRBApQVAADoAAEeAAAUApaLApZXApWVAADmApYBAAA2AACMAAB6ApqVApdBAADoAppNApoXApnhApmRApjjAAC6AplpAAEgAAE-AADIAAAwAAB6AAAUApwXApvhApupAAEgAAE2AAF2AAB6AqhXAp0DAABwAqOZAqJNAqALAp5BAAEGAp7RAAFcAp_pAp-VAABgAADkAAD0AqEhAqDpAAEgAAFGAqIBAqHVAADoAADaAAAwAqNhAqMpAAEgAAFGAAAyAqWBAqVNAqUpAqThAAEgAAF0AAFGAAAWAqgLAqfNAqehAqdRAqcVAACKAACMAADeAAF0AAAWAAEaAq_DAq-RAqxLAqmBAADIAqsNAqrhAqqpAAEQAAFGAAEyAqwpAqvhAAEQAAEyAAFGAq1BAq0VAADoAADaAq9ZAq8NAq7hAq6pAACqAAFGAAEyAAAUAAEaAACiArNZArMNArHLArEBAAEGArGVAABgAACuArLBArKVAADoAADaAAFaAAEmAAB6AuMbAsrDArSXAABiAr0PArVRAAFCArlLAreNArZBAAECArbZAAAWArdVAADaAACMArgBAAECArkZArjVAADaAACkAAFcArtZAroNAAAWArsVArrBAADoAAAUAACKArzNAryVArxBAADoAAC4AACKAAFcAsUZAsFBAsENAr5LAAEGAr7VAADoAsDRAr-pAACqAsClAsBhAAA6AAA0AAE4AACKAABMAsTNAsSLAsJVAABgAsRRAsMpAACqAsQlAsPhAAA6AAE8AAE4AABYAAA2AABMAsqRAsbBAsYLAADIAsaVAADoAAC8AspLAsoNAshlAsgVAAD8AACMAsnnAsmhAslpAAEQAAE4AAEiAABEAABMAAA2AABoAtjPAtENAsvZAAAWAs1LAsyBAAECAs0VAADaAACMAtDXAs-hAs5RAACiAs9BAs8VAADoAADcAADIAtCBAtBVAADoAAF2AAAwAAB6AtSLAtHBAAECAtNXAtMhAtLRAACiAAAmAAAyAtRZAtQVAADaAACuAAB6AteZAtdhAtYXAtXRAACiAAAmAtcBAtbVAADoAAEeAAAUAAAyAtiBAthVAADoAABgAAAUAt9ZAt8NAtxLAtoBAAEGAtuXAtthAtsRAAFcAAAuAACsAtwVAABgAACuAt7hAt2XAt1RAAFcAAAuAt6BAt5VAADoAAD-AAA2AACsAABMAuLNAuGLAuFXAuEhAuDnAAEqAABEAACsAAB6AuKVAuJBAADoAAA2AAC8AABMAvuZAutXAuQDAABkAumNAuXLAuUBAAEGAuWVAABgAACCAufBAuaRAAFcAuePAudVAADoAADMAAAuAulPAukhAujRAAFcAADIAAAwAAA2AusPAurhAuqpAAEgAAFOAAAyAABMAvbPAvKNAu3LAuyBAAEGAu2DAu1VAABgAACCAADYAvJDAvERAu9hAu8lAAA6AAA4AvDVAvABAADoAvCpAACqAAFMAAA0AvIBAvHVAADoAACKAACIAADYAvaDAvZRAvSBAvPLAADIAvRVAADoAADAAvYLAvXhAvWpAAEQAAFOAAFQAAAUAACeAADYAvtNAvkLAvfBAAEGAvjDAviVAABgAACCAADYAvsDAvrBAvqpAvpRAACqAACiAAFGAAA2AADYAABMAAAEA2TFAzEDAwxXAwKbAv1HAADYAwJPAwABAv5LAAFaAv7NAAEmAv9ZAAB6Av_VAACuAABgAwCNAAEmAwEZAAB6AwILAwHVAADaAAFWAAE6AAE0AwMZAAB6AwiNAwZLAwQBAAAUAwWPAwTHAABMAwVVAAEeAACCAwYVAAEeAAFEAwhBAwcVAACuAwgHAwfPAABMAADaAAFIAAE6AwwPAwvHAwqBAwnVAACuAwpLAAA2AABgAwuLAwtVAAD-AAFWAAE6AAFUAAAWAx_HAxSbAw1ZAAAEAxFNAw-LAw5BAAAUAw7VAADAAw9RAAAmAADsAxARAAAmAxEBAxDVAACCAACKAAAMAxRRAxMLAxJBAADIAxLVAADMAAFWAxQVAxPBAACCAAE6AABgAAFcAxsPAxhLAxWNAABMAxeZAxZBAAA2AxbRAAAuAxdVAAC8AADsAxgRAAAuAAFcAxjRAAAuAxrBAxqVAxnZAACMAxpNAABMAAFcAACKAAAMAx-RAxvNAAAmAx9ZAx2BAxzVAACMAx1LAADIAADaAx8LAx5nAABEAx7VAADcAAFEAAE6AAAWAACiAytbAysPAybBAyKLAyFNAAAUAyHZAAEaAyJRAADIAAFcAySVAyNNAADOAyPZAACMAyRRAADkAAFcAyWZAyVRAADeAACKAyaNAyZRAAAmAACKAABgAyrLAyiNAyfVAADaAyhRAAAmAADsAyoZAylRAADeAynVAADaAADsAyqVAADaAAFWAAE6AAE0AzDRAzCPAy5LAyyNAAAmAy4ZAy1BAADIAy3VAADcAACCAAFUAzBVAzABAy9NAAAmAy_ZAACMAAFUAAE6AAFIAAE0AAEEA1GHA0HBAzgZAzJbAAAEAzVPAzMVAACMAzOLAAA2AzUXAzThAzSRAABoAAEUAAAOAAFgAzfXAzeRAzdhAzaNAAFcAzclAAEiAAAgAAAOAAEUAAFwAz2NAzjPAABMAzvbAzmVAACCAzuhAztRAzqXAACeAzsLAAAUAAFgAAEUAAAOAz1XAz0pAzzhAAEgAAAOAAFGAAFkA0GRA0FXAz-bAz7VAACCAz9LAACIAABgA0EPA0BVAABYA0DLAAA2AABgAAAWAAFqAAEUA1FLA0ebA0LZAAAEA0VNA0URA0PXAACeA0RlAAA4A0TVAADAAACuAAEUA0dRA0cXA0bhA0aVAACKAAFWAAAOAAFqAAEUA00PA0pZA0iVAAC8A0oXA0nhA0mRAABoAAEUAAAOAACuA0rNAABMA0zRA0yhA0xXA0wVAACKAAFWAAFqAAAOAAEUA1ERA1DXA1ChA09ZA06NAAFcA08lAAEiAAAgA1BNA1AVAACKAAFEAAAWAAAOAAFwAAEUAAE6A10bA1zPA1mBA1VNA1MLAAAUA1OVAADOA1UXA1ThA1SRAACiAAEUAAAOAAFgA1hZA1YLAAEaA1ghA1dXA1cRAACiAAEUA1fVAACMAAFgAAAOA1lRA1kXAACiAAFqAAEUA1yLA1xRA1qXAACiA1uNA1tVAADaAACuA1wVAADaAACuAAEUAAE6AAE0A2SPA2RXA2QRA2PhA2EZA1_BA18LAAC4A1-VAACMAAFIA2DLA2CVAACKAACCAAE6A2ONA2LLA2IVAACKA2KBAAAUAACCA2NpAAEgAAAKAAFUAAAOAAEUAADYAAE0A6XNA4qPA3hZA2YbAAAWA2wXA2tDA2cHAAD4A2kLA2jlA2gBAABcA2iVAABgAACCAAA4A2sBA2rlA2ohAAEiA2qVAACuAAFIAAA4AAE6A2vRAAFcAAEUA3MHA3BDA26LA21BAAA2A23VAABgA25RAAAuAADsA28RAAAuA3ABA2_VAAEIAACKAAAMA3HLA3EVAABgA3GBAAA2AACuA3LBA3KVAAEIAAFgAAE6A3gDA3XLA3WlA3RVAABgA3VBA3UhAAA-AAFKAACCAAA4A3fBA3ehA3dlA3cRAAA6AAEEAAA4AAFKAAE6AADYA4PLA4ADA3tHA3qXA3nBAAA2A3pVAAD-AACMA3sRAAAuAAEAA3_bA3wlAAAgA32XA3zBAAFaA31VAADaAACMA3-pA37BA36RAADIAAEAA39VAADaAACMAAC0AAAEA4OXA4NhA4MRA4FbAACiA4LHA4IVAACKA4KpAAEgAAC0AAAEAAEUAAAOAAB6A4hDA4gBA4fVA4YbA4VXAACuA4XRAADkAAEAA4eHA4bXAACuA4dRAAAuAAEAAAAEAAEuAAE6A4pRA4ohA4nXA4mpAAEgAAC0AAB6AAAOAAEUA5qbA5pHA5IDA4vXAADYA4_LA44ZA4zVAABgA41BAAEKA43RAACSAADsA4-RA47VAADMA49BAADIAACMAAEAA5HBA5CVAACCA5GZA5FRAACSAACKAAEuAAE6A5aZA5ZRA5MXAAFcA5SLA5PVAABgA5RBAAEKAACuA5YhA5XBA5WVAACCAAFgAAE6AAAOAAEUA5kLA5jXA5ihA5hRA5gpAAEgAAC0AAEUAAAOAAB6A5oBA5nVAACCAAEuAAE6AAE0A6WHA6NDA58LA51XA50lA5xBAAFyA5zVAAD8AAFEAAEwA57RA56lA55hAAA6AAEyAAEwAACiA6MBA6DXA6CpA6BVAACuAADaAAFGA6LRA6KhA6JpA6IlAAA6AAEwAAFGAAEyAACiAAE6A6VRA6UXA6ThA6SpAAEgAAFGAAAOAAFwAAEUAAE0AAFABGKJBBbbA94FA8pNA7SPA6fHAABMA65XA6iDAAEmA6wLA6lBAAAUA6nRAACiA6ppAACgA6rVAADaA6vhA6unAAEqAAEoAACQA6yRAACiA60pAACgA64BA63VAADOAABsAADIA7HLA68BAAAUA6-pAACgA7GhA7FRA7CDAAAmA7EVAADaAACuAABaAADEA7RRA7KDAAAmA7QhA7PBA7OVAADOAABsAADgAADEAABaA8GHA7vXA7WZAAAEA7YRAACeA7aDAADYA7mLA7lnA7elAAA4A7gVAADAA7iBAAAUA7khAAEqAACQAABWA7unA7plAAA4A7tBA7sVAACCAABsAADIAABWA8FRA7yZAAAEA8EhA71DAAAmA79LA74lAAA4A76BAAAUA78VAADAAACuA8DBA8AlAAA4A8CVAACCAABsAADCAADEAABaA8kXA8XRA8KDAAAmA8QBA8NLAAAUA8PVAACkAABsA8WhA8VLA8UVAACKAACWAAA2AACsA8jDA8eBA8bLAAAUA8dVAACuAABsA8iVA8hLAAEeAAA2AABeAAAuA8oDA8nRAAAmAABaAADUA93ZA8sHAAAEA9SXA8vDAAB6A9BRA84LA8zBAAC4A81PAACiA83VAACKAACWA9AVA87BAACMA8_hA8-lAAEiAADSAAAwAABsA9RlA9QPA9LLA9GBAAAsA9IhAAEiA9KVAADaAACQA9PBA9OVAACMAABsAADIAAAuAAAcA92RA9lDA9WPAADeA9khA9ZpAAC0A9fLA9cBAADIA9eVAADcAACWA9jVA9iBAACMAAA2AABsAADEA9tBA9sPA9pLAAEaA9rVAACMAABsAADUA91LA90hA9zPA9yVAADaAACuAADUAADEAADgAABaAACmBAAZA-9NA-iXA99PAAAWA-RHA-ADAADWA-CRAAFcA-IBA-FLAAEKA-HVAACCAABsA-QLA-LVAABgA-PhA-OnAAEqAABWAACQAADIA-TRAAFcA-hlA-gDA-bBA-YLAABcA-aVAACuAABsA-fVA-eLAABgAAA2AABeAAAuAABSA-kPAAAWA-0HA-zRA-oDAACSA-yhA-vBA-sLAAEKA-uVAACCAABsA-xlAAA6AADGAADEAABaA-8DA-7RA-6hA-5lAAA6AACoAADEAABaAADUA_tDA_aRA_NHA_CXAADWA_ILA_FBAADIA_HVAADMAACUA_MVA_LBAACCAAAUAABsA_ZPA_UBA_RLAADIA_TVAADkAABsA_YLA_XVAADaAACUAAAUAABMA_sXA_dHAADWA_rlA_qPA_lBA_iLAAFaA_kVAACuAABsA_pLA_oVAADaAACUAAAUAABMAAAcAABaA__XA_-RA_5BA_2HA_zLAACIA_1VAACCAABsA_4PAACiAABMA_9lA_8hAAEiAAAyAADSAAAmAAByBA4DBAjRBAYBBAJPBAGLAADIBAIVAADkAABsBAXHBAMXAADYBAWhBAPpAAAKBARLAADIBAVNBAUVAACCAABsAACmAADEAACyBAiLBAdHBAcVAADMAACMBAhPBAgVAADaAACMAACyAACYBA3NBAoHBAnXAADYAABaBA2PBA1XBAwBBAtLAAFaBAvVAACuAABsBA0LBAzVAADaAACMAACYAABaAABUAABKBBaXBBZNBBEPBA_LBA-RAACiAAAABBDBBBCRAACiAAAAAACYBBYHBBPBBBORBBNhBBKLAACIBBMVAACCAABsAAACAAAABBXLBBWhBBVRBBUVAACKAACMAAAAAAACAACYAACyAACmAAB6BGJPBEoXBDXNBCKFBBhHAABMBB7LBBqRBBlBAAAUBBnDAAAmBBpVAACKAACCBBwDBBtBAAAUBBvVAAEeAACCBB6pBBzBAAAUBB5VBB2ZAABgBB4hAAEkAAAkAACCAAAIBCJVBCIBBB_RAACkBCBDAACuBCHpBCEZAACMBCGnAAEsAAEoAAAIAACaAABqBC6HBCnLBCWDBCPRAAAuBCRBAAA2BCTVAAD-BCVZAAD4AACMBCgZBCZBAAA2BCbVAABgBCfhBCelAAEiAACOAACQBCmRBCjBAAA2BClVAACKAACMAAAABC5VBCwBBCrRAABYBCtDAACuBCvZAAEIAAAABC0DBCzZAAD4AACYBC4ZBC3RAAFcAADIAACYAABqBDWZBDJLBC-RAAFcBDEDBDBBAABcBDDVAABgAACCBDIlBDHhAAEiAAAkAAA4BDVBBDUVBDNDAACuBDPRAAFcBDTlBDShAAEiAAAkAAA4AABqAACaAAAEBEnZBEGFBDzHBDcRAABoBDylBDrLBDgnAABEBDiVAAC8BDkpAAC0BDmBAAA2BDoDAAB6BDqhAAEiAACQBDxVBDuDAAB6BDwBAACMAADIAABqAAAcBEBLBD2DAAB6BD8RBD5BAAC4BD7VAACKAACCBEAlBD_pAAC0AAAIAAAcBEFVBEEBAACMAACaAABqBEmHBEZLBEQRBELBAAA2BENDAAAuBEPVAACKAACUBEYlBEXDBEUBAAA2BEWVAAD-AACUAAAmAAAcBElVBEeRBEdBAABYAAAUBEklBEjDBEiBAACuAAAUAAAmAAAcAABqAACwAACmBGIhBFbNBE-DBE9RBEuFAAAmBEwHAAAuBE4LBEzBAADIBE3ZBE2lAAA6AAA4AAAEBE8BBE7lAAA6AAA4AACaAABaBFMLBFDFBFCHAABMAADYBFLHBFGBAAA2BFKlBFJRAAA6AABaAAB2AADYBFaBBFRFBFQHAABMAADYBFZHBFYVBFXRBFWlAAA6AAB2AABaAABqAADYAAC-BGHRBF0DBFfHAAAuBFzFBFqLBFpZBFkBAADIBFmpAAC0BFoVAADcAACCAACmBFyVBFxZBFupAAC0BFwBAACMAACaAACmAABqAACwBGGFBF_LBF-HBF9ZBF6BAAA2BF8VAAC8AACuAACmAADYBGFBBGEZBGDVAACMAABqAACmAAC-AAByAABaAAB4AACEBHKbBGzFBGmXBGXHBGQZAAAEBGWNBGTDAADYBGVRAACeAAEUAACmBGlPBGeNBGbDAAEmBGdRAACiAAEUBGkZBGhDAAB6BGjRAACiAAEUAACmAAE0BGyDBGxRBGqNAAAmBGwZBGtHAAAEBGvPAADeAAE0AACmAABaAABwBHJZBHINBG_XBG4PAAAWBG-HBG7DAADWBG9RAAFcAAEUAAE0BHHDBHCPAAAWBHGHBHFRAACSAABaAAE0AABwAAFAAAAeBIOPBINHBHsXBHdFBHQNAABMBHcZBHXLBHURAABoBHWDAAB6AAEUBHbBBHaVAACMAABqAAE6AACmBHrNBHqZBHhDAAD4BHlBBHkRAAFcAAEUBHpLBHoVAABgAADoAAE6AAAeAAFABIMDBH9FBHwNAABMBH8ZBH1LBH0RAAAuAABaBH7VBH6hBH5BAACMAAE6AAB4AABqAACmBILNBIELBIDhBICRAAAuAABaAAB4BIKVBIJhBIIRAAAuAABaAAB4AABqAAFAAABiAAAGAACE"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 5, 8), (1, 5, 10), (2, 6, 9), (2, 6, 10), (3, 6, 9), (3, 6, 10), (4, 5, 8), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model11968
