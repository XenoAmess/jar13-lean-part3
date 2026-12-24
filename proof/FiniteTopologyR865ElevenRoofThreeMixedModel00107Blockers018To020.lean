module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[3120, 525360, 195, 390, 325, 780, 585, 1560, 650, 525864, 49344, 49801, 2145, 98688, 164480, 49155, 147465, 82240, 98310, 49738, 148032, 148568, 3234, 163850, 147788, 279616, 99476, 151640, 264240, 411736, 786480, 101540, 558208, 296064, 327700, 4632, 264728, 98956, 4372, 264468, 3624, 167080, 196620, 559232, 51361, 1105, 197376, 81925, 4177, 264273, 49541, 197912, 200984, 461080, 794705, 196937, 3364, 83217, 86289, 346385, 164041, 795160, 82697, 164236, 268840, 2600, 82508, 1300, 329228, 280073, 328960, 268450, 82307, 165394, 1170, 198164, 393874, 99082, 393809, 393240, 394004, 296458, 278738, 278545, 278868, 328773, 148099, 296003, 541760, 541957, 279683, 279813, 656896, 148229, 53330, 313426, 918178, 395776, 394752, 790820, 99602, 197254, 987684, 197189, 791080, 332300, 332032, 329984, 852776, 330252, 852004, 918308, 1056816, 8289, 3145776, 98627, 279128, 150632, 1180940, 656652, 164419, 394508, 591104, 199976, 394378, 98501, 147658, 542784, 328838, 165016, 197002, 328472, 525409, 592128, 394313, 328082, 294930, 543241, 296198, 328017, 819234, 852386, 295316, 49478, 295576, 819620, 297222, 819880, 295121, 917544, 397580, 82118, 329862, 164614, 395402, 297482, 395532]


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 22) fixedMasks 262416 0 := by
  exact ColourTree.checkMasks_sound (.pivot 16 (.pivot 2 (.leaf 34) (.pivot 10 (.leaf 70) (.pivot 3 (.pivot 9 (.leaf 131) (.pivot 17 (.leaf 79) (.pivot 6 (.pivot 0 (.leaf 139) (.pivot 7 (.pivot 1 (.leaf 135) (.pivot 11 (.leaf 107) (.pivot 14 (.leaf 17) (.pivot 15 (.leaf 13) (.leaf 15))))) (.pivot 19 (.pivot 11 (.leaf 107) (.pivot 5 (.leaf 30) (.pivot 1 (.pivot 15 (.leaf 136) (.leaf 14)) (.leaf 22)))) (.leaf 92)))) (.pivot 19 (.pivot 11 (.leaf 107) (.pivot 5 (.leaf 30) (.pivot 0 (.pivot 14 (.leaf 83) (.leaf 20)) (.leaf 12)))) (.leaf 92))))) (.pivot 11 (.leaf 107) (.pivot 6 (.pivot 0 (.leaf 139) (.pivot 7 (.pivot 14 (.leaf 17) (.pivot 9 (.pivot 17 (.leaf 46) (.leaf 16)) (.pivot 5 (.pivot 19 (.leaf 30) (.leaf 137)) (.leaf 40)))) (.pivot 9 (.pivot 15 (.pivot 14 (.leaf 17) (.pivot 17 (.leaf 46) (.leaf 16))) (.pivot 14 (.leaf 17) (.pivot 5 (.pivot 19 (.leaf 30) (.leaf 32)) (.leaf 44)))) (.pivot 5 (.pivot 15 (.pivot 1 (.leaf 136) (.leaf 8)) (.pivot 19 (.leaf 30) (.leaf 32))) (.leaf 40))))) (.pivot 5 (.pivot 19 (.leaf 30) (.pivot 14 (.pivot 7 (.pivot 0 (.leaf 83) (.pivot 9 (.pivot 1 (.leaf 135) (.pivot 15 (.leaf 13) (.pivot 17 (.leaf 46) (.leaf 23)))) (.leaf 6))) (.pivot 15 (.pivot 0 (.leaf 83) (.pivot 1 (.leaf 136) (.leaf 2))) (.leaf 32))) (.leaf 88))) (.pivot 9 (.pivot 0 (.pivot 14 (.leaf 83) (.pivot 7 (.pivot 17 (.leaf 46) (.leaf 117)) (.pivot 15 (.pivot 1 (.leaf 136) (.leaf 22)) (.leaf 10)))) (.leaf 12)) (.leaf 40)))))))) (.pivot 2 (.pivot 10 (.leaf 67) (.pivot 9 (.pivot 3 (.leaf 5) (.pivot 17 (.leaf 80) (.pivot 6 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 84) (.leaf 16))) (.pivot 5 (.pivot 15 (.pivot 19 (.leaf 30) (.pivot 14 (.pivot 1 (.leaf 136) (.pivot 0 (.leaf 83) (.pivot 7 (.leaf 142) (.leaf 2)))) (.leaf 88))) (.pivot 19 (.leaf 30) (.pivot 7 (.pivot 11 (.leaf 28) (.pivot 14 (.pivot 1 (.leaf 3) (.leaf 23)) (.leaf 88))) (.leaf 32)))) (.pivot 0 (.pivot 14 (.leaf 83) (.pivot 11 (.leaf 39) (.leaf 117))) (.pivot 11 (.leaf 39) (.leaf 12))))))) (.pivot 6 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 84) (.pivot 3 (.pivot 17 (.leaf 79) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 7 (.leaf 142) (.leaf 86))) (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 15)) (.leaf 14)))) (.pivot 5 (.pivot 15 (.pivot 19 (.leaf 30) (.pivot 11 (.leaf 28) (.leaf 137))) (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 15)) (.leaf 11))) (.pivot 11 (.leaf 39) (.leaf 40)))))) (.pivot 5 (.pivot 19 (.leaf 30) (.pivot 11 (.leaf 28) (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 142) (.pivot 17 (.pivot 3 (.leaf 79) (.pivot 0 (.leaf 83) (.leaf 6))) (.leaf 92))) (.pivot 15 (.pivot 0 (.leaf 83) (.pivot 1 (.leaf 136) (.leaf 2))) (.leaf 32))) (.leaf 88)))) (.pivot 3 (.pivot 17 (.leaf 79) (.pivot 0 (.pivot 14 (.leaf 83) (.leaf 20)) (.pivot 7 (.pivot 19 (.pivot 15 (.leaf 142) (.pivot 1 (.leaf 3) (.leaf 120))) (.leaf 92)) (.pivot 15 (.pivot 1 (.leaf 136) (.leaf 2)) (.leaf 14))))) (.pivot 11 (.leaf 39) (.leaf 40))))))) (.pivot 3 (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 11 (.leaf 36) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 14 (.leaf 116) (.leaf 47))) (.pivot 7 (.pivot 15 (.leaf 144) (.pivot 1 (.leaf 8) (.leaf 18))) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 5 (.pivot 19 (.leaf 30) (.pivot 14 (.pivot 0 (.leaf 83) (.leaf 2)) (.leaf 88))) (.leaf 22))) (.pivot 19 (.pivot 5 (.leaf 30) (.leaf 31)) (.leaf 32))))))) (.pivot 17 (.leaf 79) (.pivot 6 (.pivot 0 (.pivot 10 (.leaf 45) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 7 (.leaf 148) (.leaf 101))) (.pivot 7 (.pivot 1 (.leaf 2) (.leaf 18)) (.leaf 14)))) (.pivot 14 (.pivot 10 (.leaf 25) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 7 (.leaf 10) (.leaf 101))) (.pivot 7 (.pivot 1 (.leaf 82) (.leaf 18)) (.leaf 14)))) (.leaf 47))) (.pivot 0 (.pivot 14 (.leaf 83) (.leaf 20)) (.leaf 103))))) (.pivot 0 (.pivot 6 (.pivot 10 (.leaf 45) (.pivot 5 (.pivot 11 (.leaf 12) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 7 (.leaf 148) (.pivot 9 (.pivot 17 (.leaf 78) (.leaf 42)) (.leaf 8)))) (.pivot 7 (.pivot 1 (.leaf 2) (.leaf 18)) (.pivot 19 (.leaf 30) (.leaf 32))))) (.pivot 9 (.pivot 17 (.leaf 78) (.leaf 42)) (.pivot 11 (.leaf 49) (.leaf 40))))) (.pivot 14 (.leaf 83) (.pivot 9 (.pivot 17 (.pivot 10 (.leaf 98) (.pivot 7 (.pivot 19 (.pivot 1 (.leaf 76) (.pivot 15 (.leaf 14) (.leaf 18))) (.leaf 88)) (.pivot 15 (.pivot 1 (.leaf 136) (.leaf 151)) (.leaf 10)))) (.leaf 42)) (.leaf 66)))) (.pivot 9 (.pivot 17 (.pivot 10 (.leaf 98) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 6 (.pivot 14 (.leaf 20) (.leaf 47)) (.pivot 5 (.pivot 7 (.leaf 14) (.leaf 2)) (.pivot 7 (.leaf 14) (.leaf 2))))) (.pivot 7 (.pivot 1 (.leaf 76) (.leaf 18)) (.pivot 6 (.pivot 11 (.leaf 97) (.pivot 5 (.pivot 19 (.leaf 30) (.leaf 32)) (.leaf 31))) (.leaf 125))))) (.leaf 42)) (.pivot 6 (.pivot 14 (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 7 (.leaf 10) (.leaf 8))) (.pivot 7 (.pivot 10 (.leaf 25) (.pivot 5 (.pivot 1 (.leaf 82) (.leaf 18)) (.pivot 1 (.leaf 82) (.leaf 18)))) (.leaf 37))) (.leaf 47)) (.leaf 6))))))) 262416 0 (by decide +kernel)
theorem forces_000432 : MaskForcesClause (m := 22) fixedMasks 262160 256 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 11 (.leaf 36) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 7 (.pivot 14 (.leaf 116) (.pivot 19 (.pivot 5 (.leaf 30) (.pivot 15 (.leaf 144) (.pivot 1 (.leaf 8) (.leaf 15)))) (.pivot 16 (.pivot 2 (.leaf 34) (.leaf 89)) (.leaf 122)))) (.pivot 19 (.pivot 5 (.leaf 30) (.pivot 14 (.leaf 116) (.pivot 2 (.pivot 16 (.leaf 34) (.pivot 1 (.pivot 15 (.leaf 136) (.leaf 13)) (.leaf 22))) (.leaf 56)))) (.pivot 15 (.pivot 16 (.pivot 2 (.leaf 34) (.pivot 1 (.leaf 136) (.leaf 3))) (.leaf 122)) (.leaf 32))))) (.pivot 19 (.pivot 5 (.leaf 30) (.pivot 0 (.pivot 7 (.pivot 15 (.leaf 144) (.pivot 2 (.pivot 16 (.leaf 34) (.pivot 14 (.leaf 83) (.leaf 17))) (.leaf 56))) (.pivot 2 (.pivot 16 (.leaf 34) (.pivot 14 (.leaf 83) (.leaf 17))) (.leaf 56))) (.leaf 12))) (.pivot 14 (.pivot 0 (.leaf 83) (.pivot 7 (.pivot 16 (.pivot 2 (.leaf 34) (.leaf 4)) (.leaf 122)) (.pivot 16 (.pivot 2 (.leaf 34) (.leaf 4)) (.leaf 122)))) (.leaf 88)))))) (.pivot 17 (.leaf 79) (.pivot 6 (.pivot 0 (.pivot 10 (.leaf 45) (.pivot 19 (.pivot 5 (.leaf 30) (.pivot 7 (.pivot 15 (.leaf 148) (.pivot 1 (.leaf 2) (.pivot 2 (.pivot 16 (.leaf 34) (.leaf 46)) (.leaf 153)))) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 11 (.leaf 49) (.leaf 22))) (.leaf 14)))) (.leaf 92))) (.pivot 14 (.pivot 10 (.leaf 25) (.pivot 19 (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 5 (.leaf 30) (.pivot 7 (.leaf 10) (.pivot 2 (.pivot 11 (.leaf 127) (.leaf 22)) (.leaf 3))))) (.pivot 16 (.pivot 5 (.leaf 30) (.pivot 2 (.leaf 34) (.pivot 1 (.pivot 7 (.leaf 82) (.leaf 14)) (.leaf 153)))) (.leaf 46))) (.leaf 92))) (.pivot 2 (.pivot 16 (.leaf 34) (.leaf 46)) (.leaf 93)))) (.pivot 16 (.pivot 2 (.leaf 34) (.pivot 0 (.pivot 14 (.leaf 83) (.leaf 20)) (.leaf 4))) (.leaf 46))))) (.pivot 6 (.pivot 0 (.pivot 10 (.leaf 45) (.pivot 11 (.leaf 49) (.pivot 5 (.pivot 19 (.leaf 30) (.pivot 16 (.pivot 2 (.leaf 34) (.pivot 7 (.pivot 17 (.pivot 9 (.leaf 78) (.leaf 5)) (.leaf 119)) (.pivot 15 (.pivot 1 (.leaf 136) (.leaf 3)) (.leaf 32)))) (.leaf 122))) (.pivot 9 (.pivot 17 (.leaf 78) (.pivot 7 (.pivot 2 (.pivot 16 (.leaf 34) (.leaf 123)) (.leaf 56)) (.pivot 15 (.pivot 1 (.leaf 136) (.leaf 22)) (.leaf 41)))) (.leaf 40))))) (.pivot 14 (.pivot 10 (.leaf 25) (.pivot 1 (.pivot 15 (.leaf 136) (.pivot 7 (.leaf 82) (.pivot 19 (.pivot 5 (.leaf 30) (.pivot 11 (.leaf 127) (.pivot 9 (.pivot 17 (.leaf 20) (.leaf 41)) (.leaf 40)))) (.leaf 32)))) (.pivot 9 (.pivot 17 (.leaf 20) (.pivot 2 (.pivot 16 (.leaf 34) (.pivot 19 (.pivot 5 (.leaf 30) (.pivot 7 (.pivot 11 (.leaf 127) (.leaf 123)) (.leaf 130))) (.leaf 122))) (.pivot 7 (.pivot 19 (.pivot 15 (.leaf 10) (.leaf 23)) (.leaf 119)) (.leaf 3)))) (.pivot 2 (.pivot 5 (.pivot 16 (.leaf 34) (.pivot 19 (.leaf 30) (.leaf 122))) (.pivot 11 (.pivot 19 (.leaf 127) (.leaf 9)) (.leaf 40))) (.leaf 5))))) (.pivot 9 (.pivot 17 (.pivot 10 (.leaf 98) (.pivot 7 (.pivot 1 (.leaf 76) (.pivot 15 (.leaf 14) (.leaf 15))) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 2 (.pivot 16 (.leaf 34) (.leaf 72)) (.leaf 3))) (.pivot 2 (.pivot 16 (.leaf 34) (.leaf 13)) (.leaf 50))))) (.leaf 16)) (.pivot 16 (.pivot 2 (.leaf 34) (.leaf 5)) (.leaf 62))))) (.pivot 9 (.pivot 17 (.pivot 10 (.leaf 98) (.pivot 7 (.pivot 5 (.pivot 19 (.leaf 30) (.pivot 11 (.leaf 28) (.pivot 14 (.pivot 16 (.pivot 1 (.leaf 76) (.pivot 0 (.leaf 83) (.pivot 2 (.leaf 34) (.leaf 4)))) (.leaf 122)) (.leaf 88)))) (.pivot 0 (.pivot 14 (.leaf 83) (.pivot 16 (.pivot 1 (.leaf 76) (.pivot 11 (.leaf 97) (.pivot 2 (.leaf 34) (.leaf 56)))) (.leaf 17))) (.pivot 11 (.leaf 97) (.leaf 12)))) (.pivot 19 (.pivot 5 (.leaf 30) (.pivot 0 (.pivot 14 (.leaf 83) (.pivot 15 (.pivot 1 (.leaf 136) (.pivot 2 (.pivot 11 (.leaf 97) (.leaf 22)) (.leaf 3))) (.leaf 10))) (.pivot 2 (.pivot 1 (.pivot 15 (.leaf 136) (.pivot 11 (.leaf 97) (.leaf 12))) (.leaf 2)) (.leaf 4)))) (.pivot 14 (.pivot 0 (.leaf 83) (.pivot 5 (.pivot 15 (.pivot 1 (.leaf 136) (.leaf 2)) (.leaf 32)) (.leaf 132))) (.leaf 88))))) (.pivot 2 (.pivot 16 (.leaf 34) (.pivot 0 (.pivot 14 (.leaf 83) (.leaf 17)) (.leaf 55))) (.pivot 14 (.pivot 0 (.leaf 83) (.leaf 4)) (.leaf 24)))) (.pivot 0 (.pivot 14 (.leaf 83) (.pivot 16 (.pivot 2 (.leaf 34) (.leaf 5)) (.leaf 17))) (.leaf 6))))) 262160 256 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 22) fixedMasks 262160 0 := by
  exact mask_tree_join 8 forces_000003 forces_000432
theorem forces_000803 : MaskForcesClause (m := 22) fixedMasks 263424 16 := by
  exact ColourTree.checkMasks_sound (.pivot 16 (.leaf 70) (.pivot 2 (.pivot 3 (.pivot 17 (.leaf 121) (.pivot 9 (.leaf 5) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 6 (.pivot 0 (.leaf 4) (.pivot 1 (.leaf 138) (.pivot 14 (.leaf 25) (.leaf 86)))) (.pivot 0 (.pivot 14 (.leaf 91) (.leaf 20)) (.pivot 1 (.leaf 138) (.leaf 2))))) (.pivot 6 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 25) (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 15)) (.leaf 14)))) (.pivot 14 (.pivot 0 (.leaf 91) (.pivot 5 (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 120)) (.leaf 14)) (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 120)) (.leaf 14)))) (.leaf 20)))))) (.pivot 0 (.pivot 14 (.leaf 91) (.pivot 6 (.leaf 4) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 9 (.pivot 17 (.leaf 98) (.pivot 1 (.leaf 138) (.leaf 126))) (.pivot 1 (.leaf 138) (.leaf 8)))) (.pivot 9 (.pivot 17 (.leaf 98) (.pivot 1 (.pivot 7 (.leaf 3) (.leaf 10)) (.leaf 23))) (.pivot 1 (.pivot 7 (.leaf 3) (.leaf 10)) (.leaf 19)))))) (.pivot 6 (.pivot 14 (.leaf 25) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 9 (.pivot 17 (.leaf 98) (.leaf 16)) (.pivot 1 (.leaf 138) (.leaf 8)))) (.pivot 9 (.pivot 17 (.leaf 98) (.leaf 16)) (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 15)) (.leaf 11))))) (.pivot 9 (.pivot 17 (.leaf 98) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 1 (.leaf 138) (.leaf 2))) (.pivot 14 (.pivot 5 (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 23)) (.leaf 60)) (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 23)) (.leaf 60))) (.leaf 16)))) (.leaf 6))))) (.pivot 9 (.pivot 17 (.leaf 98) (.pivot 3 (.pivot 5 (.pivot 11 (.leaf 40) (.pivot 15 (.pivot 19 (.leaf 9) (.pivot 14 (.pivot 0 (.leaf 69) (.pivot 6 (.leaf 25) (.pivot 1 (.leaf 81) (.pivot 7 (.leaf 33) (.leaf 2))))) (.pivot 6 (.pivot 0 (.leaf 6) (.leaf 47)) (.leaf 127)))) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 14 (.leaf 25) (.leaf 47))) (.pivot 14 (.pivot 0 (.leaf 69) (.pivot 7 (.pivot 1 (.leaf 8) (.leaf 18)) (.leaf 125))) (.pivot 1 (.pivot 7 (.leaf 8) (.leaf 10)) (.leaf 18)))))) (.pivot 0 (.pivot 14 (.leaf 69) (.pivot 15 (.pivot 1 (.leaf 81) (.pivot 7 (.leaf 33) (.pivot 6 (.leaf 6) (.leaf 151)))) (.pivot 6 (.leaf 6) (.pivot 1 (.pivot 7 (.leaf 8) (.leaf 10)) (.leaf 18))))) (.pivot 6 (.pivot 14 (.leaf 25) (.leaf 47)) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 1 (.leaf 81) (.leaf 2))) (.pivot 7 (.pivot 1 (.leaf 8) (.leaf 18)) (.leaf 125)))))) (.leaf 42))) (.pivot 6 (.pivot 14 (.leaf 25) (.pivot 0 (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 1 (.leaf 2) (.leaf 18))) (.pivot 3 (.pivot 17 (.leaf 134) (.pivot 15 (.pivot 1 (.leaf 87) (.leaf 101)) (.leaf 14))) (.pivot 15 (.pivot 1 (.leaf 87) (.leaf 8)) (.leaf 37)))) (.leaf 47))) (.pivot 3 (.pivot 0 (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 1 (.pivot 17 (.leaf 124) (.pivot 14 (.leaf 90) (.leaf 20))) (.leaf 18))) (.pivot 14 (.pivot 17 (.leaf 16) (.pivot 15 (.pivot 1 (.leaf 15) (.leaf 101)) (.leaf 14))) (.pivot 15 (.pivot 1 (.pivot 17 (.leaf 23) (.leaf 20)) (.leaf 151)) (.leaf 10)))) (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 1 (.pivot 17 (.leaf 124) (.leaf 103)) (.leaf 18))) (.pivot 15 (.pivot 1 (.pivot 17 (.leaf 23) (.leaf 103)) (.leaf 2)) (.leaf 125)))) (.pivot 0 (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 1 (.leaf 90) (.leaf 18))) (.pivot 15 (.pivot 1 (.leaf 15) (.leaf 8)) (.leaf 37))) (.leaf 66)) (.leaf 6))))))) 263424 16 (by decide +kernel)
theorem forces_001088 : MaskForcesClause (m := 22) fixedMasks 263168 272 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 3 (.pivot 17 (.leaf 98) (.pivot 5 (.pivot 11 (.leaf 40) (.pivot 19 (.leaf 9) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 16 (.pivot 2 (.leaf 68) (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 1 (.leaf 8) (.pivot 14 (.leaf 25) (.leaf 15)))) (.pivot 15 (.pivot 1 (.leaf 81) (.leaf 3)) (.leaf 43)))) (.leaf 133))) (.pivot 16 (.pivot 2 (.leaf 68) (.pivot 7 (.pivot 0 (.pivot 14 (.leaf 69) (.leaf 127)) (.leaf 4)) (.pivot 0 (.pivot 14 (.leaf 69) (.leaf 127)) (.leaf 4)))) (.leaf 133))))) (.pivot 6 (.pivot 14 (.leaf 25) (.pivot 0 (.leaf 6) (.pivot 16 (.pivot 2 (.leaf 68) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 1 (.leaf 81) (.leaf 3))) (.pivot 7 (.pivot 1 (.leaf 8) (.leaf 15)) (.leaf 50)))) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 1 (.leaf 81) (.leaf 72))) (.pivot 7 (.pivot 1 (.leaf 8) (.leaf 15)) (.leaf 13)))))) (.pivot 0 (.pivot 14 (.leaf 69) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 16 (.pivot 2 (.leaf 68) (.pivot 1 (.leaf 81) (.leaf 3))) (.leaf 17))) (.pivot 16 (.pivot 2 (.leaf 68) (.pivot 1 (.pivot 7 (.leaf 8) (.leaf 10)) (.leaf 143))) (.leaf 17)))) (.pivot 2 (.pivot 16 (.leaf 68) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 1 (.leaf 81) (.leaf 2))) (.pivot 14 (.pivot 7 (.pivot 1 (.leaf 8) (.leaf 115)) (.leaf 13)) (.leaf 17)))) (.leaf 4)))))) (.pivot 17 (.leaf 98) (.pivot 6 (.pivot 14 (.leaf 25) (.pivot 0 (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 1 (.leaf 2) (.leaf 23))) (.pivot 16 (.pivot 2 (.leaf 85) (.pivot 15 (.pivot 1 (.leaf 87) (.leaf 3)) (.leaf 63))) (.pivot 15 (.pivot 1 (.leaf 87) (.leaf 130)) (.leaf 13)))) (.leaf 16))) (.pivot 0 (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 1 (.leaf 90) (.leaf 23))) (.pivot 16 (.pivot 2 (.leaf 47) (.pivot 15 (.pivot 1 (.leaf 15) (.leaf 3)) (.leaf 63))) (.pivot 15 (.pivot 1 (.leaf 15) (.leaf 130)) (.leaf 13)))) (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 128) (.leaf 23)) (.leaf 17)) (.leaf 24))) (.pivot 2 (.pivot 16 (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 126)) (.leaf 10)) (.leaf 17)) (.leaf 24)))) (.pivot 16 (.pivot 2 (.pivot 7 (.pivot 15 (.leaf 33) (.pivot 1 (.leaf 128) (.leaf 23))) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 2)) (.leaf 60))) (.leaf 4)) (.leaf 55)))))) (.pivot 6 (.pivot 7 (.pivot 14 (.leaf 25) (.pivot 0 (.pivot 15 (.leaf 33) (.pivot 1 (.leaf 2) (.pivot 3 (.pivot 17 (.leaf 134) (.pivot 2 (.pivot 16 (.leaf 85) (.leaf 46)) (.leaf 153))) (.pivot 2 (.pivot 16 (.leaf 85) (.leaf 77)) (.leaf 5))))) (.pivot 3 (.pivot 15 (.leaf 33) (.pivot 1 (.pivot 17 (.leaf 124) (.pivot 16 (.pivot 2 (.leaf 128) (.leaf 93)) (.leaf 46))) (.leaf 15))) (.pivot 16 (.pivot 2 (.pivot 15 (.leaf 33) (.pivot 1 (.leaf 128) (.leaf 15))) (.leaf 5)) (.leaf 62))))) (.pivot 3 (.pivot 17 (.pivot 0 (.leaf 134) (.pivot 14 (.leaf 25) (.pivot 16 (.pivot 2 (.leaf 42) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 3)) (.leaf 50))) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 72)) (.leaf 13))))) (.pivot 14 (.leaf 25) (.pivot 0 (.pivot 15 (.pivot 5 (.pivot 1 (.leaf 87) (.pivot 2 (.pivot 16 (.leaf 85) (.leaf 46)) (.leaf 3))) (.pivot 16 (.pivot 2 (.leaf 85) (.pivot 1 (.leaf 87) (.leaf 3))) (.leaf 46))) (.leaf 14)) (.pivot 2 (.pivot 16 (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 86)) (.leaf 14)) (.leaf 46)) (.leaf 93))))) (.pivot 2 (.pivot 16 (.pivot 0 (.leaf 85) (.pivot 14 (.leaf 25) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 8)) (.leaf 11)))) (.pivot 14 (.leaf 25) (.pivot 0 (.pivot 15 (.pivot 1 (.leaf 87) (.leaf 8)) (.leaf 13)) (.leaf 62)))) (.leaf 5)))) (.pivot 3 (.pivot 7 (.pivot 17 (.pivot 1 (.leaf 124) (.pivot 15 (.leaf 33) (.pivot 0 (.pivot 14 (.leaf 16) (.pivot 2 (.pivot 16 (.leaf 42) (.leaf 17)) (.leaf 143))) (.pivot 2 (.pivot 16 (.leaf 42) (.leaf 115)) (.leaf 4))))) (.pivot 15 (.leaf 33) (.pivot 0 (.pivot 14 (.pivot 1 (.leaf 90) (.pivot 2 (.pivot 16 (.leaf 47) (.leaf 46)) (.leaf 153))) (.leaf 20)) (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 128) (.leaf 120)) (.leaf 46)) (.leaf 4))))) (.pivot 0 (.pivot 14 (.pivot 17 (.leaf 16) (.pivot 15 (.pivot 16 (.pivot 2 (.leaf 47) (.pivot 1 (.leaf 15) (.leaf 3))) (.leaf 46)) (.leaf 14))) (.pivot 15 (.pivot 16 (.pivot 2 (.pivot 17 (.leaf 42) (.leaf 20)) (.pivot 1 (.pivot 17 (.leaf 23) (.leaf 20)) (.leaf 3))) (.leaf 17)) (.leaf 10))) (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 42) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 2)) (.leaf 14))) (.pivot 14 (.pivot 15 (.pivot 5 (.pivot 1 (.pivot 17 (.leaf 23) (.leaf 46)) (.leaf 2)) (.pivot 1 (.pivot 17 (.leaf 23) (.leaf 46)) (.leaf 2))) (.leaf 13)) (.leaf 17))) (.leaf 4)))) (.pivot 0 (.pivot 2 (.pivot 16 (.pivot 7 (.pivot 1 (.leaf 128) (.pivot 15 (.leaf 33) (.pivot 14 (.leaf 47) (.leaf 19)))) (.pivot 14 (.leaf 47) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 8)) (.leaf 10)))) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 17 (.pivot 1 (.pivot 14 (.leaf 15) (.leaf 17)) (.leaf 8)) (.leaf 46))) (.pivot 14 (.pivot 7 (.pivot 1 (.leaf 90) (.leaf 77)) (.leaf 13)) (.leaf 17)))) (.leaf 5)) (.leaf 6))))) 263168 272 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000432
#print axioms forces_000002
#print axioms forces_000803
#print axioms forces_001088

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000802 : MaskForcesClause (m := 22) fixedMasks 263168 16 := by
  exact mask_tree_join 8 forces_000803 forces_001088
theorem forces_001522 : MaskForcesClause (m := 22) fixedMasks 262400 1040 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 16 (.pivot 3 (.pivot 2 (.leaf 5) (.pivot 11 (.leaf 107) (.pivot 5 (.pivot 19 (.leaf 108) (.pivot 6 (.pivot 7 (.pivot 0 (.leaf 6) (.pivot 15 (.leaf 13) (.pivot 1 (.leaf 8) (.pivot 14 (.leaf 17) (.leaf 15))))) (.pivot 15 (.pivot 1 (.leaf 77) (.leaf 74)) (.leaf 32))) (.pivot 7 (.pivot 14 (.pivot 0 (.leaf 62) (.leaf 45)) (.leaf 88)) (.pivot 14 (.pivot 0 (.leaf 62) (.leaf 45)) (.leaf 88))))) (.leaf 0)))) (.pivot 17 (.leaf 46) (.pivot 6 (.pivot 7 (.pivot 15 (.leaf 13) (.pivot 1 (.pivot 0 (.leaf 2) (.pivot 11 (.leaf 107) (.pivot 5 (.pivot 14 (.leaf 17) (.leaf 16)) (.leaf 0)))) (.leaf 23))) (.pivot 15 (.pivot 1 (.pivot 0 (.leaf 115) (.pivot 11 (.leaf 107) (.pivot 5 (.pivot 14 (.leaf 17) (.leaf 16)) (.leaf 0)))) (.leaf 74)) (.leaf 129))) (.pivot 14 (.pivot 0 (.pivot 7 (.pivot 1 (.leaf 72) (.pivot 15 (.leaf 13) (.leaf 23))) (.pivot 15 (.pivot 1 (.leaf 15) (.leaf 74)) (.leaf 129))) (.leaf 45)) (.leaf 21))))) (.pivot 5 (.pivot 3 (.pivot 2 (.leaf 5) (.pivot 7 (.pivot 1 (.leaf 8) (.pivot 0 (.pivot 15 (.pivot 11 (.leaf 65) (.pivot 6 (.leaf 6) (.pivot 19 (.leaf 147) (.pivot 14 (.leaf 11) (.leaf 88))))) (.leaf 18)) (.pivot 15 (.pivot 19 (.leaf 147) (.pivot 6 (.pivot 14 (.leaf 10) (.leaf 47)) (.leaf 45))) (.leaf 18)))) (.pivot 15 (.pivot 1 (.pivot 11 (.leaf 65) (.pivot 0 (.pivot 6 (.leaf 6) (.pivot 19 (.leaf 140) (.pivot 14 (.leaf 15) (.leaf 88)))) (.pivot 6 (.pivot 14 (.leaf 19) (.leaf 47)) (.leaf 45)))) (.leaf 74)) (.leaf 26)))) (.pivot 17 (.pivot 2 (.pivot 6 (.pivot 0 (.leaf 4) (.pivot 1 (.pivot 15 (.leaf 153) (.pivot 19 (.leaf 111) (.pivot 7 (.leaf 3) (.leaf 32)))) (.pivot 7 (.pivot 15 (.leaf 14) (.pivot 14 (.leaf 20) (.leaf 15))) (.leaf 74)))) (.pivot 19 (.leaf 111) (.pivot 7 (.pivot 14 (.pivot 0 (.leaf 93) (.leaf 45)) (.leaf 88)) (.pivot 15 (.pivot 1 (.leaf 153) (.leaf 74)) (.leaf 32))))) (.pivot 7 (.pivot 6 (.pivot 15 (.leaf 14) (.pivot 1 (.pivot 0 (.leaf 2) (.pivot 14 (.leaf 20) (.leaf 47))) (.leaf 18))) (.pivot 0 (.pivot 15 (.leaf 14) (.pivot 1 (.pivot 11 (.leaf 97) (.pivot 14 (.leaf 86) (.pivot 19 (.leaf 96) (.leaf 88)))) (.leaf 18))) (.leaf 45))) (.pivot 6 (.pivot 15 (.pivot 0 (.pivot 1 (.leaf 120) (.leaf 74)) (.pivot 14 (.leaf 20) (.leaf 47))) (.leaf 26)) (.pivot 15 (.pivot 0 (.pivot 1 (.pivot 14 (.leaf 15) (.pivot 19 (.leaf 140) (.leaf 88))) (.leaf 74)) (.leaf 45)) (.leaf 26))))) (.pivot 6 (.pivot 2 (.pivot 0 (.leaf 4) (.pivot 15 (.pivot 1 (.pivot 14 (.leaf 143) (.leaf 16)) (.pivot 7 (.pivot 14 (.leaf 10) (.leaf 16)) (.leaf 74))) (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 23)) (.leaf 129)))) (.leaf 42)) (.pivot 14 (.pivot 15 (.pivot 0 (.pivot 1 (.leaf 15) (.pivot 7 (.pivot 2 (.leaf 50) (.leaf 42)) (.leaf 74))) (.leaf 45)) (.pivot 7 (.pivot 1 (.pivot 2 (.leaf 3) (.leaf 42)) (.leaf 23)) (.leaf 129))) (.leaf 21))))) (.pivot 6 (.pivot 7 (.pivot 2 (.pivot 3 (.leaf 5) (.pivot 1 (.leaf 3) (.pivot 17 (.pivot 14 (.leaf 20) (.pivot 11 (.leaf 97) (.leaf 0))) (.pivot 15 (.pivot 14 (.leaf 10) (.pivot 0 (.leaf 4) (.leaf 16))) (.leaf 23))))) (.pivot 17 (.pivot 15 (.leaf 14) (.pivot 1 (.pivot 14 (.leaf 20) (.pivot 0 (.leaf 2) (.leaf 47))) (.leaf 18))) (.pivot 3 (.pivot 1 (.leaf 8) (.pivot 15 (.pivot 14 (.leaf 10) (.pivot 0 (.leaf 6) (.leaf 47))) (.leaf 18))) (.leaf 42)))) (.pivot 11 (.pivot 2 (.pivot 17 (.leaf 97) (.pivot 3 (.leaf 5) (.pivot 15 (.pivot 1 (.leaf 146) (.leaf 74)) (.leaf 129)))) (.pivot 15 (.pivot 17 (.leaf 97) (.pivot 3 (.pivot 1 (.leaf 155) (.leaf 74)) (.leaf 42))) (.leaf 26))) (.leaf 0))) (.pivot 0 (.pivot 7 (.pivot 17 (.pivot 11 (.leaf 97) (.leaf 0)) (.pivot 3 (.pivot 1 (.leaf 8) (.pivot 19 (.pivot 11 (.pivot 15 (.leaf 43) (.pivot 2 (.leaf 5) (.leaf 18))) (.leaf 0)) (.leaf 1))) (.pivot 14 (.pivot 2 (.pivot 15 (.leaf 50) (.pivot 1 (.leaf 3) (.leaf 23))) (.leaf 42)) (.leaf 21)))) (.pivot 11 (.pivot 15 (.pivot 1 (.pivot 3 (.leaf 155) (.pivot 17 (.leaf 97) (.pivot 14 (.leaf 15) (.leaf 21)))) (.leaf 74)) (.pivot 17 (.leaf 97) (.pivot 3 (.pivot 19 (.pivot 2 (.leaf 5) (.leaf 26)) (.leaf 1)) (.leaf 129)))) (.leaf 0))) (.leaf 45))))) (.pivot 3 (.pivot 17 (.pivot 2 (.pivot 16 (.leaf 42) (.pivot 6 (.pivot 7 (.pivot 15 (.leaf 63) (.pivot 1 (.leaf 3) (.pivot 5 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 24) (.leaf 15))) (.pivot 11 (.leaf 156) (.leaf 0))))) (.pivot 5 (.pivot 19 (.leaf 149) (.pivot 0 (.leaf 4) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 74)) (.leaf 32)))) (.pivot 11 (.leaf 156) (.leaf 0)))) (.pivot 5 (.pivot 7 (.pivot 15 (.leaf 63) (.pivot 12 (.leaf 150) (.pivot 0 (.pivot 14 (.leaf 16) (.pivot 1 (.leaf 3) (.leaf 94))) (.leaf 45)))) (.pivot 19 (.leaf 149) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 74)) (.leaf 32)))) (.pivot 0 (.pivot 11 (.leaf 156) (.leaf 0)) (.leaf 45))))) (.pivot 16 (.pivot 6 (.pivot 7 (.pivot 1 (.leaf 130) (.pivot 0 (.leaf 55) (.pivot 11 (.leaf 107) (.pivot 5 (.pivot 14 (.leaf 17) (.pivot 15 (.leaf 13) (.leaf 15))) (.leaf 0))))) (.pivot 11 (.leaf 107) (.pivot 5 (.pivot 0 (.leaf 55) (.pivot 19 (.leaf 149) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 74)) (.leaf 32)))) (.leaf 0)))) (.pivot 0 (.pivot 7 (.pivot 1 (.leaf 130) (.pivot 11 (.leaf 107) (.pivot 5 (.pivot 14 (.leaf 16) (.pivot 19 (.leaf 149) (.leaf 88))) (.leaf 0)))) (.pivot 19 (.pivot 11 (.leaf 107) (.pivot 5 (.leaf 149) (.leaf 0))) (.pivot 14 (.leaf 16) (.leaf 88)))) (.leaf 45))) (.pivot 5 (.pivot 0 (.pivot 1 (.pivot 15 (.leaf 23) (.pivot 7 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 154) (.pivot 14 (.leaf 16) (.pivot 19 (.leaf 149) (.leaf 88))))) (.leaf 26))) (.pivot 7 (.pivot 15 (.pivot 6 (.leaf 60) (.pivot 14 (.leaf 16) (.pivot 19 (.leaf 149) (.leaf 88)))) (.leaf 18)) (.leaf 74))) (.pivot 1 (.pivot 15 (.leaf 23) (.pivot 7 (.pivot 6 (.pivot 14 (.leaf 126) (.leaf 47)) (.leaf 45)) (.leaf 26))) (.pivot 6 (.pivot 15 (.pivot 7 (.pivot 14 (.leaf 10) (.leaf 47)) (.leaf 74)) (.leaf 18)) (.leaf 45)))) (.pivot 0 (.pivot 7 (.pivot 1 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 154) (.leaf 0))) (.pivot 15 (.pivot 6 (.leaf 60) (.pivot 19 (.pivot 11 (.leaf 43) (.leaf 0)) (.leaf 1))) (.leaf 18))) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 74)) (.leaf 26))) (.pivot 6 (.pivot 7 (.pivot 14 (.pivot 1 (.leaf 126) (.pivot 15 (.leaf 10) (.leaf 18))) (.leaf 47)) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 74)) (.leaf 26))) (.leaf 45)))))) (.pivot 16 (.pivot 19 (.pivot 11 (.leaf 107) (.pivot 5 (.pivot 1 (.pivot 2 (.leaf 110) (.pivot 6 (.pivot 7 (.leaf 141) (.pivot 15 (.leaf 140) (.leaf 14))) (.pivot 7 (.leaf 141) (.pivot 15 (.leaf 140) (.leaf 14))))) (.pivot 15 (.pivot 7 (.leaf 13) (.leaf 74)) (.leaf 73))) (.leaf 0))) (.leaf 92)) (.pivot 2 (.pivot 6 (.pivot 7 (.pivot 1 (.leaf 3) (.pivot 5 (.pivot 15 (.pivot 19 (.leaf 145) (.leaf 92)) (.leaf 73)) (.pivot 19 (.pivot 15 (.pivot 11 (.leaf 43) (.leaf 0)) (.leaf 73)) (.leaf 1)))) (.pivot 15 (.pivot 1 (.pivot 5 (.pivot 19 (.leaf 140) (.leaf 92)) (.pivot 11 (.leaf 146) (.leaf 0))) (.leaf 74)) (.leaf 14))) (.pivot 19 (.pivot 1 (.pivot 5 (.pivot 15 (.leaf 140) (.pivot 7 (.leaf 3) (.leaf 14))) (.pivot 0 (.pivot 7 (.leaf 3) (.pivot 15 (.pivot 11 (.leaf 146) (.leaf 0)) (.leaf 14))) (.leaf 45))) (.pivot 0 (.pivot 7 (.pivot 15 (.pivot 5 (.leaf 145) (.pivot 11 (.leaf 43) (.leaf 0))) (.leaf 73)) (.leaf 74)) (.leaf 45))) (.leaf 92))) (.leaf 75)))) (.leaf 7))) 262400 1040 (by decide +kernel)
theorem forces_002159 : MaskForcesClause (m := 22) fixedMasks 262144 1296 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 16 (.pivot 3 (.pivot 9 (.pivot 5 (.pivot 11 (.leaf 65) (.pivot 6 (.pivot 7 (.pivot 17 (.leaf 42) (.pivot 15 (.leaf 37) (.pivot 0 (.leaf 6) (.pivot 1 (.leaf 8) (.pivot 14 (.leaf 66) (.leaf 15)))))) (.pivot 19 (.leaf 110) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 74)) (.leaf 32)))) (.pivot 19 (.leaf 110) (.pivot 7 (.pivot 14 (.pivot 0 (.leaf 47) (.leaf 45)) (.leaf 88)) (.pivot 14 (.pivot 0 (.leaf 47) (.leaf 45)) (.leaf 88)))))) (.pivot 6 (.pivot 7 (.pivot 1 (.leaf 8) (.pivot 0 (.leaf 6) (.pivot 11 (.leaf 109) (.leaf 0)))) (.pivot 11 (.leaf 109) (.leaf 0))) (.pivot 0 (.pivot 11 (.leaf 109) (.leaf 0)) (.leaf 45)))) (.pivot 17 (.leaf 42) (.pivot 19 (.pivot 1 (.pivot 5 (.leaf 110) (.pivot 6 (.pivot 7 (.pivot 11 (.leaf 152) (.leaf 0)) (.pivot 15 (.leaf 18) (.leaf 14))) (.pivot 0 (.pivot 14 (.leaf 47) (.leaf 20)) (.leaf 45)))) (.pivot 7 (.pivot 15 (.pivot 6 (.pivot 5 (.leaf 110) (.pivot 11 (.leaf 43) (.leaf 0))) (.pivot 0 (.pivot 5 (.leaf 110) (.pivot 11 (.leaf 43) (.leaf 0))) (.leaf 45))) (.leaf 73)) (.leaf 74))) (.leaf 92)))) (.pivot 9 (.pivot 6 (.pivot 7 (.pivot 1 (.pivot 17 (.leaf 101) (.pivot 0 (.leaf 2) (.pivot 14 (.leaf 151) (.leaf 16)))) (.pivot 17 (.pivot 0 (.leaf 103) (.pivot 5 (.pivot 14 (.leaf 20) (.pivot 15 (.leaf 14) (.leaf 15))) (.pivot 11 (.leaf 97) (.leaf 0)))) (.pivot 5 (.pivot 0 (.pivot 15 (.leaf 125) (.leaf 23)) (.pivot 14 (.pivot 15 (.leaf 10) (.leaf 23)) (.leaf 16))) (.pivot 15 (.pivot 14 (.leaf 10) (.pivot 0 (.leaf 125) (.leaf 16))) (.leaf 23))))) (.pivot 5 (.pivot 17 (.pivot 0 (.leaf 103) (.pivot 19 (.leaf 110) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 74)) (.leaf 32)))) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 74)) (.leaf 129))) (.pivot 11 (.pivot 17 (.leaf 97) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 74)) (.leaf 129))) (.leaf 0)))) (.pivot 0 (.pivot 14 (.leaf 47) (.pivot 17 (.pivot 19 (.pivot 5 (.leaf 110) (.pivot 7 (.pivot 11 (.leaf 97) (.leaf 0)) (.pivot 11 (.leaf 97) (.leaf 0)))) (.leaf 88)) (.leaf 21))) (.leaf 45))) (.leaf 7))) (.pivot 3 (.pivot 19 (.pivot 1 (.pivot 9 (.pivot 5 (.pivot 15 (.leaf 140) (.pivot 7 (.leaf 8) (.leaf 13))) (.pivot 0 (.pivot 7 (.leaf 8) (.pivot 15 (.pivot 14 (.leaf 15) (.pivot 6 (.leaf 6) (.leaf 17))) (.leaf 13))) (.pivot 6 (.pivot 14 (.pivot 11 (.leaf 127) (.leaf 0)) (.leaf 57)) (.leaf 45)))) (.pivot 17 (.pivot 0 (.pivot 5 (.leaf 149) (.pivot 14 (.leaf 16) (.pivot 7 (.pivot 6 (.leaf 2) (.leaf 17)) (.pivot 15 (.leaf 23) (.leaf 13))))) (.pivot 5 (.leaf 149) (.pivot 6 (.pivot 14 (.pivot 7 (.leaf 126) (.pivot 11 (.leaf 127) (.leaf 0))) (.leaf 57)) (.leaf 45)))) (.leaf 46))) (.pivot 0 (.pivot 5 (.pivot 9 (.pivot 11 (.leaf 65) (.pivot 15 (.pivot 7 (.leaf 147) (.leaf 74)) (.leaf 100))) (.pivot 17 (.leaf 149) (.leaf 46))) (.pivot 7 (.pivot 15 (.pivot 11 (.leaf 43) (.leaf 0)) (.leaf 100)) (.leaf 74))) (.pivot 6 (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 10) (.leaf 100)) (.leaf 74)) (.leaf 57)) (.leaf 45)))) (.leaf 122)) (.pivot 17 (.pivot 9 (.pivot 19 (.pivot 6 (.pivot 7 (.pivot 14 (.leaf 20) (.pivot 0 (.pivot 1 (.leaf 2) (.pivot 11 (.leaf 97) (.pivot 5 (.pivot 15 (.leaf 14) (.leaf 100)) (.leaf 0)))) (.leaf 57))) (.pivot 14 (.leaf 20) (.pivot 0 (.pivot 1 (.pivot 5 (.pivot 15 (.leaf 120) (.leaf 13)) (.pivot 11 (.leaf 97) (.leaf 0))) (.leaf 74)) (.leaf 57)))) (.pivot 0 (.pivot 7 (.pivot 15 (.leaf 14) (.pivot 1 (.pivot 5 (.leaf 96) (.pivot 11 (.leaf 97) (.leaf 0))) (.leaf 100))) (.pivot 15 (.pivot 1 (.pivot 5 (.leaf 140) (.pivot 11 (.leaf 97) (.leaf 0))) (.leaf 74)) (.leaf 13))) (.leaf 45))) (.leaf 122)) (.leaf 7)) (.leaf 51)))) (.leaf 67)) 262144 1296 (by decide +kernel)
theorem forces_001521 : MaskForcesClause (m := 22) fixedMasks 262144 1040 := by
  exact mask_tree_join 8 forces_001522 forces_002159
theorem forces_000801 : MaskForcesClause (m := 22) fixedMasks 262144 16 := by
  exact mask_tree_join 10 forces_000802 forces_001521

#print axioms forces_000802
#print axioms forces_001522
#print axioms forces_002159
#print axioms forces_001521
#print axioms forces_000801

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000001 : MaskForcesClause (m := 22) fixedMasks 262144 0 := by
  exact mask_tree_join 4 forces_000002 forces_000801
theorem forces_002477 : MaskForcesClause (m := 22) fixedMasks 1296 262144 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.leaf 67) (.pivot 16 (.pivot 3 (.pivot 17 (.leaf 51) (.pivot 9 (.leaf 7) (.pivot 19 (.leaf 122) (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 7 (.pivot 15 (.leaf 13) (.pivot 1 (.leaf 74) (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 97)) (.leaf 140)))) (.pivot 15 (.pivot 1 (.leaf 100) (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 97)) (.leaf 96))) (.leaf 14)))) (.pivot 7 (.pivot 14 (.pivot 0 (.leaf 57) (.pivot 1 (.leaf 74) (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 97)) (.pivot 15 (.leaf 13) (.leaf 120))))) (.leaf 20)) (.pivot 14 (.pivot 0 (.leaf 57) (.pivot 1 (.pivot 11 (.pivot 5 (.leaf 0) (.pivot 15 (.leaf 100) (.leaf 14))) (.leaf 97)) (.leaf 2))) (.leaf 20))))))) (.pivot 19 (.leaf 122) (.pivot 1 (.pivot 0 (.pivot 6 (.leaf 45) (.pivot 14 (.leaf 57) (.pivot 7 (.leaf 74) (.pivot 15 (.leaf 100) (.leaf 10))))) (.pivot 5 (.pivot 7 (.leaf 74) (.pivot 15 (.leaf 100) (.pivot 11 (.leaf 0) (.leaf 43)))) (.pivot 9 (.pivot 17 (.leaf 46) (.leaf 149)) (.pivot 11 (.pivot 15 (.leaf 100) (.pivot 7 (.leaf 74) (.leaf 147))) (.leaf 65))))) (.pivot 9 (.pivot 17 (.leaf 46) (.pivot 0 (.pivot 5 (.pivot 6 (.leaf 45) (.pivot 14 (.leaf 57) (.pivot 7 (.pivot 11 (.leaf 0) (.leaf 127)) (.leaf 126)))) (.leaf 149)) (.pivot 5 (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 13) (.leaf 23)) (.pivot 6 (.leaf 17) (.leaf 2))) (.leaf 16)) (.leaf 149)))) (.pivot 5 (.pivot 0 (.pivot 6 (.leaf 45) (.pivot 14 (.leaf 57) (.pivot 11 (.leaf 0) (.leaf 127)))) (.pivot 7 (.pivot 15 (.leaf 13) (.pivot 14 (.pivot 6 (.leaf 17) (.leaf 6)) (.leaf 15))) (.leaf 8))) (.pivot 15 (.pivot 7 (.leaf 13) (.leaf 8)) (.leaf 140))))))) (.pivot 3 (.pivot 9 (.leaf 7) (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 14 (.pivot 17 (.leaf 21) (.pivot 19 (.leaf 88) (.pivot 5 (.pivot 7 (.pivot 11 (.leaf 0) (.leaf 97)) (.pivot 11 (.leaf 0) (.leaf 97))) (.leaf 110)))) (.leaf 47))) (.pivot 7 (.pivot 5 (.pivot 11 (.leaf 0) (.pivot 17 (.pivot 15 (.leaf 129) (.pivot 1 (.leaf 74) (.leaf 18))) (.leaf 97))) (.pivot 17 (.pivot 15 (.leaf 129) (.pivot 1 (.leaf 74) (.leaf 18))) (.pivot 0 (.pivot 19 (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 74) (.leaf 18))) (.leaf 110)) (.leaf 103)))) (.pivot 1 (.pivot 17 (.pivot 5 (.pivot 15 (.leaf 23) (.pivot 14 (.pivot 0 (.leaf 16) (.leaf 125)) (.leaf 10))) (.pivot 0 (.pivot 14 (.leaf 16) (.pivot 15 (.leaf 23) (.leaf 10))) (.pivot 15 (.leaf 23) (.leaf 125)))) (.pivot 0 (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 97)) (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 14)) (.leaf 20))) (.leaf 103))) (.pivot 17 (.pivot 0 (.pivot 14 (.leaf 16) (.leaf 151)) (.leaf 2)) (.leaf 101)))))) (.pivot 9 (.pivot 17 (.pivot 19 (.leaf 92) (.pivot 1 (.pivot 7 (.leaf 74) (.pivot 15 (.leaf 73) (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 43)) (.leaf 110))) (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 43)) (.leaf 110))))) (.pivot 5 (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 14 (.leaf 20) (.leaf 47))) (.pivot 7 (.pivot 15 (.leaf 14) (.leaf 18)) (.pivot 11 (.leaf 0) (.leaf 152)))) (.leaf 110)))) (.leaf 42)) (.pivot 5 (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 11 (.leaf 0) (.leaf 109))) (.pivot 7 (.pivot 11 (.leaf 0) (.leaf 109)) (.pivot 1 (.pivot 0 (.pivot 11 (.leaf 0) (.leaf 109)) (.leaf 6)) (.leaf 8)))) (.pivot 11 (.pivot 6 (.pivot 19 (.pivot 7 (.pivot 14 (.leaf 88) (.pivot 0 (.leaf 45) (.leaf 47))) (.pivot 14 (.leaf 88) (.pivot 0 (.leaf 45) (.leaf 47)))) (.leaf 110)) (.pivot 7 (.pivot 19 (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 74) (.leaf 18))) (.leaf 110)) (.pivot 17 (.pivot 15 (.pivot 0 (.pivot 1 (.pivot 14 (.leaf 15) (.leaf 66)) (.leaf 8)) (.leaf 6)) (.leaf 37)) (.leaf 42)))) (.leaf 65))))))) 1296 262144 (by decide +kernel)
theorem forces_002792 : MaskForcesClause (m := 22) fixedMasks 1040 262400 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 3 (.leaf 7) (.pivot 17 (.pivot 16 (.pivot 2 (.leaf 75) (.pivot 6 (.pivot 19 (.leaf 92) (.pivot 1 (.pivot 0 (.leaf 45) (.pivot 7 (.leaf 74) (.pivot 15 (.leaf 73) (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 43)) (.leaf 145))))) (.pivot 5 (.pivot 0 (.leaf 45) (.pivot 7 (.pivot 15 (.leaf 14) (.pivot 11 (.leaf 0) (.leaf 146))) (.leaf 3))) (.pivot 15 (.pivot 7 (.leaf 14) (.leaf 3)) (.leaf 140))))) (.pivot 7 (.pivot 15 (.leaf 14) (.pivot 1 (.leaf 74) (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 146)) (.pivot 19 (.leaf 92) (.leaf 140))))) (.pivot 1 (.pivot 5 (.pivot 19 (.leaf 1) (.pivot 15 (.leaf 73) (.pivot 11 (.leaf 0) (.leaf 43)))) (.pivot 15 (.leaf 73) (.pivot 19 (.leaf 92) (.leaf 145)))) (.leaf 3))))) (.pivot 19 (.leaf 92) (.pivot 11 (.pivot 5 (.leaf 0) (.pivot 1 (.pivot 15 (.leaf 73) (.pivot 7 (.leaf 74) (.leaf 13))) (.pivot 2 (.pivot 6 (.pivot 7 (.pivot 15 (.leaf 14) (.leaf 140)) (.leaf 141)) (.pivot 7 (.pivot 15 (.leaf 14) (.leaf 140)) (.leaf 141))) (.leaf 110)))) (.leaf 107)))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 0 (.pivot 6 (.leaf 45) (.pivot 7 (.pivot 15 (.leaf 26) (.pivot 1 (.leaf 74) (.leaf 23))) (.pivot 14 (.leaf 47) (.pivot 1 (.pivot 15 (.leaf 18) (.leaf 10)) (.leaf 126))))) (.pivot 7 (.pivot 15 (.leaf 26) (.pivot 1 (.leaf 74) (.leaf 23))) (.pivot 1 (.pivot 15 (.leaf 18) (.pivot 6 (.pivot 19 (.leaf 1) (.pivot 11 (.leaf 0) (.leaf 43))) (.leaf 60))) (.pivot 6 (.pivot 11 (.leaf 0) (.leaf 154)) (.leaf 2))))) (.pivot 0 (.pivot 1 (.pivot 6 (.leaf 45) (.pivot 15 (.leaf 18) (.pivot 7 (.leaf 74) (.pivot 14 (.leaf 47) (.leaf 10))))) (.pivot 15 (.pivot 7 (.leaf 26) (.pivot 6 (.leaf 45) (.pivot 14 (.leaf 47) (.leaf 126)))) (.leaf 23))) (.pivot 1 (.pivot 7 (.leaf 74) (.pivot 15 (.leaf 18) (.pivot 6 (.pivot 14 (.pivot 19 (.leaf 88) (.leaf 149)) (.leaf 16)) (.leaf 60)))) (.pivot 15 (.pivot 7 (.leaf 26) (.pivot 6 (.pivot 11 (.pivot 14 (.pivot 19 (.leaf 88) (.leaf 149)) (.leaf 16)) (.leaf 154)) (.leaf 2))) (.leaf 23))))) (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 7 (.pivot 19 (.pivot 14 (.leaf 88) (.leaf 16)) (.pivot 11 (.pivot 5 (.leaf 0) (.leaf 149)) (.leaf 107))) (.pivot 1 (.pivot 11 (.pivot 5 (.leaf 0) (.pivot 14 (.pivot 19 (.leaf 88) (.leaf 149)) (.leaf 16))) (.leaf 107)) (.leaf 130)))) (.pivot 7 (.pivot 11 (.pivot 5 (.leaf 0) (.pivot 0 (.pivot 19 (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 74) (.leaf 23))) (.leaf 149)) (.leaf 55))) (.leaf 107)) (.pivot 1 (.pivot 0 (.pivot 11 (.pivot 5 (.leaf 0) (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 13)) (.leaf 17))) (.leaf 107)) (.leaf 55)) (.leaf 130))))) (.pivot 16 (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 45) (.pivot 11 (.leaf 0) (.leaf 156))) (.pivot 7 (.pivot 19 (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 74) (.leaf 23))) (.leaf 149)) (.pivot 15 (.pivot 12 (.pivot 0 (.leaf 45) (.pivot 14 (.pivot 1 (.leaf 94) (.leaf 3)) (.leaf 16))) (.leaf 150)) (.leaf 63)))) (.pivot 7 (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 156)) (.pivot 19 (.pivot 0 (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 74) (.leaf 23))) (.leaf 4)) (.leaf 149))) (.pivot 15 (.pivot 1 (.pivot 5 (.pivot 11 (.leaf 0) (.leaf 156)) (.pivot 0 (.pivot 14 (.leaf 15) (.leaf 24)) (.leaf 4))) (.leaf 3)) (.leaf 63)))) (.leaf 42))))) (.pivot 16 (.pivot 5 (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 7 (.pivot 11 (.leaf 0) (.pivot 15 (.pivot 17 (.pivot 3 (.leaf 129) (.pivot 19 (.leaf 1) (.pivot 2 (.leaf 26) (.leaf 5)))) (.leaf 97)) (.pivot 1 (.leaf 74) (.pivot 3 (.pivot 17 (.pivot 14 (.leaf 21) (.leaf 15)) (.leaf 97)) (.leaf 155))))) (.pivot 17 (.pivot 3 (.pivot 14 (.leaf 21) (.pivot 2 (.leaf 42) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 3)) (.leaf 50)))) (.pivot 1 (.pivot 19 (.leaf 1) (.pivot 11 (.leaf 0) (.pivot 15 (.pivot 2 (.leaf 18) (.leaf 5)) (.leaf 43)))) (.leaf 8))) (.pivot 11 (.leaf 0) (.leaf 97))))) (.pivot 7 (.pivot 11 (.leaf 0) (.pivot 2 (.pivot 15 (.leaf 26) (.pivot 17 (.pivot 3 (.leaf 42) (.pivot 1 (.leaf 74) (.leaf 155))) (.leaf 97))) (.pivot 17 (.pivot 3 (.pivot 15 (.leaf 129) (.pivot 1 (.leaf 74) (.leaf 146))) (.leaf 5)) (.leaf 97)))) (.pivot 2 (.pivot 17 (.pivot 3 (.leaf 42) (.pivot 1 (.pivot 15 (.leaf 18) (.pivot 14 (.pivot 0 (.leaf 47) (.leaf 6)) (.leaf 10))) (.leaf 8))) (.pivot 15 (.pivot 1 (.leaf 18) (.pivot 14 (.pivot 0 (.leaf 47) (.leaf 2)) (.leaf 20))) (.leaf 14))) (.pivot 3 (.pivot 1 (.pivot 17 (.pivot 15 (.leaf 23) (.pivot 14 (.pivot 0 (.leaf 16) (.leaf 4)) (.leaf 10))) (.pivot 14 (.pivot 11 (.leaf 0) (.leaf 97)) (.leaf 20))) (.leaf 3)) (.leaf 5))))) (.pivot 3 (.pivot 17 (.pivot 6 (.pivot 14 (.leaf 21) (.pivot 15 (.pivot 7 (.leaf 129) (.pivot 1 (.leaf 23) (.pivot 2 (.leaf 42) (.leaf 3)))) (.pivot 0 (.leaf 45) (.pivot 1 (.pivot 7 (.leaf 74) (.pivot 2 (.leaf 42) (.leaf 50))) (.leaf 15))))) (.pivot 2 (.leaf 42) (.pivot 0 (.pivot 15 (.pivot 7 (.leaf 129) (.pivot 1 (.leaf 23) (.leaf 3))) (.pivot 1 (.pivot 7 (.leaf 74) (.pivot 14 (.leaf 16) (.leaf 10))) (.pivot 14 (.leaf 16) (.leaf 143)))) (.leaf 4)))) (.pivot 2 (.pivot 7 (.pivot 6 (.pivot 15 (.leaf 26) (.pivot 0 (.leaf 45) (.pivot 1 (.leaf 74) (.pivot 14 (.pivot 19 (.leaf 88) (.leaf 140)) (.leaf 15))))) (.pivot 15 (.leaf 26) (.pivot 0 (.pivot 14 (.leaf 47) (.leaf 20)) (.pivot 1 (.leaf 74) (.leaf 120))))) (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 15 (.pivot 1 (.leaf 18) (.pivot 11 (.pivot 14 (.pivot 19 (.leaf 88) (.leaf 96)) (.leaf 86)) (.leaf 97))) (.leaf 14))) (.pivot 15 (.pivot 1 (.leaf 18) (.pivot 0 (.pivot 14 (.leaf 47) (.leaf 20)) (.leaf 2))) (.leaf 14)))) (.pivot 6 (.pivot 19 (.pivot 7 (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 74) (.leaf 153))) (.pivot 14 (.leaf 88) (.pivot 0 (.leaf 45) (.leaf 93)))) (.leaf 111)) (.pivot 0 (.pivot 1 (.pivot 7 (.leaf 74) (.pivot 15 (.pivot 14 (.leaf 15) (.leaf 20)) (.leaf 14))) (.pivot 15 (.pivot 19 (.pivot 7 (.leaf 32) (.leaf 3)) (.leaf 111)) (.leaf 153))) (.leaf 4))))) (.pivot 2 (.pivot 7 (.pivot 15 (.leaf 26) (.pivot 1 (.leaf 74) (.pivot 11 (.pivot 0 (.pivot 6 (.leaf 45) (.pivot 14 (.leaf 47) (.leaf 19))) (.pivot 6 (.pivot 19 (.pivot 14 (.leaf 88) (.leaf 15)) (.leaf 140)) (.leaf 6))) (.leaf 65)))) (.pivot 1 (.pivot 0 (.pivot 15 (.leaf 18) (.pivot 19 (.pivot 6 (.leaf 45) (.pivot 14 (.leaf 47) (.leaf 10))) (.leaf 147))) (.pivot 15 (.leaf 18) (.pivot 11 (.pivot 6 (.pivot 19 (.pivot 14 (.leaf 88) (.leaf 11)) (.leaf 147)) (.leaf 6)) (.leaf 65)))) (.leaf 8))) (.leaf 5)))) (.pivot 3 (.pivot 17 (.pivot 6 (.pivot 14 (.leaf 21) (.pivot 0 (.leaf 45) (.pivot 7 (.pivot 15 (.leaf 129) (.pivot 1 (.leaf 74) (.leaf 15))) (.pivot 1 (.pivot 15 (.leaf 23) (.leaf 13)) (.leaf 72))))) (.pivot 7 (.pivot 15 (.leaf 129) (.pivot 1 (.leaf 74) (.pivot 0 (.pivot 11 (.pivot 5 (.leaf 0) (.pivot 14 (.leaf 16) (.leaf 17))) (.leaf 107)) (.leaf 115)))) (.pivot 15 (.pivot 1 (.leaf 23) (.pivot 0 (.pivot 11 (.pivot 5 (.leaf 0) (.pivot 14 (.leaf 16) (.leaf 17))) (.leaf 107)) (.leaf 2))) (.leaf 13)))) (.leaf 46)) (.pivot 2 (.pivot 11 (.pivot 5 (.leaf 0) (.pivot 19 (.pivot 6 (.pivot 7 (.pivot 14 (.leaf 88) (.pivot 0 (.leaf 45) (.leaf 62))) (.pivot 14 (.leaf 88) (.pivot 0 (.leaf 45) (.leaf 62)))) (.pivot 7 (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 74) (.leaf 77))) (.pivot 0 (.pivot 15 (.pivot 1 (.pivot 14 (.leaf 15) (.leaf 17)) (.leaf 8)) (.leaf 13)) (.leaf 6)))) (.leaf 108))) (.leaf 107)) (.leaf 5))))) 1040 262400 (by decide +kernel)
theorem forces_002476 : MaskForcesClause (m := 22) fixedMasks 1040 262144 := by
  exact mask_tree_join 8 forces_002477 forces_002792
theorem forces_003430 : MaskForcesClause (m := 22) fixedMasks 272 263168 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 6 (.pivot 3 (.pivot 0 (.leaf 6) (.pivot 2 (.leaf 5) (.pivot 16 (.pivot 15 (.pivot 14 (.leaf 17) (.pivot 7 (.leaf 13) (.pivot 1 (.leaf 77) (.leaf 90)))) (.pivot 7 (.pivot 17 (.leaf 46) (.pivot 1 (.leaf 8) (.pivot 14 (.leaf 17) (.leaf 15)))) (.leaf 33))) (.pivot 7 (.pivot 14 (.pivot 15 (.leaf 10) (.pivot 1 (.leaf 8) (.leaf 18))) (.leaf 47)) (.pivot 1 (.pivot 15 (.pivot 14 (.leaf 19) (.leaf 47)) (.leaf 33)) (.leaf 128)))))) (.pivot 7 (.pivot 0 (.pivot 2 (.leaf 4) (.pivot 16 (.pivot 14 (.leaf 17) (.pivot 15 (.leaf 13) (.pivot 5 (.pivot 1 (.leaf 2) (.pivot 17 (.leaf 46) (.leaf 23))) (.pivot 1 (.leaf 2) (.pivot 17 (.leaf 46) (.leaf 23)))))) (.pivot 17 (.pivot 15 (.leaf 14) (.pivot 1 (.leaf 2) (.leaf 18))) (.leaf 42)))) (.pivot 14 (.pivot 15 (.leaf 10) (.pivot 16 (.leaf 17) (.pivot 2 (.pivot 1 (.leaf 3) (.pivot 17 (.leaf 20) (.leaf 23))) (.pivot 17 (.leaf 20) (.leaf 42))))) (.pivot 17 (.pivot 15 (.leaf 14) (.pivot 16 (.leaf 46) (.pivot 2 (.pivot 1 (.leaf 3) (.leaf 15)) (.leaf 47)))) (.leaf 16)))) (.pivot 17 (.pivot 15 (.pivot 0 (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 46) (.pivot 1 (.leaf 120) (.leaf 128)))) (.pivot 14 (.leaf 20) (.pivot 1 (.pivot 2 (.leaf 153) (.pivot 16 (.leaf 46) (.leaf 47))) (.leaf 90)))) (.leaf 33)) (.pivot 1 (.pivot 15 (.pivot 0 (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 115) (.leaf 42))) (.pivot 14 (.pivot 2 (.leaf 143) (.pivot 16 (.leaf 17) (.leaf 42))) (.leaf 16))) (.leaf 33)) (.leaf 124))))) (.pivot 7 (.pivot 3 (.pivot 2 (.leaf 5) (.pivot 16 (.pivot 14 (.pivot 0 (.leaf 62) (.pivot 15 (.leaf 13) (.pivot 1 (.leaf 8) (.leaf 87)))) (.leaf 25)) (.pivot 0 (.pivot 14 (.pivot 15 (.leaf 11) (.pivot 1 (.leaf 8) (.leaf 18))) (.leaf 25)) (.leaf 85)))) (.pivot 17 (.pivot 14 (.pivot 0 (.pivot 2 (.leaf 93) (.pivot 16 (.leaf 46) (.pivot 15 (.leaf 14) (.pivot 1 (.leaf 86) (.leaf 18))))) (.pivot 15 (.leaf 14) (.pivot 5 (.pivot 16 (.leaf 46) (.pivot 2 (.pivot 1 (.leaf 3) (.leaf 87)) (.leaf 85))) (.pivot 1 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 46) (.leaf 85))) (.leaf 87))))) (.leaf 25)) (.pivot 0 (.pivot 14 (.pivot 16 (.pivot 15 (.leaf 13) (.pivot 1 (.leaf 72) (.leaf 23))) (.pivot 2 (.pivot 15 (.leaf 50) (.pivot 1 (.leaf 3) (.leaf 23))) (.leaf 42))) (.leaf 25)) (.leaf 134)))) (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 16 (.leaf 62) (.pivot 2 (.leaf 5) (.pivot 15 (.pivot 1 (.leaf 15) (.leaf 128)) (.leaf 33)))) (.pivot 15 (.pivot 1 (.leaf 15) (.pivot 17 (.pivot 16 (.leaf 46) (.pivot 2 (.leaf 93) (.leaf 128))) (.leaf 124))) (.leaf 33))) (.pivot 15 (.pivot 1 (.pivot 3 (.pivot 2 (.leaf 5) (.pivot 16 (.leaf 77) (.leaf 85))) (.pivot 17 (.pivot 2 (.leaf 153) (.pivot 16 (.leaf 46) (.leaf 85))) (.leaf 134))) (.leaf 2)) (.leaf 33))) (.leaf 25)))) (.pivot 3 (.pivot 17 (.pivot 6 (.pivot 0 (.pivot 16 (.leaf 55) (.pivot 2 (.leaf 4) (.pivot 7 (.pivot 15 (.leaf 60) (.pivot 1 (.leaf 2) (.leaf 18))) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 128)) (.leaf 33))))) (.pivot 14 (.pivot 7 (.pivot 2 (.leaf 24) (.pivot 16 (.leaf 17) (.pivot 15 (.leaf 10) (.pivot 1 (.leaf 126) (.leaf 18))))) (.pivot 15 (.pivot 2 (.leaf 24) (.pivot 16 (.leaf 17) (.pivot 1 (.leaf 23) (.leaf 128)))) (.leaf 33))) (.pivot 7 (.pivot 16 (.pivot 15 (.leaf 13) (.pivot 1 (.leaf 130) (.leaf 15))) (.pivot 2 (.pivot 15 (.leaf 63) (.pivot 1 (.leaf 3) (.leaf 15))) (.leaf 47))) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 90)) (.leaf 33))))) (.pivot 14 (.pivot 0 (.leaf 16) (.pivot 7 (.pivot 16 (.pivot 15 (.leaf 13) (.pivot 1 (.leaf 130) (.leaf 87))) (.pivot 2 (.pivot 15 (.leaf 63) (.pivot 1 (.leaf 3) (.leaf 87))) (.leaf 85))) (.pivot 15 (.pivot 1 (.leaf 23) (.leaf 2)) (.leaf 33)))) (.leaf 25))) (.leaf 98)) (.pivot 17 (.pivot 5 (.pivot 6 (.pivot 0 (.pivot 2 (.leaf 4) (.pivot 16 (.pivot 15 (.pivot 14 (.leaf 17) (.pivot 7 (.leaf 13) (.pivot 1 (.leaf 115) (.leaf 8)))) (.pivot 7 (.pivot 1 (.leaf 2) (.leaf 81)) (.leaf 33))) (.leaf 68))) (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 17) (.pivot 2 (.pivot 1 (.leaf 143) (.pivot 7 (.leaf 10) (.leaf 8))) (.leaf 68))) (.pivot 7 (.pivot 16 (.leaf 17) (.pivot 2 (.pivot 1 (.leaf 3) (.leaf 81)) (.leaf 68))) (.leaf 33))) (.leaf 69))) (.pivot 14 (.pivot 0 (.pivot 16 (.pivot 15 (.pivot 7 (.leaf 13) (.pivot 1 (.leaf 15) (.leaf 8))) (.pivot 7 (.pivot 1 (.leaf 72) (.leaf 81)) (.leaf 33))) (.pivot 2 (.pivot 15 (.pivot 7 (.leaf 50) (.pivot 1 (.leaf 15) (.leaf 8))) (.pivot 7 (.pivot 1 (.leaf 3) (.leaf 81)) (.leaf 33))) (.leaf 68))) (.leaf 6)) (.leaf 25))) (.pivot 11 (.pivot 19 (.pivot 6 (.pivot 16 (.leaf 133) (.pivot 2 (.pivot 7 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 127) (.leaf 69))) (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 127) (.leaf 69)))) (.leaf 68))) (.pivot 0 (.pivot 16 (.leaf 133) (.pivot 2 (.pivot 7 (.pivot 15 (.leaf 43) (.pivot 1 (.leaf 3) (.leaf 81))) (.pivot 15 (.pivot 1 (.pivot 14 (.leaf 15) (.leaf 25)) (.leaf 8)) (.leaf 33))) (.leaf 68))) (.leaf 6))) (.leaf 9)) (.leaf 40))) (.leaf 98)))) 272 263168 (by decide +kernel)

#print axioms forces_000001
#print axioms forces_002477
#print axioms forces_002792
#print axioms forces_002476
#print axioms forces_003430

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003863 : MaskForcesClause (m := 22) fixedMasks 16 263424 := by
  exact ColourTree.checkMasks_sound (.pivot 16 (.pivot 2 (.pivot 9 (.pivot 6 (.pivot 3 (.pivot 0 (.leaf 6) (.pivot 14 (.leaf 66) (.pivot 7 (.pivot 15 (.leaf 37) (.pivot 1 (.leaf 8) (.leaf 15))) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 90)) (.leaf 33))))) (.pivot 0 (.pivot 7 (.pivot 15 (.leaf 125) (.pivot 1 (.leaf 2) (.pivot 17 (.leaf 103) (.leaf 23)))) (.pivot 15 (.pivot 1 (.leaf 18) (.pivot 17 (.leaf 103) (.leaf 124))) (.leaf 33))) (.pivot 7 (.pivot 14 (.pivot 15 (.leaf 10) (.pivot 1 (.leaf 151) (.pivot 17 (.leaf 20) (.leaf 23)))) (.pivot 17 (.pivot 15 (.leaf 14) (.pivot 1 (.leaf 101) (.leaf 15))) (.leaf 16))) (.pivot 15 (.pivot 1 (.leaf 18) (.pivot 17 (.pivot 14 (.leaf 20) (.leaf 90)) (.leaf 124))) (.leaf 33))))) (.pivot 14 (.pivot 0 (.leaf 47) (.pivot 7 (.pivot 3 (.pivot 15 (.leaf 37) (.pivot 1 (.leaf 8) (.leaf 87))) (.pivot 17 (.pivot 15 (.leaf 14) (.pivot 1 (.leaf 101) (.leaf 87))) (.leaf 134))) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 2)) (.leaf 33)))) (.leaf 25))) (.pivot 17 (.pivot 3 (.leaf 42) (.pivot 5 (.pivot 0 (.pivot 6 (.pivot 15 (.pivot 7 (.leaf 125) (.pivot 1 (.leaf 18) (.leaf 8))) (.pivot 7 (.pivot 1 (.leaf 2) (.leaf 81)) (.leaf 33))) (.pivot 14 (.leaf 47) (.leaf 25))) (.pivot 14 (.pivot 15 (.pivot 6 (.pivot 1 (.leaf 18) (.pivot 7 (.leaf 10) (.leaf 8))) (.leaf 6)) (.pivot 1 (.pivot 7 (.pivot 6 (.leaf 151) (.leaf 6)) (.leaf 33)) (.leaf 81))) (.leaf 69))) (.pivot 11 (.pivot 15 (.pivot 6 (.pivot 14 (.pivot 1 (.leaf 18) (.pivot 7 (.leaf 10) (.leaf 8))) (.pivot 0 (.pivot 7 (.leaf 125) (.pivot 1 (.leaf 18) (.leaf 8))) (.leaf 69))) (.pivot 0 (.pivot 14 (.leaf 47) (.leaf 25)) (.leaf 6))) (.pivot 19 (.pivot 14 (.pivot 6 (.leaf 127) (.pivot 0 (.leaf 47) (.leaf 6))) (.pivot 0 (.pivot 6 (.pivot 1 (.pivot 7 (.leaf 2) (.leaf 33)) (.leaf 81)) (.leaf 25)) (.leaf 69))) (.leaf 9))) (.leaf 40)))) (.leaf 98))) (.pivot 3 (.pivot 0 (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 17 (.pivot 15 (.pivot 14 (.leaf 16) (.pivot 5 (.pivot 7 (.leaf 60) (.pivot 1 (.leaf 23) (.leaf 3))) (.pivot 7 (.leaf 60) (.pivot 1 (.leaf 23) (.leaf 3))))) (.pivot 7 (.pivot 1 (.leaf 2) (.leaf 138)) (.leaf 33))) (.leaf 98))) (.pivot 14 (.pivot 15 (.pivot 9 (.pivot 7 (.leaf 11) (.pivot 1 (.leaf 15) (.leaf 3))) (.pivot 17 (.leaf 16) (.leaf 98))) (.pivot 7 (.pivot 9 (.pivot 1 (.leaf 8) (.leaf 138)) (.pivot 17 (.leaf 16) (.leaf 98))) (.leaf 33))) (.leaf 25))) (.pivot 14 (.pivot 6 (.pivot 15 (.pivot 9 (.pivot 1 (.leaf 19) (.pivot 7 (.leaf 10) (.leaf 3))) (.pivot 17 (.pivot 1 (.leaf 23) (.pivot 7 (.leaf 10) (.leaf 3))) (.leaf 98))) (.pivot 7 (.pivot 9 (.pivot 1 (.leaf 8) (.leaf 138)) (.pivot 17 (.pivot 1 (.leaf 126) (.leaf 138)) (.leaf 98))) (.leaf 33))) (.leaf 4)) (.leaf 91))) (.pivot 17 (.pivot 9 (.pivot 15 (.pivot 6 (.pivot 14 (.leaf 20) (.pivot 0 (.pivot 5 (.pivot 7 (.leaf 14) (.pivot 1 (.leaf 120) (.leaf 3))) (.pivot 7 (.leaf 14) (.pivot 1 (.leaf 120) (.leaf 3)))) (.leaf 91))) (.pivot 0 (.pivot 14 (.pivot 7 (.leaf 14) (.pivot 1 (.leaf 15) (.leaf 3))) (.leaf 25)) (.leaf 4))) (.pivot 7 (.pivot 6 (.pivot 0 (.pivot 1 (.leaf 2) (.leaf 138)) (.pivot 14 (.leaf 20) (.leaf 91))) (.pivot 0 (.pivot 1 (.pivot 14 (.leaf 86) (.leaf 25)) (.leaf 138)) (.leaf 4))) (.leaf 33))) (.leaf 5)) (.leaf 121)))) (.leaf 70)) 16 263424 (by decide +kernel)
theorem forces_003429 : MaskForcesClause (m := 22) fixedMasks 16 263168 := by
  exact mask_tree_join 8 forces_003430 forces_003863
theorem forces_002475 : MaskForcesClause (m := 22) fixedMasks 16 262144 := by
  exact mask_tree_join 10 forces_002476 forces_003429
theorem forces_004149 : MaskForcesClause (m := 22) fixedMasks 256 262160 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 6 (.pivot 9 (.pivot 0 (.leaf 6) (.pivot 14 (.pivot 16 (.leaf 17) (.pivot 2 (.leaf 5) (.leaf 34))) (.leaf 83))) (.pivot 17 (.pivot 2 (.pivot 14 (.leaf 24) (.pivot 0 (.leaf 4) (.leaf 83))) (.pivot 16 (.pivot 0 (.leaf 55) (.pivot 14 (.leaf 17) (.leaf 83))) (.leaf 34))) (.pivot 10 (.pivot 7 (.pivot 19 (.pivot 14 (.leaf 88) (.pivot 0 (.pivot 5 (.leaf 132) (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 2) (.leaf 136)))) (.leaf 83))) (.pivot 5 (.pivot 0 (.pivot 2 (.leaf 4) (.pivot 1 (.leaf 2) (.pivot 15 (.pivot 11 (.leaf 12) (.leaf 97)) (.leaf 136)))) (.pivot 14 (.pivot 15 (.leaf 10) (.pivot 1 (.pivot 2 (.leaf 3) (.pivot 11 (.leaf 22) (.leaf 97))) (.leaf 136))) (.leaf 83))) (.leaf 30))) (.pivot 5 (.pivot 0 (.pivot 11 (.leaf 12) (.leaf 97)) (.pivot 14 (.pivot 16 (.leaf 17) (.pivot 1 (.pivot 11 (.pivot 2 (.leaf 56) (.leaf 34)) (.leaf 97)) (.leaf 76))) (.leaf 83))) (.pivot 19 (.pivot 11 (.pivot 14 (.leaf 88) (.pivot 16 (.leaf 122) (.pivot 1 (.pivot 0 (.pivot 2 (.leaf 4) (.leaf 34)) (.leaf 83)) (.leaf 76)))) (.leaf 28)) (.leaf 30)))) (.leaf 98)))) (.pivot 0 (.pivot 14 (.pivot 9 (.pivot 16 (.leaf 62) (.pivot 2 (.leaf 5) (.leaf 34))) (.pivot 17 (.leaf 16) (.pivot 10 (.pivot 7 (.pivot 15 (.pivot 2 (.leaf 50) (.pivot 16 (.leaf 13) (.leaf 34))) (.pivot 1 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 72) (.leaf 34))) (.leaf 136))) (.pivot 1 (.pivot 15 (.leaf 15) (.leaf 14)) (.leaf 76))) (.leaf 98)))) (.pivot 10 (.pivot 1 (.pivot 9 (.pivot 2 (.leaf 5) (.pivot 5 (.pivot 11 (.leaf 40) (.pivot 19 (.leaf 9) (.leaf 127))) (.pivot 16 (.pivot 19 (.leaf 122) (.leaf 30)) (.leaf 34)))) (.pivot 17 (.pivot 2 (.pivot 7 (.leaf 3) (.pivot 19 (.leaf 119) (.pivot 15 (.leaf 23) (.leaf 10)))) (.pivot 16 (.pivot 19 (.leaf 122) (.pivot 5 (.pivot 7 (.leaf 130) (.pivot 11 (.leaf 123) (.leaf 127))) (.leaf 30))) (.leaf 34))) (.leaf 20))) (.pivot 15 (.pivot 7 (.pivot 19 (.leaf 32) (.pivot 5 (.pivot 11 (.pivot 9 (.leaf 40) (.pivot 17 (.leaf 41) (.leaf 20))) (.leaf 127)) (.leaf 30))) (.leaf 82)) (.leaf 136))) (.leaf 25))) (.pivot 10 (.pivot 11 (.pivot 5 (.pivot 9 (.leaf 40) (.pivot 17 (.pivot 7 (.pivot 15 (.leaf 41) (.pivot 1 (.leaf 22) (.leaf 136))) (.pivot 2 (.leaf 56) (.pivot 16 (.leaf 123) (.leaf 34)))) (.leaf 78))) (.pivot 19 (.pivot 16 (.leaf 122) (.pivot 2 (.pivot 7 (.pivot 15 (.leaf 32) (.pivot 1 (.leaf 3) (.leaf 136))) (.pivot 17 (.leaf 119) (.pivot 9 (.leaf 5) (.leaf 78)))) (.leaf 34))) (.leaf 30))) (.leaf 49)) (.leaf 45)))) (.pivot 9 (.pivot 17 (.pivot 6 (.pivot 16 (.leaf 46) (.pivot 2 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 20) (.leaf 83))) (.leaf 34))) (.pivot 0 (.pivot 14 (.pivot 2 (.leaf 93) (.pivot 16 (.leaf 46) (.leaf 34))) (.pivot 10 (.pivot 19 (.leaf 92) (.pivot 15 (.pivot 16 (.leaf 46) (.pivot 5 (.pivot 2 (.pivot 1 (.leaf 153) (.pivot 7 (.leaf 14) (.leaf 82))) (.leaf 34)) (.leaf 30))) (.pivot 1 (.pivot 5 (.pivot 7 (.pivot 2 (.leaf 3) (.pivot 11 (.leaf 22) (.leaf 127))) (.leaf 10)) (.leaf 30)) (.leaf 136)))) (.leaf 25))) (.pivot 10 (.pivot 19 (.leaf 92) (.pivot 5 (.pivot 7 (.pivot 15 (.leaf 14) (.pivot 1 (.pivot 11 (.leaf 22) (.leaf 49)) (.leaf 136))) (.pivot 15 (.pivot 1 (.pivot 2 (.leaf 153) (.pivot 16 (.leaf 46) (.leaf 34))) (.leaf 2)) (.leaf 148))) (.leaf 30))) (.leaf 45)))) (.leaf 79)) (.pivot 10 (.pivot 11 (.pivot 6 (.pivot 19 (.pivot 14 (.leaf 88) (.pivot 0 (.pivot 7 (.pivot 16 (.leaf 122) (.pivot 2 (.leaf 4) (.leaf 34))) (.pivot 16 (.leaf 122) (.pivot 2 (.leaf 4) (.leaf 34)))) (.leaf 83))) (.pivot 5 (.pivot 0 (.leaf 12) (.pivot 7 (.pivot 2 (.leaf 56) (.pivot 16 (.pivot 14 (.leaf 17) (.leaf 83)) (.leaf 34))) (.pivot 15 (.pivot 2 (.leaf 56) (.pivot 16 (.pivot 14 (.leaf 17) (.leaf 83)) (.leaf 34))) (.leaf 144)))) (.leaf 30))) (.pivot 0 (.pivot 7 (.pivot 19 (.pivot 15 (.leaf 32) (.pivot 16 (.leaf 122) (.pivot 2 (.pivot 1 (.leaf 3) (.leaf 136)) (.leaf 34)))) (.pivot 5 (.pivot 14 (.pivot 2 (.leaf 56) (.pivot 16 (.pivot 1 (.leaf 22) (.pivot 15 (.leaf 13) (.leaf 136))) (.leaf 34))) (.leaf 116)) (.leaf 30))) (.pivot 14 (.pivot 19 (.pivot 16 (.leaf 122) (.pivot 2 (.leaf 89) (.leaf 34))) (.pivot 5 (.pivot 15 (.pivot 1 (.leaf 15) (.leaf 8)) (.leaf 144)) (.leaf 30))) (.leaf 116))) (.leaf 6))) (.leaf 36)) (.leaf 7)))) 256 262160 (by decide +kernel)
theorem forces_004518 : MaskForcesClause (m := 22) fixedMasks 0 262416 := by
  exact ColourTree.checkMasks_sound (.pivot 16 (.pivot 2 (.pivot 3 (.pivot 0 (.pivot 9 (.pivot 6 (.leaf 6) (.pivot 14 (.leaf 47) (.pivot 15 (.pivot 7 (.leaf 37) (.pivot 10 (.pivot 5 (.pivot 1 (.leaf 18) (.leaf 82)) (.pivot 1 (.leaf 18) (.leaf 82))) (.leaf 25))) (.pivot 1 (.pivot 7 (.leaf 8) (.leaf 10)) (.leaf 136))))) (.pivot 17 (.leaf 42) (.pivot 10 (.pivot 15 (.pivot 7 (.pivot 6 (.leaf 125) (.pivot 11 (.pivot 5 (.leaf 31) (.pivot 19 (.leaf 32) (.leaf 30))) (.leaf 97))) (.pivot 1 (.leaf 18) (.leaf 76))) (.pivot 1 (.pivot 6 (.pivot 5 (.pivot 7 (.leaf 2) (.leaf 14)) (.pivot 7 (.leaf 2) (.leaf 14))) (.pivot 14 (.leaf 47) (.leaf 20))) (.leaf 136))) (.leaf 98)))) (.pivot 6 (.pivot 14 (.pivot 9 (.leaf 66) (.pivot 17 (.leaf 42) (.pivot 10 (.pivot 7 (.pivot 15 (.leaf 10) (.pivot 1 (.leaf 151) (.leaf 136))) (.pivot 19 (.leaf 88) (.pivot 1 (.pivot 15 (.leaf 18) (.leaf 14)) (.leaf 76)))) (.leaf 98)))) (.leaf 83)) (.pivot 10 (.pivot 5 (.pivot 9 (.pivot 11 (.leaf 40) (.leaf 49)) (.pivot 17 (.leaf 42) (.leaf 78))) (.pivot 11 (.pivot 15 (.pivot 7 (.pivot 19 (.leaf 32) (.leaf 30)) (.pivot 1 (.leaf 18) (.leaf 2))) (.pivot 1 (.pivot 7 (.pivot 9 (.leaf 8) (.pivot 17 (.leaf 42) (.leaf 78))) (.leaf 148)) (.leaf 136))) (.leaf 12))) (.leaf 45)))) (.pivot 9 (.pivot 17 (.pivot 6 (.pivot 0 (.leaf 103) (.pivot 14 (.leaf 20) (.leaf 83))) (.pivot 0 (.pivot 14 (.leaf 47) (.pivot 10 (.pivot 15 (.pivot 7 (.leaf 14) (.pivot 1 (.leaf 18) (.leaf 82))) (.pivot 1 (.pivot 7 (.leaf 101) (.leaf 10)) (.leaf 136))) (.leaf 25))) (.pivot 10 (.pivot 15 (.pivot 7 (.leaf 14) (.pivot 1 (.leaf 18) (.leaf 2))) (.pivot 1 (.pivot 7 (.leaf 101) (.leaf 148)) (.leaf 136))) (.leaf 45)))) (.leaf 79)) (.pivot 10 (.pivot 11 (.pivot 6 (.pivot 7 (.pivot 15 (.pivot 19 (.leaf 32) (.pivot 5 (.leaf 31) (.leaf 30))) (.pivot 1 (.pivot 5 (.leaf 22) (.pivot 19 (.pivot 14 (.leaf 88) (.pivot 0 (.leaf 2) (.leaf 83))) (.leaf 30))) (.leaf 136))) (.pivot 15 (.pivot 1 (.leaf 18) (.leaf 8)) (.leaf 144))) (.pivot 0 (.pivot 14 (.leaf 47) (.leaf 116)) (.leaf 6))) (.leaf 36)) (.leaf 7)))) (.pivot 10 (.pivot 9 (.pivot 6 (.pivot 5 (.pivot 3 (.pivot 11 (.leaf 40) (.leaf 39)) (.pivot 17 (.pivot 0 (.pivot 7 (.pivot 15 (.leaf 14) (.pivot 1 (.leaf 2) (.leaf 136))) (.pivot 19 (.leaf 92) (.pivot 15 (.pivot 1 (.leaf 120) (.leaf 3)) (.leaf 142)))) (.pivot 14 (.leaf 20) (.leaf 83))) (.leaf 79))) (.pivot 19 (.pivot 11 (.pivot 14 (.leaf 88) (.pivot 7 (.pivot 15 (.leaf 32) (.pivot 0 (.pivot 1 (.leaf 2) (.leaf 136)) (.leaf 83))) (.pivot 15 (.pivot 17 (.leaf 92) (.pivot 3 (.pivot 0 (.leaf 6) (.leaf 83)) (.leaf 79))) (.leaf 142)))) (.leaf 28)) (.leaf 30))) (.pivot 0 (.pivot 14 (.pivot 3 (.pivot 5 (.pivot 11 (.leaf 40) (.leaf 39)) (.pivot 15 (.pivot 7 (.leaf 11) (.pivot 1 (.leaf 15) (.leaf 3))) (.pivot 19 (.pivot 11 (.leaf 137) (.leaf 28)) (.leaf 30)))) (.pivot 17 (.pivot 15 (.pivot 7 (.leaf 14) (.pivot 1 (.leaf 15) (.leaf 3))) (.pivot 1 (.pivot 7 (.leaf 86) (.leaf 142)) (.leaf 136))) (.leaf 79))) (.leaf 84)) (.leaf 4))) (.pivot 3 (.pivot 17 (.pivot 6 (.pivot 5 (.pivot 0 (.pivot 11 (.leaf 12) (.leaf 39)) (.pivot 14 (.pivot 11 (.leaf 117) (.leaf 39)) (.leaf 83))) (.pivot 15 (.pivot 19 (.pivot 7 (.leaf 32) (.pivot 11 (.pivot 14 (.leaf 88) (.pivot 1 (.leaf 23) (.leaf 3))) (.leaf 28))) (.leaf 30)) (.pivot 19 (.pivot 14 (.leaf 88) (.pivot 1 (.pivot 0 (.pivot 7 (.leaf 2) (.leaf 142)) (.leaf 83)) (.leaf 136))) (.leaf 30)))) (.pivot 0 (.pivot 14 (.leaf 16) (.leaf 84)) (.leaf 4))) (.leaf 80)) (.leaf 5))) (.leaf 67))) (.pivot 2 (.pivot 10 (.pivot 3 (.pivot 11 (.pivot 6 (.pivot 5 (.pivot 9 (.leaf 40) (.pivot 0 (.leaf 12) (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 10) (.pivot 1 (.leaf 22) (.leaf 136))) (.pivot 17 (.leaf 117) (.leaf 46))) (.leaf 83)))) (.pivot 19 (.pivot 14 (.leaf 88) (.pivot 7 (.pivot 15 (.leaf 32) (.pivot 0 (.pivot 1 (.leaf 2) (.leaf 136)) (.leaf 83))) (.pivot 0 (.pivot 9 (.leaf 6) (.pivot 1 (.pivot 15 (.pivot 17 (.leaf 23) (.leaf 46)) (.leaf 13)) (.leaf 135))) (.leaf 83)))) (.leaf 30))) (.pivot 0 (.pivot 7 (.pivot 9 (.pivot 5 (.leaf 40) (.pivot 15 (.pivot 19 (.leaf 32) (.leaf 30)) (.pivot 1 (.leaf 8) (.leaf 136)))) (.pivot 15 (.pivot 14 (.pivot 5 (.leaf 44) (.pivot 19 (.leaf 32) (.leaf 30))) (.leaf 17)) (.pivot 14 (.pivot 17 (.leaf 16) (.leaf 46)) (.leaf 17)))) (.pivot 14 (.pivot 9 (.pivot 5 (.leaf 40) (.pivot 19 (.leaf 137) (.leaf 30))) (.pivot 17 (.leaf 16) (.leaf 46))) (.leaf 17))) (.leaf 139))) (.leaf 107)) (.pivot 9 (.pivot 17 (.pivot 6 (.pivot 19 (.leaf 92) (.pivot 11 (.pivot 5 (.pivot 0 (.leaf 12) (.pivot 14 (.leaf 20) (.leaf 83))) (.leaf 30)) (.leaf 107))) (.pivot 0 (.pivot 7 (.pivot 19 (.leaf 92) (.pivot 11 (.pivot 5 (.pivot 1 (.leaf 22) (.pivot 15 (.leaf 14) (.leaf 136))) (.leaf 30)) (.leaf 107))) (.pivot 1 (.pivot 11 (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 13)) (.leaf 17)) (.leaf 107)) (.leaf 135))) (.leaf 139))) (.leaf 79)) (.leaf 131))) (.leaf 70)) (.leaf 34))) 0 262416 (by decide +kernel)

#print axioms forces_003863
#print axioms forces_003429
#print axioms forces_002475
#print axioms forces_004149
#print axioms forces_004518

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_004148 : MaskForcesClause (m := 22) fixedMasks 0 262160 := by
  exact mask_tree_join 8 forces_004149 forces_004518
theorem forces_002474 : MaskForcesClause (m := 22) fixedMasks 0 262144 := by
  exact mask_tree_join 4 forces_002475 forces_004148
theorem forces_000000 : MaskForcesClause (m := 22) fixedMasks 0 0 := by
  exact mask_tree_join 18 forces_000001 forces_002474

#print axioms forces_004148
#print axioms forces_002474
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1792, 1984, 1984, 1536, 1536, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 264, 272, 288, 513, 514, 516, 520, 592, 608, 656, 672, 1025, 1026, 1028, 1032, 1104, 1120, 1168, 1184]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[80, 160, 544, 576, 1056, 1088], [257], [258], [260], [264], [513], [514], [516], [520]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3120, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨525360, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨195, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨390, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨325, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨780, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨585, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1560, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨650, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨525864, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨49344, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨49801, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2145, ⟨[(0,8), (5,8), (0,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98688, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨164480, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨49155, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147465, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨82240, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨98310, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨49738, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨148032, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨148568, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨3234, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨163850, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147788, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨279616, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨99476, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨151640, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨264240, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨411736, ⟨[(4,6), (5,6), (3,8), (4,8), (0,9), (5,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨786480, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨101540, ⟨[(4,6), (5,6), (2,8), (5,8), (1,9), (4,9), (1,10), (2,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558208, ⟨[(4,6), (5,6), (1,9), (4,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨296064, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨327700, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨4632, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨264728, ⟨[(4,6), (5,6), (3,8), (4,8), (3,9), (5,9)], [264]⟩⟩,
  .edge ⟨98956, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨4372, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨264468, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3624, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨167080, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨196620, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨559232, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨51361, ⟨[(0,8), (5,8), (1,9), (5,9), (0,10), (1,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1105, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨197376, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨81925, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4177, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨264273, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨49541, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨197912, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨200984, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨461080, ⟨[(4,6), (5,6), (3,8), (4,8), (2,9), (5,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨794705, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨196937, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3364, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨83217, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨86289, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨346385, ⟨[(4,6), (5,6), (0,8), (4,8), (2,9), (5,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨164041, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨795160, ⟨[(4,6), (5,6), (3,8), (4,8), (3,9), (5,9)], [264]⟩⟩,
  .edge ⟨82697, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨164236, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨268840, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨2600, ⟨[(3,8), (5,8), (3,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨82508, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1300, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨329228, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨280073, ⟨[(0,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨328960, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨268450, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82307, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨165394, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1170, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨198164, ⟨[(2,8), (4,8), (3,9), (4,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨393874, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨99082, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨393809, ⟨[(0,8), (4,8), (0,9), (3,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨393240, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394004, ⟨[(2,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨296458, ⟨[(1,8), (3,8), (3,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨278738, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨278545, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨278868, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨328773, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨148099, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨296003, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541760, ⟨[(4,6), (5,6), (0,9), (4,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨541957, ⟨[(4,6), (5,6), (0,8), (2,8), (2,9), (4,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨279683, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨279813, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨656896, ⟨[(4,6), (5,6), (3,9), (4,9), (3,10), (5,10)], [520]⟩⟩,
  .edge ⟨148229, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨53330, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨313426, ⟨[(4,6), (5,6), (1,8), (4,8), (0,9), (5,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨918178, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (3,9), (3,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨395776, ⟨[(4,6), (5,6), (3,9), (5,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨394752, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨790820, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨99602, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨197254, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨987684, ⟨[(4,6), (5,6), (2,8), (5,8), (3,9), (4,9), (2,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨197189, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791080, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨332300, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨332032, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨329984, ⟨[(4,6), (5,6), (2,9), (5,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨852776, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (3,9), (2,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨330252, ⟨[(4,6), (5,6), (2,8), (3,8), (3,9), (5,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨852004, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨918308, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (3,9), (3,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1056816, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨8289, ⟨[(0,8), (5,8), (0,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨3145776, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98627, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨279128, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [264]⟩⟩,
  .edge ⟨150632, ⟨[(4,6), (5,6), (3,8), (5,8), (0,9), (4,9), (0,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1180940, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨656652, ⟨[(4,6), (5,6), (2,8), (3,8), (2,9), (4,9), (3,10), (5,10)], [260]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164419, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨394508, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨591104, ⟨[(4,6), (5,6), (2,9), (4,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨199976, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨394378, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨98501, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨147658, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨542784, ⟨[(0,9), (5,9), (0,10), (5,10)], [513]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328838, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨165016, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨197002, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨328472, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [264]⟩⟩,
  .edge ⟨525409, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨592128, ⟨[(2,9), (5,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨394313, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨328082, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨294930, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨543241, ⟨[(0,8), (3,8), (3,9), (5,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨296198, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨328017, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨819234, ⟨[(4,6), (5,6), (1,8), (5,8), (1,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨852386, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (2,9), (2,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨295316, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨49478, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295576, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩,
  .edge ⟨819620, ⟨[(4,6), (5,6), (2,8), (5,8), (1,9), (2,9), (1,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨297222, ⟨[(4,6), (5,6), (1,8), (2,8), (2,9), (5,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨819880, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (3,9), (1,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨295121, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨917544, ⟨[(4,6), (5,6), (3,8), (5,8), (3,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨397580, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨82118, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329862, ⟨[(4,6), (5,6), (1,8), (2,8), (1,9), (5,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨164614, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨395402, ⟨[(4,6), (5,6), (1,8), (3,8), (1,9), (5,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨297482, ⟨[(4,6), (5,6), (1,8), (3,8), (3,9), (5,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨395532, ⟨[(4,6), (5,6), (2,8), (3,8), (2,9), (5,9), (3,10), (4,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AmqlAMhJAGwRAB_hAAGFAABEAAIVAACMAAwHAALTAAEGAANjAACeAAlNAAQBAAEWAAaPAATDAAEOAAVXAADWAAXdAAAiAAZfAAAaAAAeAAknAAdXAADWAAfLAAA8AAjDAAifAAEQAAAcAAAsAAC4AAvnAAoXAADWAAqLAAA8AAuBAAtdAACmAAAoAAAYAAC4AAyXAADWABYNAA1BAAEWABBPAA4dAAAiAA8TAA7jAABcAAAgABALAA_nAAA8AAESAABQABPTABIfABFdAAAiABHjAABcAAAgABKdAAAiABOLABNnAAA8AABAAABYABXLABUfABTDAAEQAAAQABWnAAA8AABAAABQABwLABbnAAA8ABvdABoPABfBAACmABnTABiDAAEOABkfAAAaABmjAABcAAAuAAAMABufABrBAACmABtDAAEQAAAEAABAAACwAB-TAB9BAB0dAACmAB4PAB3jAABcAADqAB8fAB7DAAEQAAAsAAAUAAAYAABQAD_FACCVAACGACuTACFHAAAKACHjAACgACNNACKBAAAIACMdAACoAAAgAClLACafACRnAAA8ACZdACUDAAEQACWBAACmACYPAAEcAAAEAACwACcnAAA8ACkPACfXAAA4ACjdACiDAAAGAAAuAACwAABAACrBACodAACmACqXAABOAADqACtXAABOAAAYADQNACxBAAAIACzdAACoADBHAC2jAACeAC8fAC5DAAEQAC7PAAEcAACsADAPAC_DAAAGAAAeAAAcADNLADIfADFnAAA8ADHXAAA4AAESADMPADLDAAAGAAAeAAAWADPXAABOAABQADoLADTnAAA8ADVXAAA4ADndADgPADZfAAEcADfjADcHAACeADeBAACmAAAMAAC4ADmfADjBAACmADlDAAEQAAAEAABAAACwAD8HADrjAACeADvBADudAACmAAAoAD3PAD2nADzfAAEcAD1DAAAGAADwAAC4AD7fAD6DAAEQAAAEAAAcAD-XAABOAABQAFHHAEiTAEDVAAAOAEFXAABIAELNAEIBAAAMAEKdAADoAABeAERPAEOfAAEgAEQDAAAQAAAkAEdfAEUDAAEQAEcLAEXnAAA8AEbdAEaBAACmAAAEAACwAAAsAEhnAEgLAAA8AAA-AABAAEkjAACeAFCNAEzBAEoVAABaAEufAErDAAEQAEtPAAEoAADKAEyPAExDAAAEAAAkAAAcAFBdAE2VAAAyAE8fAE5DAAEQAE7PAAAUAADKAFAPAE_DAACkAAAkAAAcAABeAFGBAFFdAACmAAAoAADOAF7BAFmNAFLVAABaAFfLAFOXAAAYAFYfAFRDAAEQAFTPAAEoAFXTAFWjAACcAABUAAAQAFcPAFbDAAAEAAAkAFenAAA8AABAAFjTAFijAACcAABUAFlXAABiAABQAFodAACmAF6TAF5jAFsVAADEAF0PAFznAFwDAACYAFyfAAAcAAAkAACwAF4fAF3DAAEQAAEuAAAUAABUAACEAGbTAGajAF_VAADEAGNfAGCDAAEQAGGNAGFdAAAoAABeAGKLAGJPAAAcAAAEAGMPAAAcAAAEAGRPAGQDAACYAAAkAGZNAGUXAADCAGYLAGXnAAA8AABAAAA-AAD6AABUAGvNAGudAGjfAGgDAAEQAGiPAAAUAAAQAGtPAGmVAAAyAGqLAGpDAACkAAAkAGsDAACkAAAkAABKAABeAAAMAJKHAIFTAG0VAAAOAG2XAABIAHgNAG5BAAAMAHJPAG8dAADoAHEnAG_LAAA8AHBfAAEgAHDDAAAQAAAeAHIhAHHFAABEAACyAAD0AHXnAHMLAAA8AHOdAADoAHWFAHRhAABEAHVDAHUfAAEQAAAaAAAsAABwAHffAHehAHbFAABEAHdDAAEQAAAGAAD0AABAAH2nAHjLAAA8AH1BAHuPAHnfAAEgAHtFAHqhAABEAHsdAACmAAAiAABwAH0FAHxhAABEAHzdAACmAAAiAABwAAAYAIEdAH5BAACmAH_PAH-hAH9FAABEAAAIAAD0AIDhAICFAABEAAAIAAD0AACwAIHjAACeAJBNAIgBAILVAABaAIfnAIOLAAA8AIYPAIRfAAEoAITDAAAEAIXFAIWhAABEAABcAAEyAIefAIbDAAEQAIdXAABiAAAsAAAcAAC4AI8dAIjVAAAyAI7nAIwfAInDAAEQAIpLAAA8AIrPAAAUAIvFAIuXAAD-AAAsAAAGAI6hAIzLAAA8AI1FAABEAI5DAI4PAACkAAAcAAEyAABcAAC4AJAFAI_hAABEAABcAAC6AJJhAJEFAABEAJIBAJHdAACmAAAoAAAIAABcALENAJxBAJOVAABaAJQXAABiAJiLAJTnAAA8AJhhAJWFAABEAJcPAJbjAJaTAACcAAAKAADuAJgfAJfDAAEQAAAGAABAAAD0AJwTAJljAACcAJrPAJqFAJphAABEAAD2AABwAJvfAJuDAAEQAAAsAABSAABQAKndAJ0VAAAyAKEDAJ3fAAEQAJ5PAACkAKDnAJ8LAAA8AJ-XAAD-AKCTAKBjAAAoAABSAABQAABAAKaTAKHjAAAoAKTFAKKhAABEAKSnAKNLAAA8AKRPAKQXAAD-AAD2AAEEAAD0AKZPAKYnAKXfAAAUAAAuAADuAAAGAKmFAKhLAKehAABEAKgnAAA8AAD0AKlXAKknAAD-AAASAABQAAAKAK_TAK-jAKrVAADEAKxPAKuDAACYAKwfAAAcAAAeAK5fAK0DAAEQAK4FAK3hAABEAACQAAAGAK9FAK8hAABEAAAaAABkAAAgALDhALCFAABEAAAKAAB8AMYTAMLjALIVAADEALoPALZLALMnAAA8ALOXAAA4ALYdALXhALSDAACYALUBAACmALWFAABEAAAIAAD0AACwALlBALcdAACmALkhALfDAACYALhXAADCALjFAABEAABwAAAiALnXAADCAAAYAMAnALrLAAA8AL3BALudAACmAL2fALxDAAEQAL1FAL0XAADCAAAsAAAGAAAUAL_FAL-DAL7fAAEQAL9XAADCAAAYAAAEAAAIAMKdAMDBAACmAMJLAMIfAMHDAAEQAAAEAABAAAEIAACwAMTFAMOhAABEAMSBAMRdAACmAAAiAABuAMXdAMWBAACmAAAIAAAwAMgBAMbdAACmAMfhAMeFAABEAAAKAAAiAAAMAXxVARARAMlhAACMAOhFANWHAMpjAADyAMrTAAAKAM9fAMuPAABCAM2NAMxBAAAIAMzDAAEUAM1dAAAyAACsAM6BAM5dAAC2AAAoAM8DAAEUAAAEANHNANABAAAIANCdAAAyANGPANFDAAAGAAAeAAAcANVdANKBAAC2ANQLANPPANODAAAGAADwAAAcANUPANTDAAAGAADwAAAcAAAoAN0BANZdAAC2ANbNAAAIANnfANePAABCANkTANhjAADEANjDAAEUAAD8ANmDAAEUAAAQANvTANqjAADEANuDANtPAAAGAAAUAAAuANzDANyPAAAGAAAUAAAmAOKNAN3dAAAyAOBfAN6PAABCAN-TAN9jAADEAAAgAOADAAEUAAAQAOFTAOEjAADEAAAgAOJPAOIDAAAGAAAeAAAWAOgTAONjAADEAOTfAOQPAABCAOSDAAEUAAAEAOfdAOaLAOZPAOYDAAAGAAAuAAB4AOePAOdDAAAGAAAuAAB4AAAgAAAMAPvTAOkjAADEAPuHAPNLAOoXAABQAO6fAOrnAAASAO1dAOuBAACKAOwNAAAyAOyDAACiAO0PAABCAAAEAO5NAO4BAAAMAABeAAD-APANAO9BAAAMAO_dAAAyAABeAPIdAPDBAACKAPHPAPGDAAAQAAAkAAD6APMDAPLPAAAQAAAUAAAkAPfBAPQdAACKAPYfAPTDAACiAPVPAABCAPXNAAAMAAEuAPaNAAAMAPeDAPdPAAAQAAAUAAAkAPjNAPidAAAyAABeAPpfAPmPAABCAPoDAACiAAAEAPtPAPsDAAAQAAAkAAD6AABUAQHNAPydAAAyAQGBAP5PAP2fAABCAP4DAAAEAAAkAQBHAP8jAAEMAQAfAP_DAACuAADKAAAcAQFfAQEDAACuAAAQAABKAABeAQxHAQiBAQTPAQMfAABCAQSDAQPjAAD4AQRdAAC0AAAoAAAkAQbdAQWjAAAgAQafAQZDAAAeAADKAAAcAQhfAQgDAQfjAAAuAAAoAAEuAAAUAQqPAQlfAABCAQpDAQojAAD4AADOAAAkAQwfAQvDAQujAAAuAADOAAAEAAD6AQ_BAQ-dAQ5PAQ2fAABCAQ4DAAC0AAAkAQ9fAQ8DAAAeAAAQAABKAACEAAAMAUCTASxHAREjAADEARsLARHXAABQARJnAAASARdNARMBAAAMARchARPFAACIARXPARSfAABCARUDAAAQARWdAAAyAAAeARbfARaDAACiAAAGAABWAAEKARrhARgFAACIARmPARlBARkdAACKAAD-AAAIARqBARpdAACKAAD-AAAIAAEKASKNARvdAAAyARxBAAAMAR_hAR0FAACIAR6fAR3PAABCAR5DAACiAAAGAR-PAR9DAAAQAAAeAABkASFfASCPAABCASEDAACiAACQASJPASIDAAAQAAAeAAAaASgBASNdAACKASXfASQPAABCASWhASTFAACIASVDAACiAAAGAAAiASfhASaFAACIASeDASdPAAAQAAAUAAEeAAAiASwFASjhAACIASpfASmPAABCASoDAACiAAAEASvdASuPAStDAAAQAADmAAAaAAAiAAAIASzjAADEATLNAS2dAAAyATKBAS9PAS6fAABCAS8DAAAEAAAuATFhATAFAACqATEfATDDAACuAAAGAAB-ATJfATIDAACuAAEEAAAaAAAgATzBATgdATTPATQfAABCATSDAAC0AAAuATbhATWFAABeATafATZDAAAeAAAGAAB-ATffATeDAAAeAAEEAAAaATqPATjfAABCATpFATohATnDAAEAAAAuAAAiAAAwATyFATxhATwfATvDAAAkAAD8AAAUAAAiAAAwAUBhAUAFAT7PAT4fAABCAT6DAAEAAAAuAT_fAT-DAAAkAAAEAAB4AAAIAABuAVyNAUtPAUGdAAAyAUYBAUJfAABCAULDAAAEAUTHAUOjAAEMAUSFAURhAACqAABcAAEyAUXFAUWhAACqAACaAAAKAUkHAUbfAABCAUjDAUejAAD4AUihAUhFAAEAAAC6AABcAAAeAUshAUrFAUofAABCAUqDAAEAAAAeAAAKAAB8AVdHAVAjAUxBAAEMAUzdAAAyAU7hAU2FAABUAU6fAU5DAAAuAAAGAABkAU_fAU-DAAAuAACQAAAaAVCdAAAyAVUBAVTfAVMLAVHDAACuAVLFAVKhAACqAABcAAAGAVShAVPFAACqAVRDAACuAAAGAABcAAAcAVcFAVbhAVafAVZDAAAkAACsAAAcAABcAAC6AVxFAVohAVhBAACqAVjdAAAyAVnfAVmDAAAkAAAQAAAWAVqdAAAyAVwBAVvfAVuDAACuAAAQAAAaAAB8AAAKAXMHAWZPAWGjAV3DAAD4AV5fAABCAWBBAV8dAAAgAWAFAV_hAABUAAAiAAEeAWFFAWEhAABUAADmAAAIAWIfAABCAWSBAWRdAWMDAAC0AWQFAWPhAABeAABcAAEyAAAoAWYFAWXhAWWDAAEAAADwAABcAAAIAWzBAWmdAWdjAAAgAWlfAWkhAWhFAABeAWjDAAAeAAAGAABcAAAcAWyfAWxhAWsFAWrjAABUAAAoAWwDAWvjAAAuAAAoAAAGAAAiAAAUAXLFAW8hAW3jAABUAW7fAW6DAAAkAAAEAAAcAXKdAXJfAXELAXDDAXCjAAAuAABcAAAEAXIDAXHjAAAuAABcAAAEAAAaAAAiAAAIAXwBAXvFAXehAXXPAXSDAAEAAXUfAABCAXWdAABeAAAmAXZdAABeAXdfAXcDAAAkAAAQAAAUAXofAXhPAABCAXnjAXmDAXldAAAeAAAiAAAQAABcAXudAXtPAXsDAAC0AACaAAAaAAAiAAAKAAAMAhvRAdYTAZFhAYYHAX3FAAAKAX5XAADWAYXLAX8nAADYAYMNAYHPAYABAAAMAYCfAAAaAYEDAAAQAYGdAAAiAAAeAYLfAYKDAACaAACUAABAAYSPAYRdAYQBAAB8AABaAACwAYWdAYVBAAB8AABaAACwAAAAAYajAABcAY2NAYpPAYefAAAaAYoDAYhBAAAEAYjXAADWAYnLAYmdAAAiAAAgAAAAAAAuAY1fAY0DAYtBAADmAYvXAADWAYzLAYydAAAiAAAgAAAAAACUAAECAZEdAZDBAY-PAY7DAACQAY9fAAAaAAAuAZCfAZBDAAAeAACUAAECAABaAAAqAbpLAZ0HAZJFAAAKAZhPAZMDAAAQAZYBAZXfAZQXAACCAZSNAAAMAZUnAAEmAZWdAAAWAACwAAAkAZgfAZbnAAEmAZfNAZedAAAUAABeAABaAAAkAZzfAZyDAZlXAACCAZtBAZoNAAAMAZqnAAEYAZsdAAAeAACwAZxNAZwdAAAmAABeAABaAACUAAA0AbCjAaVFAaINAZ5BAAAIAaBDAZ8fAAEyAZ-nAADeAaAPAAAGAABAAaHPAaEfAAAcAaGdAAAoAAAeAACUAaKnAADeAaQPAaPdAaOBAAC6AABaAACwAaUfAaTDAAEyAACUAABAAatPAagNAaZfAAAcAafDAacBAAAEAaedAAAoAABeAAAkAasBAajfAAAcAarDAamXAADCAaodAACsAaqnAADAAACwAAAkAABaAa3NAa2fAazBAayDAADwAACUAa1dAAAoAABeAAA0AbBfAbABAa_DAa8dAAAeAa-nAAEYAACwAACUAABaAAA0AbWNAbVFAbGBAAAIAbQfAbLDAbKdAAEeAAAgAbPPAbOdAAAUAAAgAACUAbUPAbTDAAAGAAAuAAECAABUAbodAbhfAbgBAbbDAAAeAbfPAbeFAABkAABUAACUAABaAbnPAbmDAblFAAAGAABUAAAuAAECAAAqAcnNAcSPAb9FAbuHAAAKAbwDAAAGAb2jAbzdAAAoAb1XAADCAAAAAb8fAb5dAAAUAb7BAAAIAAAgAAAuAcHjAcAfAAAcAcGDAcDdAAAoAcFBAAAEAABeAAAkAcRHAcKDAAAQAcQfAcNdAAAUAcPBAAAMAABeAAAkAABUAcmXAcdFAcWjAADCAcYHAAAKAccfAcbDAAEkAACUAAECAclfAcgjAADCAckHAcjDAAE2AACUAABUAAA0AAAAAdXBAdCPActjAcsXAADCAAAAAc5HAcwDAAAQAc4nAc3XAc0fAABWAc2FAAAKAAAkAAAAAAACAdBdAdAFAc9fAABkAc_DAAAGAAAuAABUAAAqAdWXAdNfAdMDAdHHAAE2AdJjAADCAdLdAAAeAAAqAACUAdPjAADCAdVHAdUnAdTFAAAKAAA0AAACAAECAAAAAABaAhuHAgZjAeSFAddhAABUAd5NAdsPAdhfAAB-AdjDAAAGAdpLAdmBAAAIAdodAAAwAAAeAdrXAAE4AAAAAd2LAdvnAAEqAdxBAAAIAd1fAd0DAAAuAACUAABAAd4XAAE4AAAAAeNLAeGPAd9fAAB-Ad_ZAAEsAeFBAeCdAAAgAeEDAAAGAAC8AABaAeInAAEqAeMfAeLDAAAuAACUAABAAeRBAeQXAAE4AAAAAABaAfGhAevNAeiPAeXDAAEEAeZBAABuAebXAADWAehLAeedAAAiAegfAAAaAAAeAAAAAekXAADWAeuLAenBAABuAepnAAEqAetfAesDAAAuAACUAABAAAAAAfFBAe8PAezDAAEEAe1XAADWAe7LAe4dAAAgAe6nAAEqAACwAAAAAfCnAe_XAADWAfBLAAEqAAAAAfEdAAAgAACwAABaAf0LAfhBAfWDAfLfAAAuAfVPAfONAAAEAfQXAAE0AfSdAAAgAfUnAAEqAACwAAA0AfgPAfffAfaNAAB4AfcdAAAgAfenAAEqAACwAAAkAACUAfrDAfkfAAAuAfqPAfpNAfodAAD8AABeAABaAAA0AfzNAfyfAfxPAfwdAAAUAABeAACUAAAkAABaAgKBAgFPAf8DAf5NAAAEAf7XAAE0AAAAAgEfAf_NAAB4AgDnAgCXAABWAAAAAAACAAAkAgJfAgIDAAAuAACUAAA0AgYNAgTPAgSdAgPDAAD8AgRfAAAUAAAkAABeAgXfAgWDAAAuAACUAAA0AABaAgzhAgynAgdXAADWAgxLAgsDAghFAADcAgnNAgkPAAEaAgmfAAEYAAAcAgpPAAEaAgrfAAEYAAAcAgwfAgvPAAAaAACUAACSAAAAAAC4AhtFAhQNAhFPAg4DAAAGAg-LAg9fAg8nAAEiAAC4AACSAhEnAhDfAhCXAABWAAAAAACSAAACAhPfAhODAhLLAhKnAAEYAAC4AhNXAAEkAAAAAACUAAAcAhsnAhhDAhYLAhVfAAEYAhXPAAAGAAAcAhgBAhbPAAAGAhffAheXAAEkAAAAAAAcAABaAhrBAhqPAhpfAhmLAAEiAhoXAABWAAAAAACSAACUAABaAAC4AACWAAAOAmpFAkghAjNHAioTAiXLAh2XAACCAiKNAiDPAh6jAABUAh8fAABKAh-BAAAMAiADAAAQAiCdAACEAAAeAiFnAADcAiJfAiIDAAAkAACUAABAAiMnAADcAiSPAiRdAiQBAABeAABaAACwAiWdAiVBAABeAABaAACwAijNAigPAibDAAAQAidBAAAMAifXAADaAAAAAiiXAADaAAAAAinBAimXAADaAAAAAABaAiqjAABUAjMnAi7DAiuLAADcAi2NAizPAiyXAAEwAAAAAi1fAAAkAAAcAi6BAi5dAABeAAAoAABaAjLPAjKfAjDNAjALAADcAjCXAABWAAAAAjJBAjGLAADcAjIXAABWAAAAAABaAACSAACUAAC4AkfTAkONAj1PAjYDAjTjAADKAjVBAAAEAjXdAAEuAAAgAjkjAjbBAADOAjhLAjedAAAoAjgfAAAcAAAeAjjXAADCAAAAAjuLAjpBAjofAAD6AAAuAjtdAjsfAAAUAAAuAAAgAj0fAjxdAAAUAjzBAAD6AAAgAAAuAkFLAkAjAj5BAADOAj7nAADcAj_fAj-DAAAkAACUAABAAkEfAkDDAAAkAACUAAECAkNXAkIjAADCAkMfAkLDAAAkAACUAAECAAAAAkeBAkRdAABeAkdjAkcnAkVLAADcAkZPAkYXAADCAAAAAkbXAADCAAAAAACwAAAqAABaAAAOAlyHAlxnAlUDAk7TAkqLAknfAAEYAkpPAAAQAAAaAk0BAktPAAAQAkzfAkwdAAAeAkyNAAAMAAAiAAAaAk6NAk5dAk4XAAD-AAAAAAByAABaAlTjAlIBAk_LAAEqAlBdAAAgAlFPAlENAAAEAAAiAlHfAAAuAAAaAlKLAAEqAlSNAlRdAlOPAAD8AlQXAAD-AAAAAAByAABaAABcAloBAlhLAleTAlZXAACCAldfAlcPAAEmAACUAADIAlgjAAEqAABcAlnPAlmfAllXAABWAAAAAADIAACUAlwNAlvdAluPAltfAAAUAADIAACUAAByAABaAAD0AmojAmnTAmmnAmRNAmEPAl5dAAAoAmDBAl8DAAAEAl-XAADCAmCLAmBfAAAcAADIAAAAAAByAmGdAAAoAmQBAmPDAmMLAmLfAADwAAAaAmOXAADCAAAAAACUAAByAmlBAmcPAmVfAAAcAmbDAmYLAADAAmaXAADCAAAAAADIAmkfAmjDAmgLAAEYAmiXAADCAAAAAACUAAAaAABaAAD0AAAOAABmAACGBA0JA1lVAroRAmvFAACGAo5hAnoHAmzjAABmAm1TAAAOAm3nAAD0AnNNAm6BAABaAnEPAm9fAAAaAm_DAACUAnDLAnCXAAAAAADCAAEYAnMfAnHDAADIAnLLAnKXAAAAAADCAADAAAAcAnbPAnadAnRBAAByAnTDAACUAnXLAnWXAAAAAADCAnZfAAAaAADwAAAoAnndAneBAAByAnmDAnlXAniLAAAAAnkfAADIAAAcAADCAAAEAAAoAnqnAAD0AoIDAn1BAnuNAABaAnwdAAByAnyPAACUAn0fAADIAAAUAn9LAn4PAACUAn6fAADIAn8XAAAAAABWAoBTAoAjAABcAAEqAoHXAoEfAADIAoGPAACUAAEmAACCAoiTAoLjAABcAoXBAoWLAoPNAABaAoRdAAByAoVPAoUXAAAAAAD-AAD8AAEqAohLAogdAodPAocfAAAaAAAuAofNAAAiAAAEAAAgAAEqAo0LAorBAomNAABaAoodAAByAoqXAAAAAAD-AozPAoufAAAaAoydAoxNAAAiAAAMAAAeAAAQAo4fAo3PAAAaAAAQAAEYAqNHAo8TAAAOApONAo_BAABaApNdApCjAAAqApEnAACwApMLApJPApIXAAAAAADCApLXAAAAAADCAADcAABeApoPApZLApSXAAAAApYjApVfAAECApXDAACUAAAkAADCApfjApcfAAECApeDAACUAAAkApnBApmnApjfAABAAplDAACUAAAkAADcAADOAqGDAp7jApyLAptfAAAuApxdApwBAAAgAAD6AAAUAp4BAp1dAAAgAp3fAAAuAAAUAp6fAAAuAAD6AqFBAqALAp_XAAAAAADCAqEdAqDfAAAeAAAcAAAoAADOAqMjAqLBAqKdAAAgAAEuAAAEAADKAqzTAqyjAqRnAAC4AqjDAqUPAACUAqWfAACSAqeNAqZBAABaAqdLAqcXAAAAAABWAADcAqiLAqhXAAAAAABWAADcAqxLAqqNAqnBAABaAqpdAAAoAABeAquPAqtfAAAcAAAkAqwXAAAAAAEwAADcAABUArFLAq6NAq3BAABaAq5XAAAAAADaAq-PAq9XAAAAAADaArEDArDBArCXAAAAAADaAAAMAAAQArnXArUNArTnArOPArLdAACwArNBAABaAABeArQdAACwArSBAABaAABeAADcArcPArbnArYfAABAAraDAACUAAAkAADcArmjArlfArkBArjDAridAAAeAACEAAAQAAAMAABKAABUAACCAwATArrHAAAOAtBjAsohArvFAACWAsNNArynAAC4Ar-DAr1BAABaAr3PAACUAr5fAACSAr9LAr8XAAAAAABWAAEiAsILAsBBAABaAsHPAsEfAAAcAsGXAAAAAAEkAAAGAsMfAsLPAAAcAAAGAAEYAsZPAsQfAAAcAsSDAACUAsWLAsVXAAAAAAEkAsYnAAC4AAEYAsnDAsiLAsdnAAACAsffAACSAshXAAAAAABWAskfAACSAsmnAAC4AAEiAAAGAsqnAAC4AtAXAstLAAAAAszDAswfAACSAsyPAACUAAAaAs_FAs6NAs5PAs4fAAAcAAEYAAEaAs-PAs9fAAAcAAEYAAEaAADcAADWAvJFAuWhAtpLAtUBAtHNAABaAtNPAtKfAAA0AtMDAACUAAAuAtPdAABeAtTDAtSfAAAkAAAUAAD8AtaPAtXfAAA0AtZDAACUAAAuAtkDAtdfAAAkAtjNAtgnAAACAtiXAAAAAABWAAB4AtoNAtnXAAAAAAE0AAAEAt9BAt0DAttNAABaAtvfAAAkAtxPAACUAtzdAABeAAAUAt8fAt3PAAA0At5NAABaAt7dAABeAAD8AAAuAuJDAuAPAACUAuCfAAAkAuINAuHdAuGnAACwAAEqAAAgAAB4AuVfAuMPAAA0AuUNAuTXAuSdAuRnAACwAAEqAAAgAAE0AAAEAAAuAuuNAuZBAABaAujPAuenAuddAACwAAAgAuiXAuhLAAAAAAEqAADWAutDAusXAunLAAAAAurdAuqnAACwAAEqAAAgAADWAAEEAu8PAu7XAuyLAAAAAu6BAu5nAu2fAABAAu4DAACUAAAuAAEqAABuAADWAvIDAvHBAvGXAvBLAAAAAvFdAvEfAAAeAAAaAAAiAADWAABuAAEEAv_hAvkNAvRLAvOBAABaAvQXAAAAAAE4AvZPAvYnAvVfAABAAvXDAACUAAAuAAEqAvjfAviZAvdBAABaAvhdAvgDAAC8AAAGAAAgAAEsAAB-AvyPAvpLAvoXAAAAAAE4AvxnAvwBAvtfAABAAvvDAACUAAAuAAAIAAEqAv-fAv9DAv4LAv3XAAAAAAE4Av8BAv7dAAAeAAAwAAAIAAAGAAB-AABUA0UhAxxLAw0NAwFBAABaAwbPAwIXAAAAAwSfAwRjAwMHAAECAwOnAAACAwQFAAA0AAAKAADCAwUDAACUAwaHAwZjAwYdAAAqAAAeAADCAAE2AwxjAwmHAwfdAAAqAwhFAABUAwlfAwkDAAAuAAAGAABkAwwDAwpnAAACAwrXAAAAAwvfAwuFAAAkAAAKAABWAAAQAwzXAAAAAADCAxKPAw3XAAAAAxBFAw6fAAA0AxAjAw9HAABUAw_DAACUAAE2AADCAxJjAxIHAxFfAAECAxHDAACUAAEkAAAKAADCAxgFAxXjAxOHAABUAxWDAxRfAAAkAxVdAxUBAABeAAAMAAAUAAAQAxffAxaDAAAkAxedAxdBAABeAAAEAAAoAAAcAxwHAxvDAxqjAxlfAAAuAxpdAxoBAAAgAAAIAAAUAxudAxtXAAAAAADCAAAoAAAGAAAKAznHAyajAyHNAx2dAAAqAx-fAx5PAAECAx7DAAAuAx9FAABUAAAGAyABAABaAyGDAyDPAACUAyFFAABUAABkAAAeAyJFAABUAyZBAyQfAyNPAAECAyPDAAAuAAAGAyWDAyTPAACUAyVdAAAgAAAUAyYdAAAgAAEeAAAIAzIFAyxPAyoNAyffAAA0AyhBAABaAyjDAACUAyndAymnAACwAAEYAAAeAyqfAAA0AyuBAytdAABeAAAoAywDAACUAADwAy_NAy0BAABaAy-fAy3DAAAkAy9XAy8dAy7nAACwAADAAACsAADCAAAcAzHfAzCDAAAkAzGBAzFdAABeAAAoAAAEAAAcAzWNAzVnAzQPAzNfAABAAzPDAACUAAEyAzSdAACwAzUBAABaAAC6AADeAzmBAzfDAzaPAACUAzefAzddAAAeAAAoAAAcAzlfAzknAzjPAABAAAAGAADeAAEyAAAIA0TFAz8PAzrfAAA0AztDAACUAz7XAz0BAzxNAABaAzzdAABeAAAmAz6NAz5nAz4dAACwAAAeAAEYAAAMAACCA0SDA0HBA0AfAAAkA0GnA0DNAABaA0FdAABeAAAUAAEmA0JfAAAkA0RXA0QNA0PnA0OdAACwAAAWAAEmAAAMAACCAAAQAAAKA1CHA1BjA0mNA0ZdAAAqA0bBAABaA0hPA0efAAECA0gDAACUAAAeA0lDA0kfAAAuAAAaAACQA00PA0pfAAECA0rDAACUA0zBA0yXA0vLAAAAA0xdAAAgAAAiAADWAADmA1AfA03DAAAuA0_BA0-XA07LAAAAA09dAAAgAAAiAADWAAAEAAAaAABcA1kFA1jXA1GLAAAAA1inA1TNA1OPA1LdAACwA1NBAABaAAB8A1QdAACwA1SBAABaAAB8A1ZPA1WfAABAA1YDAACUAACaA1hBA1gfA1fDA1edAAAeAAAiAAAQAAAaAAAMAADYAADWAAAKA8XRA5WTA3nNA2OHA1rBAAAMA1tFAAAKA1_hA12fA1xdAAAiA1zPAAAaA11DAACaAAC0A1-PA15jAABcA17DAAAQA19dAAAiAAAeAABCA2HPA2GdA2DfAAAUA2FDAAAQAAAkAABeA2NDA2MfA2LdAAAmAABeAABCAAEAA3CPA2pBA2SFAAAIA2ihA2VdAAAiA2XfAAAaA2dLA2aDAAAEA2cjAABcAAAuA2fDAAAEA2hjAABcAAAuA2ojA2lfAAAcA2nDAAAEAAAkAABUA23dA2sfAAAUA2uhAAAiA20FA2xDAAAGA2zjAAAoAAAuA22jAAAoAABUA3BjA26fAAAcA28hAABcA3AFA2_DAAAGAAAeAABeAAAgA3WjA3VfA3MBA3HFAAAIA3JhAABcA3LDAADwAAEAA3OdAAAoA3UDA3RFAAEyA3ThAABcAABeAAC0AABCA3mDA3lfA3eBA3bFAAAIA3dhAADmAABUA3kdA3hFAAEeA3jhAAAiAABUAAAgAABCAAD4A4tPA3-HA3rFAAAKA31hA30dA3vBAAB8A3xfAAAaA3zDAAAQAACuAAAyA39BA38dA35fAAAWA37DAAAQAAAkAAAyAACqA4cjA4bdA4KBA4DFAAC6A4FhAABcA4HfAAAcA4JDAACsAAAkA4MfAAAcA4ULA4PhAABcA4TFA4SDAAAGAACuAACqA4aDA4XFAAAGA4ZhAABcAACqAACuAAAyA4sBA4rdA4khA4hfAAAaA4jDAACQAAAuA4qFA4nfAABkA4pDAAAGAAAuAABUAAAyAAEMA5VdA5EBA45HA4yhAAB8A40FAAAKA44fA43DAAAeAAEAAABCA5DfA48DAAAeA5CjA4_hAABcA5BFAAC6AAEAAAD4AABCA5UfA5TDA5MHA5JFAAAKA5LhAACaAACqA5SjA5PFAAEyA5RhAABcAACqAAEMAAAEAABCAAAyA6oHA6njA6QNA5pBA5chAABuA5eFAAAIA5kPA5hfAAB4A5jDAAAEAAAkA5ofA5nDAAAuAAEAAABCA59dA50PA5tFAAAwA5vhAAAiA5xfAAAUA5zDAAD8AAAkA58fA53FAAAwA55hAAAiA57DAAAuAAEAAABCA6LPA6EhA6BfAAAaA6DDAAEEAAAeA6KFA6HfAAB-A6JDAAAGAAAeAABeA6PfA6ODAAAuAAC0AABCA6mdA6TBAAAgA6hPA6ahA6XfAAAaA6ZDAAEEAACuA6gFA6dfAAB-A6fDAAAGAACuAACqA6lfA6kDAAAuAAAEAABCAAAyAADEA8WjA7vLA7SNA69BA6uFAAAIA68hA63fA6ydAAAiA60PAAAaA62DAADmAAAQA67PA66DAAAEAACiAABCAACIA7RdA7IfA7BhAAAiA7HFA7EDAAEeA7GPAAAUAAAQAACIA7QPA7LhAAAiA7PFA7ODAAAGAACiAACIAABCAACKA7udA7tBA7ghA7bfA7YPAAAaA7aDAAAeAAAQA7fPA7eDAACQAACiAABCA7sFA7nfA7kPAABkA7mDAAAeAAAQA7rPA7qDAAAGAACiAABCAACIAAAMAAAyA8VXA8UnA8BNA70hAAEKA8AFA77PA74BAAAIA76dAAD-AACKA79BAAAIA7_dAAD-AACKAACIA8TBA8EhAAEKA8SFA8LPA8IfAABWA8KDAAAGAACiA8RfA8QDA8PdAAAeAAAyAAAQAABCAACIAAAMAAASAABQAADEBAzhA-4FA9rTA9UNA8rHA8eBAAAMA8gdAACEA8mPA8jfAABKA8lDAAAQAAAeA8qfA8pDAAAkAAC0AABCA87BA80PA8vfAAD6A8xDAAAEA8zjAADOAAAuA86fA83DAAAkA85jAADOAAD4AABCA9LPA9EdA8_fAAAUA9BDAAEuA9DjAAAoAAAuA9KjA9HfAAAcA9JDAADKAAAeAAAgA9TfA9ODAAAkA9SjA9RdAAAoAAC0AAD4AABCA9qdA9XBAABeA9lPA9eHA9bfAABKA9dDAAAQAACuA9kjA9hfAAAcA9jDAADKAACuAAEMA9pfA9oDAAAkAAAEAABCAAAyA-3jA9uHAABUA-QLA9_BA98NA93fA90PAAD6A92DAAAkAAAQA97PA96DAAAEAACiAABCA9-dAABeAAAyA-PdA-IfA-HNA-EDAAAkA-GPAAAUAAAQAAAMA-ODA-NPA-MNAAEuAAAMAABCAACiAACKA-2XA-lfA-gNA-ZdA-WDAAAkA-YPAAAUAAAQA-fBA-cPAAD6A-eDAAAkAAAQAACKA-kBA-jdAABeAAAyAAAMA-1nA-sdA-pNAAD-A-rBAABeAAAMA-0BA-zNA-yDA-xPAAAEAABCAACiAAAyAACKAAASAABQAADEBAEHA_nBA_SNA-9TAAAMA_RjA_MfA_BdAAAgA_HLA_EPAAB4A_GDAAAuAAAGA_JPAAB4A_LDAAAuAAAGA_QPA_PDAAAEAAEUAABCAADEA_mdA_dfA_aTA_XPAAAWA_ZDAAAeAAAGA_cjAAAgAADEA_lPA_iTA_hDAAAQAAEUA_kjAAAgAADEAABCAAAyBADdBACNA_3fA_wTA_tDAAAmA_vPAAAUAAAGA_2jA_zDAAAuA_1PAAAUAAAGAADEBABPA_8TA_7DAAAQAAEUBAAjA__DAAD8AAEUAADEAABCAAAIAAC2BAyjBAxTBAgfBAXNBAKdAAAoBAWBBARLBAOPAAAcBAQDAADwAAAGBATPAAAcBAVDAADwAAAGAAC2BAfBBAedBAbPAAAcBAdDAAAeAAAGAAAyAAAIBAwPBApNBAmBBAlDAAAEAAEUBAodAAAoAAC2BAvBBAuDBAtdAACsAAAyAAEUAAAIAABCAAAKAADyAACMBGmRBENHBCUNBBBTBA6BAAAMBBAdBA9hAAAiBA_FAAAKAABEAACmBBPjBBIFBBFdAAAwBBHBAAAIAACmBBOhBBLBAABuBBNdAAAiAACmAABEBCTVBB0PBBdnBBUdAACwBBcBBBXLAAEIBBZfAABABBbDAAAEAAEQAACmBBzLBBoBBBhFAAAIBBjDAAAEBBnfBBmXAAAYAADCAAEQBBydBBrfAAAUBBxDBBuFAAAGBBwXAAAsAADCAAEQAACmAAA8BCELBB5BBB4XAAAYAADCBCDdBB8hAAAiBCCDBCBXBCAFAABwAABEAADCAACYAACmBCSnBCRXBCIdAACwBCKhAAD0BCQDBCPBBCOFAAAIAABEAACmAACYAAA4AAA8AADEBDoBBCzdBCcTBCZhAAB8BCbFAAAKAABEBCejAAAgBCyVBCtPBCmfBCjFAABkBClhAAAaAABEBCsDBCpFAAAGBCrhAACQAABEAAEQBCxDBCwfAAAeAAAcAACYAADEBDnVBDYDBDDTBC4FAAAKBC-LBC7XAABQBC9nAAASAAD-BDChBDBnAAD0AAA8AABEBDXjBDMFBDHPAAAGBDJnAADuBDLfAAAuAAAUBDWhBDPnAAD0BDVLBDSPAAEEBDUXAAD2AAD-AAA8AABEAAAoBDmfBDlPBDcnAABABDkLBDjXBDgTAABQBDijAABSAAAoAAD-AAA8AACkAAEQAAAyBEMVBELXBD6LBDtTAABQBD5jBD0PBDxfAABSBDzDAAAsAAEQBD2FAABwBD4hAAD2AABEAACcBEKnBD9hAAD0BEJFBEEPBEBfAABABEDDAAAGAAEQBEGjAADuBEITAAAKAACcAABEAAA8AABiAABaBFTTBFSjBEZNBEShAABcBEYFBEVBAAAIBEXdAAAoAACmAABEBE7BBEgdBEdFAAC6BEfhAABcAABEBE6VBEjnAAC4BEvfBEmhAABcBEuLBEtFBEqDAAEyBEsPAAAcAACkAABEAAA8BE5DBE4LBE3PBE0FAAAGBE2XAAAsAAD-AAAUAAA8AAEQAAAyBFRVBE-nAAC4BFQLBFHPBFCfAAAcBFGDBFFXAAAsAABiAAEQBFPfBFODBFLFAAEyBFNhAABcAABEAAAEAAEoAAA8AABaAACeBGlVBGkXBF7NBFmnBFZdAACwBFlBBFgPBFdhAAD0BFfFAAAIAABEBFihAAD0BFkFAAAIAABEAACmBF6LBFpBAAAYBFxPBFsFAABwBFwhBFvdAAAiAACmAABEBF5fBF0FAABwBF4hBF3dAAAiAACmAABEAAEgAAA8BGjBBGUPBGHnBGAfAABABGChAAD0BGGFBGFDAAAGAAEQAABEBGTLBGSdBGLFAABwBGRhBGODAAAsBGQfAAAaAAEQAABEAADoAAA8BGidBGbnBGYhAAD0BGaFAACyAABEBGhLBGgfBGfDAAAeAAAQAAEgAAA8AADoAAAMAABIAAAOBLYhBJZFBISHBHfBBHATBGtNAAAMBGvdAABeBG7fBGyPAABKBG6VBG3LBG2DAAAkAACkBG5DAAAkAACkAAAyBG_DBG-PAAAQAAAUAAEQBHCjAABUBHeVBHRfBHOPBHHNAAD6BHNXBHKLAAA-BHMnAABAAAA8AADCBHQDAAAkAACYBHdDBHaNBHXLBHWPAAAEAAAcBHZPAAAEAAAcBHcdAABeAAAoAAEQAADEBH1NBH0dBHjTAACEBHljAABUBHzVBHsPBHpfAAAUBHrDAAEuAAEQBHunAACwBHyDBHxfAAAkAAAcAACYAADEAACmBIRVBH-LBH7TBH6XAABQAABiBH9jAABUAACcBIQXBIHfBIEPBIDnAABAAAA8BIGDAAAkAAAEBIPDBIOPBILTAAAQBINjAABUAACcAAEoAAEQAAAYAABaBI4TBI3jBIaNBIXBAADOBIZdAAAoAACmBIqBBIddAABeBIpVBIkfBIhPAAAcBIjDAAAkAACkBIoDBInPAADKAAAUAAEQAAAyBI2VBIxfBIuPAAAcBIwDAAAkAAAEBI1DBI0PAADKAAEoAAEQAABaAACeBJYVBJXXBJSNBJNPBJCfBI_nAABABJBLAAA-AAA8BJMDBJFLAAAsBJLnBJIdAACwBJKBAAAEAACmAAA8AAEQBJRfBJQDAAAkAAAQAAEgBJWBBJVdAABeAADoAAAMAABIAAAOBLXVBKsTBKLNBJ0LBJhHBJgXAABQAABOBJzjBJwBBJpPBJmfAAAcBJoDAAAEAAEQBJrnAAC4BJvfBJuDAADwAAAGAAEcBJydAAAoAACmAACeBKKnBKJXBJ4dAACwBKAPBJ7fAABABJ_BBJ-DAAAEAAEQAACmBKIfBKDjAAC4BKHHBKGBAAAMAACmAACeAAEcAAA4AAA8BKrBBKqdBKdHBKSLBKRXAABQAABOBKYfBKVPAAAWBKXDAAAeAAAGBKcnBKbXAAESAAA4AAA8BKpjBKkfBKhPAAAcBKjDAAAeAAAGBKoDBKnPAACsAAEcAAEQAACeAACoAAAIBLWHBLVjBLQNBK5LBK0BBKzXAAAYAABOBK4dBK3XAADqAABOAACmBLFfBLEnBK9PAABABLDXBLAdAACwBLCDAAAuAAAGAAA4AAA8BLPnBLIdAACwBLODBLNBBLMPAAAEAAEcAACmAAEQAAA8BLUBBLTdAAAgAACoAAAIAACgAAAKAACGBNSFBNRVBMqHBMpXBMENBLtLBLgTAABQBLiBAAAYBLsdBLpPBLmfAAAUBLoDAAAsAAEQBLrjAADqAABcAACmBMDnBLwdAACwBL4PBLzfAABABL3BBL2DAAAEAAEQAACmBMCBBL7TAAAMBMBDBMAfBL_jAAAuAABcAAAaAAEOAACmAAA8BMoBBMdPBMQTBMJLAABQBMNfBMMnAABAAAA8BMPDAAAQAAEQBMYfBMXdBMULAABYBMWnAABAAAA8AAAiBMcdBMbjAAAgAABcAAAiBMndBMkTBMhLAABQBMjnAAESAAA8BMmjAAAgAABcAAAiAAEWAADWBNQTBNPjBM4NBMvnAAC4BM3XBM2LBMzBAAAYBM1dAAAoAACmAAA8AADWBNOBBNFPBM8nAAC4BNEXBNDLBNADAAAsBNCfAAAcAAEQAAA8AADWBNNDBNMXBNLdBNKfAAAeAAAaAAAiAADWAAEOAAEWAACeAAEGAACMAABE"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 9), (4, 6, 10), (4, 7, 9), (4, 7, 10), (5, 6, 9), (5, 6, 10), (5, 7, 9), (5, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107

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

#print axioms checked_018
#print axioms checked_019

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00107
