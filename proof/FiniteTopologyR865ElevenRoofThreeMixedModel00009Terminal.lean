module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[6240, 387, 774, 645, 1548, 1161, 1290, 3112, 266336, 267304, 786528, 24960, 25865, 6337, 2209, 49920, 5192, 24579, 42505, 40965, 272512, 534656, 50444, 2596, 527432, 83200, 148760, 280832, 6724, 271012, 270369, 535045, 47300, 41600, 47681, 559616, 297472, 43553, 294948, 43172, 272901, 81930, 147474, 281610, 41350, 274560, 50698, 272643, 49158, 25222, 25349, 6466, 2338, 30914, 26786, 534787, 31041, 542976, 26913, 559237, 55874, 51746, 42124, 51492, 25738, 297093, 297222, 281094, 280707, 543238, 542851, 55620, 559366, 73737, 139281, 273417, 295714, 295585, 98316, 163860, 297996, 270754, 41731, 279332, 278562, 278945, 49795, 49541, 299520, 80961, 330752, 76833, 4418, 75011, 100904, 4676, 75269, 84264, 348456, 99840, 83462, 266788, 82700, 85026, 101412, 330252, 99590, 99082, 266530, 329994, 329865, 74880, 74380, 266401, 75944, 4289, 83075, 98953, 82313, 99461, 74122]


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 20) fixedMasks 264224 0 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 0 (.leaf 14) (.pivot 13 (.leaf 20) (.pivot 1 (.pivot 8 (.leaf 52) (.pivot 14 (.leaf 84) (.pivot 9 (.pivot 2 (.leaf 23) (.pivot 15 (.leaf 36) (.leaf 19))) (.pivot 10 (.pivot 2 (.pivot 15 (.leaf 38) (.leaf 15)) (.leaf 50)) (.pivot 2 (.pivot 15 (.leaf 38) (.leaf 15)) (.leaf 50)))))) (.pivot 2 (.pivot 9 (.leaf 23) (.pivot 15 (.leaf 38) (.pivot 8 (.pivot 14 (.leaf 27) (.leaf 17)) (.leaf 82)))) (.pivot 15 (.pivot 9 (.leaf 36) (.pivot 8 (.pivot 14 (.leaf 27) (.leaf 17)) (.leaf 2))) (.leaf 19)))))) (.pivot 9 (.pivot 2 (.leaf 23) (.pivot 15 (.leaf 36) (.pivot 8 (.pivot 1 (.leaf 52) (.pivot 14 (.leaf 27) (.leaf 48))) (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 90) (.leaf 78))) (.pivot 0 (.pivot 13 (.leaf 30) (.pivot 1 (.pivot 14 (.leaf 84) (.leaf 11)) (.leaf 44))) (.pivot 1 (.pivot 14 (.leaf 84) (.leaf 87)) (.leaf 1))))))) (.pivot 8 (.pivot 1 (.leaf 52) (.pivot 14 (.leaf 27) (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 90) (.leaf 41))) (.pivot 0 (.pivot 13 (.leaf 30) (.pivot 2 (.pivot 15 (.leaf 38) (.leaf 33)) (.leaf 49))) (.pivot 2 (.pivot 15 (.leaf 38) (.leaf 86)) (.leaf 3)))))) (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 90) (.pivot 0 (.pivot 13 (.leaf 30) (.pivot 1 (.pivot 14 (.leaf 84) (.leaf 11)) (.leaf 120))) (.pivot 1 (.pivot 14 (.leaf 84) (.leaf 118)) (.leaf 1))))) (.pivot 0 (.pivot 13 (.leaf 30) (.pivot 14 (.pivot 1 (.leaf 84) (.pivot 2 (.pivot 15 (.leaf 38) (.leaf 33)) (.leaf 2))) (.leaf 11))) (.pivot 1 (.pivot 14 (.leaf 84) (.pivot 2 (.pivot 15 (.leaf 38) (.leaf 15)) (.leaf 3))) (.leaf 1))))))) 264224 0 (by decide +kernel)
theorem forces_000143 : MaskForcesClause (m := 20) fixedMasks 2208 262144 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.leaf 14) (.pivot 13 (.pivot 15 (.pivot 2 (.leaf 39) (.pivot 9 (.leaf 33) (.pivot 1 (.pivot 14 (.leaf 54) (.pivot 3 (.pivot 8 (.leaf 52) (.pivot 10 (.leaf 7) (.pivot 16 (.leaf 114) (.leaf 25)))) (.pivot 8 (.leaf 52) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 102)) (.leaf 4))))) (.pivot 8 (.pivot 14 (.leaf 11) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 16 (.leaf 114) (.leaf 100))) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 41)) (.leaf 4)))) (.leaf 2))))) (.pivot 14 (.pivot 1 (.leaf 54) (.pivot 8 (.leaf 11) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 9 (.pivot 2 (.leaf 23) (.pivot 16 (.leaf 114) (.leaf 106))) (.pivot 16 (.leaf 114) (.leaf 99)))) (.pivot 9 (.pivot 2 (.leaf 23) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 78)) (.leaf 6))) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 107)) (.leaf 6)))))) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 9 (.pivot 2 (.leaf 23) (.pivot 1 (.pivot 8 (.leaf 52) (.pivot 16 (.leaf 114) (.leaf 25))) (.leaf 48))) (.pivot 16 (.leaf 114) (.leaf 99)))) (.pivot 9 (.pivot 2 (.leaf 23) (.pivot 1 (.pivot 8 (.leaf 52) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 78)) (.leaf 22))) (.leaf 48))) (.pivot 1 (.pivot 8 (.leaf 52) (.leaf 15)) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 41)) (.leaf 46))))))) (.pivot 9 (.pivot 2 (.leaf 23) (.pivot 15 (.pivot 14 (.pivot 1 (.leaf 61) (.pivot 8 (.leaf 15) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 16 (.leaf 94) (.leaf 93))) (.pivot 10 (.pivot 16 (.leaf 99) (.leaf 73)) (.leaf 6))))) (.pivot 1 (.pivot 3 (.pivot 8 (.leaf 52) (.pivot 10 (.leaf 7) (.pivot 16 (.leaf 94) (.leaf 25)))) (.pivot 8 (.leaf 52) (.pivot 10 (.pivot 16 (.leaf 99) (.leaf 73)) (.leaf 12)))) (.leaf 17))) (.leaf 19))) (.pivot 8 (.pivot 1 (.leaf 52) (.pivot 14 (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 15 (.pivot 2 (.leaf 63) (.pivot 16 (.leaf 97) (.leaf 96))) (.pivot 16 (.leaf 97) (.leaf 99)))) (.pivot 15 (.pivot 2 (.leaf 63) (.pivot 10 (.pivot 16 (.leaf 25) (.leaf 73)) (.leaf 4))) (.pivot 10 (.pivot 16 (.leaf 25) (.leaf 73)) (.leaf 18)))) (.leaf 17))) (.pivot 10 (.pivot 15 (.pivot 2 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 104) (.leaf 73))) (.pivot 3 (.leaf 7) (.pivot 14 (.pivot 1 (.pivot 16 (.leaf 103) (.leaf 73)) (.leaf 2)) (.leaf 50)))) (.pivot 1 (.pivot 3 (.leaf 7) (.pivot 2 (.pivot 14 (.pivot 16 (.leaf 103) (.leaf 73)) (.leaf 15)) (.leaf 19))) (.leaf 82))) (.pivot 15 (.pivot 2 (.pivot 1 (.pivot 14 (.leaf 48) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 25)) (.leaf 12))) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 93)) (.leaf 6))) (.pivot 14 (.pivot 1 (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 96)) (.leaf 4)) (.leaf 2)) (.leaf 50))) (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 14 (.pivot 16 (.leaf 41) (.leaf 99)) (.leaf 15)) (.leaf 18)) (.leaf 82)) (.leaf 19)))))))) 2208 262144 (by decide +kernel)
theorem forces_000382 : MaskForcesClause (m := 20) fixedMasks 2080 262272 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 2 (.leaf 23) (.pivot 15 (.pivot 8 (.pivot 1 (.leaf 52) (.pivot 14 (.leaf 15) (.pivot 13 (.pivot 0 (.leaf 37) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 16 (.leaf 94) (.leaf 116))) (.pivot 10 (.pivot 16 (.leaf 99) (.leaf 41)) (.leaf 5)))) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 16 (.leaf 94) (.leaf 111))) (.pivot 10 (.pivot 16 (.leaf 99) (.leaf 41)) (.leaf 64)))))) (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 13 (.pivot 0 (.leaf 37) (.pivot 1 (.pivot 14 (.leaf 61) (.pivot 16 (.leaf 99) (.leaf 118))) (.leaf 1))) (.pivot 1 (.pivot 14 (.leaf 61) (.leaf 11)) (.pivot 16 (.leaf 99) (.leaf 120))))) (.pivot 13 (.pivot 0 (.leaf 37) (.pivot 1 (.pivot 14 (.leaf 61) (.pivot 3 (.pivot 16 (.leaf 94) (.leaf 25)) (.leaf 5))) (.leaf 1))) (.pivot 14 (.pivot 1 (.leaf 61) (.pivot 3 (.pivot 16 (.leaf 94) (.leaf 111)) (.leaf 6))) (.leaf 11))))) (.pivot 8 (.pivot 1 (.leaf 52) (.pivot 14 (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 25) (.leaf 78))) (.pivot 13 (.pivot 0 (.leaf 58) (.pivot 3 (.pivot 16 (.leaf 97) (.leaf 119)) (.leaf 5))) (.pivot 3 (.pivot 16 (.leaf 97) (.leaf 111)) (.leaf 62)))) (.leaf 48))) (.pivot 10 (.pivot 13 (.pivot 0 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 91) (.leaf 78))) (.pivot 3 (.leaf 7) (.pivot 14 (.pivot 1 (.pivot 16 (.leaf 103) (.leaf 78)) (.leaf 1)) (.leaf 87)))) (.pivot 1 (.pivot 3 (.leaf 7) (.pivot 0 (.pivot 14 (.pivot 16 (.leaf 103) (.leaf 78)) (.leaf 11)) (.leaf 19))) (.leaf 44))) (.pivot 13 (.pivot 0 (.pivot 1 (.pivot 14 (.leaf 17) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 25)) (.leaf 22))) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 106)) (.leaf 6))) (.pivot 14 (.pivot 1 (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 119)) (.leaf 5)) (.leaf 1)) (.leaf 87))) (.pivot 0 (.pivot 1 (.pivot 3 (.pivot 14 (.pivot 16 (.leaf 41) (.leaf 111)) (.leaf 11)) (.leaf 62)) (.leaf 44)) (.leaf 19))))))) (.pivot 8 (.pivot 10 (.pivot 1 (.leaf 52) (.pivot 14 (.pivot 3 (.leaf 7) (.pivot 13 (.pivot 0 (.leaf 58) (.pivot 2 (.pivot 15 (.leaf 63) (.pivot 12 (.pivot 16 (.leaf 25) (.leaf 117)) (.leaf 88))) (.leaf 3))) (.pivot 15 (.pivot 2 (.leaf 63) (.pivot 16 (.leaf 25) (.leaf 112))) (.leaf 33)))) (.pivot 13 (.pivot 0 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 91) (.leaf 41))) (.pivot 15 (.pivot 2 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 104) (.leaf 41))) (.leaf 3)) (.leaf 86))) (.pivot 15 (.pivot 2 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 104) (.leaf 41))) (.leaf 49)) (.leaf 33))))) (.pivot 13 (.pivot 0 (.pivot 14 (.leaf 58) (.pivot 1 (.leaf 52) (.pivot 15 (.pivot 2 (.leaf 19) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 100)) (.leaf 4))) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 99)) (.leaf 46))))) (.pivot 2 (.pivot 15 (.pivot 1 (.leaf 52) (.pivot 14 (.leaf 63) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 116)) (.leaf 5)))) (.pivot 1 (.leaf 52) (.pivot 14 (.pivot 3 (.pivot 12 (.pivot 16 (.leaf 97) (.leaf 99)) (.leaf 88)) (.leaf 5)) (.leaf 86)))) (.leaf 3))) (.pivot 15 (.pivot 2 (.pivot 1 (.leaf 52) (.pivot 14 (.leaf 63) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 111)) (.leaf 64)))) (.pivot 0 (.pivot 1 (.leaf 52) (.pivot 14 (.pivot 3 (.pivot 12 (.pivot 16 (.leaf 97) (.leaf 111)) (.leaf 45)) (.leaf 4)) (.leaf 49))) (.leaf 3))) (.leaf 33)))) (.pivot 13 (.pivot 0 (.pivot 10 (.pivot 16 (.leaf 91) (.pivot 3 (.leaf 7) (.pivot 15 (.pivot 2 (.leaf 19) (.pivot 1 (.pivot 14 (.leaf 17) (.leaf 102)) (.leaf 2))) (.pivot 1 (.pivot 14 (.leaf 17) (.leaf 15)) (.leaf 107))))) (.pivot 15 (.pivot 2 (.leaf 19) (.pivot 1 (.pivot 3 (.pivot 14 (.leaf 17) (.pivot 16 (.leaf 73) (.leaf 25))) (.leaf 4)) (.leaf 2))) (.pivot 14 (.pivot 1 (.leaf 17) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 99)) (.leaf 6))) (.leaf 15)))) (.pivot 1 (.pivot 2 (.pivot 15 (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 14 (.leaf 48) (.pivot 16 (.leaf 78) (.leaf 25)))) (.pivot 10 (.pivot 14 (.leaf 48) (.pivot 16 (.leaf 104) (.leaf 118))) (.leaf 5))) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 14 (.pivot 12 (.pivot 16 (.leaf 41) (.leaf 99)) (.leaf 88)) (.leaf 15))) (.pivot 16 (.pivot 12 (.pivot 14 (.pivot 10 (.leaf 103) (.leaf 5)) (.leaf 15)) (.leaf 88)) (.leaf 117)))) (.leaf 3)) (.leaf 1))) (.pivot 15 (.pivot 2 (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 16 (.leaf 104) (.pivot 1 (.pivot 14 (.leaf 48) (.leaf 11)) (.leaf 120)))) (.pivot 14 (.pivot 1 (.leaf 48) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 111)) (.leaf 6))) (.leaf 11))) (.pivot 0 (.pivot 1 (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 14 (.pivot 12 (.pivot 16 (.leaf 41) (.leaf 111)) (.leaf 45)) (.leaf 11))) (.pivot 16 (.pivot 12 (.pivot 14 (.pivot 10 (.leaf 103) (.leaf 4)) (.leaf 11)) (.leaf 45)) (.leaf 112))) (.leaf 2)) (.leaf 3))) (.leaf 33))))) 2080 262272 (by decide +kernel)
theorem forces_000142 : MaskForcesClause (m := 20) fixedMasks 2080 262144 := by
  exact mask_tree_join 7 forces_000143 forces_000382
theorem forces_000002 : MaskForcesClause (m := 20) fixedMasks 2080 0 := by
  exact mask_tree_join 18 forces_000003 forces_000142

#print axioms forces_000003
#print axioms forces_000143
#print axioms forces_000382
#print axioms forces_000142
#print axioms forces_000002

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000789 : MaskForcesClause (m := 20) fixedMasks 264320 32 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.leaf 20) (.pivot 0 (.pivot 15 (.pivot 2 (.leaf 65) (.pivot 9 (.leaf 36) (.pivot 1 (.pivot 14 (.leaf 68) (.pivot 3 (.pivot 8 (.leaf 1) (.pivot 10 (.leaf 5) (.pivot 16 (.leaf 110) (.leaf 25)))) (.pivot 8 (.leaf 1) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 102)) (.leaf 4))))) (.pivot 8 (.pivot 14 (.leaf 27) (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 16 (.leaf 110) (.leaf 100))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 41)) (.leaf 4)))) (.leaf 2))))) (.pivot 14 (.pivot 1 (.leaf 68) (.pivot 8 (.leaf 27) (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 2 (.pivot 9 (.leaf 3) (.pivot 16 (.leaf 110) (.leaf 99))) (.pivot 16 (.leaf 110) (.leaf 106)))) (.pivot 2 (.pivot 6 (.pivot 12 (.leaf 13) (.pivot 9 (.leaf 3) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 107)) (.leaf 6)))) (.pivot 10 (.pivot 9 (.leaf 3) (.pivot 16 (.leaf 90) (.leaf 107))) (.leaf 6))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 78)) (.leaf 6)))))) (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 16 (.leaf 110) (.pivot 8 (.pivot 1 (.leaf 1) (.pivot 2 (.pivot 9 (.leaf 3) (.leaf 99)) (.leaf 48))) (.leaf 25)))) (.pivot 1 (.pivot 8 (.leaf 1) (.pivot 2 (.pivot 9 (.leaf 3) (.leaf 15)) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 78)) (.leaf 22)))) (.pivot 2 (.pivot 9 (.leaf 3) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 41)) (.leaf 46))) (.leaf 48)))))) (.pivot 15 (.pivot 9 (.leaf 36) (.pivot 2 (.pivot 1 (.pivot 8 (.leaf 66) (.pivot 3 (.pivot 10 (.leaf 80) (.pivot 14 (.leaf 48) (.pivot 16 (.leaf 78) (.leaf 25)))) (.pivot 14 (.leaf 48) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 73)) (.leaf 12))))) (.pivot 14 (.pivot 8 (.leaf 27) (.pivot 3 (.pivot 10 (.leaf 80) (.pivot 16 (.leaf 78) (.leaf 93))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 73)) (.leaf 6)))) (.leaf 17))) (.pivot 8 (.pivot 14 (.leaf 27) (.pivot 1 (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 109) (.leaf 96))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 73)) (.leaf 4))) (.leaf 17))) (.pivot 10 (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 43) (.pivot 16 (.leaf 90) (.leaf 73))) (.leaf 50)) (.leaf 2)) (.pivot 14 (.pivot 1 (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 96)) (.leaf 4)) (.leaf 2)) (.leaf 50)))))) (.pivot 2 (.pivot 9 (.pivot 14 (.pivot 1 (.leaf 67) (.pivot 8 (.leaf 27) (.pivot 3 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 105) (.leaf 93))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 73)) (.leaf 6))))) (.pivot 1 (.pivot 3 (.pivot 8 (.leaf 2) (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 105) (.leaf 25)))) (.pivot 8 (.leaf 2) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 73)) (.leaf 12)))) (.leaf 17))) (.pivot 8 (.pivot 14 (.leaf 27) (.pivot 1 (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 109) (.leaf 99))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 73)) (.leaf 18))) (.leaf 17))) (.pivot 10 (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 43) (.pivot 16 (.leaf 90) (.leaf 73))) (.leaf 15)) (.leaf 82)) (.pivot 1 (.pivot 3 (.pivot 14 (.pivot 16 (.leaf 41) (.leaf 99)) (.leaf 15)) (.leaf 18)) (.leaf 82))))) (.leaf 19))))) 264320 32 (by decide +kernel)
theorem forces_001048 : MaskForcesClause (m := 20) fixedMasks 264192 160 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 15 (.leaf 36) (.pivot 2 (.pivot 8 (.pivot 1 (.leaf 2) (.pivot 14 (.leaf 27) (.pivot 0 (.pivot 13 (.leaf 40) (.pivot 3 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 105) (.leaf 111))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 41)) (.leaf 64)))) (.pivot 3 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 105) (.leaf 116))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 41)) (.leaf 5)))))) (.pivot 10 (.pivot 3 (.leaf 4) (.pivot 0 (.pivot 13 (.leaf 40) (.pivot 14 (.pivot 1 (.leaf 67) (.pivot 16 (.leaf 90) (.leaf 120))) (.leaf 11))) (.pivot 1 (.pivot 14 (.leaf 67) (.pivot 16 (.leaf 90) (.leaf 118))) (.leaf 1)))) (.pivot 0 (.pivot 13 (.leaf 40) (.pivot 14 (.pivot 1 (.leaf 67) (.pivot 3 (.pivot 16 (.leaf 105) (.leaf 111)) (.leaf 6))) (.leaf 11))) (.pivot 1 (.pivot 14 (.leaf 67) (.pivot 3 (.pivot 16 (.leaf 105) (.leaf 25)) (.leaf 5))) (.leaf 1))))) (.pivot 8 (.pivot 14 (.leaf 27) (.pivot 1 (.pivot 0 (.pivot 13 (.leaf 47) (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 109) (.leaf 111))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 78)) (.leaf 62)))) (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 109) (.leaf 119))) (.pivot 10 (.pivot 16 (.leaf 90) (.leaf 78)) (.leaf 5)))) (.leaf 48))) (.pivot 10 (.pivot 0 (.pivot 13 (.pivot 3 (.leaf 75) (.pivot 16 (.leaf 90) (.leaf 78))) (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 43) (.pivot 16 (.leaf 90) (.leaf 78))) (.leaf 11)) (.leaf 44))) (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 43) (.pivot 16 (.leaf 90) (.leaf 78))) (.leaf 87)) (.leaf 1))) (.pivot 0 (.pivot 1 (.pivot 14 (.pivot 13 (.leaf 17) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 111)) (.leaf 62))) (.pivot 3 (.pivot 13 (.pivot 16 (.leaf 73) (.leaf 25)) (.leaf 11)) (.leaf 22))) (.pivot 3 (.pivot 13 (.pivot 16 (.leaf 73) (.leaf 106)) (.leaf 44)) (.leaf 6))) (.pivot 1 (.pivot 3 (.pivot 14 (.pivot 16 (.leaf 41) (.leaf 119)) (.leaf 87)) (.leaf 5)) (.leaf 1))))))) (.pivot 8 (.pivot 10 (.pivot 14 (.leaf 27) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 0 (.pivot 13 (.leaf 47) (.pivot 15 (.pivot 2 (.leaf 66) (.pivot 16 (.leaf 90) (.leaf 112))) (.leaf 33))) (.pivot 2 (.pivot 15 (.leaf 66) (.pivot 16 (.leaf 90) (.leaf 117))) (.leaf 3)))) (.pivot 0 (.pivot 13 (.pivot 3 (.leaf 75) (.pivot 16 (.leaf 90) (.leaf 41))) (.pivot 2 (.pivot 15 (.pivot 3 (.leaf 80) (.pivot 16 (.leaf 90) (.leaf 41))) (.leaf 33)) (.leaf 49))) (.pivot 2 (.pivot 15 (.pivot 3 (.leaf 80) (.pivot 16 (.leaf 90) (.leaf 41))) (.leaf 86)) (.leaf 3))))) (.pivot 0 (.pivot 13 (.pivot 1 (.leaf 47) (.pivot 14 (.leaf 27) (.pivot 2 (.pivot 15 (.leaf 19) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 99)) (.leaf 46))) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 100)) (.leaf 4))))) (.pivot 14 (.leaf 27) (.pivot 1 (.pivot 15 (.pivot 2 (.leaf 66) (.pivot 3 (.pivot 16 (.leaf 109) (.leaf 111)) (.leaf 4))) (.leaf 33)) (.pivot 2 (.pivot 3 (.pivot 15 (.pivot 16 (.leaf 78) (.leaf 111)) (.leaf 33)) (.leaf 64)) (.leaf 49))))) (.pivot 2 (.pivot 15 (.pivot 1 (.leaf 66) (.pivot 14 (.leaf 27) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 116)) (.leaf 5)))) (.pivot 3 (.pivot 14 (.leaf 27) (.pivot 1 (.pivot 16 (.leaf 109) (.leaf 99)) (.leaf 86))) (.leaf 5))) (.leaf 3)))) (.pivot 10 (.pivot 0 (.pivot 13 (.pivot 3 (.leaf 75) (.pivot 16 (.leaf 90) (.pivot 1 (.pivot 14 (.leaf 17) (.pivot 2 (.pivot 15 (.leaf 19) (.leaf 15)) (.leaf 102))) (.pivot 2 (.pivot 15 (.leaf 19) (.leaf 107)) (.leaf 2))))) (.pivot 14 (.pivot 1 (.pivot 3 (.leaf 43) (.pivot 15 (.pivot 2 (.leaf 48) (.pivot 16 (.leaf 90) (.leaf 112))) (.leaf 33))) (.pivot 2 (.pivot 15 (.pivot 3 (.leaf 80) (.pivot 16 (.leaf 90) (.leaf 120))) (.leaf 33)) (.leaf 2))) (.leaf 11))) (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 43) (.pivot 2 (.pivot 15 (.leaf 48) (.pivot 16 (.leaf 90) (.leaf 117))) (.leaf 3))) (.pivot 2 (.pivot 15 (.pivot 3 (.leaf 80) (.pivot 16 (.leaf 90) (.leaf 118))) (.leaf 15)) (.leaf 3))) (.leaf 1))) (.pivot 0 (.pivot 13 (.pivot 1 (.pivot 14 (.leaf 17) (.pivot 15 (.pivot 2 (.leaf 19) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 25)) (.leaf 4))) (.leaf 15))) (.pivot 2 (.pivot 15 (.leaf 19) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 99)) (.leaf 6))) (.leaf 2))) (.pivot 14 (.pivot 1 (.pivot 15 (.pivot 2 (.leaf 48) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 111)) (.leaf 4))) (.leaf 33)) (.pivot 2 (.pivot 16 (.pivot 3 (.pivot 15 (.leaf 78) (.leaf 33)) (.leaf 6)) (.leaf 111)) (.leaf 2))) (.leaf 11))) (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 14 (.pivot 15 (.leaf 48) (.pivot 16 (.leaf 41) (.leaf 99))) (.pivot 15 (.pivot 16 (.leaf 78) (.leaf 25)) (.leaf 15))) (.leaf 5)) (.leaf 3)) (.leaf 1)))))) 264192 160 (by decide +kernel)
theorem forces_000788 : MaskForcesClause (m := 20) fixedMasks 264192 32 := by
  exact mask_tree_join 7 forces_000789 forces_001048
theorem forces_001445 : MaskForcesClause (m := 20) fixedMasks 2048 262176 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 0 (.pivot 7 (.pivot 6 (.leaf 13) (.pivot 1 (.pivot 14 (.pivot 13 (.leaf 17) (.pivot 15 (.pivot 2 (.leaf 48) (.pivot 9 (.leaf 86) (.pivot 19 (.leaf 70) (.leaf 10)))) (.pivot 2 (.pivot 19 (.leaf 70) (.leaf 10)) (.leaf 38)))) (.pivot 8 (.leaf 1) (.pivot 2 (.pivot 15 (.pivot 13 (.leaf 19) (.pivot 19 (.leaf 59) (.leaf 10))) (.pivot 9 (.leaf 3) (.leaf 15))) (.pivot 15 (.pivot 9 (.pivot 13 (.leaf 33) (.pivot 19 (.leaf 35) (.leaf 10))) (.leaf 83)) (.leaf 38))))) (.pivot 2 (.pivot 15 (.pivot 13 (.leaf 19) (.pivot 14 (.pivot 8 (.leaf 87) (.pivot 19 (.leaf 59) (.leaf 10))) (.leaf 84))) (.pivot 9 (.leaf 3) (.pivot 14 (.pivot 8 (.pivot 13 (.leaf 11) (.pivot 19 (.leaf 57) (.leaf 10))) (.leaf 76)) (.leaf 84)))) (.pivot 14 (.pivot 8 (.pivot 13 (.leaf 11) (.pivot 15 (.pivot 19 (.leaf 57) (.leaf 10)) (.leaf 38))) (.pivot 15 (.pivot 9 (.pivot 13 (.leaf 33) (.pivot 19 (.leaf 35) (.leaf 10))) (.leaf 2)) (.leaf 38))) (.leaf 84))))) (.pivot 13 (.pivot 1 (.pivot 8 (.pivot 6 (.leaf 51) (.pivot 14 (.leaf 17) (.pivot 15 (.pivot 2 (.leaf 19) (.pivot 9 (.leaf 82) (.pivot 19 (.leaf 55) (.leaf 10)))) (.pivot 2 (.pivot 19 (.leaf 55) (.leaf 10)) (.leaf 38))))) (.pivot 2 (.pivot 9 (.pivot 6 (.leaf 28) (.pivot 14 (.leaf 17) (.pivot 15 (.leaf 19) (.pivot 19 (.leaf 31) (.leaf 10))))) (.pivot 14 (.leaf 17) (.pivot 15 (.leaf 19) (.leaf 15)))) (.pivot 14 (.leaf 17) (.pivot 15 (.pivot 9 (.pivot 10 (.pivot 6 (.leaf 34) (.pivot 19 (.leaf 35) (.leaf 10))) (.pivot 6 (.leaf 34) (.pivot 19 (.leaf 35) (.leaf 10)))) (.leaf 83)) (.leaf 38))))) (.pivot 2 (.pivot 9 (.pivot 6 (.leaf 28) (.pivot 14 (.pivot 8 (.leaf 50) (.pivot 15 (.leaf 19) (.pivot 19 (.leaf 31) (.leaf 10)))) (.leaf 84))) (.pivot 15 (.leaf 19) (.pivot 14 (.pivot 8 (.pivot 10 (.pivot 6 (.leaf 56) (.pivot 19 (.leaf 57) (.leaf 10))) (.pivot 6 (.leaf 56) (.pivot 19 (.leaf 57) (.leaf 10)))) (.leaf 76)) (.leaf 84)))) (.pivot 14 (.pivot 8 (.pivot 15 (.pivot 9 (.leaf 15) (.pivot 10 (.pivot 6 (.leaf 56) (.pivot 19 (.leaf 57) (.leaf 10))) (.pivot 3 (.pivot 6 (.leaf 56) (.pivot 19 (.leaf 57) (.leaf 10))) (.leaf 4)))) (.leaf 38)) (.pivot 15 (.pivot 9 (.pivot 6 (.leaf 34) (.pivot 19 (.leaf 35) (.leaf 10))) (.leaf 2)) (.leaf 38))) (.leaf 84)))) (.pivot 1 (.pivot 2 (.pivot 8 (.pivot 6 (.leaf 51) (.pivot 15 (.pivot 14 (.leaf 48) (.pivot 19 (.leaf 72) (.leaf 10))) (.pivot 9 (.leaf 2) (.leaf 33)))) (.pivot 14 (.pivot 9 (.pivot 6 (.leaf 28) (.pivot 15 (.leaf 48) (.pivot 19 (.leaf 69) (.leaf 10)))) (.pivot 15 (.leaf 48) (.leaf 33))) (.leaf 11))) (.pivot 9 (.pivot 15 (.pivot 8 (.pivot 6 (.leaf 51) (.pivot 14 (.leaf 15) (.pivot 19 (.leaf 35) (.leaf 10)))) (.pivot 14 (.pivot 6 (.leaf 60) (.pivot 19 (.leaf 35) (.leaf 10))) (.leaf 11))) (.leaf 38)) (.leaf 29))) (.pivot 8 (.pivot 14 (.pivot 9 (.pivot 15 (.leaf 15) (.pivot 2 (.pivot 6 (.leaf 28) (.pivot 19 (.leaf 57) (.leaf 10))) (.leaf 38))) (.pivot 2 (.pivot 15 (.pivot 10 (.pivot 3 (.leaf 22) (.pivot 6 (.leaf 71) (.pivot 19 (.leaf 57) (.leaf 10)))) (.pivot 6 (.leaf 71) (.pivot 19 (.leaf 57) (.leaf 10)))) (.leaf 33)) (.leaf 29))) (.leaf 84)) (.leaf 81))))) (.pivot 13 (.pivot 7 (.pivot 14 (.pivot 8 (.leaf 11) (.pivot 1 (.pivot 2 (.pivot 9 (.leaf 49) (.pivot 15 (.leaf 48) (.pivot 6 (.leaf 53) (.pivot 19 (.leaf 21) (.leaf 10))))) (.pivot 15 (.pivot 9 (.leaf 33) (.pivot 3 (.pivot 6 (.leaf 53) (.pivot 19 (.leaf 21) (.leaf 10))) (.pivot 6 (.leaf 53) (.pivot 19 (.leaf 21) (.leaf 10))))) (.leaf 38))) (.pivot 9 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 6 (.leaf 28) (.pivot 19 (.leaf 21) (.leaf 10))) (.leaf 38))) (.pivot 15 (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 32) (.pivot 19 (.leaf 21) (.leaf 10))) (.pivot 6 (.leaf 32) (.pivot 19 (.leaf 21) (.leaf 10)))) (.leaf 2)) (.leaf 76))))) (.pivot 1 (.pivot 8 (.pivot 6 (.leaf 51) (.pivot 15 (.pivot 2 (.leaf 44) (.pivot 19 (.leaf 21) (.leaf 10))) (.pivot 2 (.pivot 19 (.leaf 21) (.leaf 10)) (.leaf 38)))) (.pivot 9 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 6 (.leaf 28) (.pivot 19 (.leaf 21) (.leaf 10))) (.leaf 38))) (.pivot 2 (.pivot 15 (.pivot 10 (.pivot 3 (.leaf 62) (.pivot 6 (.leaf 32) (.pivot 19 (.leaf 21) (.leaf 10)))) (.pivot 6 (.leaf 32) (.pivot 19 (.leaf 21) (.leaf 10)))) (.leaf 15)) (.leaf 83)))) (.leaf 84))) (.pivot 8 (.pivot 1 (.pivot 6 (.leaf 51) (.pivot 15 (.pivot 2 (.pivot 14 (.leaf 48) (.pivot 19 (.leaf 72) (.leaf 10))) (.pivot 9 (.pivot 14 (.leaf 15) (.pivot 19 (.leaf 35) (.leaf 10))) (.leaf 3))) (.pivot 2 (.pivot 9 (.leaf 2) (.leaf 77)) (.leaf 38)))) (.pivot 14 (.pivot 9 (.pivot 15 (.leaf 15) (.pivot 2 (.pivot 6 (.leaf 28) (.pivot 19 (.leaf 57) (.leaf 10))) (.leaf 38))) (.pivot 15 (.pivot 2 (.pivot 3 (.pivot 10 (.leaf 22) (.pivot 6 (.leaf 71) (.pivot 19 (.leaf 57) (.leaf 10)))) (.pivot 6 (.leaf 71) (.pivot 19 (.leaf 57) (.leaf 10)))) (.leaf 3)) (.leaf 77))) (.leaf 84))) (.pivot 14 (.pivot 9 (.pivot 1 (.pivot 2 (.pivot 6 (.leaf 28) (.pivot 15 (.leaf 48) (.pivot 19 (.leaf 69) (.leaf 10)))) (.pivot 15 (.pivot 3 (.pivot 6 (.leaf 60) (.pivot 19 (.leaf 35) (.leaf 10))) (.pivot 6 (.leaf 60) (.pivot 19 (.leaf 35) (.leaf 10)))) (.leaf 38))) (.leaf 1)) (.pivot 15 (.pivot 1 (.pivot 2 (.leaf 48) (.leaf 3)) (.leaf 1)) (.leaf 77))) (.leaf 85)))) (.leaf 30))) (.pivot 7 (.pivot 9 (.pivot 1 (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 15 (.pivot 14 (.leaf 86) (.pivot 13 (.leaf 33) (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 117) (.leaf 25)))) (.pivot 10 (.pivot 6 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 99) (.leaf 98))) (.leaf 8)) (.leaf 9))))) (.leaf 38))) (.pivot 13 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 14 (.leaf 49) (.pivot 3 (.pivot 10 (.leaf 4) (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 112) (.leaf 25)))) (.pivot 10 (.pivot 6 (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 111) (.leaf 98))) (.leaf 8)) (.leaf 9)))) (.leaf 38))) (.leaf 30))) (.pivot 14 (.pivot 8 (.pivot 13 (.leaf 11) (.pivot 15 (.leaf 15) (.pivot 0 (.pivot 2 (.leaf 3) (.leaf 38)) (.leaf 30)))) (.leaf 108)) (.leaf 84))) (.pivot 2 (.pivot 15 (.pivot 1 (.pivot 0 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 48) (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 16 (.leaf 78) (.leaf 25))) (.pivot 10 (.pivot 16 (.leaf 119) (.leaf 98)) (.leaf 9))))) (.pivot 13 (.pivot 8 (.leaf 44) (.pivot 3 (.pivot 10 (.leaf 62) (.pivot 14 (.leaf 48) (.pivot 16 (.leaf 78) (.leaf 25)))) (.pivot 10 (.pivot 14 (.leaf 48) (.pivot 16 (.leaf 111) (.leaf 98))) (.leaf 9)))) (.leaf 30))) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 87) (.pivot 13 (.leaf 11) (.leaf 30))) (.leaf 84)) (.leaf 108))) (.leaf 88)) (.leaf 101))) (.pivot 0 (.pivot 13 (.pivot 1 (.pivot 2 (.pivot 15 (.leaf 19) (.pivot 9 (.pivot 14 (.leaf 17) (.pivot 10 (.pivot 8 (.leaf 2) (.pivot 3 (.leaf 4) (.pivot 16 (.leaf 96) (.leaf 98)))) (.pivot 3 (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 73) (.leaf 25))) (.leaf 9)))) (.leaf 88))) (.pivot 9 (.pivot 15 (.pivot 8 (.leaf 82) (.pivot 3 (.pivot 10 (.leaf 18) (.pivot 14 (.leaf 17) (.pivot 16 (.leaf 73) (.leaf 25)))) (.pivot 10 (.pivot 14 (.leaf 17) (.pivot 16 (.leaf 99) (.leaf 98))) (.leaf 9)))) (.leaf 38)) (.leaf 101))) (.pivot 8 (.pivot 14 (.pivot 9 (.pivot 2 (.leaf 50) (.pivot 15 (.leaf 15) (.leaf 38))) (.pivot 2 (.pivot 15 (.leaf 19) (.leaf 88)) (.leaf 101))) (.leaf 84)) (.leaf 108))) (.leaf 45)) (.leaf 113)))) 2048 262176 (by decide +kernel)
theorem forces_000787 : MaskForcesClause (m := 20) fixedMasks 2048 32 := by
  exact mask_tree_join 18 forces_000788 forces_001445

#print axioms forces_000789
#print axioms forces_001048
#print axioms forces_000788
#print axioms forces_001445
#print axioms forces_000787

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000001 : MaskForcesClause (m := 20) fixedMasks 2048 0 := by
  exact mask_tree_join 5 forces_000002 forces_000787
theorem forces_002084 : MaskForcesClause (m := 20) fixedMasks 262176 2048 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 7 (.pivot 0 (.leaf 113) (.pivot 13 (.leaf 45) (.pivot 1 (.pivot 8 (.leaf 108) (.pivot 14 (.leaf 84) (.pivot 9 (.pivot 2 (.leaf 101) (.pivot 15 (.leaf 88) (.leaf 19))) (.pivot 2 (.pivot 15 (.leaf 38) (.leaf 15)) (.leaf 50))))) (.pivot 2 (.pivot 9 (.leaf 101) (.pivot 15 (.leaf 38) (.pivot 8 (.pivot 3 (.pivot 10 (.leaf 9) (.pivot 14 (.pivot 16 (.leaf 98) (.leaf 99)) (.leaf 17))) (.pivot 10 (.pivot 14 (.pivot 16 (.leaf 25) (.leaf 73)) (.leaf 17)) (.leaf 18))) (.leaf 82)))) (.pivot 15 (.pivot 9 (.leaf 88) (.pivot 14 (.pivot 10 (.pivot 3 (.leaf 9) (.pivot 8 (.pivot 16 (.leaf 25) (.leaf 73)) (.leaf 2))) (.pivot 8 (.pivot 3 (.pivot 16 (.leaf 98) (.leaf 96)) (.leaf 4)) (.leaf 2))) (.leaf 17))) (.leaf 19)))))) (.pivot 9 (.pivot 2 (.leaf 101) (.pivot 15 (.leaf 88) (.pivot 1 (.pivot 8 (.leaf 108) (.pivot 14 (.leaf 84) (.pivot 0 (.pivot 13 (.leaf 30) (.leaf 11)) (.leaf 87)))) (.pivot 0 (.pivot 13 (.leaf 30) (.pivot 8 (.pivot 3 (.pivot 10 (.leaf 9) (.pivot 14 (.pivot 16 (.leaf 98) (.leaf 111)) (.leaf 48))) (.pivot 10 (.pivot 14 (.pivot 16 (.leaf 25) (.leaf 78)) (.leaf 48)) (.leaf 62))) (.leaf 44))) (.pivot 8 (.pivot 14 (.pivot 3 (.pivot 10 (.leaf 9) (.pivot 16 (.leaf 98) (.leaf 119))) (.pivot 10 (.pivot 16 (.leaf 25) (.leaf 78)) (.leaf 5))) (.leaf 48)) (.leaf 1)))))) (.pivot 1 (.pivot 14 (.leaf 84) (.pivot 8 (.leaf 108) (.pivot 13 (.pivot 15 (.pivot 0 (.leaf 30) (.pivot 2 (.leaf 38) (.leaf 3))) (.leaf 15)) (.leaf 11)))) (.pivot 0 (.pivot 13 (.leaf 30) (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 14 (.pivot 3 (.pivot 10 (.leaf 9) (.pivot 6 (.leaf 8) (.pivot 8 (.pivot 16 (.leaf 98) (.leaf 111)) (.leaf 2)))) (.pivot 10 (.pivot 8 (.pivot 16 (.leaf 25) (.leaf 112)) (.leaf 2)) (.leaf 4))) (.leaf 49))) (.leaf 33))) (.pivot 2 (.pivot 15 (.leaf 38) (.pivot 14 (.pivot 13 (.pivot 3 (.pivot 10 (.leaf 9) (.pivot 6 (.leaf 8) (.pivot 8 (.pivot 16 (.leaf 98) (.leaf 99)) (.leaf 1)))) (.pivot 10 (.pivot 8 (.pivot 16 (.leaf 25) (.leaf 117)) (.leaf 1)) (.leaf 5))) (.leaf 33)) (.leaf 86))) (.leaf 3)))))) (.pivot 0 (.pivot 13 (.leaf 30) (.pivot 7 (.pivot 8 (.pivot 14 (.leaf 85) (.pivot 9 (.pivot 15 (.leaf 77) (.pivot 1 (.leaf 1) (.pivot 2 (.leaf 3) (.leaf 48)))) (.pivot 1 (.leaf 1) (.pivot 2 (.pivot 15 (.leaf 38) (.pivot 3 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 60)) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 60)))) (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 10) (.leaf 69)) (.leaf 48)) (.leaf 28)))))) (.pivot 1 (.pivot 14 (.leaf 84) (.pivot 9 (.pivot 15 (.leaf 77) (.pivot 2 (.leaf 3) (.pivot 3 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 71)) (.pivot 10 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 71)) (.leaf 22))))) (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 28))) (.leaf 15)))) (.pivot 6 (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 9 (.leaf 77) (.leaf 2))) (.pivot 2 (.pivot 9 (.leaf 3) (.pivot 14 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 15))) (.pivot 14 (.pivot 19 (.leaf 10) (.leaf 72)) (.leaf 48)))) (.leaf 51)))) (.pivot 14 (.pivot 1 (.leaf 84) (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 83) (.pivot 15 (.leaf 15) (.pivot 10 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 32)) (.pivot 3 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 32)) (.leaf 62))))) (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 28))) (.leaf 33))) (.pivot 6 (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 19 (.leaf 10) (.leaf 21))) (.pivot 2 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 44))) (.leaf 51)))) (.pivot 8 (.pivot 1 (.pivot 9 (.pivot 15 (.leaf 76) (.pivot 2 (.leaf 2) (.pivot 3 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 32)) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 32))))) (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 28))) (.leaf 33))) (.pivot 2 (.pivot 15 (.leaf 38) (.pivot 9 (.pivot 3 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 53)) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 53))) (.leaf 33))) (.pivot 9 (.pivot 15 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 21)) (.leaf 53)) (.leaf 48)) (.leaf 49)))) (.leaf 11))))) (.pivot 7 (.pivot 13 (.pivot 1 (.pivot 8 (.leaf 81) (.pivot 14 (.leaf 84) (.pivot 9 (.pivot 2 (.leaf 29) (.pivot 15 (.leaf 33) (.pivot 10 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 71)) (.pivot 3 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 71)) (.leaf 22))))) (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 28))) (.leaf 15))))) (.pivot 2 (.pivot 9 (.leaf 29) (.pivot 15 (.leaf 38) (.pivot 8 (.pivot 14 (.leaf 11) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 60))) (.pivot 6 (.pivot 14 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 15)) (.leaf 51))))) (.pivot 8 (.pivot 14 (.leaf 11) (.pivot 9 (.pivot 15 (.leaf 33) (.leaf 48)) (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 10) (.leaf 69)) (.leaf 48)) (.leaf 28)))) (.pivot 6 (.pivot 15 (.pivot 9 (.leaf 33) (.leaf 2)) (.pivot 14 (.pivot 19 (.leaf 10) (.leaf 72)) (.leaf 48))) (.leaf 51))))) (.pivot 1 (.pivot 2 (.pivot 14 (.leaf 84) (.pivot 8 (.pivot 15 (.leaf 38) (.pivot 9 (.leaf 2) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 34)))) (.pivot 15 (.leaf 38) (.pivot 9 (.pivot 10 (.pivot 3 (.leaf 4) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 56))) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 56))) (.leaf 15))))) (.pivot 9 (.pivot 15 (.pivot 14 (.leaf 84) (.pivot 8 (.leaf 76) (.pivot 10 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 56)) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 56))))) (.leaf 19)) (.pivot 6 (.pivot 14 (.leaf 84) (.pivot 8 (.pivot 15 (.pivot 19 (.leaf 10) (.leaf 31)) (.leaf 19)) (.leaf 50))) (.leaf 28)))) (.pivot 8 (.pivot 2 (.pivot 14 (.pivot 15 (.leaf 38) (.pivot 9 (.leaf 83) (.pivot 10 (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 34)) (.pivot 6 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 34))))) (.leaf 17)) (.pivot 9 (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 19)) (.leaf 17)) (.pivot 6 (.pivot 14 (.pivot 15 (.pivot 19 (.leaf 10) (.leaf 31)) (.leaf 19)) (.leaf 17)) (.leaf 28)))) (.pivot 6 (.pivot 14 (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 19 (.leaf 10) (.leaf 55))) (.pivot 2 (.pivot 9 (.pivot 19 (.leaf 10) (.leaf 55)) (.leaf 82)) (.leaf 19))) (.leaf 17)) (.leaf 51))))) (.pivot 6 (.pivot 1 (.pivot 2 (.pivot 14 (.leaf 84) (.pivot 8 (.pivot 15 (.leaf 38) (.pivot 9 (.leaf 2) (.pivot 13 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 33)))) (.pivot 13 (.pivot 15 (.leaf 38) (.pivot 19 (.leaf 10) (.leaf 57))) (.leaf 11)))) (.pivot 15 (.pivot 9 (.pivot 14 (.leaf 84) (.pivot 8 (.leaf 76) (.pivot 13 (.pivot 19 (.leaf 10) (.leaf 57)) (.leaf 11)))) (.leaf 3)) (.pivot 13 (.pivot 14 (.leaf 84) (.pivot 8 (.pivot 19 (.leaf 10) (.leaf 59)) (.leaf 87))) (.leaf 19)))) (.pivot 14 (.pivot 8 (.pivot 2 (.pivot 15 (.leaf 38) (.pivot 9 (.leaf 83) (.pivot 13 (.pivot 19 (.leaf 10) (.leaf 35)) (.leaf 33)))) (.pivot 15 (.pivot 9 (.leaf 15) (.leaf 3)) (.pivot 13 (.pivot 19 (.leaf 10) (.leaf 59)) (.leaf 19)))) (.leaf 1)) (.pivot 13 (.pivot 15 (.pivot 2 (.leaf 38) (.pivot 19 (.leaf 10) (.leaf 70))) (.pivot 2 (.pivot 9 (.pivot 19 (.leaf 10) (.leaf 70)) (.leaf 86)) (.leaf 48))) (.leaf 17)))) (.leaf 13))))) 262176 2048 (by decide +kernel)
theorem forces_002722 : MaskForcesClause (m := 20) fixedMasks 160 264192 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 8 (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 2 (.leaf 3) (.pivot 3 (.leaf 5) (.pivot 14 (.pivot 15 (.leaf 15) (.pivot 16 (.leaf 25) (.leaf 78))) (.pivot 15 (.pivot 16 (.leaf 99) (.leaf 41)) (.leaf 48)))))) (.pivot 13 (.pivot 14 (.leaf 11) (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 111) (.pivot 3 (.leaf 6) (.pivot 15 (.leaf 33) (.leaf 78))))) (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 16 (.leaf 111) (.leaf 41))) (.leaf 48))))) (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 15 (.pivot 3 (.leaf 6) (.pivot 16 (.leaf 99) (.leaf 73))) (.leaf 19))) (.pivot 14 (.pivot 15 (.leaf 15) (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 16 (.leaf 25) (.leaf 73))) (.leaf 19))) (.leaf 17))))) (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.pivot 2 (.leaf 3) (.pivot 15 (.leaf 15) (.pivot 3 (.pivot 16 (.leaf 118) (.leaf 90)) (.leaf 80)))) (.pivot 3 (.pivot 2 (.leaf 3) (.pivot 15 (.pivot 16 (.leaf 117) (.leaf 90)) (.leaf 48))) (.leaf 43)))) (.pivot 13 (.pivot 14 (.leaf 11) (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 15 (.leaf 33) (.pivot 3 (.pivot 16 (.leaf 120) (.leaf 90)) (.leaf 80)))) (.pivot 3 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 16 (.leaf 112) (.leaf 90)) (.leaf 48))) (.leaf 43)))) (.pivot 3 (.pivot 16 (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 15 (.leaf 107) (.leaf 19))) (.pivot 14 (.pivot 2 (.leaf 102) (.pivot 15 (.leaf 15) (.leaf 19))) (.leaf 17))) (.leaf 90)) (.leaf 75))))) (.pivot 10 (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 15 (.pivot 3 (.leaf 5) (.pivot 14 (.pivot 1 (.leaf 86) (.pivot 16 (.leaf 99) (.leaf 109))) (.leaf 27))) (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 5) (.pivot 16 (.leaf 116) (.leaf 78))) (.leaf 27)) (.leaf 66)))) (.pivot 13 (.pivot 14 (.pivot 1 (.pivot 2 (.leaf 49) (.pivot 3 (.leaf 64) (.pivot 15 (.leaf 33) (.pivot 16 (.leaf 111) (.leaf 78))))) (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 16 (.leaf 111) (.leaf 109))) (.leaf 66)))) (.leaf 27)) (.pivot 1 (.pivot 14 (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 16 (.leaf 100) (.leaf 73))) (.pivot 15 (.pivot 3 (.leaf 46) (.pivot 16 (.leaf 99) (.leaf 73))) (.leaf 19))) (.leaf 27)) (.leaf 47)))) (.pivot 14 (.pivot 1 (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 15 (.leaf 86) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 90)) (.leaf 80)))) (.pivot 13 (.pivot 2 (.leaf 49) (.pivot 15 (.leaf 33) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 90)) (.leaf 80)))) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 90)) (.leaf 75)))) (.pivot 3 (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 15 (.pivot 16 (.leaf 117) (.leaf 90)) (.leaf 66))) (.pivot 13 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 16 (.leaf 112) (.leaf 90)) (.leaf 66))) (.leaf 47))) (.leaf 6))) (.leaf 27)))) (.pivot 15 (.pivot 2 (.pivot 8 (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 3 (.leaf 5) (.pivot 14 (.leaf 87) (.pivot 16 (.leaf 119) (.leaf 41))))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 13 (.leaf 44) (.pivot 16 (.leaf 106) (.leaf 73)))) (.pivot 14 (.pivot 3 (.leaf 22) (.pivot 13 (.leaf 11) (.pivot 16 (.leaf 25) (.leaf 73)))) (.pivot 13 (.pivot 3 (.leaf 62) (.pivot 16 (.leaf 111) (.leaf 41))) (.leaf 17))))) (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.leaf 87) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 90)) (.leaf 43)))) (.pivot 13 (.pivot 1 (.leaf 44) (.pivot 14 (.leaf 11) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 90)) (.leaf 43)))) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 90)) (.leaf 75))))) (.pivot 14 (.pivot 1 (.leaf 48) (.pivot 0 (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 16 (.leaf 78) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 119) (.leaf 109)) (.leaf 6))) (.pivot 13 (.pivot 3 (.pivot 10 (.leaf 62) (.pivot 16 (.leaf 78) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 109)) (.leaf 6))) (.leaf 47)))) (.leaf 27))) (.pivot 8 (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.pivot 3 (.leaf 5) (.pivot 16 (.leaf 25) (.leaf 105))) (.leaf 67))) (.pivot 13 (.pivot 14 (.leaf 11) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 16 (.leaf 111) (.leaf 105))) (.leaf 67))) (.leaf 40))) (.pivot 3 (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.pivot 16 (.leaf 118) (.leaf 90)) (.leaf 67))) (.pivot 13 (.pivot 14 (.leaf 11) (.pivot 1 (.pivot 16 (.leaf 120) (.leaf 90)) (.leaf 67))) (.leaf 40))) (.leaf 4))) (.pivot 1 (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 16 (.leaf 41) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 116) (.leaf 105)) (.leaf 4))) (.pivot 13 (.pivot 3 (.pivot 10 (.leaf 64) (.pivot 16 (.leaf 41) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 105)) (.leaf 4))) (.leaf 40))) (.leaf 27)) (.leaf 2)))) (.leaf 36))) 160 264192 (by decide +kernel)
theorem forces_003119 : MaskForcesClause (m := 20) fixedMasks 32 264320 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 0 (.pivot 15 (.pivot 2 (.leaf 19) (.pivot 9 (.pivot 8 (.pivot 10 (.pivot 1 (.leaf 82) (.pivot 3 (.leaf 18) (.pivot 14 (.leaf 15) (.pivot 16 (.leaf 99) (.leaf 41))))) (.pivot 1 (.leaf 82) (.pivot 14 (.leaf 15) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 90)) (.leaf 43))))) (.pivot 14 (.pivot 1 (.leaf 17) (.pivot 3 (.pivot 10 (.leaf 18) (.pivot 16 (.leaf 73) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 99) (.leaf 109)) (.leaf 6)))) (.leaf 27))) (.pivot 14 (.pivot 1 (.leaf 17) (.pivot 3 (.pivot 8 (.pivot 10 (.leaf 12) (.pivot 16 (.leaf 73) (.leaf 90))) (.leaf 2)) (.pivot 8 (.pivot 10 (.pivot 16 (.leaf 25) (.leaf 105)) (.leaf 4)) (.leaf 2)))) (.pivot 1 (.pivot 8 (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 73) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 93) (.leaf 105)) (.leaf 4))) (.leaf 27)) (.leaf 67))))) (.pivot 9 (.pivot 2 (.pivot 8 (.pivot 10 (.pivot 14 (.leaf 50) (.pivot 1 (.leaf 2) (.pivot 3 (.leaf 4) (.pivot 16 (.leaf 96) (.leaf 41))))) (.pivot 1 (.leaf 2) (.pivot 14 (.leaf 50) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 90)) (.leaf 43))))) (.pivot 14 (.pivot 1 (.leaf 17) (.pivot 3 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 73) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 96) (.leaf 109)) (.leaf 6)))) (.leaf 27))) (.pivot 1 (.pivot 14 (.leaf 17) (.pivot 8 (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 73) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 93) (.leaf 78)) (.leaf 80))) (.leaf 27))) (.pivot 8 (.pivot 3 (.pivot 14 (.pivot 10 (.leaf 12) (.pivot 16 (.leaf 73) (.leaf 90))) (.leaf 48)) (.pivot 10 (.pivot 14 (.pivot 16 (.leaf 25) (.leaf 78)) (.leaf 48)) (.leaf 80))) (.leaf 66)))) (.leaf 36))) (.pivot 15 (.pivot 14 (.pivot 3 (.pivot 1 (.pivot 2 (.leaf 48) (.pivot 9 (.pivot 10 (.leaf 46) (.pivot 16 (.leaf 41) (.leaf 90))) (.leaf 3))) (.pivot 8 (.pivot 2 (.pivot 10 (.leaf 22) (.pivot 16 (.leaf 78) (.leaf 90))) (.pivot 9 (.leaf 15) (.leaf 3))) (.leaf 1))) (.pivot 10 (.pivot 16 (.pivot 8 (.leaf 25) (.pivot 1 (.pivot 2 (.leaf 48) (.pivot 9 (.leaf 99) (.leaf 3))) (.leaf 1))) (.leaf 110)) (.leaf 5))) (.pivot 1 (.pivot 8 (.pivot 3 (.pivot 2 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 78) (.leaf 90))) (.pivot 6 (.pivot 10 (.leaf 6) (.pivot 9 (.pivot 16 (.leaf 107) (.leaf 90)) (.leaf 3))) (.pivot 12 (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 107) (.leaf 90))) (.leaf 3)) (.leaf 13)))) (.pivot 10 (.pivot 2 (.pivot 16 (.leaf 106) (.leaf 110)) (.pivot 9 (.pivot 16 (.leaf 99) (.leaf 110)) (.leaf 3))) (.leaf 5))) (.leaf 27)) (.leaf 68))) (.pivot 2 (.pivot 9 (.pivot 1 (.pivot 8 (.leaf 2) (.pivot 14 (.pivot 3 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 41) (.leaf 90))) (.pivot 10 (.pivot 16 (.leaf 100) (.leaf 110)) (.leaf 5))) (.leaf 27))) (.pivot 14 (.pivot 3 (.pivot 8 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 102) (.leaf 90))) (.leaf 1)) (.pivot 8 (.pivot 10 (.pivot 16 (.leaf 25) (.leaf 110)) (.leaf 5)) (.leaf 1))) (.leaf 68))) (.leaf 36)) (.leaf 65)))) (.leaf 20)) 32 264320 (by decide +kernel)
theorem forces_002721 : MaskForcesClause (m := 20) fixedMasks 32 264192 := by
  exact mask_tree_join 7 forces_002722 forces_003119

#print axioms forces_000001
#print axioms forces_002084
#print axioms forces_002722
#print axioms forces_003119
#print axioms forces_002721

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002083 : MaskForcesClause (m := 20) fixedMasks 32 2048 := by
  exact mask_tree_join 18 forces_002084 forces_002721
theorem forces_003380 : MaskForcesClause (m := 20) fixedMasks 262272 2080 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 8 (.pivot 13 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 0 (.leaf 3) (.pivot 1 (.leaf 2) (.pivot 3 (.pivot 16 (.leaf 112) (.pivot 12 (.leaf 45) (.pivot 14 (.leaf 11) (.pivot 10 (.leaf 4) (.leaf 103))))) (.pivot 10 (.pivot 14 (.leaf 11) (.pivot 12 (.leaf 45) (.pivot 16 (.leaf 111) (.leaf 41)))) (.leaf 7))))) (.pivot 10 (.pivot 14 (.leaf 11) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 16 (.leaf 111) (.leaf 78))) (.leaf 48))) (.pivot 3 (.pivot 16 (.pivot 1 (.leaf 120) (.pivot 14 (.leaf 11) (.leaf 48))) (.leaf 104)) (.leaf 7))))) (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 2 (.leaf 3) (.pivot 15 (.pivot 3 (.pivot 16 (.leaf 117) (.pivot 12 (.leaf 88) (.pivot 14 (.leaf 15) (.pivot 10 (.leaf 5) (.leaf 103))))) (.pivot 10 (.pivot 14 (.leaf 15) (.pivot 12 (.leaf 88) (.pivot 16 (.leaf 99) (.leaf 41)))) (.leaf 7))) (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 14 (.pivot 16 (.leaf 118) (.leaf 104)) (.leaf 48))) (.pivot 10 (.pivot 14 (.pivot 16 (.leaf 25) (.leaf 78)) (.leaf 48)) (.leaf 7)))))) (.pivot 10 (.pivot 15 (.pivot 14 (.leaf 15) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 16 (.leaf 99) (.leaf 73))) (.leaf 17))) (.pivot 2 (.pivot 1 (.leaf 2) (.pivot 3 (.leaf 4) (.pivot 14 (.pivot 16 (.leaf 25) (.leaf 73)) (.leaf 17)))) (.leaf 19))) (.pivot 16 (.pivot 3 (.pivot 15 (.pivot 1 (.leaf 107) (.pivot 14 (.leaf 15) (.leaf 17))) (.pivot 2 (.pivot 1 (.leaf 2) (.pivot 14 (.leaf 102) (.leaf 17))) (.leaf 19))) (.leaf 7)) (.leaf 91))))) (.pivot 10 (.pivot 13 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 0 (.leaf 3) (.pivot 1 (.pivot 14 (.leaf 49) (.pivot 3 (.leaf 4) (.pivot 12 (.leaf 45) (.pivot 16 (.leaf 111) (.leaf 97))))) (.leaf 52))) (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 64) (.pivot 16 (.leaf 111) (.leaf 78))) (.leaf 63)) (.leaf 52)))) (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 15 (.pivot 1 (.pivot 14 (.leaf 86) (.pivot 3 (.leaf 5) (.pivot 12 (.leaf 88) (.pivot 16 (.leaf 99) (.leaf 97))))) (.leaf 52)) (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 5) (.pivot 16 (.leaf 116) (.leaf 78))) (.leaf 63)) (.leaf 52)))) (.pivot 14 (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 46) (.pivot 16 (.leaf 99) (.leaf 73))) (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 16 (.leaf 100) (.leaf 73))) (.leaf 19))) (.leaf 52)) (.leaf 58)))) (.pivot 1 (.pivot 14 (.pivot 13 (.pivot 15 (.leaf 33) (.pivot 2 (.leaf 49) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 104)) (.leaf 7)))) (.pivot 0 (.pivot 15 (.leaf 86) (.pivot 2 (.leaf 3) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 104)) (.leaf 7)))) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 91)) (.leaf 7)))) (.pivot 3 (.pivot 13 (.pivot 15 (.leaf 33) (.pivot 2 (.pivot 16 (.leaf 112) (.leaf 25)) (.leaf 63))) (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 15 (.pivot 12 (.leaf 88) (.pivot 16 (.leaf 117) (.leaf 25))) (.leaf 63))) (.leaf 58))) (.leaf 7))) (.leaf 52)))) (.pivot 2 (.pivot 15 (.pivot 8 (.pivot 10 (.pivot 13 (.pivot 0 (.leaf 19) (.pivot 1 (.leaf 44) (.pivot 3 (.leaf 62) (.pivot 14 (.leaf 11) (.pivot 16 (.leaf 111) (.leaf 41)))))) (.pivot 0 (.pivot 14 (.leaf 87) (.pivot 1 (.leaf 1) (.pivot 3 (.leaf 5) (.pivot 16 (.leaf 119) (.leaf 41))))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 16 (.leaf 106) (.leaf 73))) (.pivot 14 (.pivot 3 (.leaf 22) (.pivot 16 (.leaf 25) (.leaf 73))) (.leaf 17))))) (.pivot 13 (.pivot 1 (.leaf 44) (.pivot 3 (.pivot 0 (.leaf 19) (.pivot 14 (.leaf 11) (.pivot 16 (.leaf 78) (.leaf 103)))) (.leaf 7))) (.pivot 0 (.pivot 3 (.pivot 14 (.leaf 87) (.pivot 1 (.leaf 1) (.pivot 16 (.leaf 78) (.leaf 103)))) (.leaf 7)) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 91)) (.leaf 7))))) (.pivot 1 (.pivot 14 (.leaf 48) (.pivot 10 (.pivot 13 (.pivot 3 (.leaf 62) (.pivot 16 (.leaf 111) (.leaf 97))) (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 16 (.leaf 119) (.leaf 97))) (.leaf 58))) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 25)) (.leaf 7)))) (.leaf 52))) (.pivot 8 (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 11) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 16 (.leaf 111) (.leaf 94))) (.leaf 61))) (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.pivot 3 (.leaf 5) (.pivot 16 (.leaf 25) (.leaf 94))) (.leaf 61))) (.leaf 37))) (.pivot 3 (.pivot 13 (.pivot 1 (.pivot 16 (.leaf 120) (.leaf 99)) (.pivot 14 (.leaf 11) (.leaf 61))) (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.pivot 16 (.leaf 118) (.leaf 99)) (.leaf 61))) (.leaf 37))) (.leaf 7))) (.pivot 1 (.pivot 14 (.pivot 13 (.pivot 3 (.pivot 10 (.leaf 64) (.pivot 16 (.leaf 41) (.leaf 99))) (.pivot 10 (.pivot 16 (.leaf 111) (.leaf 94)) (.leaf 7))) (.pivot 0 (.pivot 3 (.pivot 10 (.leaf 5) (.pivot 16 (.leaf 41) (.leaf 99))) (.pivot 10 (.pivot 16 (.leaf 116) (.leaf 94)) (.leaf 7))) (.leaf 37))) (.leaf 15)) (.leaf 52)))) (.leaf 23))) 262272 2080 (by decide +kernel)
theorem forces_003785 : MaskForcesClause (m := 20) fixedMasks 262144 2208 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 13 (.pivot 9 (.pivot 8 (.pivot 10 (.pivot 15 (.pivot 2 (.leaf 19) (.pivot 1 (.leaf 82) (.pivot 3 (.leaf 18) (.pivot 14 (.leaf 15) (.pivot 16 (.leaf 99) (.leaf 41)))))) (.pivot 2 (.pivot 14 (.leaf 50) (.pivot 1 (.leaf 2) (.pivot 3 (.leaf 4) (.pivot 16 (.leaf 96) (.leaf 41))))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 16 (.leaf 93) (.leaf 78))) (.pivot 14 (.pivot 3 (.leaf 12) (.pivot 16 (.leaf 25) (.leaf 78))) (.leaf 48))))) (.pivot 15 (.pivot 1 (.leaf 82) (.pivot 3 (.pivot 2 (.leaf 19) (.pivot 14 (.leaf 15) (.pivot 16 (.leaf 73) (.leaf 103)))) (.leaf 7))) (.pivot 2 (.pivot 3 (.pivot 14 (.leaf 50) (.pivot 1 (.leaf 2) (.pivot 16 (.leaf 73) (.leaf 103)))) (.leaf 7)) (.pivot 3 (.pivot 16 (.leaf 73) (.leaf 104)) (.leaf 7))))) (.pivot 1 (.pivot 14 (.leaf 17) (.pivot 3 (.pivot 15 (.pivot 10 (.leaf 18) (.pivot 16 (.leaf 73) (.leaf 25))) (.pivot 2 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 73) (.leaf 25))) (.leaf 63))) (.pivot 10 (.pivot 15 (.pivot 16 (.leaf 99) (.leaf 97)) (.pivot 2 (.pivot 16 (.leaf 96) (.leaf 97)) (.leaf 63))) (.leaf 7)))) (.leaf 52))) (.pivot 2 (.pivot 15 (.leaf 19) (.pivot 14 (.pivot 1 (.leaf 17) (.pivot 3 (.pivot 8 (.pivot 10 (.leaf 12) (.pivot 16 (.leaf 73) (.leaf 99))) (.leaf 52)) (.pivot 8 (.pivot 10 (.pivot 16 (.leaf 25) (.leaf 94)) (.leaf 7)) (.leaf 52)))) (.pivot 1 (.pivot 8 (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 73) (.leaf 99))) (.pivot 10 (.pivot 16 (.leaf 93) (.leaf 94)) (.leaf 7))) (.leaf 15)) (.leaf 61)))) (.leaf 23))) (.pivot 15 (.pivot 14 (.pivot 3 (.pivot 9 (.pivot 1 (.pivot 10 (.leaf 46) (.pivot 16 (.leaf 41) (.leaf 111))) (.pivot 8 (.leaf 15) (.leaf 52))) (.pivot 2 (.pivot 1 (.leaf 48) (.pivot 8 (.pivot 10 (.leaf 22) (.pivot 16 (.leaf 78) (.leaf 111))) (.leaf 52))) (.leaf 23))) (.pivot 10 (.pivot 9 (.pivot 16 (.leaf 99) (.leaf 114)) (.pivot 2 (.pivot 1 (.leaf 48) (.pivot 8 (.pivot 16 (.leaf 25) (.leaf 114)) (.leaf 52))) (.leaf 23))) (.leaf 7))) (.pivot 1 (.pivot 8 (.pivot 3 (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 107) (.leaf 111))) (.pivot 2 (.pivot 10 (.leaf 6) (.pivot 16 (.leaf 78) (.leaf 111))) (.leaf 23))) (.pivot 10 (.pivot 9 (.pivot 16 (.leaf 99) (.leaf 114)) (.pivot 2 (.pivot 16 (.leaf 106) (.leaf 114)) (.leaf 23))) (.leaf 7))) (.leaf 11)) (.leaf 54))) (.pivot 2 (.pivot 9 (.pivot 1 (.pivot 8 (.leaf 2) (.pivot 14 (.pivot 3 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 41) (.leaf 111))) (.pivot 10 (.pivot 16 (.leaf 100) (.leaf 114)) (.leaf 7))) (.leaf 11))) (.pivot 14 (.pivot 3 (.pivot 8 (.pivot 10 (.leaf 4) (.pivot 16 (.leaf 102) (.leaf 111))) (.leaf 52)) (.pivot 8 (.pivot 10 (.pivot 16 (.leaf 25) (.leaf 114)) (.leaf 7)) (.leaf 52))) (.leaf 54))) (.leaf 33)) (.leaf 39)))) (.leaf 14)) 262144 2208 (by decide +kernel)
theorem forces_003379 : MaskForcesClause (m := 20) fixedMasks 262144 2080 := by
  exact mask_tree_join 7 forces_003380 forces_003785
theorem forces_004024 : MaskForcesClause (m := 20) fixedMasks 0 264224 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 9 (.pivot 8 (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.pivot 2 (.leaf 3) (.pivot 15 (.leaf 15) (.leaf 38))) (.leaf 84))) (.pivot 13 (.pivot 14 (.leaf 11) (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 15 (.leaf 33) (.leaf 38))) (.leaf 84))) (.leaf 30))) (.pivot 3 (.pivot 16 (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.leaf 118) (.leaf 84))) (.pivot 13 (.pivot 1 (.leaf 120) (.pivot 14 (.leaf 11) (.leaf 84))) (.leaf 30))) (.leaf 90)) (.leaf 7))) (.pivot 1 (.pivot 14 (.pivot 10 (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 15 (.leaf 86) (.leaf 38))) (.pivot 13 (.pivot 2 (.leaf 49) (.pivot 15 (.leaf 33) (.leaf 38))) (.leaf 30))) (.pivot 3 (.pivot 16 (.leaf 41) (.leaf 90)) (.leaf 7))) (.leaf 27)) (.leaf 52))) (.pivot 2 (.pivot 15 (.pivot 8 (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 14 (.leaf 87) (.leaf 84))) (.pivot 13 (.pivot 1 (.leaf 44) (.pivot 14 (.leaf 11) (.leaf 84))) (.leaf 30))) (.pivot 3 (.pivot 16 (.leaf 78) (.leaf 90)) (.leaf 7))) (.pivot 1 (.pivot 14 (.leaf 48) (.leaf 27)) (.leaf 52))) (.leaf 36)) (.leaf 23))) (.pivot 0 (.pivot 13 (.pivot 1 (.pivot 2 (.pivot 15 (.leaf 19) (.pivot 9 (.pivot 8 (.leaf 2) (.pivot 14 (.leaf 17) (.leaf 27))) (.leaf 36))) (.pivot 9 (.pivot 15 (.pivot 8 (.leaf 82) (.pivot 14 (.leaf 17) (.leaf 27))) (.leaf 38)) (.leaf 23))) (.pivot 8 (.pivot 14 (.pivot 9 (.pivot 10 (.pivot 2 (.leaf 50) (.pivot 15 (.leaf 15) (.leaf 38))) (.pivot 2 (.leaf 50) (.pivot 15 (.leaf 15) (.leaf 38)))) (.pivot 2 (.pivot 15 (.leaf 19) (.leaf 36)) (.leaf 23))) (.leaf 84)) (.leaf 52))) (.leaf 20)) (.leaf 14))) 0 264224 (by decide +kernel)

#print axioms forces_002083
#print axioms forces_003380
#print axioms forces_003785
#print axioms forces_003379
#print axioms forces_004024

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003378 : MaskForcesClause (m := 20) fixedMasks 0 2080 := by
  exact mask_tree_join 18 forces_003379 forces_004024
theorem forces_002082 : MaskForcesClause (m := 20) fixedMasks 0 2048 := by
  exact mask_tree_join 5 forces_002083 forces_003378
theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 11 forces_000001 forces_002082

#print axioms forces_003378
#print axioms forces_002082
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1792, 1280, 1920, 1920, 1536, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 264, 272, 288, 320, 513, 514, 516, 520, 672, 704, 1025, 1026, 1028, 1032, 1040, 1184, 1216]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[160, 576, 640, 1088, 1152], [257], [258], [260], [264], [513], [514], [516], [520]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6240, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨387, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨774, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨645, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1548, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1161, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1290, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3112, ⟨[(3,8), (5,8), (3,9), (5,9)], [264]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨266336, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨267304, ⟨[(5,7), (6,7), (3,8), (5,8), (3,9), (6,9)], [264]⟩⟩,
  .edge ⟨786528, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨24960, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨25865, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨6337, ⟨[(5,7), (6,7), (0,8), (6,8), (0,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨2209, ⟨[(0,8), (5,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨49920, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5192, ⟨[(3,8), (6,8), (3,9), (6,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨24579, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨42505, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨40965, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨272512, ⟨[(0,9), (5,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨534656, ⟨[(5,7), (6,7), (0,9), (5,9), (0,10), (6,10)], [513]⟩⟩,
  .edge ⟨50444, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨2596, ⟨[(2,8), (5,8), (2,9), (5,9)], [260]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨527432, ⟨[(5,7), (6,7), (3,8), (6,8), (3,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨83200, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨148760, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩,
  .edge ⟨280832, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨6724, ⟨[(5,7), (6,7), (2,8), (6,8), (2,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨271012, ⟨[(2,8), (5,8), (0,9), (2,9), (0,10), (5,10)], [260]⟩⟩,
  .edge ⟨270369, ⟨[(0,8), (5,8), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨535045, ⟨[(5,7), (6,7), (0,8), (2,8), (2,9), (5,9), (0,10), (6,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47300, ⟨[(5,7), (6,7), (2,8), (6,8), (0,9), (5,9), (0,10), (2,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨41600, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨47681, ⟨[(5,7), (6,7), (0,8), (6,8), (2,9), (5,9), (0,10), (2,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨559616, ⟨[(5,7), (6,7), (2,9), (5,9), (2,10), (6,10)], [516]⟩⟩,
  .edge ⟨297472, ⟨[(2,9), (5,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨43553, ⟨[(0,8), (5,8), (2,9), (5,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨294948, ⟨[(2,8), (5,8), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨43172, ⟨[(2,8), (5,8), (0,9), (5,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨272901, ⟨[(0,8), (2,8), (2,9), (5,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨81930, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨147474, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨281610, ⟨[(1,8), (3,8), (3,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨41350, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨274560, ⟨[(5,7), (6,7), (0,9), (6,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨50698, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨272643, ⟨[(0,8), (1,8), (1,9), (5,9), (0,10), (5,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49158, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨25222, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨25349, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨6466, ⟨[(5,7), (6,7), (1,8), (6,8), (1,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨2338, ⟨[(1,8), (5,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨30914, ⟨[(5,7), (6,7), (1,8), (6,8), (0,9), (5,9), (0,10), (1,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨26786, ⟨[(1,8), (5,8), (0,9), (5,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨534787, ⟨[(5,7), (6,7), (0,8), (1,8), (1,9), (5,9), (0,10), (6,10)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨31041, ⟨[(5,7), (6,7), (0,8), (6,8), (1,9), (5,9), (0,10), (1,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨542976, ⟨[(5,7), (6,7), (1,9), (5,9), (1,10), (6,10)], [514]⟩⟩,
  .edge ⟨26913, ⟨[(0,8), (5,8), (1,9), (5,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨559237, ⟨[(5,7), (6,7), (0,8), (2,8), (0,9), (5,9), (2,10), (6,10)], [257]⟩⟩,
  .edge ⟨55874, ⟨[(5,7), (6,7), (1,8), (6,8), (2,9), (5,9), (1,10), (2,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨51746, ⟨[(1,8), (5,8), (2,9), (5,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨42124, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨51492, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25738, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨297093, ⟨[(0,8), (2,8), (0,9), (5,9), (2,10), (5,10)], [257]⟩⟩,
  .edge ⟨297222, ⟨[(1,8), (2,8), (1,9), (5,9), (2,10), (5,10)], [258]⟩⟩,
  .edge ⟨281094, ⟨[(1,8), (2,8), (2,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨280707, ⟨[(0,8), (1,8), (0,9), (5,9), (1,10), (5,10)], [257]⟩⟩,
  .edge ⟨543238, ⟨[(5,7), (6,7), (1,8), (2,8), (2,9), (5,9), (1,10), (6,10)], [258]⟩⟩,
  .edge ⟨542851, ⟨[(5,7), (6,7), (0,8), (1,8), (0,9), (5,9), (1,10), (6,10)], [257]⟩⟩,
  .edge ⟨55620, ⟨[(5,7), (6,7), (2,8), (6,8), (1,9), (5,9), (1,10), (2,10)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨559366, ⟨[(5,7), (6,7), (1,8), (2,8), (1,9), (5,9), (2,10), (6,10)], [258]⟩⟩,
  .edge ⟨73737, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨139281, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨273417, ⟨[(0,8), (3,8), (3,9), (5,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨295714, ⟨[(1,8), (5,8), (1,9), (2,9), (2,10), (5,10)], [258]⟩⟩,
  .edge ⟨295585, ⟨[(0,8), (5,8), (0,9), (2,9), (2,10), (5,10)], [257]⟩⟩,
  .edge ⟨98316, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨163860, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297996, ⟨[(2,8), (3,8), (3,9), (5,9), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨270754, ⟨[(1,8), (5,8), (0,9), (1,9), (0,10), (5,10)], [258]⟩⟩,
  .edge ⟨41731, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨279332, ⟨[(2,8), (5,8), (1,9), (2,9), (1,10), (5,10)], [260]⟩⟩,
  .edge ⟨278562, ⟨[(1,8), (5,8), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨278945, ⟨[(0,8), (5,8), (0,9), (1,9), (1,10), (5,10)], [257]⟩⟩,
  .edge ⟨49795, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨49541, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299520, ⟨[(5,7), (6,7), (2,9), (6,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨80961, ⟨[(5,7), (6,7), (0,8), (6,8), (3,9), (5,9), (0,10), (3,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨330752, ⟨[(3,9), (5,9), (3,10), (5,10)], [520]⟩⟩,
  .edge ⟨76833, ⟨[(0,8), (5,8), (3,9), (5,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4418, ⟨[(1,8), (6,8), (1,9), (6,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨75011, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨100904, ⟨[(3,8), (5,8), (2,9), (5,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨4676, ⟨[(2,8), (6,8), (2,9), (6,9)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨75269, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨84264, ⟨[(3,8), (5,8), (1,9), (5,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨348456, ⟨[(5,7), (6,7), (3,8), (5,8), (1,9), (6,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨99840, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨83462, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨266788, ⟨[(5,7), (6,7), (2,8), (5,8), (2,9), (6,9)], [260]⟩⟩,
  .edge ⟨82700, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨85026, ⟨[(1,8), (5,8), (3,9), (5,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101412, ⟨[(2,8), (5,8), (3,9), (5,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨330252, ⟨[(2,8), (3,8), (2,9), (5,9), (3,10), (5,10)], [260]⟩⟩,
  .edge ⟨99590, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨99082, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨266530, ⟨[(5,7), (6,7), (1,8), (5,8), (1,9), (6,9)], [258]⟩⟩,
  .edge ⟨329994, ⟨[(1,8), (3,8), (1,9), (5,9), (3,10), (5,10)], [258]⟩⟩,
  .edge ⟨329865, ⟨[(0,8), (3,8), (0,9), (5,9), (3,10), (5,10)], [257]⟩⟩,
  .edge ⟨74880, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74380, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨266401, ⟨[(5,7), (6,7), (0,8), (5,8), (0,9), (6,9)], [257]⟩⟩,
  .edge ⟨75944, ⟨[(3,8), (5,8), (0,9), (5,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨4289, ⟨[(0,8), (6,8), (0,9), (6,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨83075, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨98953, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨82313, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨99461, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74122, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgiXAMTLACOlAAxPAAGBAAAcAAIbAAAoAAeDAALRAABoAANdAACoAATTAAQFAAAuAASfAABIAAAmAAZVAAYFAAXfAABMAAAeAABkAAdFAAcfAABMAAAeAABkAAoFAAhTAAAuAAjfAABMAAnRAAmdAAA2AAAiAACkAAwfAArTAABIAAvRAAudAAA2AAAiAAAEAAAmABPTAA0FAAAuAA2fAABIAA8RAA5DAABoAA7dAAA2AABgABCVAA_HAAAOABBhAAC0AACcABKBABFbAAA8ABJDABIdAACoAAAWAABYABODABNdAACoAACuAAACABnRABSDAABoABUdAAA2ABaVABXHAAAOABZhAAC0AABSABiBABdbAAA8ABhFABgfAABMAABCAABiABmFABlfAABMAACsAAAGAB5VABqHAAAOABshAAC0AB0BABvbAAA8ABzDABydAACoAAAWAADwAB4DAB3dAACoAADsAAACACFBAB8bAAA8ACEdAB_DAACoACDFACCfAABMAABCAAAEAAAWACNDACIdAACoACMFACLfAABMAAAeAAAGAAACAF-PACRBAAAcAD7bAC4fACVFAABOACXTAABCACpDACadAABsACiHACdRAABoACfVAAAOAChhAADkAAAyACkRAABoACoVACnhAADeAADMAAAIAC3RACsdAAAWACyHACvVAAAOACxhAADkAADIAC2VAC1hAADeAABSAAAIAAAEADWdAC7DAABsAC9RAAAWADJHADAVAAAOADGTADDFAAAuADFhAADkAADUADIhAADkAADGADRTADMFAAAuADQVADPhAADeAACcAAAMADVVADUhAADeAADWAAAMADmHADZVAAAOADjTADcFAAAuADiDADfRAABoADhhAADkAAAyAABgADlhAADkAADGADyTADpFAAAuADxDADsRAABoADwVADvhAADeAACcAAAsAABgAD2DAD1RAABoAAAeAD6VAD5hAADeAABSAABcAEhTAD-FAAAuAEgfAEPdAECDAAB6AEERAAAeAEKHAEHVAAAOAEJhAAC8AAC6AEOVAENhAADGAACSAAAMAEfDAEYHAETRAABoAEVVAAAOAEXhAAC8AAAyAEaRAABoAEeVAEdhAADGAACSAAAYAAAiAAAmAE_RAEkDAABoAE-dAExHAEoVAAAOAEufAErFAAB-AEthAADCAADAAEwhAADCAADGAE5fAE0FAAB-AE4VAE3hAAAyAACSAAAIAE9VAE8hAAAyAACSAAAkAAAiAFbVAFQfAFHFAFEHAAAOAFGhAADQAACSAFJHAAAOAFPdAFODAFNhAADOAACSAAAEAABkAFaDAFTHAAAOAFZFAFYdAFXhAADOAACSAAAeAAAmAACkAFzfAFqFAFlDAFgdAABgAFkHAFjhAACcAAAyAAAYAFpHAFohAACcAAC6AAAMAFydAFxDAFwHAFvhAABSAADAAAAIAAAEAABkAF9FAF8DAF7HAF6dAF5hAABSAADGAAAeAAAkAACkAAAmAIgTAGBFAAAuAHJfAGgRAGFDAABoAGHdAAAeAGVbAGKBAABKAGQHAGNVAAAOAGPhAAC8AADoAGUVAGThAADGAABSAAAKAGbHAGYVAAAOAGahAAC8AADeAGfVAGehAADGAABSAACAAG0VAGjHAAAOAGtbAGmBAABKAGsDAGpdAAB6AGrhAADGAADsAAACAGxDAGwdAAB6AAAWAGzhAADGAADwAHAbAG3BAABKAG_DAG6dAAB6AG-HAG9hAAC8AAAyAAAKAAACAHIdAHDDAAB6AHHHAHGhAAC8AADeAAAMAAAWAHhRAHMDAABoAHgdAHTVAHQHAAAOAHShAAAyAACcAHbbAHWBAAB0AHaHAHZhAADCAADuAAAKAHfHAHehAADCAADeAAB8AABgAH9VAHybAHpBAHmHAAAOAHohAAC2AACcAHrHAAAOAHxdAHwDAHvhAADOAACcAAACAACuAH8DAH1HAAAOAH7BAH6dAH5hAADOAACcAAAWAAAmAABYAIVbAIMBAIHDAICdAAAiAIGHAIFhAACSAAAyAAAsAILHAIKhAACSAADUAAAMAIUdAITDAISHAIRhAABSAADuAAAKAAACAACuAIfBAIeDAIdHAIcdAIbhAABSAADeAAAWAAB8AABYAAAmAKWRAJTVAIkDAABoAI6dAInHAAAOAIzbAIqBAAB0AIyFAItfAAB-AIxZAIwhAAAyAADqAACwAAAGAI5fAI2FAAB-AI4hAAAyAADgAABCAJKbAJBBAI-HAAAOAJAhAAC2AABSAJJfAJIFAJFHAAAOAJHhAADQAABSAAAGAACsAJSfAJRFAJOHAAAOAJQhAADQAABSAABiAABCAJ9bAJmBAJXdAAB0AJZDAABoAJhfAJcFAAAmAJgHAJfhAACSAADIAAAIAJlHAJkhAACSAADGAABcAJ8FAJxfAJqDAABoAJsdAAB-AJwHAJvhAACcAADoAAAKAJzDAABoAJ7dAJ6HAJ5ZAJ4hAADCAADGAACwAAAKAACsAAAGAKVfAKIFAKBDAABoAKDdAAB-AKHHAKGhAACcAADeAACAAKUBAKLDAABoAKTdAKSHAKRZAKQhAADCAADeAABaAAAIAABiAAAGAABCALmbAK_BAKqVAKbhAAC2AKdHAAAOAKlfAKgFAAAmAKkDAKjdAAAiAADMAAAEAKpDAKodAAAiAAAeAADWAK2fAKtFAAAmAK1DAK0HAKxdAAAiAKzhAACSAAAyAAAIAAAEAK-dAK5DAAAiAK9HAK8hAACSAADGAAAMAAAeALlDALkFALRfALKHALFVAAAOALHdAABgALJhAACcAAAyALQVALNdAABgALPhAADQAADsAAAKALbHALUVAAAOALadALZZALYhAABSAADGAACwAAAeALjhALiZALhdALgVAADOAAAKAAAeAACwAADqAAAGAAACAMSfAL7FALyVALrHAAAOALthAADQALxDALwdAABgAAAWAADwAL6dAL1DAABgAL5HAL4hAACcAADeAAAMAAAWAMRBAMQDAMHHAMAVAAAOAMGdAMFZAMEhAABSAADeAABaAAAWAMPhAMOZAMNdAMMVAADOAAAIAAAWAABaAADgAAAEAAAGAABCAWllAQYPAMXbAAAoAOJBAM-fAMbFAACCAMdTAABIAMvDAMgdAACIAMoHAMjRAAACAMlVAAAKAMnhAADcAAAyAMqRAAACAMuVAMthAAC0AADMAAAIAM9RAMydAAA2AM4HAM1VAAAKAM3hAADcAADIAM8VAM7hAAC0AABSAAAIAAAEANmdANBDAACIANDRAAA2ANPHANGVAAAKANMFANJTAAAGANLhAADcAADGANOhAADcAADUANhFANaNANTZAAAaANVTAAAGANZVANYhAAC0AADWAAAMANgVANdTAAAGANfhAAC0AADWAAAMANlVANkhAAC0AACcAAAMAN0HANpVAAAKANrhAADcANzRANuDAAACANyFANxTAAAGAADGAABgAAAyAOADAN3RAAACAN7FAN6TAAAGAAAeAN_VAN-hAAC0AACcAAAsAOIFAODTAAAGAOHVAOGhAAC0AABSAABcAABgAPRfAOMTAABIAOuFAOfDAOQRAACEAOYHAOTVAACgAOVdAABgAOXhAACcAAAyAOadAABgAOeVAOdhAAC0AACSAAAYAOtdAOiRAAA2AOoHAOlVAACgAOnhAACcAAC6AOsVAOrhAAC0AACSAAAMAAAiAO-RAOxdAAA2AO9DAO4HAO1VAAAMAO3hAADaAADAAO8VAO7hAAC0AACSAAAIAAAiAPIVAPHDAPGdAPDHAABWAPFhAAC0AACSAABkAAAEAPQdAPPDAPOHAPNhAABSAADAAAAIAAAEAABkAQXFAP0TAPjdAPWDAACGAPYRAAA2APeHAPbVAAAIAPdhAADSAAC6APiVAPhhAAC0AACSAAAMAPzDAPsHAPnRAAAEAPpVAAAIAPrhAADSAAAyAPuRAAAEAPyVAPxhAAC0AACSAAAYAAAiAQERAP3dAAA2AQDDAP-HAP7VAAAMAP9hAADaAADGAQCVAQBhAAC0AACSAAAkAAAiAQOVAQNDAQMdAQJHAABWAQLhAAC0AACSAAAeAACkAQWDAQVHAQUdAQThAABSAADGAAAeAAAkAACkAAAmAS8TAQbfAABIARjFAQ6RAQfDAAAEAQhdAAA2AQvBAQkbAABQAQqHAQnVAAAIAQphAADSAADeAQuVAQthAAC0AABSAACAAQ1HAQyVAAAIAQ0hAADSAADoAQ5VAQ4hAAC0AABSAAAKAROVAQ9HAAAIARHBARAbAABQARGdARDDAACGARFhAAC0AADwAAAWARNDARKdAACGARMhAAC0AADsAAACARaBARRbAABQARZdARUDAACGARYHARXhAADSAADeAAAMAAAWARiDARddAACGARhHARghAADSAAAyAAAKAAACASBRARmdAAA2ASADAR1BARqbAABeARwHARtVAAAMARvhAADaAADeAR0VARzhAAC0AACcAAB8AR7HAR4VAAAMAR6hAADaAADuAR_VAR-hAAC0AACcAAAKAABgASbVASSBASJbASGHAACWASIhAAC0AACcASRDASQdASNHAABWASPhAAC0AACcAAAWAABYASaDASZdASWHAABWASYhAAC0AACcAACuAAACASzBASsDASldASgbAAAiASkHASjhAABSAADeAAB8ASrHASqbASphAACSAAAyAAAWAAAsASyHASxbASwhAACSAADUAABYAAAMAS7DAS6HAS5dAS4hAABSAADuAACuAAAKAAACAUqRATtVATAdAAA2ATUDATDHAAAMATNBATGbAABeATMfATJFAACEATLhAAC0AADgAABCATTFATQfAACEATShAAC0AADqAAAGATkBATbbATYHAACWATahAAC0AABSATjFATifATfHAACgAThhAAC0AABSAABCAABiATsFATrfAToHAACgATqhAAC0AABSAACsAAAGAUVBAUAbATxDAABeATzdAAA2AT7FAT2fAAAmAT6HAT5hAACSAADGAABcAT_HAT-hAACSAADIAAAIAUCdAAA2AUMDAULfAUGFAACEAUKHAUJhAADaAADeAAAIAABCAUUFAUTHAUSfAURhAACcAADeAABCAACAAABiAUpFAUgfAUZDAACEAUbdAAA2AUfHAUehAACcAADoAAAKAUoHAUjdAAA2AUnDAUmhAADaAADGAACsAAAKAAAGAVoVAVTBAU-bAUvHAACWAUxhAAC0AU5DAU0dAAAiAU4FAU3fAAAmAAAeAADMAU9FAU8fAAAmAADWAAAEAVSdAVJDAVCHAABWAVIfAVFFAABgAVHhAAC0AADgAABCAVRFAVQfAVNHAACgAVPhAAC0AADwAABCAAAEAAAWAVnDAVedAVXHAABWAVdFAVafAABgAVchAAC0AADqAAAGAVmFAVlfAViHAACgAVkhAAC0AADsAAAeAAAGAAACAWUBAV_bAV2DAVtdAAAiAV1fAVwFAAAmAV0HAVzhAACSAAAyAAAIAAAeAV-FAV5fAAAmAV9HAV8hAACSAADGAAAMAAAEAWTdAWKDAWJfAWEFAABgAWIHAWHhAABSAADeAAAIAABCAWSFAWRhAWQHAWPfAACcAABCAAAMAADeAAAEAAAWAWkDAWjFAWiHAWddAWafAABgAWchAABSAADGAWhfAWghAACcAAAyAAAeAAAKAAAGAAACAdvZAa2BAX5PAWqNAAAaAXQDAW7dAWubAAAiAW2fAWxFAABgAWzTAACsAW1nAACMAAAUAW6FAW5nAACMAAAUAABMAW9RAAACAXHFAXEfAXBbAAAmAXDnAAB2AAAUAXGTAAAGAAAeAXPfAXOTAXLbAABCAXNnAABGAAAUAACmAABMAXmFAXbfAXUbAAAmAXadAXXRAACuAXZnAAB2AAAUAACoAXdTAAAGAXldAXkRAXhbAAAWAXjnAAByAAAUAACYAACoAX4dAXvRAXqbAAAWAXufAXtnAAByAAAUAABMAX3fAX2TAXzbAABCAX1nAABGAAAUAAAEAABMAACoAZpbAYuDAYNRAX-NAABmAYAdAAAiAYIfAYDFAAAmAYFTAACkAYHnAABuAAAUAYMFAYLnAABuAAAUAABMAYdFAYYTAYRNAAA4AYTdAAAiAYVfAAAmAYXnAAA-AAAUAYadAAAiAYcfAAAmAAAeAYfdAAAiAYtfAYsTAYnVAYkNAABEAYmnAABGAAAUAYpNAABEAYrnAABGAAAUAACmAABMAZMFAY7TAYyNAAA4AY6dAY1RAABkAY3fAAAmAY5nAAA-AAAUAACoAY9fAAAmAZLdAZKRAZFVAZCNAABwAZEnAAByAAAUAZHNAABwAZJnAAByAAAUAACYAACoAZodAZfRAZefAZRTAAAeAZXVAZUNAABwAZWnAAByAAAUAZdHAZaNAABwAZcnAAByAAAUAAAIAABMAZnfAZmTAZjNAABEAZlnAABGAAAUAAAEAABMAACoAaXDAaEFAZ3RAZuNAABmAZ0fAZxdAABgAZznAACQAAAUAZ2TAAAEAABCAaDdAaATAZ7NAAA4AZ9fAABgAZ_nAACKAAAUAaCfAABgAABCAAAWAaWTAaVfAaORAaJNAABmAaLdAAAeAaNnAABGAAAUAaUdAaRNAAB4AaTnAABGAAAUAAAWAABMAAA6Aa1RAa0dAajTAacfAAAeAaiFAafNAAA4AahnAAByAAAUAABMAazFAayfAatVAaoHAAAsAaqNAACOAasnAAByAAAUAavNAACOAaxnAAByAAAUAABCAAA6AACoAACiAdubAcZPAbudAa7RAAAWAbVDAbGFAa_TAABiAbBfAABgAbDNAABqAbFnAAAqAAAUAbUfAbJTAABCAbPHAbMNAABqAbOnAAAqAAAUAbRNAABqAbTnAAAqAAAUAABMAbfTAbYfAABCAbeFAbbNAAA4AbdnAAAqAAAUAABMAbtfAbsFAbnHAbkNAABAAbmnAAAqAAAUAbpNAABAAbrnAAAqAAAUAAAEAACYAcYDAb9RAbyNAABmAb4fAb1FAABYAb3nAAAqAAAUAb8FAb7nAAAqAAAUAABMAcHTAcAfAABCAcGFAcDNAAA4AcFnAAAqAAAUAABMAcXFAcWfAcRVAcMHAAB8AcONAABAAcQnAAAqAAAUAcTNAABAAcVnAAAqAAAUAAAeAACmAACoAdNRAcwDAcdNAABmAcrfAckFAchdAABgAcjnAACQAAAUAcqTAcndAAAeAcpnAABGAAAUAAAGAcvFAcuTAAAEAACaAABMAdMdAc7TAc0fAAAeAc6FAc3NAAA4Ac5nAAByAAAUAABMAdLfAdKFAdFHAdAVAAAsAdCNAACOAdEnAAByAAAUAdHNAACOAdJnAAByAAAUAAAGAACaAACoAdtdAdmTAdlDAdYFAdTNAAA4AdVfAABgAdXnAACKAAAUAdkfAdfHAdcNAAB4AdenAABGAAAUAdhNAAB4AdjnAABGAAAUAABMAAACAdsfAdrDAdqFAABgAAAGAAACAACaAACqAAA8AfjPAeyTAelDAeMBAd1FAAAGAeLfAd4dAACsAd6bAABCAeCHAd9VAAAKAd_RAAACAeBhAADqAAAyAeKVAeJNAeGRAAACAeIhAADGAADEAAAQAAASAABMAekbAePfAABCAejFAeSdAABiAeaHAeVVAAAIAeXRAAAEAeZhAADgAAAyAeiVAehNAeeRAAAEAeghAADeAADEAAAQAAASAABMAAA8AexdAewRAepbAAAWAerfAAAeAevBAeuFAAAGAABMAAA8AADYAACoAfiFAfhfAfYDAfFBAe4RAAACAe6dAABgAfAHAe9VAAAKAe_hAACcAAAyAfEVAfDhAADuAADEAAASAfXbAfIRAABYAfQHAfLVAAB8AfNdAABgAfPhAACcAAAyAfWVAfTdAABgAfVhAADeAADEAAASAAA8AfgRAffdAfcBAACuAfebAAAWAAA8AACoAADYAACwAADKAghBAggbAgRDAf8FAfpfAAAmAf7TAfsdAAAiAf0VAfvRAAAEAfxHAAAIAfzhAADAAADEAf6HAf3RAAAEAf5hAACSAAAyAAASAACwAgQTAgPfAgARAACkAgIHAgDVAAAkAgFdAAAiAgHhAACSAAAyAgOVAgLdAAAiAgNhAADGAADEAAASAABMAADKAgfRAgedAgZTAgWFAABkAgYfAAAeAABMAgdFAgcfAAAmAACwAADKAACoAADYAABaAADiA0yLAqhlAjYZAhlPAgoBAADiAgqbAABaAg6DAgtRAADYAgvdAACoAg1TAgyFAADKAg0fAACwAAAmAg5FAg4fAABMAAAeAABkAhQFAg9TAADKAg_fAABMAhPRAhIHAhDVAAASAhHdAhGhAADEAADGAAAiAhOVAhNdAhMhAAAyAACSAAAiAAAkAACkAhkfAhTTAACwAhjdAhcVAhXHAAASAhbRAhahAAAyAACSAAAEAhiRAhhHAhghAADEAADAAAAIAAAEAAAiAAAmAiXTAhoFAADKAhqfAACwAh0DAhtRAADYAhvdAACoAhzBAhybAAA8AAAWAACuAiIBAh3bAAA8AiHRAiAHAh7VAAASAh_dAh-hAADEAADeAABgAiGVAiFdAiEhAAAyAACcAABgAAB8AABYAiWRAiVdAiQHAiNVAAASAiPhAADEAADuAiUVAiThAAAyAACcAAAKAABgAAACAilDAiadAACoAicRAADYAikbAijfAigBAAA8AiiFAABMAAAGAAAeAAAWAi_BAiobAAA8Ai-fAirFAABMAi9dAi2HAivVAAASAixNAAAQAi1RAi0hAADEAADeAAAEAi8VAi7RAi6hAAAyAADgAAAEAAAIAABiAABCAjXFAjCfAABMAjWdAjVbAjOHAjHVAAASAjJNAAAQAjNRAjMhAADEAADGAAACAjUVAjTRAjShAAAyAADqAAACAAAKAABCAACsAAAGAmSBAjbbAAA8AkxPAj-RAjfdAACqAjnTAjifAACaAjkDAAACAjmFAAAGAABgAjpDAAACAj3FAjsfAABMAjyHAjxNAjwnAAAUAABGAAB4Aj2NAj1nAAAUAABGAAB4Aj9NAj8fAj7nAAAUAACKAABgAAA4AkcDAkBdAACoAkTTAkEfAACaAkGFAAAGAkMHAkLNAkKnAAAUAAByAACOAkSVAkRNAkQnAAAUAAByAACOAAAsAkbfAkWFAABMAkaNAkZnAAAUAAByAAA4AAAeAkwNAkjfAkgFAABMAkiTAACaAAAEAkrFAkmTAAAGAkqdAkpnAAAUAABGAAAeAkvdAkunAAAUAACQAABgAABmAlddAk0DAACoAlQRAlHTAk4FAACmAk6fAAAeAlAVAk_NAk-nAAAUAAAqAABAAlGHAlFNAlEnAAAUAAAqAABAAAB8AlPfAlKFAABMAlONAlNnAAAUAAAqAAA4AABCAlcNAlXfAlUFAABMAlWnAAAUAAAqAlbFAlanAAAUAAAqAABYAABmAmRRAl4DAlvTAlifAACYAlkFAAAEAlqHAlpNAlonAAAUAAAqAABAAluNAltnAAAUAAAqAABAAl3fAlyFAABMAl2NAl1nAAAUAAAqAAA4AABCAmIFAl7fAABMAmHTAmCHAmBNAmAnAAAUAAAqAABqAmGNAmFnAAAUAAAqAABqAABCAmQTAmPfAmONAmNnAAAUAAAqAABqAABgAABiAAAWApQPAnhbAm0DAmXRAACiAmZdAACoAmrTAmcFAAA6AmefAABCAmkVAmjNAminAAAUAAByAACOAmqHAmpNAmonAAAUAAByAACOAAAsAmzfAmuFAABMAmyNAmxnAAAUAAByAAA4AAAeAnIFAm3TAAA6Am5fAABMAnBRAm8dAAAWAnANAm_nAAAUAABGAAB4AnHNAnGdAnFnAAAUAABGAAAeAABmAnWRAnLdAAAWAnPTAnOfAABCAABgAnVNAnUfAnTnAAAUAACKAABgAAA4AngNAnbfAnaTAABCAAAEAnfdAnenAAAUAACQAABgAABmAodDAoAFAnldAACoAnvRAnofAABMAnqTAAAEAnuNAntnAAAUAABGAABEAnxfAABMAn_TAn6VAn1HAAAIAn5NAn4nAAAUAAByAABwAn-NAn9nAAAUAAByAABwAAAeAoSTAoRfAoEdAACoAoGRAACYAoMVAoLNAoKnAAAUAAByAABwAoQNAoPnAAAUAAByAABwAAAmAocNAoVdAACoAobRAoafAoZnAAAUAAA-AAAmAABkAAA4Ao_RAowFAovdAoifAABMAokTAACmAoqVAopNAoonAAAUAABGAABEAouNAotnAAAUAABGAABEAAAiAo2TAo1dAo0fAAAeAAAmAAAiAo-NAo9dAo8fAo7nAAAUAAA-AAAmAAAiAAA4ApPNApOdApHfApEFAABMApGnAAAUAABuApNFApMTApLnAAAUAABuAACkAAAmAAAiAABmAqgNAp7DApmFApVdAACoApfRApYfAABMApaTAAAEApebApdnAAAUAABGAABCAplbApifAABMApknAAAUAAByAAAWApyfApxTApqdAACoApsRAACYApwbApvnAAAUAAByAAAWAAAGAp6bAp1dAACoAp5RAp4nAAAUAAB2AACuAAAmAqRdAqQRAqHFAqAfAABMAqCTAACmAqGbAqFnAAAUAABGAABCAqLfAqKTAAAeAAAGAqPbAqOnAAAUAAB2AAAmAAACAqfbAqYfAqVFAABMAqXnAAAUAACMAqeFAqdTAqcnAAAUAACMAACsAABgAAAiAAAaAwvPAuMTAsfRAriVAq3BAqoDAAACAqqFAAAGAqsHAAAKAqydAqvfAAAeAqxhAAAyAACcAq2fAq1hAADGAABSAABgArNbAq6dAAAWArEDAq9FAAAEAq_hAADeArBHAAAMArDfAABCAACcArGfAABCArMFArJHAAAIArLhAADeAABSAABgArXDArQFAAAEArWfArTHAAAMArVhAADGAACSAAAmArhdArafAAAeArgFArdHAAAIArfhAAAyAACSAAAmAAAiAr4BArlDAAACArvdAroFAAAGArqfAAAeAruHArthAADsAAC0AACgAr3HAryFAAAGAr2fAr1hAADqAAC0AABgAABWAsObAr7dAAAWAsFDAr-FAAAEAsAfAABCAsEHAsDhAADwAAC0AACgAsNHAsIfAABCAsMFAsLhAADgAAC0AABgAABWAseHAsdhAsWDAsTFAAAEAsVfAADWAAAmAscdAsZFAADMAsbfAAAeAAAmAAAiAAC0AACWAtdVAs2BAsjFAAAGAstfAsmHAAAKAssdAspDAACsAsrhAADGAADaAAA2As1DAs0dAsxHAAAKAszhAADoAACcAAA2AACEAtMbAtLdAtCDAs7FAABiAs9HAACAAs_fAABCAtBhAADeAACcAtEfAABCAtKFAtHHAAAIAtJhAADeAADaAACEAAA2AtcDAtbdAtUFAtRHAAAIAtThAADIAACSAtafAtXHAABcAtZhAADGAACSAAAmAAA2AABeAuLdAt4DAtpBAtiFAAAGAtkfAACsAtoHAtnhAABSAAC0AACgAtzbAtsFAABiAtufAABCAtyHAtxhAABSAAC0AACgAt3HAt2hAABSAAC0AACWAuKHAuBBAt8FAAAGAuAfAt_hAADqAAC0AACEAuJbAuEfAABCAuIFAuHhAADgAAC0AACEAABeAAAMAAA2AwufAvnFAvKRAuxVAuaBAuTDAAACAuVHAAAKAuXdAACuAuZhAADuAABSAuiDAudHAAAMAufbAABYAuhhAADUAACSAuqdAulHAAAsAunbAAAWAuphAAAyAACSAuwbAutHAAB8AuvhAADeAABSAAAiAu7BAu0DAAACAu2dAACuAu6HAu5hAACcAAC0AABWAvFbAu-DAABYAvAdAAAWAvEHAvDhAACcAAC0AABWAvJHAvIhAACcAAC0AACWAvmdAvNDAABgAvZBAvUHAvRVAAAKAvThAACcAAC0AvYVAvXhAADuAADaAAAMAvlbAvgHAvdVAAB8AvfhAACcAAC0AvkVAvjhAADeAADaAAAMAABeAAA2AwRRAv-VAvzBAvsDAAACAvydAvvHAAAKAvxhAAAyAADSAACGAv9bAv2dAAAWAv8DAv5HAAAMAv7hAADeAADSAACGAABQAwQHAwHBAwCDAAACAwGdAwFhAADsAAC0AACGAwPbAwKdAAAWAwODAwNhAADwAAC0AACGAABQAAAIAwtDAwsdAwfBAwaHAwXVAAAKAwZhAABSAAC0AweVAwdhAADoAADSAAAIAwrbAwmHAwjVAACAAwlhAABSAAC0AwqVAwphAADeAADSAAAIAABQAAA2AAAEAABIA0xbAzABAx5fAw0FAAAmAxYTAxJRAxAVAw5DAACkAw7HAAAkAw9dAAAeAw_hAADGAABSAxCDAACkAxEdAAAeAxIHAxHhAACSAAC0AABWAxXdAxMDAAAiAxSHAxPVAAAkAxRhAACSAAC0AxWVAxVhAADGAADaAAAMAAA2AxqdAxbDAAAiAxjHAxiRAxfVAAAYAxhhAACSAAC0AAAEAxpRAxoVAxnhAAAyAADSAAAIAAAEAx4DAx3RAxyHAxvVAAAMAxxhAACSAAC0Ax2VAx1hAAC6AADSAAAIAAA2AACGAy_TAyeFAyPRAyGVAx_dAABkAyBDAAAEAyDHAAAIAyFhAADAAABSAyIDAAAEAyKdAABkAyOHAyNhAACSAAC0AABWAyddAySDAAAiAyYHAyVVAAAIAyXhAACSAAC0AycVAybhAADAAADaAAAMAAA2AyuDAyhdAAAiAytRAyoHAylVAAAMAynhAACSAAC0AysVAyrhAAC6AACcAACgAAA2Ay-RAy3HAy2dAyzVAAAYAy1hAACSAAC0AABgAy9VAy8dAy7hAAAyAACcAABgAACgAACEAABIA0MfAzldAzYHAzNDAzGFAABgAzMTAzJVAABcAzLhAABSAAC0AAAGAzXRAzUFAzRVAAAsAzThAACcAAC0AzWTAAAeAAAGAAACAzkVAzjhAzcRAAAyAziDAzfFAABgAzhTAADGAAAGAAACAADcAAAKA0LDA0KRAz_HAzuFAzrVAAAMAzthAACcAAC0Az2NAzxVAAAMAz1TAz0hAADWAAC0AAAGAz-ZAz9TAz6VAAAMAz8hAADWAAC0AAAGAAAaA0JVA0EFA0DhAADUAADcA0ITA0HhAADGAADcAAAGAAAKAAA2AACIA0wFA0vTA0eDA0RRAAAEA0ddA0YHA0VVAAAIA0XhAABSAAC0A0cVA0bhAADIAADcAAAKAAA2A0udA0nHA0mRA0jVAAAIA0lhAADMAAC0AAACA0tRA0sVA0rhAAAyAADcAAAKAAACAACIAABIAACCAAAoA-4lA7JPA4oTA2zRA1kbA05fAABCA1RFA08BAAAGA0-DAAAEA1IHA1BhAADgA1DZAABaA1FdAAAWA1HVAAAIAADOA1QVA1LdAAAWA1NZAABaA1PhAADeAABSAAAOA1bVA1UdAAAWA1aDA1XHAAAMA1ZhAADeAACcAABgA1jHA1ihA1fDAADwA1hdAAAWAABgAADQAAAOA2MBA1nDAAACA1pFAAAGA19fA10HA1thAADqA1vZAACwA1xdAAAeA1zVAAAKAADOA18VA13dAAAeA15ZAACwA17hAADGAABSAAAOA2FHA2AVAAAKA2EdA2DhAADsAADQAABgA2LVA2KdA2JhAAAyAACcAABgAAAOA2iVA2XfA2QdAAAeA2WDA2THAAAMA2VhAADGAACSAAAiA2hFA2aDAAAEA2cHAAAIA2gdA2fhAAAyAACSAAAiAAAmA2yhA2xHA2qfA2nDAADWA2pdAAAeAAAiA2wFA2tDAAAEA2vdAADMAAAiAAAmAAAOAAC2A33VA3ObA23fAABCA3FFA26BAAAGA3EDA29dAABiA2_HAAAIA3BZAABaA3DhAADeAADCAABoA3NDA3MdA3JHAACAA3LhAADeAACcAAB-AABoA3mBA3RFAAAGA3dfA3cDA3VdAACsA3XHAAAKA3ZZAACwA3bhAADGAADCAABoA3lDA3kdA3hHAAAKA3jhAADoAACcAAB-AABoA32dA31DA3ufA3rHAABcA3thAADGAACSA30FA3xHAAAIA3zhAADIAACSAAAmAABoAAB0A4nDA4SdA4DbA38fAABCA3-FAABiA4CHA4BhAABSAADQAAAOA4NBA4GfAACsA4IFAAAGA4MHA4LhAABSAADQAAAOA4RHA4QhAABSAAC2AAAOA4mHA4bbA4WfAABCA4aFA4ZhAADgAAAyAAB-A4lBA4eFAAAGA4kfA4hZAACwA4jhAADqAAAyAAB-AAB0AAAOAABoA7IFA6BfA5qRA5PVA44bA4vBAAAmA4xDAABYA4zHAAB8A41dAAAWA43hAADeAABSA5CBA47dAACuA49DAAACA4_HAAAKA5BhAADuAABSA5IDA5FHAAAMA5HhAADUAACSA5OdA5LHAAAsA5NhAAAyAACSAAAiA5bbA5SDAABYA5aHA5VBAAAmA5XdAAAWA5ZhAACcAADOAAAOA5lBA5kHA5fdAACuA5hDAAACA5jhAACcAADOAAAOA5pHA5ohAACcAAC2AAAOA6ADA5tdAABgA57VA50bA5xHAAB8A5zhAADeAADCA56BA53HAAAKA55hAADuAADCAAB0A5_HA5-hAACcAAAyAAAOAABoA6rRA6YVA6NbA6GdAAAWA6MDA6JHAAAMA6LhAADeAAC8AAB6A6XBA6QDAAACA6WdA6THAAAKA6VhAAAyAAC8AAB6AABKA6qHA6hbA6eDA6dhAADwAADGA6gdAAAWAAB6A6pBA6kDAAACA6odA6nhAADsAADGAAB6AABKAAAOA7HDA7GdA65bA60HA6xVAACAA6zhAABSAADGA64VA63hAADeAAC8AAAOA7FBA7AHA69VAAAKA6_hAABSAADGA7EVA7DhAADoAAC8AAAOAABKAAAeAABoAAAuA-3BA9ObA8pTA8MRA7xVA7afA7RFAAAmA7TDAACkA7VHAAAkA7XdAAAeA7ZhAADGAABSA7kFA7ddAABkA7fDAAAEA7hHAAAIA7jhAADAAABSA7qDA7nHAAAMA7phAAC6AACcA7wdA7tHAAAYA7vhAAAyAACcAABgA79fA70DAACkA78HA73FAAAmA75dAAAeA77hAACSAADOAAAOA8HFA8GHA8BdAABkA8DDAAAEA8FhAACSAADOAAAOA8LHA8KhAACSAADQAAAOA8oDA8PdAAAiA8dHA8WfA8TVAAAkA8VhAACSAAAyA8cFA8ZVAAAIA8bhAACSAAAyAAB-A8nVA8ifA8hhAADGAADCA8mFA8lhAADAAADCAAB-AAAOAABoA9NFA8sfAAAmA8-dA8vDAAAiA83HA82RA8zVAAAYA81hAACSAADGAABoA89RA88VA87hAAAyAAC8AAAOAABoA9MDA9LRA9GHA9DVAAAMA9FhAACSAADGA9KVA9JhAAC6AAC8AAAOAAAeAAB6AAAuA-SfA91dA9mHA9bTA9YDA9VVAABcA9XhAABSAADeA9aRAAAeAABoA9lFA9eDAABgA9kRA9hVAAAsA9jhAACcAADeAABoAAAuA90VA9rTA9qhAADGAADkA9zFA9uDAABgA9yRA9xhAAAyAADkAABoAAAuAAAOA-RDA-QRA-FHA9-TA97VAAAMA99hAADWAADeA-EFA-BVAAAMA-DhAACcAADeAAAuA-PVA-KTA-JhAADGAADkA-OFA-NhAADUAADkAAAuAAAOAAAWAABsA-2FA-1TA-kDA-XRAAAEA-jdA-eHA-bVAAAIA-dhAABSAADeA-iVA-hhAADIAADkAAAOAAAWA-0dA-tHA-sRA-pVAAAIA-rhAADMAADeAABoA-zRA-yVA-xhAAAyAADkAAAOAABoAABsAABCAABOAAAcBAWPA_5TA_iRA_RVA_GBA-_DAAACA_FdA_CFAAAGA_EfAAAeAABMAACoA_QbA_JdAAAWA_PDA_MFAAAEA_OfAABCAABMAACoAAA8A_hHA_ghA_ZBA_WDAAACA_YdAADsAACoA_fbA_cDAADwA_edAAAWAACoAAA8AAC0AAAOA_4DA_3dA_yVA_rBA_oFAAAGA_qfAACsAABMA_xbA_uFAABiA_wfAABCAABMAAA8A_2HA_1hAABSAAC0AAAOAAA2AABoBAVFBAUfBAPRBAKVBADBBAADAAACBACdAACuAACoBAJbBAGDAABYBAIdAAAWAACoAAA8BAOHBANhAACcAAC0AAAOBATDBASdAABgAAA2AABoAABIAAAuBBCBBBBbBAsDBAjFBAcfAAAmBAiTBAfRAAAEBAhdAAAiAAA2AABIBArTBAqfBAnRAACkBApdAAAiAAA2AABMAAAuBBARBA_dBA6TBA1VBAyFAABkBA0fAAAeAABMBA3FAABkBA5fAAAeAABMBA-FBA9fAAAmAABIAAAuAACoAABoAAAoAAAc"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(5, 7, 9), (5, 7, 10), (6, 7, 9), (6, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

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

#print axioms checked_015

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 11 rows) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder actual) := by
  have identified : actual = originalOrder := Subsingleton.elim _ _
  subst actual
  apply R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert
    (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · have same : maskClauses cert.facets.length fixedMasks =
          cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) := by
      rw [← support_exact]
      simp only [maskClauses, Array.map_map, Function.comp_def]; rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00009
