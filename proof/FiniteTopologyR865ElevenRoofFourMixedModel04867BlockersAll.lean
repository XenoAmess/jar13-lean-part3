module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[25356, 24600, 99, 850, 25418, 326, 25472, 33300, 24786, 25216, 90442, 90496, 788, 271178, 271232, 202, 3168, 5408, 17425, 20500, 6464, 5443, 12672, 148352, 21248, 12300, 169, 3242, 3075, 18208, 19338, 18313, 6245, 5222, 19264, 6150, 5125, 147480, 213376, 6538, 594, 65944, 206403, 207424, 3665, 561, 5513, 207395, 206368, 3634, 396, 209478, 3273, 209445, 6740, 5684, 65841, 147633, 6435, 197194, 9225, 71954, 154002, 197161, 9322, 10250, 65874, 147666, 10345, 24980, 10432, 147860, 65812, 26642, 293, 3366, 9376, 203340, 19206, 18181, 10840, 10403, 10630, 21062, 21132, 270360, 9516, 10572, 17987, 18057, 25162, 12618, 19008, 13080, 393240, 920, 197248, 9873, 90409, 12585, 10898, 213260, 3397, 12948, 664, 5292, 26964, 26737, 9784, 12453, 24753, 18450, 5905, 17592, 9411, 9605, 26144, 25129, 27171, 19082, 17952, 18979, 21029, 98324, 270546, 12486, 394112, 6930, 28977, 29010, 33420, 180529, 6348, 25714, 25908, 104664, 173344, 173061, 206085, 176128, 209152, 103538, 163852, 196876, 164224, 104561]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 19) fixedMasks 784 0 := by
  exact ColourTree.checkMasks_sound (.pivot 14 (.pivot 7 (.pivot 13 (.leaf 6) (.pivot 3 (.leaf 95) (.pivot 2 (.leaf 12) (.pivot 17 (.leaf 23) (.pivot 12 (.leaf 24) (.leaf 25)))))) (.pivot 2 (.leaf 12) (.pivot 6 (.pivot 1 (.leaf 3) (.pivot 11 (.leaf 34) (.pivot 5 (.pivot 10 (.leaf 29) (.pivot 0 (.leaf 45) (.leaf 28))) (.pivot 3 (.pivot 13 (.leaf 1) (.pivot 12 (.leaf 24) (.leaf 35))) (.pivot 12 (.leaf 24) (.leaf 35)))))) (.pivot 5 (.pivot 10 (.leaf 29) (.pivot 0 (.leaf 45) (.pivot 3 (.pivot 13 (.leaf 1) (.pivot 12 (.leaf 24) (.leaf 36))) (.pivot 11 (.pivot 1 (.leaf 111) (.leaf 15)) (.leaf 52))))) (.pivot 3 (.pivot 13 (.leaf 1) (.pivot 12 (.leaf 24) (.pivot 0 (.pivot 10 (.leaf 18) (.leaf 76)) (.leaf 109)))) (.pivot 12 (.leaf 24) (.pivot 11 (.pivot 1 (.leaf 111) (.leaf 15)) (.leaf 132)))))))) (.pivot 2 (.leaf 12) (.pivot 3 (.pivot 7 (.leaf 95) (.pivot 13 (.pivot 12 (.leaf 93) (.pivot 1 (.pivot 6 (.leaf 3) (.pivot 10 (.pivot 5 (.leaf 108) (.pivot 0 (.leaf 60) (.pivot 11 (.leaf 65) (.leaf 32)))) (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 11 (.leaf 65) (.leaf 16))) (.leaf 36)))) (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 11 (.pivot 6 (.leaf 80) (.pivot 10 (.leaf 60) (.leaf 33))) (.leaf 35))) (.pivot 10 (.pivot 5 (.leaf 108) (.pivot 6 (.pivot 11 (.leaf 80) (.leaf 35)) (.leaf 2))) (.leaf 36))))) (.pivot 6 (.pivot 1 (.leaf 3) (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 10 (.pivot 12 (.leaf 112) (.pivot 11 (.leaf 44) (.leaf 35))) (.leaf 76))) (.pivot 12 (.pivot 11 (.leaf 20) (.pivot 10 (.pivot 5 (.leaf 17) (.leaf 81)) (.leaf 28))) (.pivot 10 (.pivot 5 (.pivot 11 (.leaf 16) (.leaf 35)) (.leaf 109)) (.leaf 36))))) (.pivot 5 (.pivot 0 (.leaf 45) (.pivot 12 (.pivot 10 (.leaf 17) (.pivot 1 (.pivot 11 (.leaf 127) (.leaf 70)) (.leaf 114))) (.pivot 1 (.pivot 10 (.pivot 11 (.leaf 49) (.leaf 70)) (.leaf 36)) (.leaf 125)))) (.pivot 12 (.pivot 11 (.pivot 1 (.leaf 127) (.pivot 0 (.pivot 10 (.leaf 112) (.leaf 76)) (.leaf 2))) (.leaf 70)) (.pivot 0 (.pivot 1 (.pivot 10 (.pivot 11 (.leaf 28) (.leaf 70)) (.leaf 76)) (.leaf 125)) (.leaf 109))))))) (.pivot 1 (.pivot 6 (.leaf 3) (.pivot 12 (.pivot 11 (.leaf 127) (.pivot 7 (.pivot 13 (.leaf 22) (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 10 (.leaf 112) (.leaf 16))) (.pivot 10 (.pivot 5 (.leaf 17) (.leaf 68)) (.leaf 60)))) (.pivot 5 (.pivot 0 (.leaf 45) (.pivot 10 (.leaf 17) (.leaf 52))) (.pivot 0 (.pivot 10 (.leaf 112) (.leaf 16)) (.leaf 26))))) (.pivot 7 (.pivot 13 (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 10 (.leaf 97) (.pivot 11 (.leaf 100) (.leaf 16)))) (.pivot 10 (.pivot 5 (.leaf 76) (.pivot 11 (.leaf 100) (.leaf 32))) (.leaf 36))) (.leaf 25)) (.pivot 5 (.pivot 0 (.leaf 45) (.pivot 10 (.pivot 11 (.leaf 49) (.leaf 132)) (.leaf 36))) (.pivot 0 (.pivot 10 (.pivot 11 (.leaf 28) (.leaf 132)) (.leaf 105)) (.leaf 26)))))) (.pivot 12 (.pivot 7 (.pivot 13 (.leaf 22) (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 10 (.leaf 112) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 65)) (.leaf 64)))) (.pivot 10 (.pivot 5 (.leaf 17) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 65)) (.leaf 2))) (.leaf 60)))) (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 10 (.leaf 112) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 27)) (.leaf 15)))) (.pivot 5 (.pivot 10 (.leaf 17) (.pivot 13 (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 28)) (.leaf 15)) (.leaf 60))) (.leaf 26)))) (.pivot 13 (.pivot 7 (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 11 (.pivot 6 (.leaf 70) (.pivot 10 (.leaf 97) (.leaf 33))) (.leaf 35))) (.pivot 10 (.pivot 17 (.pivot 5 (.leaf 76) (.pivot 6 (.pivot 11 (.leaf 70) (.leaf 35)) (.leaf 2))) (.pivot 5 (.leaf 76) (.pivot 6 (.pivot 11 (.leaf 70) (.leaf 35)) (.leaf 2)))) (.leaf 36))) (.pivot 5 (.pivot 0 (.leaf 45) (.pivot 11 (.pivot 10 (.pivot 6 (.leaf 16) (.leaf 15)) (.leaf 36)) (.leaf 35))) (.pivot 6 (.pivot 10 (.pivot 11 (.pivot 0 (.leaf 44) (.leaf 26)) (.leaf 35)) (.leaf 105)) (.leaf 15)))) (.leaf 25))))))) 784 0 (by decide +kernel)
theorem forces_000339 : MaskForcesClause (m := 19) fixedMasks 17152 16 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 13 (.leaf 6) (.pivot 3 (.pivot 2 (.leaf 50) (.pivot 10 (.pivot 0 (.leaf 31) (.pivot 5 (.leaf 29) (.pivot 17 (.leaf 23) (.pivot 11 (.pivot 1 (.leaf 30) (.pivot 6 (.leaf 34) (.leaf 2))) (.pivot 12 (.leaf 24) (.pivot 6 (.pivot 1 (.leaf 15) (.leaf 35)) (.leaf 32))))))) (.pivot 17 (.leaf 23) (.pivot 11 (.pivot 1 (.leaf 30) (.pivot 6 (.leaf 34) (.pivot 12 (.leaf 24) (.pivot 0 (.pivot 5 (.leaf 26) (.leaf 33)) (.leaf 36))))) (.pivot 12 (.leaf 24) (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 26) (.pivot 6 (.leaf 15) (.leaf 16))) (.leaf 35)) (.leaf 36))))))) (.pivot 17 (.leaf 23) (.pivot 12 (.leaf 24) (.pivot 2 (.pivot 10 (.pivot 5 (.leaf 29) (.pivot 11 (.pivot 6 (.leaf 34) (.pivot 0 (.leaf 79) (.pivot 1 (.leaf 78) (.leaf 2)))) (.pivot 0 (.leaf 79) (.pivot 6 (.pivot 1 (.leaf 5) (.leaf 65)) (.leaf 68))))) (.pivot 11 (.pivot 6 (.leaf 34) (.pivot 1 (.leaf 78) (.pivot 5 (.pivot 0 (.leaf 74) (.leaf 60)) (.leaf 64)))) (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 74) (.pivot 6 (.leaf 5) (.leaf 16))) (.leaf 65)) (.leaf 60)))) (.leaf 25)))))) (.pivot 5 (.pivot 10 (.leaf 29) (.pivot 6 (.pivot 11 (.leaf 34) (.pivot 3 (.pivot 1 (.pivot 13 (.leaf 4) (.pivot 2 (.leaf 5) (.pivot 0 (.leaf 2) (.pivot 12 (.leaf 24) (.leaf 36))))) (.pivot 0 (.pivot 2 (.leaf 74) (.pivot 12 (.leaf 24) (.leaf 35))) (.leaf 28))) (.pivot 2 (.pivot 0 (.leaf 74) (.pivot 1 (.leaf 5) (.leaf 28))) (.pivot 12 (.leaf 24) (.pivot 13 (.pivot 0 (.pivot 1 (.leaf 2) (.leaf 35)) (.leaf 36)) (.leaf 25)))))) (.pivot 0 (.pivot 3 (.pivot 13 (.leaf 117) (.pivot 2 (.leaf 74) (.pivot 12 (.leaf 24) (.pivot 1 (.pivot 11 (.leaf 121) (.leaf 70)) (.leaf 125))))) (.pivot 1 (.pivot 11 (.leaf 121) (.pivot 2 (.leaf 74) (.pivot 12 (.leaf 24) (.leaf 132)))) (.leaf 15))) (.pivot 3 (.pivot 2 (.pivot 13 (.leaf 0) (.pivot 1 (.pivot 11 (.leaf 78) (.leaf 70)) (.leaf 114))) (.pivot 12 (.leaf 24) (.leaf 36))) (.pivot 13 (.pivot 12 (.leaf 24) (.pivot 11 (.pivot 2 (.pivot 1 (.leaf 78) (.leaf 15)) (.leaf 36)) (.leaf 52))) (.leaf 60)))))) (.pivot 6 (.pivot 11 (.leaf 34) (.pivot 3 (.pivot 13 (.pivot 1 (.leaf 4) (.pivot 2 (.leaf 0) (.pivot 12 (.leaf 24) (.leaf 35)))) (.pivot 2 (.pivot 1 (.leaf 5) (.pivot 0 (.pivot 10 (.leaf 79) (.leaf 76)) (.leaf 81))) (.pivot 12 (.leaf 24) (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 88) (.leaf 76)) (.leaf 35)) (.leaf 109))))) (.pivot 1 (.pivot 2 (.leaf 5) (.pivot 12 (.leaf 24) (.pivot 13 (.pivot 0 (.pivot 10 (.leaf 88) (.leaf 105)) (.leaf 26)) (.leaf 25)))) (.pivot 13 (.pivot 12 (.leaf 24) (.pivot 2 (.pivot 0 (.pivot 10 (.leaf 79) (.leaf 27)) (.leaf 26)) (.leaf 35))) (.leaf 65))))) (.pivot 3 (.pivot 13 (.pivot 2 (.leaf 0) (.pivot 12 (.leaf 24) (.pivot 0 (.pivot 10 (.leaf 60) (.pivot 1 (.pivot 11 (.leaf 65) (.leaf 16)) (.leaf 33))) (.pivot 11 (.pivot 1 (.leaf 65) (.leaf 2)) (.leaf 32))))) (.pivot 2 (.pivot 10 (.pivot 0 (.leaf 79) (.pivot 1 (.pivot 11 (.leaf 78) (.leaf 70)) (.leaf 2))) (.leaf 76)) (.pivot 12 (.leaf 24) (.pivot 1 (.pivot 0 (.pivot 10 (.pivot 11 (.leaf 28) (.leaf 70)) (.leaf 76)) (.leaf 109)) (.leaf 125))))) (.pivot 13 (.pivot 12 (.leaf 24) (.pivot 2 (.pivot 0 (.pivot 10 (.leaf 79) (.pivot 1 (.pivot 11 (.leaf 78) (.leaf 16)) (.leaf 15))) (.leaf 26)) (.pivot 11 (.pivot 1 (.pivot 0 (.pivot 10 (.leaf 28) (.leaf 105)) (.leaf 26)) (.leaf 15)) (.leaf 132)))) (.pivot 1 (.pivot 11 (.pivot 2 (.leaf 78) (.pivot 12 (.leaf 24) (.leaf 25))) (.leaf 70)) (.leaf 15))))))) 17152 16 (by decide +kernel)
theorem forces_000640 : MaskForcesClause (m := 19) fixedMasks 768 16400 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 7 (.pivot 3 (.pivot 2 (.leaf 50) (.pivot 12 (.leaf 22) (.leaf 19))) (.pivot 17 (.pivot 12 (.leaf 22) (.pivot 2 (.pivot 10 (.pivot 0 (.leaf 115) (.pivot 5 (.leaf 76) (.pivot 1 (.pivot 18 (.leaf 14) (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 82) (.pivot 15 (.leaf 144) (.pivot 16 (.leaf 96) (.leaf 145)))))) (.pivot 18 (.leaf 14) (.pivot 6 (.pivot 11 (.leaf 70) (.leaf 111)) (.leaf 2)))))) (.pivot 11 (.pivot 6 (.leaf 70) (.pivot 0 (.pivot 18 (.leaf 14) (.pivot 1 (.leaf 82) (.pivot 5 (.leaf 74) (.pivot 15 (.leaf 144) (.pivot 16 (.leaf 96) (.leaf 141)))))) (.leaf 18))) (.pivot 0 (.pivot 18 (.leaf 14) (.pivot 1 (.pivot 5 (.leaf 74) (.pivot 6 (.leaf 5) (.leaf 16))) (.leaf 111))) (.leaf 18)))) (.leaf 19))) (.leaf 37))) (.pivot 3 (.pivot 2 (.pivot 12 (.leaf 25) (.pivot 0 (.pivot 10 (.leaf 60) (.pivot 6 (.pivot 1 (.leaf 5) (.pivot 11 (.leaf 87) (.leaf 111))) (.pivot 5 (.leaf 74) (.pivot 11 (.pivot 1 (.leaf 65) (.pivot 17 (.pivot 15 (.leaf 142) (.pivot 16 (.leaf 143) (.leaf 141))) (.leaf 67))) (.leaf 16))))) (.pivot 1 (.pivot 6 (.leaf 5) (.pivot 10 (.pivot 5 (.leaf 86) (.pivot 17 (.pivot 11 (.leaf 65) (.pivot 15 (.leaf 142) (.pivot 16 (.leaf 143) (.leaf 145)))) (.leaf 57))) (.leaf 18))) (.pivot 10 (.pivot 5 (.leaf 86) (.pivot 17 (.pivot 6 (.pivot 11 (.leaf 87) (.leaf 111)) (.leaf 2)) (.leaf 57))) (.leaf 18))))) (.pivot 12 (.pivot 1 (.pivot 6 (.leaf 91) (.pivot 0 (.pivot 5 (.leaf 99) (.pivot 10 (.leaf 60) (.pivot 11 (.leaf 65) (.leaf 16)))) (.pivot 10 (.pivot 5 (.leaf 17) (.pivot 17 (.pivot 15 (.leaf 139) (.pivot 16 (.leaf 140) (.leaf 123))) (.leaf 57))) (.leaf 18)))) (.pivot 0 (.pivot 5 (.leaf 99) (.pivot 11 (.pivot 6 (.leaf 20) (.pivot 17 (.pivot 15 (.leaf 139) (.pivot 16 (.leaf 140) (.leaf 123))) (.leaf 67))) (.leaf 111))) (.pivot 10 (.pivot 5 (.leaf 17) (.pivot 17 (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 111)) (.leaf 2)) (.leaf 57))) (.leaf 18)))) (.leaf 19))) (.pivot 17 (.pivot 10 (.pivot 12 (.pivot 5 (.leaf 17) (.pivot 0 (.pivot 2 (.leaf 36) (.pivot 1 (.pivot 6 (.leaf 21) (.pivot 15 (.leaf 139) (.pivot 16 (.leaf 140) (.leaf 123)))) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 111)) (.leaf 15)))) (.leaf 26))) (.pivot 2 (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 74) (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 28) (.pivot 15 (.leaf 137) (.pivot 16 (.leaf 138) (.leaf 135)))))) (.pivot 5 (.leaf 74) (.pivot 6 (.pivot 11 (.leaf 102) (.leaf 111)) (.leaf 15)))) (.pivot 5 (.pivot 1 (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 75) (.pivot 15 (.leaf 136) (.pivot 16 (.leaf 48) (.leaf 135))))) (.pivot 6 (.pivot 11 (.leaf 16) (.leaf 111)) (.leaf 15))) (.leaf 26))) (.leaf 19))) (.pivot 5 (.pivot 0 (.pivot 12 (.pivot 1 (.pivot 2 (.leaf 74) (.pivot 11 (.leaf 58) (.pivot 15 (.leaf 139) (.pivot 16 (.leaf 140) (.leaf 123))))) (.pivot 2 (.leaf 74) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 111)) (.leaf 15)))) (.pivot 2 (.leaf 74) (.leaf 19))) (.leaf 18)) (.leaf 113))) (.leaf 37)))) (.pivot 3 (.pivot 7 (.pivot 2 (.leaf 50) (.pivot 12 (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 26) (.pivot 6 (.leaf 15) (.pivot 10 (.leaf 46) (.pivot 11 (.leaf 39) (.leaf 16))))) (.pivot 6 (.leaf 15) (.pivot 10 (.pivot 5 (.leaf 17) (.pivot 11 (.leaf 39) (.leaf 107))) (.leaf 18)))) (.pivot 11 (.pivot 10 (.pivot 0 (.leaf 46) (.pivot 5 (.leaf 17) (.pivot 6 (.leaf 20) (.leaf 2)))) (.pivot 0 (.pivot 5 (.leaf 26) (.pivot 6 (.leaf 20) (.leaf 133))) (.leaf 18))) (.leaf 73))) (.leaf 19))) (.pivot 1 (.pivot 0 (.pivot 2 (.pivot 6 (.leaf 5) (.pivot 5 (.leaf 74) (.pivot 10 (.pivot 11 (.leaf 28) (.leaf 70)) (.leaf 76)))) (.pivot 12 (.pivot 5 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 58) (.leaf 70))) (.pivot 10 (.pivot 6 (.leaf 21) (.pivot 11 (.leaf 28) (.leaf 70))) (.leaf 76))) (.leaf 19))) (.pivot 5 (.pivot 2 (.pivot 6 (.leaf 5) (.pivot 10 (.pivot 11 (.leaf 75) (.leaf 70)) (.leaf 18))) (.pivot 10 (.pivot 12 (.leaf 17) (.leaf 19)) (.leaf 18))) (.leaf 110))) (.pivot 6 (.pivot 11 (.pivot 5 (.pivot 12 (.leaf 20) (.pivot 2 (.pivot 0 (.leaf 74) (.pivot 10 (.leaf 16) (.leaf 18))) (.leaf 19))) (.pivot 0 (.pivot 2 (.pivot 10 (.leaf 102) (.leaf 76)) (.pivot 12 (.leaf 20) (.leaf 19))) (.leaf 110))) (.leaf 73)) (.leaf 8)))) (.leaf 1))) 768 16400 (by decide +kernel)
theorem forces_000338 : MaskForcesClause (m := 19) fixedMasks 768 16 := by
  exact mask_tree_join 14 forces_000339 forces_000640
theorem forces_000002 : MaskForcesClause (m := 19) fixedMasks 768 0 := by
  exact mask_tree_join 4 forces_000003 forces_000338

#print axioms forces_000003
#print axioms forces_000339
#print axioms forces_000640
#print axioms forces_000338
#print axioms forces_000002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001005 : MaskForcesClause (m := 19) fixedMasks 16656 512 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 7 (.pivot 3 (.leaf 1) (.pivot 2 (.leaf 69) (.pivot 1 (.pivot 6 (.leaf 8) (.pivot 11 (.leaf 73) (.pivot 5 (.pivot 0 (.leaf 110) (.pivot 12 (.leaf 22) (.pivot 10 (.leaf 76) (.leaf 36)))) (.pivot 12 (.leaf 22) (.pivot 0 (.pivot 10 (.leaf 18) (.leaf 16)) (.leaf 32)))))) (.pivot 12 (.leaf 22) (.pivot 0 (.pivot 5 (.leaf 110) (.pivot 11 (.pivot 6 (.leaf 70) (.pivot 10 (.leaf 18) (.leaf 33))) (.leaf 35))) (.pivot 10 (.pivot 5 (.leaf 76) (.pivot 6 (.pivot 11 (.leaf 70) (.leaf 35)) (.leaf 2))) (.leaf 36))))))) (.pivot 3 (.leaf 1) (.pivot 2 (.pivot 1 (.pivot 11 (.leaf 73) (.pivot 5 (.pivot 0 (.leaf 74) (.pivot 6 (.leaf 5) (.pivot 10 (.leaf 134) (.leaf 52)))) (.pivot 16 (.leaf 72) (.pivot 0 (.pivot 10 (.leaf 18) (.pivot 6 (.leaf 5) (.leaf 16))) (.leaf 26))))) (.pivot 0 (.pivot 5 (.leaf 74) (.pivot 10 (.leaf 18) (.pivot 6 (.pivot 11 (.leaf 106) (.leaf 27)) (.leaf 15)))) (.pivot 5 (.pivot 10 (.leaf 134) (.pivot 6 (.pivot 11 (.leaf 106) (.leaf 28)) (.leaf 15))) (.leaf 26)))) (.pivot 1 (.pivot 11 (.leaf 73) (.pivot 6 (.pivot 5 (.pivot 0 (.leaf 2) (.pivot 12 (.leaf 129) (.pivot 10 (.leaf 133) (.leaf 36)))) (.pivot 12 (.leaf 129) (.pivot 0 (.pivot 10 (.leaf 18) (.leaf 105)) (.leaf 26)))) (.pivot 12 (.pivot 5 (.pivot 0 (.leaf 128) (.pivot 10 (.leaf 17) (.leaf 52))) (.pivot 0 (.pivot 10 (.leaf 18) (.leaf 16)) (.leaf 26))) (.leaf 132)))) (.pivot 0 (.pivot 12 (.pivot 5 (.leaf 128) (.pivot 17 (.pivot 15 (.leaf 139) (.leaf 130)) (.pivot 6 (.pivot 15 (.pivot 10 (.leaf 18) (.pivot 11 (.leaf 20) (.leaf 27))) (.leaf 130)) (.leaf 15)))) (.pivot 6 (.pivot 5 (.pivot 11 (.leaf 107) (.leaf 35)) (.pivot 10 (.leaf 18) (.leaf 105))) (.leaf 15))) (.pivot 5 (.pivot 12 (.pivot 17 (.pivot 10 (.leaf 17) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 28)) (.leaf 15))) (.pivot 6 (.pivot 10 (.leaf 17) (.pivot 11 (.leaf 20) (.leaf 28))) (.leaf 15))) (.pivot 11 (.pivot 6 (.pivot 10 (.leaf 16) (.leaf 36)) (.leaf 15)) (.leaf 35))) (.leaf 26))))))) (.pivot 2 (.pivot 17 (.pivot 3 (.leaf 37) (.pivot 7 (.leaf 71) (.pivot 0 (.pivot 5 (.leaf 74) (.pivot 10 (.leaf 18) (.leaf 76))) (.pivot 1 (.pivot 11 (.leaf 111) (.pivot 6 (.leaf 5) (.leaf 70))) (.pivot 5 (.pivot 10 (.pivot 6 (.pivot 11 (.leaf 16) (.leaf 65)) (.leaf 15)) (.leaf 60)) (.leaf 26)))))) (.pivot 16 (.leaf 72) (.pivot 10 (.pivot 12 (.leaf 19) (.pivot 11 (.pivot 0 (.leaf 18) (.pivot 1 (.leaf 111) (.pivot 3 (.pivot 7 (.leaf 50) (.leaf 96)) (.pivot 5 (.pivot 6 (.leaf 16) (.leaf 59)) (.leaf 63))))) (.pivot 6 (.pivot 0 (.leaf 18) (.pivot 1 (.leaf 5) (.pivot 3 (.pivot 7 (.leaf 50) (.leaf 96)) (.leaf 65)))) (.leaf 43)))) (.pivot 5 (.pivot 0 (.leaf 74) (.pivot 1 (.pivot 11 (.leaf 111) (.pivot 6 (.leaf 5) (.leaf 43))) (.pivot 6 (.pivot 3 (.pivot 7 (.leaf 50) (.leaf 96)) (.leaf 60)) (.leaf 42)))) (.leaf 48))))) (.pivot 3 (.pivot 7 (.pivot 17 (.leaf 37) (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 5 (.leaf 113) (.pivot 1 (.pivot 11 (.leaf 111) (.pivot 6 (.leaf 15) (.pivot 16 (.leaf 41) (.leaf 43)))) (.pivot 16 (.leaf 41) (.pivot 12 (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 47)) (.leaf 2)) (.leaf 53)))))) (.pivot 16 (.leaf 41) (.pivot 1 (.pivot 11 (.leaf 111) (.pivot 6 (.leaf 15) (.leaf 43))) (.pivot 0 (.pivot 5 (.leaf 26) (.leaf 48)) (.pivot 12 (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 28)) (.leaf 42)) (.leaf 36))))))) (.pivot 17 (.leaf 37) (.pivot 12 (.pivot 10 (.pivot 11 (.pivot 1 (.leaf 111) (.pivot 5 (.leaf 17) (.pivot 0 (.leaf 18) (.pivot 6 (.leaf 20) (.leaf 2))))) (.pivot 6 (.pivot 0 (.leaf 18) (.pivot 5 (.leaf 17) (.pivot 1 (.pivot 16 (.leaf 66) (.leaf 96)) (.leaf 81)))) (.leaf 70))) (.pivot 11 (.pivot 16 (.pivot 1 (.leaf 61) (.pivot 0 (.pivot 5 (.leaf 56) (.leaf 76)) (.pivot 6 (.leaf 20) (.leaf 114)))) (.leaf 96)) (.pivot 5 (.pivot 6 (.pivot 0 (.pivot 16 (.leaf 56) (.leaf 96)) (.pivot 1 (.pivot 16 (.leaf 66) (.leaf 96)) (.leaf 28))) (.leaf 70)) (.leaf 76)))) (.pivot 0 (.pivot 1 (.pivot 16 (.pivot 5 (.leaf 56) (.pivot 10 (.leaf 18) (.leaf 76))) (.leaf 96)) (.pivot 6 (.pivot 10 (.leaf 18) (.pivot 5 (.pivot 16 (.leaf 56) (.leaf 96)) (.leaf 76))) (.leaf 125))) (.pivot 1 (.pivot 5 (.pivot 11 (.leaf 111) (.pivot 6 (.pivot 16 (.leaf 66) (.leaf 96)) (.leaf 70))) (.leaf 109)) (.pivot 5 (.pivot 6 (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 35)) (.leaf 36)) (.leaf 125)) (.leaf 109))))))) (.pivot 12 (.pivot 1 (.pivot 11 (.leaf 111) (.pivot 0 (.pivot 6 (.pivot 5 (.leaf 2) (.pivot 10 (.leaf 18) (.pivot 7 (.pivot 17 (.leaf 67) (.pivot 16 (.leaf 66) (.leaf 48))) (.leaf 76)))) (.pivot 7 (.pivot 17 (.pivot 5 (.leaf 57) (.pivot 10 (.leaf 18) (.leaf 16))) (.pivot 10 (.leaf 18) (.pivot 5 (.pivot 16 (.leaf 56) (.leaf 43)) (.leaf 16)))) (.leaf 70))) (.pivot 7 (.pivot 17 (.pivot 6 (.leaf 67) (.pivot 5 (.pivot 10 (.leaf 17) (.leaf 60)) (.leaf 68))) (.pivot 10 (.pivot 5 (.leaf 17) (.pivot 6 (.pivot 16 (.leaf 66) (.leaf 63)) (.leaf 68))) (.leaf 60))) (.pivot 5 (.pivot 10 (.leaf 17) (.leaf 60)) (.leaf 26))))) (.pivot 0 (.pivot 7 (.pivot 17 (.pivot 5 (.leaf 57) (.pivot 10 (.leaf 18) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 65)) (.leaf 64)))) (.pivot 10 (.leaf 18) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 65)) (.pivot 5 (.pivot 16 (.leaf 56) (.leaf 59)) (.leaf 64))))) (.pivot 6 (.pivot 10 (.leaf 18) (.pivot 5 (.pivot 11 (.leaf 20) (.leaf 65)) (.leaf 76))) (.leaf 15))) (.pivot 10 (.pivot 5 (.leaf 17) (.pivot 7 (.pivot 17 (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 65)) (.leaf 2)) (.pivot 6 (.pivot 11 (.leaf 20) (.leaf 65)) (.leaf 2))) (.leaf 26))) (.leaf 60)))) (.leaf 25))))) 16656 512 (by decide +kernel)
theorem forces_001488 : MaskForcesClause (m := 19) fixedMasks 272 16896 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 3 (.pivot 2 (.pivot 7 (.leaf 50) (.pivot 16 (.leaf 72) (.pivot 10 (.pivot 5 (.leaf 86) (.pivot 0 (.leaf 60) (.pivot 1 (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 65) (.leaf 92))) (.pivot 6 (.pivot 11 (.leaf 87) (.leaf 121)) (.leaf 2))))) (.pivot 11 (.pivot 6 (.leaf 87) (.pivot 1 (.leaf 65) (.pivot 0 (.pivot 5 (.leaf 74) (.leaf 120)) (.leaf 88)))) (.pivot 5 (.pivot 0 (.leaf 74) (.pivot 1 (.pivot 6 (.leaf 5) (.leaf 92)) (.leaf 28))) (.leaf 120)))))) (.pivot 12 (.pivot 7 (.leaf 22) (.pivot 5 (.pivot 0 (.leaf 99) (.pivot 6 (.pivot 1 (.leaf 91) (.pivot 10 (.leaf 17) (.pivot 11 (.leaf 20) (.leaf 28)))) (.pivot 17 (.pivot 10 (.leaf 17) (.pivot 1 (.pivot 11 (.leaf 65) (.leaf 92)) (.leaf 88))) (.pivot 11 (.pivot 1 (.leaf 65) (.pivot 10 (.leaf 17) (.leaf 88))) (.leaf 92))))) (.pivot 6 (.pivot 1 (.leaf 91) (.pivot 17 (.pivot 18 (.leaf 85) (.pivot 10 (.pivot 0 (.leaf 60) (.pivot 11 (.leaf 20) (.leaf 121))) (.leaf 120))) (.pivot 10 (.pivot 0 (.leaf 60) (.pivot 11 (.leaf 20) (.leaf 121))) (.leaf 120)))) (.pivot 11 (.pivot 1 (.leaf 65) (.pivot 0 (.pivot 10 (.leaf 60) (.leaf 120)) (.leaf 2))) (.leaf 92))))) (.pivot 1 (.pivot 0 (.pivot 6 (.pivot 7 (.leaf 15) (.pivot 5 (.leaf 2) (.pivot 10 (.leaf 60) (.leaf 120)))) (.pivot 11 (.leaf 65) (.leaf 92))) (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 15) (.pivot 10 (.leaf 64) (.leaf 36))) (.pivot 11 (.leaf 65) (.leaf 92))) (.leaf 122))) (.pivot 0 (.pivot 5 (.pivot 7 (.leaf 26) (.pivot 6 (.pivot 11 (.leaf 68) (.leaf 35)) (.leaf 83))) (.pivot 10 (.leaf 60) (.leaf 120))) (.pivot 5 (.pivot 10 (.pivot 6 (.pivot 7 (.leaf 76) (.pivot 11 (.leaf 16) (.leaf 35))) (.leaf 83)) (.leaf 36)) (.leaf 122)))))) (.pivot 7 (.pivot 6 (.pivot 12 (.leaf 22) (.pivot 2 (.pivot 1 (.leaf 5) (.pivot 10 (.pivot 0 (.leaf 115) (.pivot 5 (.leaf 76) (.pivot 11 (.leaf 70) (.leaf 121)))) (.pivot 5 (.pivot 0 (.leaf 74) (.pivot 11 (.leaf 70) (.leaf 28))) (.leaf 120)))) (.pivot 5 (.pivot 1 (.pivot 0 (.leaf 2) (.pivot 10 (.leaf 76) (.leaf 36))) (.pivot 11 (.leaf 70) (.leaf 35))) (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 114) (.leaf 120)) (.pivot 11 (.leaf 70) (.leaf 35))) (.leaf 122))))) (.pivot 5 (.pivot 2 (.pivot 0 (.leaf 74) (.pivot 10 (.leaf 76) (.pivot 1 (.pivot 11 (.leaf 82) (.leaf 92)) (.leaf 88)))) (.pivot 12 (.leaf 22) (.pivot 1 (.pivot 10 (.leaf 76) (.pivot 0 (.pivot 11 (.leaf 81) (.leaf 92)) (.leaf 36))) (.leaf 83)))) (.pivot 2 (.pivot 10 (.pivot 0 (.leaf 115) (.pivot 1 (.pivot 11 (.leaf 82) (.leaf 92)) (.leaf 2))) (.leaf 120)) (.pivot 12 (.leaf 22) (.pivot 0 (.pivot 1 (.pivot 11 (.pivot 10 (.leaf 28) (.leaf 120)) (.leaf 92)) (.leaf 83)) (.leaf 122)))))) (.pivot 2 (.pivot 0 (.pivot 16 (.leaf 72) (.pivot 1 (.pivot 5 (.leaf 74) (.pivot 10 (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 28) (.leaf 92))) (.leaf 120))) (.pivot 6 (.pivot 11 (.pivot 10 (.leaf 102) (.pivot 5 (.leaf 74) (.leaf 120))) (.leaf 119)) (.leaf 15)))) (.pivot 1 (.pivot 16 (.leaf 72) (.pivot 5 (.pivot 10 (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 75) (.leaf 92))) (.leaf 89)) (.leaf 26))) (.pivot 5 (.pivot 10 (.pivot 6 (.pivot 11 (.leaf 16) (.leaf 119)) (.leaf 15)) (.leaf 89)) (.leaf 26)))) (.pivot 12 (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 17) (.pivot 0 (.pivot 16 (.leaf 56) (.pivot 1 (.leaf 2) (.pivot 11 (.leaf 20) (.leaf 119)))) (.leaf 89))) (.pivot 1 (.pivot 11 (.pivot 0 (.leaf 58) (.pivot 10 (.leaf 17) (.leaf 89))) (.leaf 92)) (.leaf 15))) (.pivot 0 (.pivot 11 (.pivot 1 (.pivot 10 (.leaf 28) (.leaf 120)) (.pivot 6 (.leaf 20) (.leaf 15))) (.pivot 1 (.pivot 6 (.pivot 10 (.leaf 21) (.leaf 120)) (.leaf 92)) (.leaf 119))) (.leaf 26))) (.leaf 84))))) (.pivot 5 (.pivot 7 (.pivot 3 (.pivot 2 (.leaf 50) (.pivot 0 (.leaf 26) (.pivot 6 (.pivot 1 (.leaf 15) (.pivot 12 (.pivot 10 (.leaf 17) (.pivot 11 (.leaf 20) (.leaf 28))) (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 35)) (.leaf 36)))) (.pivot 12 (.pivot 11 (.pivot 1 (.leaf 39) (.pivot 10 (.leaf 17) (.leaf 88))) (.leaf 92)) (.pivot 1 (.pivot 17 (.pivot 10 (.pivot 11 (.leaf 27) (.leaf 92)) (.leaf 36)) (.pivot 10 (.pivot 11 (.leaf 27) (.leaf 92)) (.leaf 36))) (.leaf 83)))))) (.pivot 6 (.pivot 2 (.pivot 1 (.leaf 5) (.pivot 0 (.leaf 74) (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 65)) (.leaf 60)))) (.pivot 12 (.pivot 11 (.leaf 20) (.pivot 1 (.pivot 0 (.leaf 2) (.pivot 10 (.leaf 17) (.leaf 60))) (.leaf 65))) (.leaf 25))) (.pivot 1 (.pivot 2 (.pivot 11 (.pivot 0 (.leaf 74) (.pivot 10 (.leaf 75) (.leaf 60))) (.leaf 92)) (.pivot 12 (.pivot 11 (.pivot 0 (.leaf 58) (.pivot 10 (.leaf 17) (.leaf 60))) (.leaf 92)) (.leaf 25))) (.leaf 90)))) (.leaf 9)) (.pivot 10 (.pivot 3 (.pivot 7 (.pivot 2 (.leaf 50) (.pivot 1 (.pivot 6 (.leaf 15) (.pivot 11 (.pivot 12 (.leaf 39) (.pivot 0 (.leaf 28) (.leaf 122))) (.leaf 92))) (.pivot 0 (.pivot 12 (.leaf 46) (.pivot 6 (.pivot 11 (.leaf 52) (.leaf 35)) (.leaf 83))) (.pivot 11 (.pivot 12 (.pivot 6 (.leaf 20) (.leaf 2)) (.leaf 122)) (.leaf 118))))) (.leaf 9)) (.pivot 0 (.pivot 2 (.pivot 1 (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 28) (.leaf 92))) (.pivot 6 (.pivot 11 (.leaf 102) (.leaf 65)) (.leaf 90))) (.pivot 7 (.pivot 1 (.pivot 12 (.pivot 6 (.leaf 21) (.pivot 11 (.leaf 28) (.leaf 92))) (.leaf 25)) (.pivot 6 (.pivot 12 (.pivot 11 (.leaf 20) (.leaf 65)) (.leaf 25)) (.leaf 90))) (.leaf 9))) (.leaf 117))) (.leaf 116)))) 272 16896 (by decide +kernel)
theorem forces_001004 : MaskForcesClause (m := 19) fixedMasks 272 512 := by
  exact mask_tree_join 14 forces_001005 forces_001488
theorem forces_001951 : MaskForcesClause (m := 19) fixedMasks 256 528 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 2 (.pivot 13 (.pivot 7 (.leaf 50) (.pivot 0 (.pivot 10 (.leaf 60) (.pivot 5 (.leaf 74) (.pivot 1 (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 65) (.leaf 16))) (.pivot 11 (.pivot 6 (.leaf 87) (.leaf 40)) (.leaf 49))))) (.pivot 1 (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 65) (.pivot 10 (.pivot 5 (.leaf 86) (.leaf 45)) (.leaf 44)))) (.pivot 5 (.pivot 10 (.leaf 86) (.pivot 6 (.pivot 11 (.leaf 87) (.leaf 28)) (.leaf 40))) (.leaf 45))))) (.pivot 7 (.leaf 50) (.pivot 1 (.pivot 5 (.pivot 6 (.leaf 5) (.pivot 11 (.pivot 0 (.leaf 74) (.pivot 10 (.leaf 75) (.leaf 97))) (.leaf 70))) (.pivot 10 (.pivot 0 (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 28) (.leaf 70))) (.leaf 45)) (.leaf 76))) (.pivot 14 (.pivot 6 (.pivot 11 (.pivot 5 (.pivot 0 (.leaf 74) (.pivot 10 (.leaf 16) (.leaf 97))) (.pivot 10 (.pivot 0 (.leaf 102) (.leaf 45)) (.leaf 76))) (.leaf 100)) (.leaf 40)) (.leaf 9))))) (.pivot 12 (.pivot 13 (.pivot 7 (.leaf 22) (.pivot 5 (.pivot 6 (.pivot 0 (.leaf 99) (.pivot 10 (.leaf 17) (.pivot 1 (.leaf 91) (.pivot 11 (.leaf 20) (.leaf 28))))) (.pivot 0 (.leaf 99) (.pivot 10 (.leaf 17) (.pivot 1 (.pivot 11 (.leaf 65) (.leaf 44)) (.leaf 40))))) (.pivot 1 (.pivot 0 (.pivot 6 (.leaf 91) (.pivot 10 (.leaf 60) (.pivot 11 (.leaf 65) (.leaf 16)))) (.leaf 45)) (.pivot 0 (.pivot 6 (.pivot 10 (.leaf 60) (.pivot 11 (.leaf 20) (.leaf 49))) (.leaf 40)) (.leaf 45))))) (.pivot 7 (.pivot 1 (.pivot 0 (.pivot 10 (.leaf 46) (.pivot 5 (.leaf 26) (.pivot 14 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 39) (.leaf 16))) (.leaf 116)))) (.pivot 5 (.pivot 11 (.leaf 39) (.pivot 6 (.leaf 15) (.pivot 10 (.leaf 17) (.leaf 44)))) (.leaf 45))) (.pivot 5 (.pivot 10 (.leaf 17) (.pivot 0 (.leaf 26) (.pivot 11 (.pivot 6 (.leaf 20) (.leaf 40)) (.leaf 28)))) (.pivot 11 (.pivot 6 (.leaf 20) (.leaf 40)) (.pivot 14 (.pivot 0 (.pivot 10 (.leaf 46) (.leaf 49)) (.leaf 45)) (.leaf 73))))) (.pivot 14 (.pivot 6 (.pivot 5 (.pivot 10 (.leaf 17) (.pivot 0 (.pivot 1 (.leaf 2) (.pivot 11 (.leaf 20) (.leaf 100))) (.leaf 97))) (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 21) (.pivot 11 (.leaf 20) (.leaf 100))) (.leaf 45)) (.leaf 76))) (.pivot 1 (.pivot 10 (.pivot 11 (.pivot 0 (.leaf 28) (.pivot 5 (.leaf 17) (.leaf 45))) (.leaf 70)) (.pivot 0 (.pivot 5 (.pivot 11 (.leaf 58) (.leaf 70)) (.leaf 76)) (.leaf 97))) (.leaf 40))) (.leaf 9)))) (.pivot 14 (.pivot 13 (.pivot 5 (.pivot 7 (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 76) (.leaf 36))) (.pivot 1 (.pivot 0 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 65) (.leaf 54))) (.pivot 10 (.pivot 6 (.leaf 64) (.pivot 11 (.leaf 65) (.leaf 54))) (.leaf 36))) (.pivot 11 (.pivot 0 (.pivot 6 (.leaf 68) (.leaf 40)) (.pivot 10 (.pivot 6 (.leaf 16) (.leaf 40)) (.leaf 36))) (.leaf 35)))) (.pivot 10 (.pivot 0 (.leaf 60) (.leaf 45)) (.leaf 55))) (.pivot 7 (.pivot 15 (.pivot 5 (.pivot 6 (.pivot 0 (.leaf 26) (.pivot 1 (.leaf 15) (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 35)) (.leaf 36)))) (.pivot 11 (.pivot 1 (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 27) (.leaf 36))) (.leaf 40)) (.leaf 54))) (.pivot 6 (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 15) (.pivot 11 (.leaf 52) (.leaf 35))) (.leaf 45)) (.leaf 55)) (.pivot 10 (.pivot 0 (.pivot 1 (.pivot 11 (.leaf 28) (.leaf 54)) (.leaf 40)) (.leaf 45)) (.leaf 55)))) (.leaf 7)) (.leaf 103))) (.leaf 19)))) (.pivot 13 (.pivot 7 (.pivot 2 (.pivot 0 (.pivot 10 (.leaf 115) (.pivot 1 (.pivot 5 (.leaf 74) (.pivot 6 (.leaf 5) (.pivot 11 (.leaf 82) (.leaf 16)))) (.pivot 5 (.leaf 74) (.pivot 11 (.pivot 6 (.leaf 70) (.leaf 40)) (.leaf 49))))) (.pivot 1 (.pivot 11 (.leaf 82) (.pivot 6 (.leaf 5) (.pivot 10 (.pivot 5 (.leaf 76) (.leaf 45)) (.leaf 44)))) (.pivot 5 (.pivot 10 (.leaf 76) (.pivot 14 (.pivot 6 (.pivot 11 (.leaf 70) (.leaf 28)) (.leaf 40)) (.leaf 18))) (.leaf 45)))) (.pivot 12 (.leaf 22) (.pivot 14 (.pivot 15 (.pivot 5 (.pivot 17 (.leaf 144) (.pivot 6 (.pivot 10 (.leaf 76) (.pivot 0 (.pivot 1 (.leaf 2) (.pivot 11 (.leaf 70) (.leaf 35))) (.leaf 36))) (.pivot 11 (.pivot 1 (.pivot 0 (.leaf 81) (.pivot 10 (.leaf 76) (.leaf 36))) (.leaf 40)) (.leaf 54)))) (.pivot 6 (.pivot 17 (.leaf 144) (.pivot 0 (.pivot 10 (.pivot 1 (.leaf 114) (.pivot 11 (.leaf 70) (.leaf 35))) (.leaf 55)) (.leaf 45))) (.pivot 11 (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 28) (.leaf 55)) (.leaf 40)) (.leaf 45)) (.leaf 54)))) (.leaf 7)) (.leaf 19)))) (.leaf 104)) (.pivot 14 (.pivot 7 (.pivot 2 (.pivot 5 (.pivot 6 (.pivot 0 (.leaf 74) (.pivot 10 (.pivot 1 (.leaf 5) (.pivot 11 (.leaf 16) (.leaf 65))) (.leaf 60))) (.pivot 11 (.pivot 1 (.pivot 0 (.leaf 74) (.pivot 10 (.leaf 75) (.leaf 60))) (.leaf 40)) (.leaf 80))) (.pivot 6 (.pivot 10 (.pivot 0 (.pivot 1 (.leaf 5) (.pivot 11 (.leaf 102) (.leaf 65))) (.leaf 45)) (.leaf 108)) (.pivot 10 (.pivot 0 (.pivot 1 (.pivot 11 (.leaf 28) (.leaf 80)) (.leaf 40)) (.leaf 45)) (.leaf 108)))) (.pivot 12 (.pivot 17 (.pivot 15 (.leaf 144) (.leaf 7)) (.pivot 5 (.pivot 6 (.pivot 15 (.pivot 10 (.leaf 17) (.pivot 0 (.pivot 1 (.leaf 2) (.pivot 11 (.leaf 20) (.leaf 65))) (.leaf 60))) (.leaf 7)) (.pivot 15 (.pivot 11 (.pivot 1 (.pivot 0 (.leaf 58) (.pivot 10 (.leaf 17) (.leaf 60))) (.leaf 40)) (.leaf 80)) (.leaf 7))) (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 0 (.pivot 1 (.leaf 21) (.pivot 11 (.leaf 20) (.leaf 65))) (.leaf 45)) (.leaf 7)) (.pivot 0 (.pivot 1 (.pivot 11 (.leaf 28) (.leaf 80)) (.leaf 40)) (.leaf 45))) (.leaf 108)))) (.leaf 25))) (.leaf 104)) (.leaf 1)))) 256 528 (by decide +kernel)
theorem forces_001003 : MaskForcesClause (m := 19) fixedMasks 256 512 := by
  exact mask_tree_join 4 forces_001004 forces_001951

#print axioms forces_001005
#print axioms forces_001488
#print axioms forces_001004
#print axioms forces_001951
#print axioms forces_001003

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000001 : MaskForcesClause (m := 19) fixedMasks 256 0 := by
  exact mask_tree_join 9 forces_000002 forces_001003
theorem forces_002426 : MaskForcesClause (m := 19) fixedMasks 528 256 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 13 (.pivot 14 (.leaf 1) (.pivot 7 (.leaf 104) (.pivot 2 (.pivot 12 (.leaf 25) (.pivot 17 (.pivot 5 (.pivot 10 (.leaf 108) (.pivot 6 (.pivot 0 (.leaf 45) (.pivot 1 (.leaf 40) (.pivot 11 (.leaf 80) (.leaf 28)))) (.pivot 15 (.leaf 7) (.pivot 0 (.leaf 45) (.pivot 1 (.pivot 11 (.leaf 65) (.leaf 20)) (.leaf 21)))))) (.pivot 6 (.pivot 15 (.leaf 7) (.pivot 11 (.leaf 80) (.pivot 1 (.leaf 40) (.pivot 0 (.pivot 10 (.leaf 60) (.leaf 17)) (.leaf 58))))) (.pivot 15 (.leaf 7) (.pivot 10 (.pivot 0 (.leaf 60) (.pivot 1 (.pivot 11 (.leaf 65) (.leaf 20)) (.leaf 2))) (.leaf 17))))) (.pivot 15 (.leaf 7) (.leaf 144)))) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 108) (.pivot 0 (.leaf 45) (.pivot 1 (.leaf 40) (.pivot 11 (.leaf 80) (.leaf 28))))) (.pivot 10 (.leaf 108) (.pivot 0 (.leaf 45) (.pivot 1 (.pivot 11 (.leaf 65) (.leaf 102)) (.leaf 5))))) (.pivot 6 (.pivot 11 (.leaf 80) (.pivot 1 (.leaf 40) (.pivot 0 (.pivot 10 (.leaf 60) (.leaf 75)) (.leaf 74)))) (.pivot 0 (.pivot 10 (.leaf 60) (.pivot 1 (.pivot 11 (.leaf 65) (.leaf 16)) (.leaf 5))) (.leaf 74))))))) (.pivot 7 (.leaf 104) (.pivot 2 (.pivot 12 (.pivot 14 (.leaf 19) (.pivot 15 (.leaf 7) (.pivot 5 (.pivot 6 (.pivot 11 (.leaf 54) (.pivot 0 (.leaf 45) (.pivot 1 (.leaf 40) (.pivot 10 (.leaf 55) (.leaf 28))))) (.pivot 17 (.pivot 0 (.leaf 45) (.pivot 10 (.leaf 55) (.pivot 1 (.pivot 11 (.leaf 35) (.leaf 70)) (.leaf 114)))) (.leaf 144))) (.pivot 17 (.pivot 6 (.pivot 11 (.leaf 54) (.pivot 1 (.leaf 40) (.pivot 0 (.pivot 10 (.leaf 36) (.leaf 76)) (.leaf 81)))) (.pivot 10 (.pivot 0 (.leaf 36) (.pivot 1 (.pivot 11 (.leaf 35) (.leaf 70)) (.leaf 2))) (.leaf 76))) (.leaf 144))))) (.leaf 22)) (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 45) (.pivot 10 (.pivot 14 (.leaf 18) (.pivot 6 (.leaf 40) (.pivot 11 (.leaf 28) (.leaf 70)))) (.leaf 76))) (.pivot 11 (.pivot 6 (.pivot 10 (.leaf 44) (.pivot 5 (.leaf 45) (.leaf 76))) (.leaf 5)) (.leaf 82))) (.pivot 10 (.pivot 1 (.pivot 5 (.pivot 11 (.leaf 49) (.pivot 6 (.leaf 40) (.leaf 70))) (.leaf 74)) (.pivot 5 (.pivot 6 (.pivot 11 (.leaf 16) (.leaf 82)) (.leaf 5)) (.leaf 74))) (.leaf 115)))))) (.pivot 2 (.pivot 12 (.pivot 14 (.leaf 19) (.pivot 13 (.pivot 7 (.leaf 103) (.pivot 15 (.leaf 7) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 55) (.pivot 0 (.leaf 45) (.pivot 1 (.leaf 40) (.pivot 11 (.leaf 54) (.leaf 28))))) (.pivot 10 (.leaf 55) (.pivot 0 (.leaf 45) (.pivot 1 (.pivot 11 (.leaf 35) (.leaf 52)) (.leaf 15))))) (.pivot 6 (.pivot 11 (.leaf 54) (.pivot 1 (.leaf 40) (.pivot 0 (.pivot 10 (.leaf 36) (.leaf 27)) (.leaf 26)))) (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 36) (.pivot 11 (.leaf 35) (.leaf 16))) (.leaf 15)) (.leaf 26)))))) (.pivot 5 (.pivot 10 (.leaf 55) (.pivot 0 (.leaf 45) (.leaf 60))) (.pivot 7 (.pivot 1 (.pivot 11 (.leaf 35) (.pivot 0 (.pivot 10 (.leaf 36) (.pivot 6 (.leaf 40) (.leaf 16))) (.pivot 6 (.leaf 40) (.leaf 68)))) (.pivot 0 (.pivot 10 (.leaf 36) (.pivot 6 (.pivot 11 (.leaf 54) (.leaf 65)) (.leaf 64))) (.pivot 6 (.pivot 11 (.leaf 54) (.leaf 65)) (.leaf 2)))) (.pivot 0 (.pivot 10 (.leaf 36) (.leaf 76)) (.leaf 26)))))) (.pivot 13 (.pivot 7 (.pivot 14 (.leaf 9) (.pivot 6 (.pivot 1 (.leaf 40) (.pivot 10 (.pivot 0 (.leaf 97) (.pivot 5 (.leaf 76) (.pivot 11 (.leaf 70) (.leaf 58)))) (.pivot 11 (.leaf 70) (.pivot 0 (.pivot 5 (.leaf 45) (.leaf 17)) (.leaf 28))))) (.pivot 5 (.pivot 10 (.leaf 76) (.pivot 0 (.leaf 45) (.pivot 1 (.pivot 11 (.leaf 100) (.leaf 20)) (.leaf 21)))) (.pivot 10 (.pivot 0 (.leaf 97) (.pivot 1 (.pivot 11 (.leaf 100) (.leaf 20)) (.leaf 2))) (.leaf 17))))) (.pivot 1 (.pivot 5 (.pivot 11 (.pivot 14 (.leaf 73) (.pivot 0 (.leaf 45) (.pivot 10 (.leaf 49) (.leaf 46)))) (.pivot 6 (.leaf 40) (.leaf 20))) (.pivot 10 (.pivot 0 (.pivot 11 (.leaf 28) (.pivot 6 (.leaf 40) (.leaf 20))) (.leaf 26)) (.leaf 17))) (.pivot 0 (.pivot 5 (.leaf 45) (.pivot 11 (.pivot 6 (.pivot 10 (.leaf 44) (.leaf 17)) (.leaf 15)) (.leaf 39))) (.pivot 10 (.pivot 5 (.pivot 14 (.leaf 116) (.pivot 6 (.pivot 11 (.leaf 16) (.leaf 39)) (.leaf 15))) (.leaf 26)) (.leaf 46))))) (.pivot 7 (.pivot 5 (.pivot 1 (.pivot 0 (.leaf 45) (.pivot 6 (.leaf 40) (.pivot 10 (.pivot 11 (.leaf 49) (.leaf 20)) (.leaf 60)))) (.pivot 0 (.leaf 45) (.pivot 6 (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 65)) (.leaf 60)) (.leaf 91)))) (.pivot 6 (.pivot 0 (.pivot 10 (.pivot 1 (.leaf 40) (.pivot 11 (.leaf 44) (.leaf 65))) (.leaf 17)) (.leaf 99)) (.pivot 0 (.pivot 10 (.pivot 1 (.pivot 11 (.leaf 28) (.leaf 20)) (.leaf 91)) (.leaf 17)) (.leaf 99)))) (.leaf 22)))) (.pivot 13 (.pivot 7 (.pivot 1 (.pivot 14 (.leaf 9) (.pivot 6 (.leaf 40) (.pivot 11 (.leaf 100) (.pivot 5 (.pivot 10 (.leaf 76) (.pivot 0 (.leaf 45) (.leaf 102))) (.pivot 0 (.pivot 10 (.leaf 97) (.leaf 16)) (.leaf 74)))))) (.pivot 5 (.pivot 10 (.leaf 76) (.pivot 0 (.leaf 45) (.pivot 6 (.pivot 11 (.leaf 70) (.leaf 28)) (.leaf 5)))) (.pivot 6 (.pivot 11 (.leaf 70) (.pivot 0 (.pivot 10 (.leaf 97) (.leaf 75)) (.leaf 74))) (.leaf 5)))) (.leaf 50)) (.pivot 7 (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 45) (.pivot 10 (.pivot 6 (.leaf 40) (.pivot 11 (.leaf 28) (.leaf 87))) (.leaf 86))) (.pivot 6 (.pivot 11 (.pivot 10 (.leaf 44) (.pivot 5 (.leaf 45) (.leaf 86))) (.leaf 65)) (.leaf 5))) (.pivot 10 (.pivot 5 (.pivot 1 (.pivot 11 (.leaf 49) (.pivot 6 (.leaf 40) (.leaf 87))) (.pivot 6 (.pivot 11 (.leaf 16) (.leaf 65)) (.leaf 5))) (.leaf 74)) (.leaf 60))) (.leaf 50))))) 528 256 (by decide +kernel)
theorem forces_002900 : MaskForcesClause (m := 19) fixedMasks 16896 272 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 5 (.pivot 10 (.leaf 116) (.pivot 3 (.pivot 0 (.leaf 117) (.pivot 2 (.pivot 7 (.leaf 9) (.pivot 1 (.pivot 6 (.leaf 90) (.pivot 12 (.leaf 25) (.pivot 11 (.leaf 65) (.leaf 20)))) (.pivot 12 (.leaf 25) (.pivot 6 (.pivot 11 (.leaf 92) (.leaf 28)) (.leaf 21))))) (.pivot 1 (.pivot 6 (.leaf 90) (.pivot 11 (.leaf 65) (.leaf 102))) (.pivot 6 (.pivot 11 (.leaf 92) (.leaf 28)) (.leaf 5))))) (.pivot 7 (.leaf 9) (.pivot 2 (.pivot 1 (.pivot 0 (.pivot 11 (.leaf 118) (.pivot 12 (.leaf 122) (.pivot 6 (.leaf 2) (.leaf 20)))) (.pivot 12 (.pivot 6 (.leaf 83) (.pivot 11 (.leaf 35) (.leaf 52))) (.leaf 46))) (.pivot 6 (.pivot 11 (.leaf 92) (.pivot 12 (.pivot 0 (.leaf 122) (.leaf 28)) (.leaf 39))) (.leaf 15))) (.leaf 50))))) (.pivot 7 (.leaf 9) (.pivot 3 (.pivot 6 (.pivot 1 (.leaf 90) (.pivot 2 (.pivot 12 (.leaf 25) (.pivot 11 (.leaf 92) (.pivot 0 (.pivot 10 (.leaf 60) (.leaf 17)) (.leaf 58)))) (.pivot 11 (.leaf 92) (.pivot 0 (.pivot 10 (.leaf 60) (.leaf 75)) (.leaf 74))))) (.pivot 2 (.pivot 12 (.leaf 25) (.pivot 11 (.pivot 1 (.leaf 65) (.pivot 0 (.pivot 10 (.leaf 60) (.leaf 17)) (.leaf 2))) (.leaf 20))) (.pivot 1 (.pivot 0 (.pivot 10 (.leaf 60) (.pivot 11 (.leaf 65) (.leaf 16))) (.leaf 74)) (.leaf 5)))) (.pivot 2 (.pivot 0 (.pivot 6 (.pivot 12 (.pivot 1 (.leaf 83) (.pivot 17 (.pivot 10 (.leaf 36) (.pivot 11 (.leaf 92) (.leaf 27))) (.pivot 10 (.leaf 36) (.pivot 11 (.leaf 92) (.leaf 27))))) (.pivot 11 (.leaf 92) (.pivot 1 (.pivot 10 (.leaf 88) (.leaf 17)) (.leaf 39)))) (.pivot 1 (.pivot 12 (.pivot 10 (.leaf 36) (.pivot 11 (.leaf 35) (.leaf 16))) (.pivot 10 (.pivot 11 (.leaf 28) (.leaf 20)) (.leaf 17))) (.leaf 15))) (.leaf 26)) (.leaf 50))))) (.pivot 3 (.pivot 7 (.pivot 2 (.pivot 12 (.leaf 84) (.pivot 5 (.pivot 0 (.leaf 26) (.pivot 11 (.pivot 1 (.leaf 119) (.pivot 6 (.leaf 92) (.pivot 10 (.leaf 120) (.leaf 21)))) (.pivot 1 (.pivot 6 (.leaf 15) (.leaf 20)) (.pivot 10 (.leaf 120) (.leaf 28))))) (.pivot 6 (.pivot 1 (.leaf 15) (.pivot 11 (.leaf 92) (.pivot 0 (.pivot 10 (.leaf 89) (.leaf 17)) (.leaf 58)))) (.pivot 10 (.pivot 0 (.leaf 89) (.pivot 16 (.pivot 1 (.pivot 11 (.leaf 119) (.leaf 20)) (.leaf 2)) (.leaf 56))) (.leaf 17))))) (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 26) (.pivot 10 (.leaf 89) (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 119) (.leaf 16))))) (.pivot 16 (.pivot 5 (.leaf 26) (.pivot 10 (.leaf 89) (.pivot 6 (.pivot 11 (.leaf 92) (.leaf 75)) (.leaf 5)))) (.leaf 72))) (.pivot 16 (.pivot 1 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 119) (.pivot 10 (.pivot 5 (.leaf 120) (.leaf 74)) (.leaf 102)))) (.pivot 5 (.pivot 10 (.leaf 120) (.pivot 6 (.pivot 11 (.leaf 92) (.leaf 28)) (.leaf 5))) (.leaf 74))) (.leaf 72)))) (.pivot 6 (.pivot 5 (.pivot 2 (.pivot 12 (.pivot 0 (.leaf 122) (.pivot 1 (.leaf 83) (.pivot 11 (.leaf 92) (.pivot 10 (.leaf 120) (.leaf 28))))) (.leaf 22)) (.pivot 10 (.leaf 120) (.pivot 0 (.pivot 1 (.leaf 2) (.pivot 11 (.leaf 92) (.leaf 82))) (.leaf 115)))) (.pivot 2 (.pivot 12 (.pivot 1 (.leaf 83) (.pivot 10 (.pivot 0 (.leaf 36) (.pivot 11 (.leaf 92) (.leaf 81))) (.leaf 76))) (.leaf 22)) (.pivot 0 (.pivot 10 (.pivot 1 (.leaf 88) (.pivot 11 (.leaf 92) (.leaf 82))) (.leaf 76)) (.leaf 74)))) (.pivot 12 (.pivot 2 (.pivot 5 (.pivot 0 (.leaf 122) (.pivot 1 (.pivot 11 (.leaf 35) (.leaf 70)) (.pivot 10 (.leaf 120) (.leaf 114)))) (.pivot 1 (.pivot 11 (.leaf 35) (.leaf 70)) (.pivot 0 (.pivot 10 (.leaf 36) (.leaf 76)) (.leaf 2)))) (.pivot 1 (.pivot 10 (.pivot 5 (.leaf 120) (.pivot 0 (.pivot 11 (.leaf 28) (.leaf 70)) (.leaf 74))) (.pivot 0 (.pivot 5 (.pivot 11 (.leaf 121) (.leaf 70)) (.leaf 76)) (.leaf 115))) (.leaf 5))) (.leaf 22)))) (.pivot 2 (.pivot 12 (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 122) (.pivot 10 (.leaf 36) (.pivot 6 (.leaf 83) (.pivot 7 (.pivot 11 (.leaf 35) (.leaf 16)) (.leaf 76))))) (.pivot 5 (.pivot 10 (.leaf 120) (.leaf 60)) (.pivot 7 (.pivot 6 (.leaf 83) (.pivot 11 (.leaf 35) (.leaf 68))) (.leaf 26)))) (.pivot 0 (.pivot 5 (.leaf 122) (.pivot 6 (.pivot 11 (.leaf 92) (.leaf 65)) (.pivot 7 (.pivot 10 (.leaf 36) (.leaf 64)) (.leaf 15)))) (.pivot 6 (.pivot 11 (.leaf 92) (.leaf 65)) (.pivot 7 (.pivot 5 (.pivot 10 (.leaf 120) (.leaf 60)) (.leaf 2)) (.leaf 15))))) (.pivot 7 (.pivot 5 (.pivot 6 (.pivot 11 (.leaf 92) (.pivot 1 (.pivot 0 (.leaf 2) (.pivot 10 (.leaf 120) (.leaf 60))) (.leaf 65))) (.pivot 1 (.pivot 17 (.pivot 10 (.leaf 120) (.pivot 0 (.pivot 11 (.leaf 121) (.leaf 20)) (.leaf 60))) (.pivot 18 (.pivot 10 (.leaf 120) (.pivot 0 (.pivot 11 (.leaf 121) (.leaf 20)) (.leaf 60))) (.leaf 85))) (.leaf 91))) (.pivot 0 (.pivot 6 (.pivot 17 (.pivot 11 (.leaf 92) (.pivot 1 (.pivot 10 (.leaf 88) (.leaf 17)) (.leaf 65))) (.pivot 10 (.pivot 1 (.leaf 88) (.pivot 11 (.leaf 92) (.leaf 65))) (.leaf 17))) (.pivot 1 (.pivot 10 (.pivot 11 (.leaf 28) (.leaf 20)) (.leaf 17)) (.leaf 91))) (.leaf 99))) (.leaf 22))) (.pivot 7 (.pivot 16 (.pivot 10 (.pivot 11 (.pivot 5 (.leaf 120) (.pivot 0 (.pivot 1 (.leaf 28) (.pivot 6 (.leaf 92) (.leaf 5))) (.leaf 74))) (.pivot 6 (.pivot 1 (.pivot 0 (.leaf 88) (.pivot 5 (.leaf 120) (.leaf 74))) (.leaf 65)) (.leaf 87))) (.pivot 5 (.pivot 0 (.pivot 1 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 121) (.leaf 87))) (.pivot 6 (.pivot 11 (.leaf 92) (.leaf 65)) (.leaf 5))) (.leaf 60)) (.leaf 86))) (.leaf 72)) (.leaf 50))))) 16896 272 (by decide +kernel)
theorem forces_003363 : MaskForcesClause (m := 19) fixedMasks 512 16656 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 2 (.pivot 3 (.pivot 12 (.leaf 25) (.pivot 1 (.pivot 0 (.pivot 10 (.leaf 60) (.pivot 5 (.pivot 7 (.leaf 26) (.pivot 17 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 65) (.leaf 20))) (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 65) (.leaf 20))))) (.leaf 17))) (.pivot 7 (.pivot 6 (.leaf 15) (.pivot 10 (.pivot 5 (.leaf 76) (.pivot 11 (.leaf 65) (.leaf 20))) (.leaf 18))) (.pivot 17 (.pivot 10 (.pivot 6 (.pivot 5 (.leaf 64) (.pivot 16 (.leaf 59) (.leaf 56))) (.pivot 11 (.leaf 65) (.leaf 20))) (.leaf 18)) (.pivot 5 (.pivot 10 (.pivot 6 (.leaf 64) (.pivot 11 (.leaf 65) (.leaf 20))) (.leaf 18)) (.leaf 57))))) (.pivot 11 (.pivot 0 (.pivot 7 (.pivot 5 (.leaf 26) (.pivot 10 (.leaf 60) (.leaf 17))) (.pivot 17 (.pivot 10 (.leaf 60) (.pivot 5 (.pivot 6 (.leaf 68) (.pivot 16 (.leaf 63) (.leaf 66))) (.leaf 17))) (.pivot 6 (.pivot 5 (.leaf 68) (.pivot 10 (.leaf 60) (.leaf 17))) (.leaf 67)))) (.pivot 6 (.pivot 7 (.leaf 70) (.pivot 17 (.pivot 10 (.pivot 5 (.leaf 16) (.pivot 16 (.leaf 43) (.leaf 56))) (.leaf 18)) (.pivot 5 (.pivot 10 (.leaf 16) (.leaf 18)) (.leaf 57)))) (.pivot 5 (.pivot 10 (.pivot 7 (.leaf 76) (.pivot 17 (.pivot 16 (.leaf 48) (.leaf 66)) (.leaf 67))) (.leaf 18)) (.leaf 2)))) (.leaf 111)))) (.pivot 7 (.pivot 17 (.pivot 12 (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 109) (.pivot 6 (.leaf 125) (.pivot 10 (.leaf 36) (.pivot 11 (.leaf 35) (.leaf 16))))) (.pivot 5 (.leaf 109) (.pivot 11 (.pivot 6 (.leaf 70) (.pivot 16 (.leaf 96) (.leaf 66))) (.leaf 111)))) (.pivot 1 (.pivot 6 (.leaf 125) (.pivot 10 (.pivot 5 (.leaf 76) (.pivot 16 (.leaf 96) (.leaf 56))) (.leaf 18))) (.pivot 16 (.leaf 96) (.pivot 5 (.pivot 10 (.leaf 76) (.leaf 18)) (.leaf 56))))) (.pivot 10 (.pivot 11 (.pivot 5 (.leaf 76) (.pivot 6 (.leaf 70) (.pivot 0 (.pivot 1 (.leaf 28) (.pivot 16 (.leaf 96) (.leaf 66))) (.pivot 16 (.leaf 96) (.leaf 56))))) (.pivot 16 (.leaf 96) (.pivot 1 (.pivot 0 (.pivot 6 (.leaf 114) (.leaf 20)) (.pivot 5 (.leaf 76) (.leaf 56))) (.leaf 61)))) (.pivot 11 (.pivot 6 (.leaf 70) (.pivot 0 (.pivot 5 (.pivot 1 (.leaf 81) (.pivot 16 (.leaf 96) (.leaf 66))) (.leaf 17)) (.leaf 18))) (.pivot 1 (.pivot 5 (.pivot 0 (.pivot 6 (.leaf 2) (.leaf 20)) (.leaf 18)) (.leaf 17)) (.leaf 111))))) (.leaf 37)) (.pivot 17 (.pivot 10 (.pivot 16 (.pivot 1 (.pivot 0 (.pivot 12 (.leaf 36) (.pivot 6 (.leaf 42) (.pivot 11 (.leaf 28) (.leaf 20)))) (.pivot 5 (.leaf 48) (.leaf 26))) (.pivot 11 (.pivot 6 (.leaf 43) (.leaf 15)) (.leaf 111))) (.leaf 41)) (.pivot 0 (.pivot 5 (.pivot 1 (.pivot 16 (.pivot 12 (.leaf 53) (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 47) (.leaf 20)))) (.leaf 41)) (.pivot 11 (.pivot 6 (.pivot 16 (.leaf 43) (.leaf 41)) (.leaf 15)) (.leaf 111))) (.leaf 113)) (.leaf 18))) (.leaf 37)))) (.pivot 17 (.pivot 16 (.pivot 10 (.pivot 5 (.leaf 48) (.pivot 0 (.pivot 1 (.pivot 6 (.leaf 42) (.pivot 3 (.leaf 60) (.pivot 7 (.leaf 96) (.leaf 50)))) (.pivot 11 (.pivot 6 (.leaf 43) (.leaf 5)) (.leaf 111))) (.leaf 74))) (.pivot 12 (.pivot 11 (.pivot 6 (.leaf 43) (.pivot 0 (.pivot 1 (.pivot 3 (.leaf 65) (.pivot 7 (.leaf 96) (.leaf 50))) (.leaf 5)) (.leaf 18))) (.pivot 0 (.pivot 1 (.pivot 3 (.pivot 5 (.leaf 63) (.pivot 6 (.leaf 59) (.leaf 16))) (.pivot 7 (.leaf 96) (.leaf 50))) (.leaf 111)) (.leaf 18))) (.leaf 19))) (.leaf 72)) (.pivot 3 (.pivot 7 (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 26) (.pivot 10 (.leaf 60) (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 65) (.leaf 16))))) (.pivot 11 (.pivot 6 (.leaf 70) (.leaf 5)) (.leaf 111))) (.pivot 5 (.pivot 10 (.leaf 76) (.leaf 18)) (.leaf 74))) (.leaf 71)) (.leaf 37)))) (.pivot 7 (.pivot 3 (.pivot 2 (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 26) (.pivot 12 (.pivot 11 (.leaf 35) (.pivot 6 (.leaf 15) (.pivot 10 (.leaf 36) (.leaf 16)))) (.pivot 17 (.pivot 6 (.leaf 15) (.pivot 10 (.pivot 11 (.leaf 28) (.leaf 20)) (.leaf 17))) (.pivot 10 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 28) (.leaf 20))) (.leaf 17))))) (.pivot 12 (.pivot 6 (.leaf 15) (.pivot 5 (.pivot 10 (.leaf 105) (.leaf 18)) (.pivot 11 (.leaf 35) (.leaf 107)))) (.pivot 5 (.pivot 17 (.pivot 6 (.leaf 15) (.pivot 15 (.leaf 130) (.pivot 10 (.pivot 11 (.leaf 27) (.leaf 20)) (.leaf 18)))) (.pivot 15 (.leaf 130) (.leaf 139))) (.leaf 128)))) (.pivot 11 (.pivot 6 (.pivot 12 (.leaf 132) (.pivot 5 (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 16) (.leaf 18))) (.pivot 0 (.pivot 10 (.leaf 52) (.leaf 17)) (.leaf 128)))) (.pivot 5 (.pivot 12 (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 105) (.leaf 18))) (.leaf 129)) (.pivot 0 (.pivot 12 (.pivot 10 (.leaf 36) (.leaf 133)) (.leaf 129)) (.leaf 2)))) (.leaf 73))) (.pivot 1 (.pivot 0 (.pivot 5 (.leaf 26) (.pivot 10 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 28) (.leaf 106))) (.leaf 134))) (.pivot 5 (.pivot 10 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 27) (.leaf 106))) (.leaf 18)) (.leaf 74))) (.pivot 11 (.pivot 5 (.pivot 16 (.pivot 0 (.leaf 26) (.pivot 10 (.pivot 6 (.leaf 16) (.leaf 5)) (.leaf 18))) (.leaf 72)) (.pivot 0 (.pivot 6 (.pivot 10 (.leaf 52) (.leaf 134)) (.leaf 5)) (.leaf 74))) (.leaf 73)))) (.leaf 1)) (.pivot 3 (.pivot 2 (.pivot 1 (.pivot 12 (.pivot 0 (.pivot 10 (.leaf 36) (.pivot 5 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 35) (.leaf 70))) (.leaf 76))) (.pivot 5 (.pivot 11 (.leaf 35) (.pivot 6 (.pivot 10 (.leaf 33) (.leaf 18)) (.leaf 70))) (.leaf 110))) (.leaf 22)) (.pivot 6 (.pivot 11 (.pivot 5 (.pivot 12 (.pivot 0 (.leaf 32) (.pivot 10 (.leaf 16) (.leaf 18))) (.leaf 22)) (.pivot 0 (.pivot 12 (.pivot 10 (.leaf 36) (.leaf 76)) (.leaf 22)) (.leaf 110))) (.leaf 73)) (.leaf 8))) (.leaf 69)) (.leaf 1)))) 512 16656 (by decide +kernel)
theorem forces_002899 : MaskForcesClause (m := 19) fixedMasks 512 272 := by
  exact mask_tree_join 14 forces_002900 forces_003363

#print axioms forces_000001
#print axioms forces_002426
#print axioms forces_002900
#print axioms forces_003363
#print axioms forces_002899

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002425 : MaskForcesClause (m := 19) fixedMasks 512 256 := by
  exact mask_tree_join 4 forces_002426 forces_002899
theorem forces_003848 : MaskForcesClause (m := 19) fixedMasks 16400 768 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 3 (.leaf 1) (.pivot 7 (.pivot 1 (.pivot 6 (.leaf 8) (.pivot 11 (.leaf 73) (.pivot 5 (.pivot 0 (.leaf 110) (.pivot 2 (.pivot 12 (.leaf 19) (.leaf 20)) (.pivot 10 (.leaf 76) (.leaf 102)))) (.pivot 12 (.pivot 2 (.leaf 19) (.pivot 0 (.pivot 10 (.leaf 18) (.leaf 16)) (.leaf 74))) (.leaf 20))))) (.pivot 0 (.pivot 5 (.leaf 110) (.pivot 2 (.pivot 10 (.leaf 18) (.pivot 12 (.leaf 19) (.leaf 17))) (.pivot 6 (.pivot 10 (.leaf 18) (.pivot 11 (.leaf 70) (.leaf 75))) (.leaf 5)))) (.pivot 2 (.pivot 12 (.leaf 19) (.pivot 5 (.pivot 10 (.leaf 76) (.pivot 6 (.pivot 11 (.leaf 70) (.leaf 28)) (.leaf 21))) (.pivot 6 (.pivot 11 (.leaf 70) (.leaf 58)) (.leaf 2)))) (.pivot 6 (.pivot 5 (.pivot 10 (.leaf 76) (.pivot 11 (.leaf 70) (.leaf 28))) (.leaf 74)) (.leaf 5))))) (.pivot 2 (.pivot 12 (.leaf 19) (.pivot 1 (.pivot 11 (.leaf 73) (.pivot 10 (.pivot 0 (.leaf 18) (.pivot 5 (.pivot 6 (.leaf 133) (.leaf 20)) (.leaf 26))) (.pivot 0 (.pivot 5 (.pivot 6 (.leaf 2) (.leaf 20)) (.leaf 17)) (.leaf 46)))) (.pivot 0 (.pivot 6 (.pivot 10 (.leaf 18) (.pivot 5 (.pivot 11 (.leaf 107) (.leaf 39)) (.leaf 17))) (.leaf 15)) (.pivot 5 (.pivot 6 (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 39)) (.leaf 46)) (.leaf 15)) (.leaf 26))))) (.leaf 50)))) (.pivot 7 (.pivot 3 (.pivot 17 (.leaf 37) (.pivot 10 (.pivot 5 (.leaf 113) (.pivot 0 (.leaf 18) (.pivot 12 (.pivot 2 (.leaf 19) (.leaf 74)) (.pivot 1 (.pivot 2 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 111) (.leaf 20))) (.leaf 74)) (.pivot 2 (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 123) (.leaf 140)) (.leaf 139)) (.leaf 58)) (.leaf 74)))))) (.pivot 12 (.pivot 2 (.leaf 19) (.pivot 0 (.pivot 5 (.leaf 26) (.pivot 1 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 111) (.leaf 16))) (.pivot 6 (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 135) (.leaf 48)) (.leaf 136)) (.leaf 75)) (.leaf 5)))) (.pivot 1 (.pivot 5 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 111) (.leaf 102))) (.leaf 74)) (.pivot 5 (.pivot 6 (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 135) (.leaf 138)) (.leaf 137)) (.leaf 28)) (.leaf 5)) (.leaf 74))))) (.pivot 5 (.pivot 0 (.leaf 26) (.pivot 2 (.pivot 1 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 111) (.leaf 20))) (.pivot 6 (.pivot 15 (.pivot 16 (.leaf 123) (.leaf 140)) (.leaf 139)) (.leaf 21))) (.leaf 36))) (.leaf 17))))) (.pivot 2 (.pivot 12 (.leaf 19) (.pivot 1 (.pivot 0 (.pivot 10 (.leaf 18) (.pivot 5 (.pivot 17 (.leaf 57) (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 111) (.leaf 20)))) (.leaf 17))) (.pivot 5 (.pivot 11 (.leaf 111) (.pivot 6 (.pivot 17 (.leaf 67) (.pivot 15 (.pivot 16 (.leaf 123) (.leaf 140)) (.leaf 139))) (.leaf 20))) (.leaf 99))) (.pivot 6 (.pivot 0 (.pivot 10 (.leaf 18) (.pivot 5 (.pivot 17 (.leaf 57) (.pivot 15 (.pivot 16 (.leaf 123) (.leaf 140)) (.leaf 139))) (.leaf 17))) (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 65)) (.leaf 60)) (.leaf 99))) (.leaf 91)))) (.pivot 12 (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 18) (.pivot 5 (.pivot 17 (.leaf 57) (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 111) (.leaf 87)))) (.leaf 86))) (.pivot 6 (.pivot 10 (.leaf 18) (.pivot 5 (.pivot 17 (.leaf 57) (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 145) (.leaf 143)) (.leaf 142)) (.leaf 65))) (.leaf 86))) (.leaf 5))) (.pivot 10 (.pivot 6 (.pivot 5 (.pivot 11 (.leaf 16) (.pivot 1 (.pivot 17 (.leaf 67) (.pivot 15 (.pivot 16 (.leaf 141) (.leaf 143)) (.leaf 142))) (.leaf 65))) (.leaf 74)) (.pivot 1 (.pivot 11 (.leaf 111) (.leaf 87)) (.leaf 5))) (.leaf 60))) (.leaf 25)))) (.pivot 3 (.pivot 17 (.leaf 37) (.pivot 12 (.pivot 2 (.leaf 19) (.pivot 10 (.pivot 11 (.pivot 0 (.leaf 18) (.pivot 18 (.pivot 1 (.leaf 111) (.pivot 5 (.pivot 6 (.leaf 16) (.leaf 5)) (.leaf 74))) (.leaf 14))) (.pivot 6 (.pivot 0 (.leaf 18) (.pivot 18 (.pivot 1 (.pivot 5 (.pivot 15 (.pivot 16 (.leaf 141) (.leaf 96)) (.leaf 144)) (.leaf 74)) (.leaf 82)) (.leaf 14))) (.leaf 70))) (.pivot 0 (.pivot 5 (.pivot 1 (.pivot 18 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 111) (.leaf 70))) (.leaf 14)) (.pivot 18 (.pivot 6 (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 145) (.leaf 96)) (.leaf 144)) (.leaf 82)) (.leaf 5)) (.leaf 14))) (.leaf 76)) (.leaf 115)))) (.leaf 22))) (.pivot 2 (.pivot 12 (.leaf 19) (.leaf 22)) (.leaf 50))))) 16400 768 (by decide +kernel)
theorem forces_004211 : MaskForcesClause (m := 19) fixedMasks 16 17152 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 5 (.pivot 6 (.pivot 3 (.pivot 13 (.pivot 1 (.leaf 15) (.pivot 11 (.leaf 70) (.pivot 2 (.pivot 12 (.leaf 25) (.leaf 24)) (.leaf 78)))) (.pivot 12 (.pivot 2 (.pivot 11 (.leaf 132) (.pivot 1 (.leaf 15) (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 105) (.leaf 28))))) (.pivot 0 (.leaf 26) (.pivot 10 (.pivot 1 (.leaf 15) (.pivot 11 (.leaf 16) (.leaf 78))) (.leaf 79)))) (.leaf 24))) (.pivot 13 (.pivot 2 (.pivot 12 (.pivot 1 (.leaf 125) (.pivot 0 (.leaf 109) (.pivot 10 (.leaf 76) (.pivot 11 (.leaf 70) (.leaf 28))))) (.leaf 24)) (.pivot 10 (.leaf 76) (.pivot 0 (.pivot 1 (.leaf 2) (.pivot 11 (.leaf 70) (.leaf 78))) (.leaf 79)))) (.pivot 2 (.pivot 12 (.pivot 0 (.pivot 11 (.leaf 32) (.pivot 1 (.leaf 2) (.leaf 65))) (.pivot 10 (.pivot 1 (.leaf 33) (.pivot 11 (.leaf 16) (.leaf 65))) (.leaf 60))) (.leaf 24)) (.leaf 0)))) (.pivot 11 (.pivot 3 (.pivot 1 (.pivot 13 (.leaf 65) (.pivot 12 (.pivot 2 (.leaf 35) (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 27) (.leaf 79)))) (.leaf 24))) (.pivot 2 (.pivot 12 (.pivot 13 (.leaf 25) (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 105) (.leaf 88)))) (.leaf 24)) (.leaf 5))) (.pivot 13 (.pivot 2 (.pivot 12 (.pivot 0 (.leaf 109) (.pivot 1 (.leaf 35) (.pivot 10 (.leaf 76) (.leaf 88)))) (.leaf 24)) (.pivot 1 (.pivot 0 (.leaf 81) (.pivot 10 (.leaf 76) (.leaf 79))) (.leaf 5))) (.pivot 1 (.pivot 2 (.pivot 12 (.leaf 35) (.leaf 24)) (.leaf 0)) (.leaf 4)))) (.leaf 34))) (.pivot 10 (.pivot 6 (.pivot 0 (.pivot 3 (.pivot 13 (.leaf 60) (.pivot 12 (.pivot 11 (.leaf 52) (.pivot 2 (.leaf 36) (.pivot 1 (.leaf 15) (.leaf 78)))) (.leaf 24))) (.pivot 2 (.pivot 12 (.leaf 36) (.leaf 24)) (.pivot 13 (.pivot 1 (.leaf 114) (.pivot 11 (.leaf 70) (.leaf 78))) (.leaf 0)))) (.pivot 3 (.pivot 1 (.leaf 15) (.pivot 11 (.pivot 2 (.pivot 12 (.leaf 132) (.leaf 24)) (.leaf 74)) (.leaf 121))) (.pivot 13 (.pivot 2 (.pivot 12 (.pivot 1 (.leaf 125) (.pivot 11 (.leaf 70) (.leaf 121))) (.leaf 24)) (.leaf 74)) (.leaf 117)))) (.pivot 11 (.pivot 3 (.pivot 2 (.pivot 12 (.pivot 13 (.leaf 25) (.pivot 0 (.leaf 36) (.pivot 1 (.leaf 35) (.leaf 2)))) (.leaf 24)) (.pivot 0 (.pivot 1 (.leaf 28) (.leaf 5)) (.leaf 74))) (.pivot 1 (.pivot 0 (.leaf 28) (.pivot 2 (.pivot 12 (.leaf 35) (.leaf 24)) (.leaf 74))) (.pivot 13 (.pivot 2 (.pivot 0 (.pivot 12 (.leaf 36) (.leaf 24)) (.leaf 2)) (.leaf 5)) (.leaf 4)))) (.leaf 34))) (.leaf 29))) (.pivot 13 (.pivot 3 (.pivot 17 (.pivot 12 (.pivot 2 (.leaf 25) (.pivot 10 (.pivot 11 (.pivot 0 (.leaf 60) (.pivot 1 (.leaf 65) (.pivot 5 (.pivot 6 (.leaf 16) (.leaf 5)) (.leaf 74)))) (.pivot 6 (.pivot 1 (.pivot 5 (.leaf 64) (.pivot 0 (.leaf 60) (.leaf 74))) (.leaf 78)) (.leaf 34))) (.pivot 5 (.pivot 11 (.pivot 0 (.pivot 6 (.leaf 68) (.pivot 1 (.leaf 65) (.leaf 5))) (.leaf 79)) (.pivot 6 (.pivot 0 (.pivot 1 (.leaf 2) (.leaf 78)) (.leaf 79)) (.leaf 34))) (.leaf 29)))) (.leaf 24)) (.leaf 23)) (.pivot 2 (.pivot 10 (.pivot 17 (.pivot 11 (.pivot 12 (.pivot 0 (.leaf 36) (.pivot 1 (.leaf 35) (.pivot 5 (.pivot 6 (.leaf 16) (.leaf 15)) (.leaf 26)))) (.leaf 24)) (.pivot 1 (.pivot 6 (.pivot 12 (.pivot 0 (.leaf 36) (.pivot 5 (.leaf 33) (.leaf 26))) (.leaf 24)) (.leaf 34)) (.leaf 30))) (.leaf 23)) (.pivot 0 (.pivot 5 (.pivot 17 (.pivot 11 (.pivot 12 (.pivot 6 (.leaf 32) (.pivot 1 (.leaf 35) (.leaf 15))) (.leaf 24)) (.pivot 1 (.pivot 6 (.leaf 2) (.leaf 34)) (.leaf 30))) (.leaf 23)) (.leaf 29)) (.leaf 31))) (.leaf 50))) (.leaf 6))) 16 17152 (by decide +kernel)
theorem forces_003847 : MaskForcesClause (m := 19) fixedMasks 16 768 := by
  exact mask_tree_join 14 forces_003848 forces_004211
theorem forces_004512 : MaskForcesClause (m := 19) fixedMasks 0 784 := by
  exact ColourTree.checkMasks_sound (.pivot 14 (.pivot 2 (.pivot 3 (.pivot 1 (.pivot 12 (.pivot 13 (.leaf 25) (.pivot 7 (.pivot 5 (.pivot 6 (.leaf 15) (.pivot 10 (.leaf 105) (.pivot 11 (.leaf 35) (.pivot 0 (.leaf 26) (.leaf 44))))) (.pivot 0 (.pivot 11 (.leaf 35) (.pivot 10 (.leaf 36) (.pivot 6 (.leaf 15) (.leaf 16)))) (.leaf 45))) (.pivot 0 (.pivot 10 (.leaf 36) (.pivot 17 (.pivot 5 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 35) (.leaf 70))) (.leaf 76)) (.pivot 5 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 35) (.leaf 70))) (.leaf 76)))) (.pivot 5 (.pivot 11 (.leaf 35) (.pivot 6 (.pivot 10 (.leaf 33) (.leaf 97)) (.leaf 70))) (.leaf 45))))) (.pivot 7 (.pivot 0 (.pivot 5 (.leaf 26) (.pivot 10 (.pivot 13 (.leaf 60) (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 28) (.leaf 20)))) (.leaf 17))) (.pivot 5 (.pivot 10 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 27) (.leaf 20))) (.leaf 112)) (.leaf 45))) (.pivot 13 (.pivot 0 (.pivot 10 (.leaf 60) (.pivot 5 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 65) (.leaf 20))) (.leaf 17))) (.pivot 5 (.pivot 10 (.pivot 6 (.leaf 64) (.pivot 11 (.leaf 65) (.leaf 20))) (.leaf 112)) (.leaf 45))) (.leaf 22)))) (.pivot 6 (.pivot 12 (.pivot 7 (.pivot 5 (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 105) (.pivot 11 (.leaf 132) (.leaf 28)))) (.pivot 0 (.pivot 10 (.leaf 36) (.pivot 11 (.leaf 132) (.leaf 49))) (.leaf 45))) (.pivot 13 (.leaf 25) (.pivot 0 (.pivot 10 (.leaf 36) (.pivot 5 (.pivot 11 (.leaf 32) (.leaf 100)) (.leaf 76))) (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 16) (.leaf 100)) (.leaf 97)) (.leaf 45))))) (.pivot 11 (.pivot 7 (.pivot 5 (.pivot 0 (.leaf 26) (.pivot 10 (.leaf 16) (.leaf 112))) (.pivot 0 (.pivot 10 (.leaf 52) (.leaf 17)) (.leaf 45))) (.pivot 13 (.pivot 0 (.pivot 10 (.leaf 60) (.pivot 5 (.leaf 68) (.leaf 17))) (.pivot 5 (.pivot 10 (.leaf 16) (.leaf 112)) (.leaf 45))) (.leaf 22))) (.leaf 127))) (.leaf 3))) (.pivot 7 (.pivot 13 (.pivot 6 (.pivot 5 (.pivot 12 (.pivot 0 (.leaf 109) (.pivot 1 (.leaf 125) (.pivot 10 (.leaf 76) (.pivot 11 (.leaf 70) (.leaf 28))))) (.pivot 11 (.leaf 70) (.pivot 1 (.pivot 0 (.leaf 2) (.pivot 10 (.leaf 76) (.leaf 112))) (.leaf 127)))) (.pivot 0 (.pivot 12 (.pivot 1 (.leaf 125) (.pivot 10 (.leaf 36) (.pivot 11 (.leaf 70) (.leaf 49)))) (.pivot 10 (.pivot 1 (.leaf 114) (.pivot 11 (.leaf 70) (.leaf 127))) (.leaf 17))) (.leaf 45))) (.pivot 1 (.pivot 0 (.pivot 12 (.pivot 10 (.leaf 36) (.pivot 5 (.leaf 109) (.pivot 11 (.leaf 35) (.leaf 16)))) (.pivot 11 (.pivot 10 (.leaf 28) (.pivot 5 (.leaf 81) (.leaf 17))) (.leaf 20))) (.pivot 5 (.pivot 10 (.leaf 76) (.pivot 12 (.pivot 11 (.leaf 35) (.leaf 44)) (.leaf 112))) (.leaf 45))) (.leaf 3))) (.pivot 12 (.pivot 1 (.pivot 0 (.pivot 10 (.leaf 36) (.pivot 5 (.pivot 6 (.leaf 2) (.pivot 11 (.leaf 35) (.leaf 80))) (.leaf 108))) (.pivot 5 (.pivot 11 (.leaf 35) (.pivot 6 (.pivot 10 (.leaf 33) (.leaf 60)) (.leaf 80))) (.leaf 45))) (.pivot 6 (.pivot 10 (.pivot 0 (.leaf 36) (.pivot 5 (.pivot 11 (.leaf 16) (.leaf 65)) (.leaf 45))) (.pivot 5 (.pivot 0 (.pivot 11 (.leaf 32) (.leaf 65)) (.leaf 60)) (.leaf 108))) (.leaf 3))) (.leaf 93))) (.leaf 95))) (.leaf 12)) (.pivot 7 (.pivot 2 (.pivot 6 (.pivot 5 (.pivot 3 (.pivot 12 (.pivot 11 (.leaf 132) (.pivot 1 (.leaf 15) (.leaf 111))) (.leaf 24)) (.pivot 13 (.pivot 12 (.pivot 0 (.leaf 109) (.pivot 10 (.leaf 76) (.leaf 18))) (.leaf 24)) (.leaf 1))) (.pivot 10 (.pivot 0 (.pivot 3 (.pivot 11 (.leaf 52) (.pivot 1 (.leaf 15) (.leaf 111))) (.pivot 13 (.pivot 12 (.leaf 36) (.leaf 24)) (.leaf 1))) (.leaf 45)) (.leaf 29))) (.pivot 1 (.pivot 11 (.pivot 5 (.pivot 3 (.pivot 12 (.leaf 35) (.leaf 24)) (.pivot 13 (.pivot 12 (.leaf 35) (.leaf 24)) (.leaf 1))) (.pivot 10 (.pivot 0 (.leaf 28) (.leaf 45)) (.leaf 29))) (.leaf 34)) (.leaf 3))) (.leaf 12)) (.pivot 13 (.pivot 3 (.pivot 2 (.pivot 17 (.pivot 12 (.leaf 25) (.leaf 24)) (.leaf 23)) (.leaf 12)) (.leaf 95)) (.leaf 6)))) 0 784 (by decide +kernel)

#print axioms forces_002425
#print axioms forces_003848
#print axioms forces_004211
#print axioms forces_003847
#print axioms forces_004512

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003846 : MaskForcesClause (m := 19) fixedMasks 0 768 := by
  exact mask_tree_join 4 forces_003847 forces_004512
theorem forces_002424 : MaskForcesClause (m := 19) fixedMasks 0 256 := by
  exact mask_tree_join 9 forces_002425 forces_003846
theorem forces_000000 : MaskForcesClause (m := 19) fixedMasks 0 0 := by
  exact mask_tree_join 8 forces_000001 forces_002424

#print axioms forces_003846
#print axioms forces_002424
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [896, 896, 1952, 1984, 2016, 1280, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 257, 258, 264, 292, 304, 513, 514, 516, 584, 592, 1060, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[36, 272, 288, 1032, 1040, 1056, 1088], [72, 528, 576, 1032], [129], [130], [257], [258], [260, 272, 288], [132]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25356, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24600, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨850, ⟨[(2,5), (4,5), (1,7), (4,7), (1,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25418, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨326, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨25472, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33300, ⟨[(2,5), (4,5), (2,7), (4,7)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24786, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨25216, ⟨[(3,6), (4,6), (3,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨90442, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨90496, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨788, ⟨[(2,5), (4,5), (2,7), (4,7)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨271178, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨271232, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨202, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨5408, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨17425, ⟨[(0,7), (4,7), (0,9), (4,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨20500, ⟨[(2,7), (4,7), (2,9), (4,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨6464, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨5443, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨12672, ⟨[(2,8), (3,8), (2,9), (3,9)], [260, 272, 288]⟩⟩,
  .edge ⟨148352, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21248, ⟨[(2,5), (4,5), (2,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12300, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨169, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3242, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨3075, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨18208, ⟨[(2,5), (4,5), (0,8), (2,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨19338, ⟨[(2,5), (4,5), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18313, ⟨[(2,5), (4,5), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6245, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨5222, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨19264, ⟨[(2,5), (4,5), (1,8), (2,8), (1,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6150, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨5125, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨147480, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨213376, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6538, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594, ⟨[(1,7), (4,7), (1,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨65944, ⟨[(2,5), (4,5), (3,7), (4,7), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨206403, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨207424, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3665, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5513, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨207395, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨206368, ⟨[(0,8), (4,8), (0,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3634, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨209478, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3273, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨209445, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6740, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5684, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨65841, ⟨[(2,5), (4,5), (0,7), (4,7), (0,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨147633, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨6435, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨197194, ⟨[(1,7), (3,7), (1,8), (4,8), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9225, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨71954, ⟨[(2,5), (4,5), (1,7), (4,7), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨154002, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨197161, ⟨[(0,7), (3,7), (0,8), (4,8), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9322, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨10250, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨65874, ⟨[(2,5), (4,5), (1,7), (4,7), (1,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨147666, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨10345, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨24980, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨10432, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨147860, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72, 528, 576, 1032]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨65812, ⟨[(2,5), (4,5), (2,7), (4,7)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26642, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨293, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨3366, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨9376, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨203340, ⟨[(2,7), (3,7), (1,8), (4,8), (1,9), (2,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨19206, ⟨[(2,5), (4,5), (1,7), (2,7), (1,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18181, ⟨[(2,5), (4,5), (0,7), (2,7), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10840, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10403, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨10630, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨21062, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21132, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨270360, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨9516, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨10572, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17987, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18057, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25162, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12618, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨19008, ⟨[(1,8), (4,8), (1,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨13080, ⟨[(2,5), (4,5), (3,7), (4,7), (2,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393240, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨920, ⟨[(2,5), (4,5), (3,7), (4,7), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197248, ⟨[(3,8), (4,8), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9873, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨90409, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12585, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨10898, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨213260, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3397, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12948, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664, ⟨[(3,7), (4,7), (3,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5292, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨26964, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨26737, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨9784, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12453, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨24753, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨18450, ⟨[(1,7), (4,7), (1,9), (4,9)], [72, 528, 576, 1032]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5905, ⟨[(2,5), (4,5), (0,7), (4,7), (0,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17592, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨9411, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨9605, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨26144, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25129, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27171, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨19082, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17952, ⟨[(0,8), (4,8), (0,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18979, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21029, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98324, ⟨[(2,5), (4,5), (2,7), (4,7)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨270546, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨12486, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨394112, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6930, ⟨[(2,5), (4,5), (1,7), (4,7), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28977, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨29010, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨33420, ⟨[(2,5), (4,5), (2,7), (3,7), (3,8), (4,8)], [132]⟩⟩,
  .edge ⟨180529, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6348, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨25714, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨25908, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [72, 528, 576, 1032]⟩⟩,
  .edge ⟨104664, ⟨[(2,5), (4,5), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨173344, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨173061, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨206085, ⟨[(2,5), (4,5), (0,7), (2,7), (0,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨176128, ⟨[(2,9), (3,9), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨209152, ⟨[(2,5), (4,5), (2,9), (3,9), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨103538, ⟨[(2,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163852, ⟨[(2,7), (3,7), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196876, ⟨[(2,5), (4,5), (2,7), (3,7), (3,10), (4,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164224, ⟨[(2,8), (3,8), (2,10), (3,10)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨104561, ⟨[(2,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (2,9)], [36, 272, 288, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Al4RAPrTAFSJABHdAAQPAAHbAAAMAAJHAAC-AALFAAAYAANjAAAuAAPZAAAwAAAyAASFAAAYAAmNAAVDAAAGAAXXAABEAAdLAAaVAAA6AAcBAABaAAA4AAjHAAgbAAACAAiZAAAwAABGAAlZAAAwAABGAA2LAApVAAA6AArBAABaAAxHAAubAAACAAwZAAAwAABIAA1XAA0DAADeAAAeAABoABAHAA5bAAACAA7ZAAAwAA_BAA-VAAAkAACYAADaABCZAAAwABGXABFDAADeAAAeAAEIABJFAAAYAC1HABMPAAC-AB0bABPZAAC6ABhDABSNAAAGABaVABVLAADYABXBAAB4ABZXAACCAABAABgBABdLAABaABfXAACCAAAgAABIABrBABkLAABaABqXABnNAACgABpVAAB4AABCAABGABzVABuLAADYAByNABxXAACgAABGAAAEAABIACQNAB3DAAAGACBBAB6LAABaACAVAB9ZAADgAB_XAABYAABGAACYACJZACEXAAAoACIVACHLAAAiAACiAAA4ACPVACOLACNXAAAgAABGAADaAABIACiLACTBAABaACbZACWVAAAiACaDACZXAAD-AACMAADkAChDACgVACfXAABiAACMAABIAAD6ACsZACrXACmDAAD-ACqBACpVAADgAACYAAAEAACMAC0BACzDACyVACxXAAA4AACMAACYAAD6AADaAD1DAC4NAAAGADUZAC7XAAD-ADJPAC-bAAAsADEBADBLAABaADDVAADgAAAgADIVADHLAAAiAACIAAB4ADPLADMBAABaADOVAAAiAABoADTBADSVAADgAAAgAAA0ADmPADlbADeBADZLAABaADbVAADCADdXAADIAAAgADkVADhLAACYADjXAADIAABAAABIAAAyADuLADpBAABaADtVADsXAABiAAEIAABIAD0BADzVADyXAAA4AAEIAADSAAA0AEhZAEMPAD5bAAAsAEDBAD8LAABaAD-VAADgAECNAEBXAAAoAACCAACAAELVAEGLAAAiAEKNAEJXAAAoAACCAAAEAAB4AEWBAEPLAABaAERVAADgAEVNAEUXAAAoAAA2AAAeAEgLAEZVAAAiAEfbAEeNAEdXAAAoAAA4AAAeAAB4AAA0AFRbAE-PAEtBAEmLAABaAEsXAEpNAACMAErVAADCAABCAABGAE9VAE2jAExLAACYAE1NAE0XAACMAABGAAAEAE4LAACYAE8NAE7XAACMAABGAAAEAABIAFILAFBBAABaAFHXAFGVAFFNAAAgAAAeAABIAABGAFQNAFPVAFOXAFNBAABYAAA0AABGAADSAAAeAAAyAKAdAGxPAFWbAAAMAGGHAFZFAABkAFtVAFcBAAA-AFeLAAA6AFgjAAAuAFmXAFjDAAA8AFlNAABEAAAEAFoZAAAwAFsNAFrDAAAeAABGAABAAFvjAAAuAF7XAFyDAAA8AF0NAABEAF2ZAAAwAF6BAF5LAAA0AABCAABIAF9ZAAAwAGFBAGEDAGBLAAA0AGDNAAAeAAAgAABGAABIAGIjAAAuAGKZAAAwAGwFAGdVAGOLAAA6AGWXAGRNAABEAGTBAACeAGVDAACcAAAEAGYBAACeAGcNAGbDAAAKAACCAACIAGnXAGgNAABEAGiDAACcAGmLAGlBAACUAAB4AACAAGvBAGuDAGrLAACUAGtNAAAKAAAgAACCAAB4AAAyAIFLAG0VAAA6AHYNAG3XAABEAHJHAHCDAG7bAAAIAG9FAAAKAG_BAAAEAHBZAAAwAABIAHIBAHFFAACUAHHZAAAwAABGAAA4AHPFAHMBAACUAHODAAAKAAA4AHRZAAAwAHXbAHWBAHVDAAAEAABGAABIAAAyAHuBAHlHAHcbAADqAHeFAACUAHgZAAAwAHkDAHjXAADyAACMAAD6AHtDAHoXAADyAHqFAACUAHsZAAAwAAEIAAAeAH6HAH3FAHybAAAAAH2DAH1XAACcAACMAADkAH5ZAAAwAABIAIEbAH9ZAAAwAIDXAICFAIBDAACcAAAeAABIAABoAAB4AI5NAIIXAABEAIiHAIRbAIMDAAAIAIOFAAAAAIQZAAAwAABGAIZFAIUDAAAKAIYBAIXVAACeAACYAACiAIbZAAAwAIhBAIgDAIfVAACwAACYAABGAADaAIuDAIlFAAAKAInZAAAwAItbAIsBAIrVAACwAADSAAA0AAAyAI4bAIxZAAAwAI3FAI2BAI1VAACeAAA2AAA0AABGAACCAJhHAJMbAI9FAAAAAI_ZAAAwAJHBAJCVAAB4AJGDAJFXAACCAAAgAABCAJLXAJKDAACCAAAEAABAAJWFAJVVAJQBAACeAJUDAJTXAACcAACMAAAEAACYAJYZAAAwAJgDAJfBAJeVAJdXAAA4AACMAACYAADaAAD6AJ3bAJkZAAAwAJuFAJtBAJoVAACeAJsDAJrXAACcAAAgAAAeAAA0AJ2XAJ1DAJ0BAJzVAAA4AADSAAA0AAAeAAEIAJ_DAJ-XAJ7FAACcAJ9ZAAAwAAAyAACMAAAeAN-bALBPAKIHAKFFAABkAKHZAAAsAAAmALAjAKLZAAAsAK_FAKkVAKPBAADmAKRLAACYAKdDAKUlAAAcAKWNAAAKAKYXAACkAKafAAEgAKchAADAAAEiAKflAAAcAKjNAKiXAACMAADeAAAEAK0XAKnNAACMAKzBAKqlAAAcAKsDAACkAKuLAACUAKwfAAEgAKyhAADAAAEaAAAkAK-BAK3lAAAcAK9DAK6LAACUAK8NAAAKAAAgAADeAAAkAAAmAABKAMnHAL2FALFZAAAyALbBALIVAAB4ALONALLDAAAKALNXAACuAADeALQLAACUALaXALTDAACCALZjALWfAAEcALYhAAEeAAEaAACGAAAgALrDALeNAAAKALqVALhLAACsALpjALkXAACCALmfAAEcALohAAEeAAEiAAByAAAkAL1VALuLAACsAL0jALzNALyXAACuAADeAAAEAAByAAAkAMmZAMNDAL6NAAC2AMCBAL9LAADGAL_VAAB4AMBXAACCAAAgAMMVAMFLAAAiAMLjAMIfAAEWAMKhAAEYAAD2AAByAAAkAMbBAMQLAADGAMaXAMTNAAAoAMZjAMWfAAEWAMYhAAEYAAD2AACGAADeAMlVAMeLAAAiAMkjAMjNAMiXAAAoAADeAAAEAAByAAAkAAAmAN9jANkVAM9ZAMsLAAAiAM8BAMvFAABIAM3DAMyNAAAqAM0fAAEWAM2hAAEYAAD2AM7NAM6XAAAoAADeAAAeAAA0ANjFANSBANLDANCLAACUANENAAAKANGXAAA4ANIfAAESANKhAAEUAAEOANNLAACUANRNANQXAADMAADeAAAeANiLANdDANWNAAAKANYXAACWANafAAEQANchAABgAAEOANhNANgXAAAgAADeAAAeAAA0AAAmAN8LAN7BAN4ZANxDANqFAACUANsXAAB0ANufAAEWANwhAAEYAAD2ANzFAACUAN3NAN2XAAAoAADeAAAeAN6FAACUAAAmAAAkAADiAABKAPqHAOpPAOCFAABkAOoZAOXDAOOBAOHLAAA0AOJNAAAeAOLVAABcAONXAABOAAAgAOQNAAAeAOWVAOTLAAAiAOVXAABOAADWAAAkAOnXAOgVAObBAABcAOdLAAAiAOfNAAAoAAAEAOmBAOjLAAA0AOlNAAAoAAEKAAAkAACSAAAmAPTDAPEBAO1FAOuNAAAKAOwLAACUAO0VAOzXAAA4AACMAACYAPDZAO8LAO5NAAAEAO7XAAB0AACMAPCVAO_NAAAqAPBXAAA4AACMAACYAAAmAPSLAPNFAPINAAAKAPMVAPLXAACWAACMAAAkAPRVAPQZAAAiAAAmAAAkAADcAPpNAPoXAPfLAPYZAAAoAPeFAPbBAACUAPdVAAAgAAAkAAAmAPnBAPkFAPjVAADMAACYAPmZAAAoAAAmAADcAACSAAAQAAACAefJAXQdASZbAQcPAPxHAAACAPzFAACKAQHDAP2NAAAQAP4XAACSAQALAP7BAADcAP9ZAAAsAP_VAACYAABIAQCZAAAsAQGBAQFVAAAkAAAgAABAAQJZAAAsAQTBAQMLAADcAQSXAQPNAACMAQRVAAAkAABCAABGAQbVAQWLAACYAQaNAQZXAACMAABGAAAEAABIAQeHAAACARGFAQzDAQiXAACSAQqLAQlBAACUAQnNAAAKAQpVAAEMAABoAQshAACQAQyBAQvVAAAkAQxNAAAKAAAgAAA0AQ9BAQ2LAACUAQ4VAAAkAQ8NAQ7XAADUAAA2AAAeARFLARAVAAEMARENARDXAADUAAA4AAAeAAA0ARmDARJXAACSARZNARSLARNBAAAEARPZAAECARRVAAEKAABIARUZAAECARYBARXVAAAkAADSAAA0ARlZARgLARdBAAEAARfVAAAiAABoARkBARjVAAAkAAAgAAA0AAEIASABAR3ZARqLAAEAARujARtfAAEWAAEEAR2NAR1fARyVAAAkAR0XAAAoAAA2AAEEAAAeAR_NAR8LAR7XAADWAABGAR-VAAAkAADSAAAeASYLASRZASKjASFVAAAiASJNASIXAAAoAAA4AAAeASQNASNVAAAiASPXAAAoAAA4AAAeASXXASWNASVVAAAgAABIAAAeAABGAAA0ATjFAS0jASdHAABKASfPAACOASlBASiLAACUASkVAAAkAACYASrDASoXAADeASqNAAAKAACMASzLASyVASxNASwXAAAgAACCAAAeAAB4AAA0AS2hAACQATSVAS5ZAAAmATHXAS8BAAAkAS-DAADeATCHATBPAABkAADAATGLATFNAAAgAAB2AAB-ATRNATKBAAAkATMDAAAKATQHATPPAABkAADAAACCAABWATiLATVBAACUATbDATYXAADeATaNAAAKAABWAThNATgHATfPAABkAADAAAB4AABUAABgAVnHAUQPATnjAABKAT9VATqBAAAkATsLAADiAT0DATvXAADeATxNAAAeATzhAABSAABWAT2hAABSAT8ZAT7NAT6XAAAoAABeAAAEAABqAT_hAABSAUFDAUCXAADeAUENAAAeAABWAUJBAUILAAA0AABgAUPZAUONAUNXAAAoAAA4AABUAABIAUSjAABKAVCZAUpVAUeXAUXDAADeAUZLAAAiAUbBAAAkAUdNAAAoAAAEAUoNAUhBAAAkAUjLAAAiAUnDAUmhAACEAADAAACiAACMAU1XAU0hAUtDAAB6AUxBAUwLAABwAACYAUzNAAAoAADkAADAAVBLAVANAU7BAU6hAABwAADAAU_DAU-hAACEAADAAAA4AACMAACYAVUBAVLDAVKhAVHLAABwAVJVAAAkAACYAADAAVTNAVOVAAAkAVSLAVRhAABwAADAAACYAAD6AVeDAVdLAVYXAADeAVcNAVbhAACEAADAAACMAADaAVmLAVlNAVkVAVjXAAAgAABGAABIAAD6AADaAXPZAWeDAVrXAADeAWHBAV4NAVvLAAAEAVxVAAAkAV3PAV0jAACGAV2hAACEAABgAACYAWGPAV_jAV8LAAByAV-VAAAkAAAgAWBVAAAkAWFLAWEhAABwAABWAAAgAACMAWZPAWQjAWLNAACGAWPLAWOVAAAiAAB4AACIAWYVAWTLAAAiAWXNAWWhAACEAAB-AACIAAB4AWdLAWcVAAAiAAB4AAA0AW-BAW1PAWqjAWjLAAByAWlVAAAkAWpNAWoXAAAoAACCAACAAWsVAAAkAWwNAWvXAAAoAACCAW0LAWzhAABwAAB2AACAAW9NAW4VAAAkAW8LAW7XAAAoAACCAACYAAAeAXOVAXBLAAAiAXNPAXIjAXHNAXGXAAAoAACCAAAEAXMNAXLXAAAoAACCAAAEAAA0AAB4AAAyAcMbAZjHAX6FAXVPAABkAXXhAACQAXnVAXaLAACsAXcBAAB4AXiDAXfNAAAKAXhXAACCAAC4AXmNAXlXAACuAADyAAAEAXxXAXqNAACuAXsDAACCAXwBAXvLAACUAADwAACwAX5LAX0BAACUAX4DAX3NAAAKAAC4AAA4AADwAY0ZAX9PAAAsAYXLAYABAADGAYINAYDDAAC2AYFVAAAiAYHXAAAoAAA4AYQjAYLVAAAiAYPDAYOXAACCAAC4AACwAYWXAYTDAACCAYVVAAAiAACwAAC4AYrNAYaDAAC2AYkjAYdlAACqAYjVAYgBAAB4AYiXAAAoAADyAADwAYqVAYnBAAB4AYpXAAAoAADyAADwAYzXAYuDAACCAYyBAYxVAAB4AADwAAAEAAC4AZMDAZBBAY-NAY5PAAAeAY7LAAAEAY9VAAB4AADwAZAXAACCAAC4AZLLAZINAZFPAAAeAZHVAACAAABIAZKXAACCAAC4AAD0AZYBAZVLAZQPAAA0AZUNAZTXAACIAABGAACmAZXVAAB4AADwAZiLAZhVAZgNAZdPAACYAZfXAAAgAABGAACmAABIAAD0Aa3PAaMNAZnZAAAsAZ5FAZqDAAAKAZyVAZtBAADmAZvLAACYAZxXAACMAADyAZ4LAZ1BAACUAZ3XAACMAAA4AADwAaDLAaADAZ9BAAAEAZ_VAACYAABIAaCXAACMAABGAaLBAaIDAaHVAADkAADwAaKXAACMAABGAAD0AaiLAaXFAaQBAACUAaSVAACYAaWDAaVXAACkAAC4AACwAaZZAAAsAahDAacVAACYAagBAafXAACiAAC4AABIAACmAasFAarVAamBAADmAaqDAapXAACkAAC4AAAEAADwAauZAAAsAa2BAa1DAa0XAazVAAA4AADwAAC4AACmAAD0AbjFAbOBAa7hAACQAbFDAa-LAACUAbEVAbBNAAAKAbDXAAA4AAC4AADwAbNNAbMXAbJVAADMAbLLAACUAADwAADuAAAeAbaDAbRhAACQAbZLAbYVAbVNAAAKAbXXAACWAAC4AACyAAA0AbiLAbhVAbgNAbfXAAAgAADuAAAeAACyAAA0AcLZAb6LAbxNAboVAAAiAbwBAbrhAABwAbtDAAAEAbvXAAAoAADuAACyAb5DAb4XAb1BAAB0Ab3VAAAiAACyAAC4AAAeAcKBAcDXAcADAb_VAAA4AADwAcCNAAAoAAAeAcJDAcINAcHVAAAqAADwAAC4AADuAAA0AACoAdgLAdfPAc2HAcRFAABkAcTBAAA0AchNAcWDAAAeAccZAcZVAAAiAcbXAAAoAAA4AcgVAcfXAAAgAABGAABIAcpZAcoXAclDAABOAcnVAAAiAACwAAC4Ac1DAcwjAcvVAcuXAAA2AAC4AABIAc0VAczXAAA2AAC4AABIAACmAdMNAdBFAc6DAAAKAc8BAACUAdAVAc_XAAAgAACCAAB4AdLZAdEXAAAoAdKDAdHBAAAEAdJVAAAiAAB4AACCAAAyAdeDAdVFAdUXAdRBAACUAdTVAACWAAB4AAC4AddZAdcXAdZBAAB0AdbVAAAiAAB4AAC4AAAyAAC0AAASAeeVAd_HAd-PAdlFAABkAdvDAdoNAAAeAduXAdrZAABOAdtBAAA4AAD0AAC4Ad3BAdyZAABcAd2NAd1XAABoAABGAACmAd9XAd8ZAd7NAAAoAAAEAAD0AADsAAASAedBAeMFAeHDAeENAAAKAeGXAAA4AAC4AeLNAeKXAADMAACCAAC0AecPAeVDAeUZAeRNAAAqAeTXAAA4AAC4AAAyAebNAeaZAeZXAAAoAACCAAAyAAC0AAASAADqAADoAi_HAfuFAfHbAekPAABkAe0BAenVAAB4AepLAACUAevDAesNAAAKAeuXAACCAAAgAezXAeyNAACuAABQAABiAe-DAe3NAAAKAe5XAACCAe9VAe8LAACsAABaAABYAfGLAfBVAACsAfFNAfEXAACuAAA4AABQAABaAfJPAABkAfdDAfULAfNNAAAKAfTXAfQBAACUAfSVAACWAADCAACMAfcVAfbBAfYNAAAKAfaXAAA4AACMAABaAACYAftdAfsNAfrXAfmLAfjBAACUAflVAAAgAADCAfqVAfpBAADMAABaAACYAADIAABQAAASAhsZAgZbAfyPAAAsAgGLAf9NAf2BAADGAf4VAAAiAf6DAAC2Af8XAAAoAAA4Af_BAADGAgBVAAAiAgFDAgEXAACCAABYAABQAgQDAgPBAgKNAAC2AgMVAAB4AgOXAACCAAAgAABaAgYBAgXNAgUVAAB4AgWXAAAoAABiAABQAABaAhFPAgwDAgnBAgeVAABcAggLAAA0AgmdAgjNAAAeAglXAABOAAAgAADoAgvLAgqXAABOAgsNAAAeAguVAAAiAABYAABaAg6LAgzVAAAiAg1BAAA0Ag5XAg4NAAAoAABQAAA4Ag-XAg9NAAAoAABQAhEdAhDBAhCVAABcAABiAABaAACSAhrdAhaNAhRLAhKVAAAiAhQBAhNDAAAEAhPXAAAoAADIAADCAhZVAhYBAhVDAAAqAhXXAAAoAADIAABaAACYAhqDAhjVAhiXAhfBAAA4AhhLAAAiAABaAACMAhpBAhoLAhnXAAB0AACMAACYAADCAABQAAASAi-dAiTbAiOLAh1PAhyBAAA0Ah0VAACYAABIAiDDAh8BAh5NAAAEAh7XAACCAABsAiCVAh_NAACAAiBXAACCAABsAABIAiNXAiIBAiHNAACIAABQAiMVAiLNAAAgAABQAABIAABGAiSVAiRBAAB4AABaAABuAi9PAi8fAipLAigNAiZBAAA0AibDAAAeAifVAieXAAAgAABGAABIAioXAinDAikBAAA0AimVAAA2AABIAABQAABsAizNAiyVAixBAiuDAAAeAiwXAABoAABGAABaAABuAi7VAi6BAi5DAi4XAAA4AABsAABQAABaAABuAAAOAADOAAAmAkbbAkaPAjpFAjUBAjFVAADmAjNDAjILAACUAjKNAAAKAjMXAACkAAAgAjPLAACUAjTXAjSNAACMAABQAABiAjeDAjXXAACkAjZNAAAKAjdVAjcLAACYAABaAABYAjoLAjhVAACYAjndAjmNAjlXAACMAAA4AABQAAAkAABaAjrZAAAsAkZdAkYfAkDLAjwjAAEgAj6NAjzVAACYAj5BAj2DAAAEAj4XAACMAABGAABIAkCXAkBDAj-BAACiAkAVAACYAABIAABQAABsAkPNAkGjAAEgAkOBAkNVAkKDAADkAkMXAACMAABGAABuAABaAkXXAkWBAkVDAkUVAAA4AABuAABQAABaAABsAAAOAAAmAADQAl3dAl2PAlFFAkyLAkpNAkiBAACUAkoVAklDAAAKAknXAAAgAACCAAB4AkxXAkwDAktBAACUAkvVAACWAAB4AABQAACgAk8NAk7VAk6BAk3DAAAKAk5XAADMAACCAABaAADYAlEVAlDBAlCDAlBXAAA4AACgAABQAABaAADYAl1ZAlKjAlJfAAEgAAAOAliLAlXNAlWfAlPVAAAiAlVBAlSDAAAEAlUXAAAoAACCAAB4AAAOAlhfAlgXAlfDAlcBAAB0AleVAAAiAAB4AABQAACgAAAOAl0VAltNAlsfAlrBAloDAAAqAlqXAAAoAACCAABaAAAOAlzBAlyDAlxXAAA4AACgAABQAABaAADYAAAyAADQAAACA8GTAtTJAo0HAnZbAl-dAAACAmAPAADQAmyFAmDZAAAyAmvjAmYLAmHVAADYAmPNAmKBAABaAmMDAABQAmOXAACgAAA4AmRfAAAOAmTBAABaAmXDAmWXAACCAAAoAAAqAmkNAmbfAAAOAmdXAACgAmfDAABQAmjBAmiVAAB4AAAiAAB0AmmfAAAOAmuVAmpBAAB4AmtDAmsXAACCAAAoAAAEAAAiAmxfAAAOAAEgAnGLAm9NAm2VAADYAm4BAABaAm6DAABQAm8XAACgAAA4Am_VAADYAnBBAABaAnFDAnEXAACCAADMAAAKAnQNAnJXAACgAnLDAABQAnPBAnOVAAB4AACWAACUAnYBAnTVAAB4AnXDAnWXAACCAAAgAAAKAACUAnbPAADQAoNFAoMZAnfdAAAmAnhfAAAOAn3LAnsNAnlXAABsAnnBAABaAnpDAABQAnrVAABuAAA4An2jAnvBAABaAnxVAABuAn1DAn0XAABGAACMAADkAAEgAoLjAoCNAn7XAABsAn9DAABQAoBBAoAVAABIAACYAACiAoKVAoFBAABIAoJDAoIXAABGAACMAAAEAACYAAEgAAAsAojBAoaDAoRLAABaAoZVAoUdAAAkAoWNAABQAoYXAAA4AACMAACYAoiXAohNAoeVAABYAogLAABaAACYAAAKAACkAozVAosDAorLAooXAABiAoqNAABQAACMAACUAoyLAoxNAowXAAAgAACkAAAKAACUAADmAsGFAqJZAo4dAAAmApkbAo7PAADOAo9fAAAOApRLApINApBVAABuApDBAABaApFDAABQApHXAABsAAA4ApKVAABuApMBAABaApQDApPXAABGAABoAAAeApbNApUXAABsApWDAABQApaBApZVAABIAAA2AAA0ApjBApiDApfVAABIAphXAABGAAAgAAAeAAA0ApqLApnVAABuAppBAABaAAB4AqEPAp3DApuXAABGAp0BApxVAABIApzNAABQAAAgAp2NAABQAACIAp_BAp6VAABIAp-NAp9XAABsAACCAACAAqDNAqCXAABsAACCAAAEAqIBAqHVAABIAACYAAA0ArdbAqyPAqNdAAASAqfNAqQDAABQAqYVAqTBAADCAqVLAACYAqXXAACMAAB0AqaXAACMAqeBAqdLAABaAAAiAAA4AqpLAqiVAACYAqkBAABaAqoDAqnXAADIAAAoAAAqAqxVAqsBAADCAqwDAqvXAADIAAAoAAAEAAAiArIDAq_LAq8XAq3dAACSAq5BAABaAq7VAABiAABcAq-NAABQAAAoArHVArGBArDXAAA4ArFNAABQAAAoAAA0AAAiArSBArLLAABaArRXArQNArPVAABYAAAiAAAeAABOArcVArbLArWdAADoAraNArZXAAAgAABOAAAeAAA0AABcAsFPAryLArpDAriBAABaArkNAABQAroVArnXAABiAAAoAAB4ArrBAABaArxNArwVArvXAAAgAACCAAB4AAC2Ar8NAr7BAr6VAr3DAABQAr5XAABYAACCAAAiAADGAsEBAsDVAsCDAsBXAAA4AAAoAAC2AAAiAADGAAAsAsubAstPAsaDAsLdAAASAsNNAABQAsPXAADIAsVLAsSVAACYAsUBAABaAADMAsZBAsYVAADCAAAgAACUAskLAsdVAACYAsfBAABaAsjNAsiXAACMAAA4AAAKAssNAsnXAACMAsrBAsqVAADCAACWAACUAAAKAABkAtSPAtDBAs6DAszLAABaAs5VAs2NAABQAs4XAAA4AACuAACsAtCNAtBXAs-VAABYAtALAABaAACsAACCAAAKAtRVAtQLAtLDAtIXAABiAtKNAABQAACuAtPNAtOXAAAgAACCAAAKAACUAAB4AABkA0jdAvobAuVLAtYVAADoAt4HAtbBAADqAttFAtePAAASAtmDAthNAAC0AtjZAAAyAtlXAACCAAAoAtoZAAAyAtsNAtrXAAC4AAA4AAAqAtzDAtwNAAC0AtyXAACCAADMAt3NAt2XAAC4AAA4AAAKAt6PAAASAuUFAuLDAuEBAt_XAADsAuBZAAD0AuDNAAAEAAAoAuKZAuHNAACmAuJXAABGAABoAABcAuTNAuOXAAC4AuSZAuRBAAD0AAA4AABOAAAeAABkAuXPAAASAvBHAusNAubDAAC0AulFAueZAAAyAugXAAC4AukBAujVAAB4AAAiAAB0AunXAAC4AurBAuqVAAB4AACWAACUAu4FAuvZAAAyAu3XAuyDAACCAu2BAu1VAAB4AAAiAAAEAAAoAvADAu_BAu8VAAB4Au-XAACCAAAgAACUAAAKAvnFAvmBAvZNAvSZAvHDAACmAvNjAvKVAABIAvMXAAC4AAA2AvPVAABIAvRXAAC4AAA2AvUXAAC4AvYDAvXVAACwAAAiAABOAvlDAvgZAvdVAABIAvfXAABGAAAgAvkVAvjXAAA4AAAoAAAiAAAeAAA0AABkAySHAw_PAwUFAvtZAACoAv_LAvwBAAA0Av4XAvzDAADuAv1NAAC4Av3VAADwAAAqAv8DAv7NAAAeAAAoAv-VAADwAAA4AwJNAwCDAAAeAwEXAAC4AwIBAwHVAACyAAAiAAB0AwTVAwMBAACyAwShAwRDAwQXAADuAAAoAAAEAABwAAAiAwqBAwfDAwYLAAA0AwaVAACyAwcNAAAeAweXAADuAAAgAwphAwiLAAA0AwkVAACyAwoNAwnXAAC4AACWAAAKAACQAw-hAw1DAwuNAAAeAwwXAADuAw0VAwzLAADwAACUAADMAw9LAw4VAADwAw8NAw7XAAC4AAA4AAAKAACUAACQAxrNAxWLAxNFAxMZAxFBAAD0AxHDAACmAxJXAAC4AxLVAADwAAA4AAAsAxPVAADwAxVBAxSDAAAEAxUXAAC4AACkAADmAxiFAxhZAxaDAACmAxgVAxdBAABIAxfXAAC4AACiAACYAAAsAxqBAxpVAxmDAACwAxoXAAC4AACkAACYAACUAyRZAyAFAx3LAxwBAAD0Ax0DAxzXAABGAACMAx2VAADwAADkAx7DAx6XAABGAACMAx_BAx-VAABIAACYAAAEAyQDAyJVAyELAADwAyIBAyHXAAA4AACMAACUAyPBAyOLAyNXAADyAACMAACYAADmAAAKAAAsAz8FAzDZAysDAyhBAyYLAAD0AyaVAABIAycNAACmAygPAyfXAABGAAAgAACYAylLAykVAADwAAB4AyrPAyoNAACmAyqXAABGAACIAAA0Ay4BAyvLAAD0AyzNAyyXAAC4AACCAy3PAy2VAABIAACAAAAeAy8NAy7XAAC4AACCAzCPAzBLAzAVAADwAAB4AAAEAAAeAz7PAziLAzPNAzIXAAC4AzODAzLBAAAEAzNVAADwAAB4AACCAzhDAzYjAzTVAADwAzXBAzWXAADyAAAoAAB4AzglAzbVAADwAzfBAzeXAADyAAAoAAB4AACqAAC2Az6BAzzNAzsjAznXAAC4AzrDAzqVAACwAAAiAACCAzyVAzvDAACwAzxXAAC4AACCAAAiAz5DAz4VAz3XAAA4AAAoAAAiAAC2AADGAAAsA0iPA0hhA0SVA0JXA0CLAADwA0IBA0FDAAA4A0HNAAC4AAAKAACUA0RNA0QDA0NBAACwA0PLAADwAACUAACCAACuA0gLA0fBA0aDA0XNAAAEA0ZXAADyAACuA0eNA0dXAAC4AACCAAAKAAB4AACsAACQAABkA5bbA4SFA2PHA0oZAAAyA1aDA07BA0sVAAB4A06LA0vPAAA0A01jA0yNAAAEA00XAACCAAAoA03NAAAEA05XAACCAAAoAAAiA1FPA0-NAAAeA1EVA1BLAACYA1DXAACCAAAoAAAkA1RjA1QVA1NNA1KLAACAA1MhAAB2AABwA1PXAACCAAAoAAAkA1ZLA1YVA1VNAACAA1XXAACCAAAoAAAkAAByA2OXA1zBA1iPA1fLAAA0A1hVAAB4AAAiA1sjA1lVAAB4A1rLA1oNAACIA1qhAAB-AACEAAAiA1yNA1vLAACIA1xVAAB4AAAiAACGA2DNA12PAACMA1-jA19VA16LAAAgA18hAABWAABwAAAkA2CLA2BVAAAgAAAkAAByA2NLA2MVA2HPAACYA2LjA2KhAABgAACEAACGAAAkAAAEAADeA3nPA3mjA23ZA2mBA2dDA2WLAADaA2YNAAD6A2aVAABIA2cXAABGAAAgA2fLAADaA2lXA2iNAACMA2khAADAAACEAADeA2wDA2pNAAD6A2vVA2sLAACYA2uhAADAAABwAAAkA2yhAADAA22LA21VAACYAAAkAABwA3RVA3GXA27LAACYA29NAACMA3DBA3ADAAA4A3ChAADAAACEA3FhAADAAABwA3IhAADAA3QDA3NBA3MNAADkAAAoA3PLAACYAABwAAB6A3dXA3UNAACMA3cBA3bLA3YDAACiA3ahAADAAACEAAAiAAAkA3lDA3kLA3jBA3iNAAAEAAAoAAAkAAAiAADeAABKA4RjA38VA37hA32DA3zBA3uZAABIA3wNAABUA3yXAAA4AAAoA31LAABgAAA0A36XA35NAABWAAAeAADeAABSA4QBA4PLA4IDA4HhA4CZAABqA4ENAAAEA4GXAABeAAAoAABSA4OXA4NNA4MhAABWAABSAAAeAADeAADiAAAkAABKA5CjA5BhA4mVA4XLAABgA4lBA4gDA4bNAABUA4dHAAB4A4fPAADAAABkA4kXA4jNAABWAAAKAADeAACUA5AZA4zXA4qNAABWA4yBA4xDA4uHAACCA4wPAADAAABkAAAKAAAkA4_BA4-DA47HA44LAAB-A46NAAB2AAAgA49PAADAAABkAADeAAAkAAAmAACQA5aHA5ZPA5UBA5PDA5ILAAA0A5KVAAB4A5MNAAAeA5OXAACCAAAgA5TXA5SNAACMAAAKAADeA5YLA5XVAACYAAAkAACUAACOAABKA7ZPA7YHA6xFA6SDA55BA5iLAAA0A5qZA5lXAABGA5nNAAAeA5pVAABIAAAgA5yjA5tNAAAeA5xVA5wXAAA4AAAoAAAiA54VA51NAAAeA53XAAA4AAAoAAAiA6DZA58NAAAeA6ALA5_VAADSAAAkA6CXAABGAADWA6RLA6OjA6HNAAAeA6JfAAEEA6NVA6MXAAA2AAAoAAAkA6QfAAEEAAEWAAEAA6wXA6hNA6WZAAEIA6cLA6ZBAAA0A6bVAAAgAAAkA6gBA6fVAABoAAAiAAEAA6pLA6oZA6lBAAA0A6nVAADSAAAkAAECA6vBA6uZA6tVAABIAAEKAAECAAAEAACSA7FDA68BA61LAAA0A67VA64NAAAeA66XAAA4AADUAAEMA7ELA7DVA7ANAAAeA7CXAAA2AADUAAAkAACUA7XXA7QLA7PhA7KBAAA0A7OVA7NNAAAgAAAKAAAkAACQA7WBA7VNA7UVAABoAAEMAAAKAACUAACSAAACA8FHA8EFA7xDA7wZA7nBA7gVAABIA7mLA7jNAAAEA7lXAABGAACMAACYA7vLA7qXAABGA7uNA7tVAABCAAAkAACMAADcAAAsA8DNA8CXA77LA76ZA73BAABAA75VAAAgAAAkAAAsA8BBA8AZA7_VAABIAACYAAAsAADcAACSAAAQAACKAAACBGgJBBzdA92bA8LHAAACA9NPA8kDA8PNAAAQA8RXAACSA8bLA8UBAADcA8YFA8XZAAAmAAAoA8aVAACYAADMA8jZA8eFAAAmA8iBA8hVAAAkAAAgAACUAAAoA80BA8nLAADcA8tFA8qVAAAkA8sZAAAmAAAiA8zNA8wVAAAkA8yXAACMAACWAAAKA9EFA83ZAAAmA8_LA86VAACYA8-NA89XAACMAAA4AAAqA9DNA9CXAACMAAB0AAAEA9MNA9LLA9IVAACYA9KXAACMAAA4AACUAAAKA91FA9QZAAAmA9iDA9TXAACSA9bVA9WBAAAkA9aLA9ZNAAEKAAAoAAA0A9hBA9gLA9fNAAAEAAAoAAAiAABcA9sBA9rNA9mVAAAkA9qLA9pXAADWAABOAAAiAAAeA90LA9zNA9yVA9xXAAAgAABOAABcAAAeAAA0AABkBA0PA_PHA96jAABKA-UVA99LAADiA9_BAAAkA-DZA-CFAAAmAACUA-LDA-KFA-HNAAAeA-JXAADeAAAoAACUA-TFA-SXA-RfA-QhAAD2AAEYAAEWAAB0AACUA-8ZA-XFAAAmA-pBA-aLAAA0A-gDA-dNAAAeA-fXAADeAAAgA-oNA-nXA-mfA-lhAAEOAABgAAEQAACWAAAKA-xDA-wLA-tNAAAeA-vXAADeAADMAACUA-7LA-6NA-5XA-4fA-3hAAEOAAEUAAESAAA4AAAKAACUA_OLA-_BAAA0A_NFA_GDA_DNAAAeA_FXAADeAAAoA_MNA_LfA_KhAAD2AAEYAAEWAAAqAABIAAAiBABFA_SZAAAmA_sDA_fBA_WVAAAkA_eLA_ZjAAByA_bNAAAEA_dXAADeAAAoAAAiA_rLA_iXAADeA_qNA_ljAACGA_pfA_ohAAD2AAEYAAEWAAAoAADGBAANA_5BA_wVAAAkA_4LA_zjAAByA_3fA_2hAAD2AAEYAAEWAAAiA__LA_-VA_9XAAAgAACCAAB4AADGAAC2BAzZBAeBBAPDBAGVAAAkBAOLBAJjAAByBALNAAAEBANXAADeAACuAACsBAdNBASVAAAkBAcLBAVjAAByBAbXBAafBAZhAAEiAAEeAAEcAACCAACsAAAKBAyVBAtNBAsLBAjXAAAgBArDBAmjAACGBAqfBAphAAEaAAEeAAEcAACCAACUBAxDBAwXAADeAACuAAAKAAB4AAAyBBuHBA3jAABKBBtZBA6FAAAmBBWVBBHXBA-BAAAkBBGlBBBDAADeBBFLBBENAAAgAAAKAACUAAAcBBVNBBKBAAAkBBUlBBTDBBSLBBRfBBQhAAEaAADAAAEgAACUAACkAAAcAACMBBsBBBrLBBgDBBflBBcNAAAEBBeXAADeAACMAAAcBBqlBBpNBBoXBBnfBBmhAAEiAADAAAEgAACkAAAKAAAcAACYAADmAAAsBByFBBxZAAAmAAAsAABkBFDPBDwLBC9NBCWHBCBbBB6DAAAeBB8XAACMBCAFBB_ZAAAyAAAwAACcBCVZBCMFBCFXAAEIBCHDAAAeBCJBAAA0BCLVAADSAAA4BCOBAAA0BCUVBCRDAAAeBCTXAAAgAACcAACeAAAwBCsbBCjFBCiZBCbDAAD6BCdBAADaBCfVAACYBChXAACMAAA4AAAwBClVAACYBCrBBCoDAAAEBCqXAACMAACcAACeBC8FBC7ZBC0BBCxXAABABCzDAAAEAACCBC6VBC3DAABCBC5XAAAgAACCAAB4AAAwAAAABDvXBDWHBDLDBDCbAACCBDKZBDFFAABGBDHBAAA0BDJVAAA2AACeAAAwBDVFBDUZBDPbAAAyBDRBAAA0BDTVAADSAACwAAAwAAAKBDobBDhFBDgZBDbBAADaBDdDAABGBDfVAACYAACwAAAwBDnDBDkBAACiBDmVAACYAACeAAAKBDuDBDtFBDsZAABGAAAwAAAAAAAIAABEBFCVBEfNBEKBBD_HBD2bAAB4BD-ZBD5XAABoBD7FAABIBD9DAAAeAACcAAAwBEDFBECZAABIAAAwBEJbBEGDAADkBEIXAACMAACcAAAABEUHBENDAAAeBETXBESFBERZAAEIAAAwAACUAADyBEebBEdFBEcZBEZDAAD6BEbXAACMAADyAAAwAACUAADqBFBXBEwHBErFBEqZBElbAAAyBEnBAABIBEpDAABGAAAEAAAwBEvBBEuDAAA4AAAKAACUBE4DBEzBAAA4BE3FBE2ZAABGAAAwAACUBFAbBE_FBE-BBE9ZAABIAAAwAAAEAAAKAAAIAABEAAA6BGfbBFwHBFvjBFuZBFJFAAAyBFdVBFUXBFNBAAB4BFPDAACCBFTLBFSNAAAgAAAKAACUBFcNBFbDBFYLAACABFaBAAB4AACUAACcAABEBFtLBFmXBFlBBFiNAACIBFkDAACCAAAKAACeBFsNBFrBBFqDAAAEAACcAACeAABEAAA6AAAwAAAuBGeFBGLVBGKjBF_XBF-ZBF3BAABIBF5DAABGBF9LBF8NAAAgAAAeAAA0AAAwBGJDBGINBGHZBGEBAABIBGGLAABCAAA0AAAwAABEAAA8AAAuBGdBBGcLBGbjBGWXBGVZBGSNAABABGUDAABGAAAeAAAwBGaDBGZNAAAEAABEAAA8AAAuAAA6AAA-AABkAAAMBKsdBKrFBJAHBIBDBHWZBGnbAAAyBG7PBGyLBGrNAAAeBGtVAADSBGvXAABGBGxBAAA0AABYBG6BBG1XAABGBG3VAABIBG5NAAAeAAAgAABaBHNBBG-VAABIBHGjBHFLBHCNAAAEBHEXAABGAACMAACYBHMLBHJNAAAEBHLXAABGAACMAACYBHVLBHQXAABGBHUNBHTVAABCAADCAACMAABaBHsPBHjBBHaLAAA0BHiVBHdbAAB4BHfNAAAeBHhXAAA4AAAoAAAiBHrLBHqVBHnNAAAeBHpXAAA2AAAoAADgAABaBIAbBH3BBHwVAAB4BH2LBHzNAAAEBH1XAACCAAAoAAAiBH_LBH-VBH7NAACABH9XAACCAAAoAADgAABaAAAsBI_NBIkZBITPBIMLBIHBAAA0BIJVAADSBILXAAEIAAA4BISBBIPVAABIBIRXAAEIAABiAABaBIVbAAAyBIdBBIYVAABIBIcLBIbXAABAAADIAACYBIjLBIiVBIhXAAAgAADIAADCAABaBI-XBIxPBIsLBIpBAAA0BIrVAAAgAADgBIwBBIvVAABoAAAiAABaBI9bBI4BBI1VAAB4BI3LAACIAAAiBI8LBI7VAAAgAADgAABaAAAsAAD-AAAGBKqPBKDbBJoNBJXLBJOZBJHBAADaBJJDAAD6BJLVAACYBJNXAACMAAA4BJQXAACMBJWDBJTBAAAEBJVVAACYAADgAAD-BJnBBJgZBJbDAAD6BJdVAABIBJfXAACMAABiBJmVBJjDAADkBJlXAACMAAD-AAAiAABaBKCDBJ5BBJyZBJtVAABIBJvLAADaBJxXAABGAAAgBJ4XBJ1VAAA4BJ3LAACiAAAiAAAoBKBLBJ8VAACYBKAZBJ_XAABGAABYAADgAABaAAAGBKpZBKYDBKPBBKIVAABIBKOLBKLNAAAEBKNXAABGAACgAADYBKXLBKSXAABGBKWNBKVVAABCAAB4AACgAABaBKoNBKhVBKcBAABIBKgLBKfXAAAgAACCAABaBKnLBKmBBKlXAABAAACCAAB4AADYAAAGAAC6AAC-AAAYBLkPBLjFBLQNBLBLBK4HBK3ZBK0XAAEIBK2DAAAeAADeAAAwBLAbBK_ZBK8BAADaBK-VAACYAAAkAAAwAAACBLPVBLOBBLJHBLGXAABoBLIDAAAeAADeBLNbBLMZAABIAAAwAAACAABaAAA6BLiDBLhXBLcLBLXHBLWZAABGAAAwBLbbBLaZAABGAAAwAAACBLgVBLfBAAA4AABaAAA6AABEAAAGAAAYBLubBLtHBLsFBLrjBLqZAAAyAAAwAAAuAAAYAAC-AAAM"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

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

#print axioms checked_018

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04867
