module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[195, 390, 780, 650, 585, 1560, 1105, 49344, 1170, 50321, 98688, 1300, 82240, 83028, 52322, 3624, 85092, 525864, 607332, 2226, 148032, 82508, 279616, 393240, 393874, 196620, 86100, 264273, 346196, 794705, 876628, 656896, 81925, 327700, 394752, 325, 4372, 264468, 794900, 278868, 197376, 197254, 8468, 2356, 147788, 394378, 148568, 328082, 328960, 197002, 4632, 264728, 795160, 279128, 328838, 99082, 294930, 99602, 296458, 163850, 50258, 397352, 8338, 82118, 57426, 296064, 51314, 98310, 4242, 278738, 49478, 164480, 295576, 165016, 165394, 3234, 147658, 328472, 197912, 268840, 49738, 164236, 394508, 329228, 98956, 198164, 99476, 295316, 394004, 296198, 164614, 147465, 98501, 49155, 197189, 328773, 278545, 148229, 279813, 49541, 98627, 82307, 296003, 279683, 295121, 328017, 394313, 3169, 164041, 83217, 148099, 149009, 164419, 393809, 4648, 280073, 49801, 4177, 8273, 2161, 4258, 196937, 82697]


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 22) fixedMasks 262224 0 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 10 (.leaf 6) (.pivot 9 (.pivot 3 (.leaf 4) (.pivot 2 (.pivot 8 (.leaf 35) (.pivot 1 (.pivot 7 (.leaf 0) (.pivot 16 (.leaf 33) (.pivot 15 (.leaf 56) (.leaf 10)))) (.pivot 16 (.leaf 33) (.pivot 17 (.leaf 113) (.pivot 7 (.pivot 15 (.leaf 104) (.leaf 59)) (.leaf 49)))))) (.pivot 1 (.pivot 7 (.leaf 0) (.pivot 15 (.leaf 56) (.pivot 17 (.leaf 113) (.pivot 8 (.pivot 16 (.leaf 105) (.leaf 25)) (.leaf 81))))) (.pivot 17 (.leaf 113) (.pivot 15 (.pivot 7 (.leaf 104) (.pivot 8 (.pivot 16 (.leaf 105) (.leaf 25)) (.leaf 1))) (.leaf 59)))))) (.pivot 8 (.pivot 2 (.leaf 35) (.pivot 1 (.pivot 7 (.leaf 0) (.pivot 15 (.leaf 56) (.pivot 17 (.pivot 3 (.leaf 23) (.pivot 16 (.leaf 105) (.leaf 84))) (.leaf 71)))) (.pivot 3 (.pivot 17 (.leaf 23) (.pivot 16 (.leaf 105) (.pivot 7 (.pivot 15 (.leaf 104) (.leaf 67)) (.leaf 41)))) (.pivot 7 (.pivot 15 (.leaf 104) (.pivot 16 (.leaf 105) (.leaf 67))) (.leaf 3))))) (.pivot 7 (.pivot 1 (.leaf 0) (.pivot 3 (.pivot 17 (.leaf 23) (.pivot 16 (.pivot 2 (.leaf 33) (.pivot 15 (.leaf 104) (.leaf 90))) (.leaf 40))) (.pivot 15 (.leaf 104) (.pivot 2 (.pivot 16 (.leaf 33) (.leaf 55)) (.leaf 2))))) (.pivot 3 (.pivot 17 (.leaf 23) (.pivot 16 (.pivot 2 (.leaf 33) (.pivot 1 (.pivot 15 (.leaf 56) (.leaf 71)) (.leaf 1))) (.leaf 40))) (.pivot 1 (.pivot 15 (.leaf 56) (.pivot 2 (.pivot 16 (.leaf 33) (.leaf 10)) (.leaf 2))) (.leaf 3))))))) (.pivot 14 (.pivot 2 (.pivot 8 (.leaf 39) (.pivot 16 (.leaf 33) (.pivot 9 (.pivot 3 (.leaf 53) (.pivot 1 (.pivot 7 (.leaf 69) (.pivot 15 (.leaf 56) (.leaf 10))) (.pivot 17 (.leaf 20) (.pivot 7 (.pivot 15 (.leaf 7) (.leaf 59)) (.leaf 49))))) (.pivot 1 (.pivot 7 (.leaf 69) (.pivot 15 (.leaf 56) (.leaf 10))) (.pivot 3 (.pivot 17 (.leaf 23) (.leaf 40)) (.pivot 7 (.pivot 15 (.leaf 7) (.leaf 55)) (.leaf 3))))))) (.pivot 1 (.pivot 7 (.leaf 69) (.pivot 3 (.pivot 9 (.leaf 53) (.pivot 15 (.leaf 56) (.pivot 17 (.leaf 23) (.leaf 71)))) (.pivot 15 (.leaf 56) (.pivot 9 (.pivot 17 (.leaf 20) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 25)) (.leaf 81))) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 84)) (.leaf 2)))))) (.pivot 3 (.pivot 9 (.leaf 53) (.pivot 17 (.leaf 23) (.pivot 7 (.pivot 15 (.leaf 7) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 67)) (.leaf 90))) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 41)) (.leaf 1))))) (.pivot 9 (.pivot 17 (.leaf 20) (.pivot 15 (.pivot 7 (.leaf 7) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 25)) (.leaf 1))) (.leaf 59))) (.pivot 7 (.pivot 15 (.leaf 7) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 67)) (.leaf 2))) (.leaf 3)))))) (.pivot 3 (.pivot 9 (.pivot 10 (.leaf 5) (.pivot 2 (.pivot 8 (.leaf 2) (.pivot 1 (.pivot 7 (.leaf 3) (.pivot 15 (.leaf 56) (.pivot 16 (.leaf 33) (.leaf 10)))) (.pivot 16 (.leaf 33) (.pivot 7 (.pivot 15 (.leaf 72) (.leaf 93)) (.leaf 101))))) (.pivot 1 (.pivot 7 (.leaf 3) (.pivot 15 (.leaf 56) (.pivot 8 (.pivot 16 (.leaf 77) (.leaf 32)) (.leaf 99)))) (.pivot 15 (.pivot 7 (.leaf 72) (.pivot 12 (.leaf 50) (.pivot 8 (.pivot 16 (.leaf 77) (.leaf 32)) (.leaf 1)))) (.leaf 93))))) (.pivot 2 (.pivot 8 (.pivot 1 (.pivot 7 (.leaf 1) (.pivot 17 (.leaf 23) (.pivot 15 (.leaf 56) (.leaf 71)))) (.pivot 17 (.leaf 23) (.pivot 7 (.pivot 15 (.leaf 87) (.leaf 93)) (.leaf 110)))) (.pivot 17 (.leaf 23) (.pivot 1 (.pivot 7 (.pivot 16 (.leaf 33) (.leaf 40)) (.pivot 15 (.leaf 56) (.leaf 71))) (.pivot 7 (.pivot 16 (.leaf 33) (.leaf 40)) (.leaf 110))))) (.pivot 1 (.pivot 7 (.pivot 17 (.leaf 23) (.pivot 8 (.pivot 16 (.leaf 47) (.leaf 32)) (.leaf 97))) (.pivot 17 (.leaf 23) (.pivot 15 (.leaf 56) (.leaf 71)))) (.pivot 17 (.leaf 23) (.pivot 7 (.pivot 15 (.pivot 8 (.pivot 16 (.leaf 10) (.leaf 32)) (.leaf 97)) (.leaf 93)) (.leaf 110)))))) (.pivot 2 (.pivot 8 (.pivot 1 (.pivot 7 (.leaf 1) (.pivot 15 (.leaf 56) (.pivot 9 (.pivot 17 (.leaf 88) (.leaf 91)) (.leaf 116)))) (.pivot 17 (.pivot 9 (.leaf 88) (.pivot 7 (.pivot 15 (.leaf 87) (.leaf 93)) (.leaf 3))) (.leaf 91))) (.pivot 1 (.pivot 7 (.pivot 10 (.leaf 8) (.pivot 9 (.pivot 17 (.leaf 24) (.leaf 91)) (.pivot 16 (.leaf 33) (.leaf 122)))) (.pivot 15 (.leaf 56) (.pivot 9 (.pivot 16 (.leaf 33) (.leaf 10)) (.leaf 116)))) (.pivot 16 (.leaf 33) (.pivot 9 (.pivot 17 (.pivot 7 (.pivot 15 (.leaf 71) (.leaf 93)) (.leaf 101)) (.leaf 91)) (.leaf 122))))) (.pivot 1 (.pivot 7 (.pivot 17 (.pivot 9 (.leaf 24) (.pivot 8 (.pivot 16 (.leaf 47) (.leaf 32)) (.leaf 2))) (.leaf 91)) (.pivot 15 (.leaf 56) (.pivot 9 (.pivot 17 (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 32)) (.leaf 99)) (.leaf 91)) (.leaf 116)))) (.pivot 9 (.pivot 17 (.pivot 15 (.pivot 7 (.leaf 71) (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 32)) (.leaf 1))) (.leaf 93)) (.leaf 91)) (.pivot 7 (.pivot 16 (.pivot 8 (.pivot 15 (.leaf 10) (.leaf 93)) (.leaf 2)) (.leaf 32)) (.leaf 3)))))))) 262224 0 (by decide +kernel)
theorem forces_000420 : MaskForcesClause (m := 22) fixedMasks 262160 64 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 8 (.pivot 9 (.pivot 3 (.leaf 2) (.pivot 7 (.pivot 1 (.leaf 1) (.pivot 17 (.leaf 88) (.pivot 15 (.leaf 87) (.leaf 59)))) (.pivot 17 (.leaf 88) (.pivot 1 (.pivot 15 (.leaf 56) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 7)) (.leaf 108))) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 76)) (.leaf 0)))))) (.pivot 7 (.pivot 1 (.leaf 1) (.pivot 15 (.leaf 87) (.pivot 3 (.pivot 17 (.leaf 23) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 20)) (.leaf 112))) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 80)) (.leaf 4))))) (.pivot 3 (.pivot 17 (.leaf 23) (.pivot 10 (.leaf 11) (.pivot 14 (.pivot 0 (.leaf 96) (.pivot 1 (.pivot 15 (.leaf 56) (.leaf 71)) (.leaf 0))) (.leaf 20)))) (.pivot 1 (.pivot 15 (.leaf 56) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 7)) (.leaf 4))) (.leaf 3))))) (.pivot 16 (.leaf 33) (.pivot 9 (.pivot 3 (.pivot 7 (.pivot 1 (.leaf 3) (.pivot 10 (.leaf 5) (.pivot 15 (.leaf 72) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 12)) (.leaf 100))))) (.pivot 10 (.leaf 5) (.pivot 14 (.pivot 0 (.leaf 96) (.pivot 1 (.pivot 15 (.leaf 56) (.leaf 10)) (.leaf 0))) (.leaf 12)))) (.pivot 7 (.pivot 1 (.pivot 17 (.leaf 24) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 12)) (.leaf 121))) (.pivot 17 (.pivot 10 (.leaf 34) (.pivot 14 (.pivot 0 (.leaf 96) (.pivot 15 (.leaf 71) (.leaf 100))) (.leaf 12))) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 12)) (.leaf 121)))) (.pivot 1 (.pivot 15 (.leaf 56) (.leaf 10)) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 12)) (.leaf 0))))) (.pivot 17 (.pivot 3 (.leaf 23) (.pivot 1 (.pivot 7 (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 12)) (.leaf 4)) (.pivot 14 (.pivot 0 (.leaf 96) (.leaf 4)) (.leaf 12))) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 12)) (.leaf 4)))) (.leaf 40))))) (.pivot 3 (.pivot 9 (.pivot 1 (.pivot 7 (.leaf 3) (.pivot 10 (.leaf 5) (.pivot 15 (.leaf 56) (.pivot 14 (.pivot 0 (.leaf 96) (.pivot 8 (.pivot 16 (.leaf 77) (.leaf 92)) (.leaf 35))) (.leaf 7))))) (.pivot 10 (.leaf 5) (.pivot 7 (.pivot 15 (.leaf 72) (.pivot 14 (.pivot 0 (.leaf 96) (.pivot 8 (.pivot 16 (.leaf 77) (.leaf 67)) (.leaf 35))) (.pivot 16 (.pivot 8 (.leaf 77) (.leaf 70)) (.leaf 67)))) (.pivot 0 (.pivot 14 (.leaf 96) (.pivot 16 (.pivot 8 (.leaf 77) (.leaf 1)) (.leaf 63))) (.leaf 0))))) (.pivot 17 (.leaf 23) (.pivot 1 (.pivot 7 (.pivot 10 (.leaf 8) (.pivot 14 (.pivot 0 (.leaf 96) (.pivot 8 (.pivot 16 (.leaf 47) (.leaf 94)) (.leaf 35))) (.leaf 20))) (.pivot 15 (.leaf 56) (.leaf 71))) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 20)) (.pivot 7 (.pivot 15 (.pivot 16 (.pivot 8 (.leaf 10) (.leaf 35)) (.leaf 94)) (.leaf 112)) (.leaf 0)))))) (.pivot 1 (.pivot 7 (.pivot 9 (.pivot 17 (.leaf 24) (.pivot 16 (.pivot 8 (.leaf 47) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 44)) (.leaf 35))) (.leaf 25))) (.pivot 0 (.pivot 14 (.leaf 96) (.pivot 16 (.pivot 8 (.leaf 47) (.leaf 2)) (.leaf 21))) (.leaf 4))) (.pivot 15 (.leaf 56) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 7)) (.pivot 9 (.pivot 17 (.pivot 16 (.pivot 8 (.leaf 40) (.leaf 35)) (.leaf 92)) (.leaf 108)) (.leaf 4))))) (.pivot 9 (.pivot 17 (.pivot 7 (.pivot 15 (.leaf 71) (.pivot 16 (.pivot 8 (.leaf 40) (.pivot 0 (.pivot 14 (.leaf 96) (.leaf 70)) (.leaf 35))) (.leaf 67))) (.pivot 0 (.pivot 14 (.leaf 96) (.pivot 16 (.pivot 8 (.leaf 40) (.leaf 1)) (.leaf 63))) (.leaf 0))) (.pivot 14 (.pivot 0 (.leaf 96) (.pivot 7 (.pivot 16 (.pivot 8 (.pivot 15 (.leaf 10) (.leaf 59)) (.leaf 35)) (.leaf 25)) (.leaf 0))) (.pivot 7 (.pivot 16 (.pivot 15 (.pivot 8 (.leaf 10) (.leaf 44)) (.leaf 59)) (.leaf 25)) (.leaf 76)))) (.pivot 7 (.pivot 14 (.pivot 0 (.leaf 96) (.leaf 4)) (.pivot 8 (.pivot 16 (.pivot 15 (.leaf 10) (.leaf 80)) (.leaf 21)) (.leaf 2))) (.leaf 3)))))) 262160 64 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 22) fixedMasks 262160 0 := by
  exact mask_tree_join 6 forces_000003 forces_000420
theorem forces_000742 : MaskForcesClause (m := 22) fixedMasks 1040 262144 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 7 (.leaf 8) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 14 (.pivot 15 (.leaf 60) (.pivot 9 (.pivot 3 (.leaf 5) (.pivot 2 (.pivot 16 (.leaf 13) (.pivot 8 (.leaf 11) (.leaf 10))) (.pivot 17 (.leaf 20) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 25)) (.leaf 81))))) (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 16 (.leaf 13) (.leaf 10))) (.pivot 3 (.pivot 17 (.leaf 46) (.leaf 71)) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 84)) (.leaf 2)))))) (.pivot 3 (.pivot 9 (.leaf 5) (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 15 (.pivot 16 (.leaf 67) (.pivot 17 (.leaf 59) (.leaf 40))) (.pivot 16 (.pivot 17 (.leaf 25) (.leaf 71)) (.leaf 10)))) (.pivot 8 (.pivot 16 (.pivot 15 (.leaf 57) (.pivot 17 (.leaf 78) (.leaf 71))) (.leaf 32)) (.pivot 15 (.pivot 17 (.leaf 59) (.leaf 97)) (.leaf 99))))) (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 9 (.pivot 17 (.pivot 15 (.leaf 74) (.pivot 16 (.leaf 85) (.leaf 10))) (.leaf 91)) (.pivot 15 (.pivot 16 (.leaf 67) (.leaf 122)) (.leaf 116)))) (.pivot 17 (.pivot 9 (.pivot 15 (.leaf 74) (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 32)) (.leaf 99))) (.pivot 8 (.pivot 15 (.pivot 16 (.leaf 57) (.leaf 32)) (.leaf 116)) (.leaf 2))) (.leaf 91)))))) (.pivot 9 (.pivot 3 (.leaf 5) (.pivot 17 (.pivot 8 (.pivot 2 (.leaf 11) (.pivot 15 (.leaf 74) (.pivot 14 (.pivot 0 (.leaf 111) (.pivot 16 (.leaf 40) (.leaf 92))) (.leaf 7)))) (.pivot 15 (.leaf 74) (.pivot 14 (.pivot 0 (.leaf 111) (.pivot 2 (.pivot 16 (.leaf 85) (.leaf 10)) (.leaf 35))) (.leaf 7)))) (.pivot 8 (.pivot 2 (.leaf 11) (.pivot 16 (.pivot 15 (.leaf 57) (.pivot 0 (.pivot 14 (.leaf 109) (.leaf 7)) (.leaf 108))) (.leaf 25))) (.pivot 15 (.pivot 0 (.pivot 14 (.leaf 93) (.pivot 2 (.pivot 16 (.leaf 67) (.leaf 12)) (.leaf 44))) (.pivot 2 (.pivot 16 (.leaf 67) (.leaf 121)) (.leaf 35))) (.pivot 0 (.pivot 2 (.pivot 14 (.pivot 16 (.leaf 32) (.leaf 10)) (.leaf 7)) (.leaf 81)) (.leaf 108)))))) (.pivot 8 (.pivot 2 (.leaf 11) (.pivot 15 (.pivot 16 (.leaf 57) (.pivot 3 (.pivot 17 (.leaf 59) (.pivot 0 (.pivot 14 (.leaf 93) (.leaf 20)) (.leaf 94))) (.pivot 0 (.pivot 14 (.leaf 93) (.leaf 21)) (.leaf 4)))) (.pivot 3 (.pivot 17 (.pivot 14 (.pivot 0 (.leaf 91) (.pivot 16 (.leaf 78) (.leaf 92))) (.leaf 7)) (.leaf 71)) (.pivot 0 (.pivot 14 (.pivot 16 (.leaf 109) (.leaf 84)) (.leaf 7)) (.leaf 4))))) (.pivot 3 (.pivot 15 (.pivot 17 (.leaf 59) (.pivot 14 (.pivot 0 (.leaf 93) (.pivot 2 (.pivot 16 (.leaf 67) (.leaf 40)) (.leaf 35))) (.leaf 20))) (.pivot 14 (.pivot 16 (.pivot 17 (.pivot 0 (.leaf 91) (.pivot 2 (.leaf 25) (.leaf 35))) (.leaf 71)) (.leaf 10)) (.leaf 7))) (.pivot 0 (.pivot 2 (.pivot 14 (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 32) (.leaf 10))) (.pivot 15 (.pivot 16 (.leaf 67) (.leaf 12)) (.leaf 7))) (.leaf 2)) (.leaf 4))))))) (.pivot 3 (.pivot 9 (.leaf 5) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 14 (.pivot 16 (.leaf 13) (.pivot 17 (.leaf 46) (.leaf 40))) (.pivot 7 (.pivot 15 (.pivot 16 (.leaf 86) (.pivot 17 (.leaf 73) (.leaf 40))) (.leaf 93)) (.pivot 16 (.pivot 17 (.leaf 25) (.leaf 110)) (.leaf 101))))) (.pivot 14 (.pivot 17 (.leaf 46) (.pivot 7 (.pivot 15 (.leaf 7) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 67)) (.leaf 90))) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 41)) (.leaf 1)))) (.pivot 7 (.pivot 15 (.pivot 16 (.pivot 8 (.leaf 10) (.pivot 17 (.leaf 73) (.leaf 97))) (.leaf 32)) (.leaf 93)) (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 78) (.leaf 110)) (.leaf 32)) (.leaf 1)))))) (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 16 (.pivot 17 (.leaf 25) (.pivot 7 (.pivot 14 (.pivot 0 (.leaf 32) (.pivot 15 (.leaf 86) (.leaf 112))) (.leaf 20)) (.pivot 0 (.pivot 14 (.leaf 32) (.leaf 20)) (.leaf 0)))) (.pivot 14 (.pivot 17 (.pivot 0 (.leaf 91) (.pivot 7 (.pivot 15 (.leaf 73) (.leaf 100)) (.leaf 0))) (.leaf 40)) (.leaf 12)))) (.pivot 0 (.pivot 14 (.pivot 17 (.leaf 91) (.pivot 7 (.pivot 15 (.leaf 9) (.pivot 8 (.pivot 16 (.leaf 109) (.leaf 67)) (.leaf 90))) (.pivot 8 (.pivot 16 (.leaf 109) (.leaf 41)) (.leaf 1)))) (.pivot 7 (.pivot 17 (.pivot 15 (.leaf 73) (.pivot 8 (.pivot 16 (.leaf 78) (.leaf 67)) (.leaf 70))) (.leaf 20)) (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 78) (.leaf 20)) (.leaf 1)) (.leaf 63)))) (.pivot 7 (.pivot 8 (.pivot 15 (.pivot 16 (.leaf 10) (.pivot 17 (.leaf 73) (.leaf 94))) (.pivot 16 (.pivot 17 (.leaf 78) (.leaf 112)) (.leaf 67))) (.leaf 35)) (.leaf 0)))))) (.pivot 0 (.pivot 6 (.leaf 6) (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 9 (.pivot 17 (.pivot 14 (.leaf 111) (.pivot 16 (.leaf 85) (.leaf 12))) (.pivot 7 (.pivot 15 (.pivot 14 (.leaf 9) (.pivot 16 (.leaf 86) (.leaf 12))) (.leaf 59)) (.pivot 14 (.pivot 16 (.leaf 32) (.leaf 49)) (.leaf 76)))) (.pivot 7 (.pivot 14 (.pivot 15 (.leaf 9) (.pivot 16 (.leaf 32) (.leaf 55))) (.pivot 15 (.pivot 16 (.leaf 86) (.leaf 12)) (.leaf 80))) (.leaf 3)))) (.pivot 9 (.pivot 17 (.pivot 14 (.leaf 111) (.pivot 7 (.pivot 15 (.leaf 71) (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 67)) (.leaf 70))) (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 63)) (.leaf 1)))) (.pivot 7 (.pivot 15 (.pivot 14 (.leaf 9) (.pivot 8 (.pivot 16 (.leaf 10) (.leaf 25)) (.leaf 44))) (.leaf 59)) (.pivot 8 (.pivot 14 (.pivot 16 (.leaf 109) (.leaf 25)) (.leaf 76)) (.leaf 1)))) (.pivot 7 (.pivot 8 (.pivot 14 (.pivot 15 (.leaf 9) (.pivot 16 (.leaf 109) (.leaf 67))) (.pivot 15 (.pivot 16 (.leaf 10) (.leaf 21)) (.leaf 80))) (.leaf 2)) (.leaf 3))))) (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 9 (.pivot 17 (.pivot 16 (.leaf 85) (.pivot 7 (.pivot 15 (.leaf 71) (.pivot 6 (.pivot 14 (.leaf 20) (.leaf 93)) (.leaf 100))) (.pivot 6 (.pivot 14 (.leaf 20) (.leaf 101)) (.leaf 0)))) (.pivot 14 (.pivot 6 (.pivot 16 (.leaf 13) (.pivot 7 (.pivot 15 (.leaf 7) (.leaf 59)) (.leaf 49))) (.pivot 7 (.pivot 15 (.pivot 16 (.leaf 86) (.leaf 121)) (.leaf 59)) (.leaf 0))) (.leaf 91))) (.pivot 6 (.pivot 14 (.pivot 16 (.leaf 13) (.pivot 7 (.pivot 15 (.leaf 7) (.leaf 55)) (.leaf 3))) (.pivot 7 (.pivot 15 (.pivot 16 (.leaf 86) (.leaf 122)) (.leaf 93)) (.leaf 3))) (.leaf 4)))) (.pivot 9 (.pivot 17 (.pivot 7 (.pivot 15 (.leaf 71) (.pivot 14 (.pivot 6 (.leaf 20) (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 67)) (.leaf 35))) (.leaf 93))) (.pivot 6 (.pivot 14 (.leaf 20) (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 32)) (.leaf 1))) (.leaf 0))) (.pivot 14 (.pivot 15 (.pivot 7 (.pivot 6 (.leaf 7) (.pivot 8 (.pivot 16 (.leaf 10) (.leaf 25)) (.leaf 35))) (.pivot 8 (.pivot 6 (.pivot 16 (.leaf 12) (.leaf 25)) (.leaf 0)) (.leaf 1))) (.leaf 59)) (.leaf 91))) (.pivot 7 (.pivot 6 (.pivot 8 (.pivot 14 (.pivot 15 (.leaf 7) (.pivot 16 (.leaf 12) (.leaf 67))) (.pivot 15 (.pivot 16 (.leaf 10) (.leaf 32)) (.leaf 93))) (.leaf 2)) (.leaf 4)) (.leaf 3))))))) 1040 262144 (by decide +kernel)
theorem forces_001324 : MaskForcesClause (m := 22) fixedMasks 80 263168 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 9 (.pivot 3 (.leaf 4) (.pivot 1 (.pivot 7 (.leaf 0) (.pivot 15 (.pivot 8 (.pivot 2 (.leaf 35) (.pivot 14 (.leaf 93) (.pivot 17 (.leaf 112) (.pivot 16 (.leaf 100) (.leaf 25))))) (.pivot 17 (.leaf 112) (.pivot 2 (.pivot 16 (.leaf 67) (.leaf 48)) (.leaf 82)))) (.leaf 65))) (.pivot 2 (.pivot 8 (.leaf 35) (.pivot 16 (.pivot 17 (.leaf 94) (.pivot 7 (.pivot 15 (.leaf 92) (.leaf 59)) (.leaf 45))) (.leaf 48))) (.pivot 17 (.pivot 7 (.pivot 15 (.leaf 71) (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 67)) (.leaf 89))) (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 54)) (.leaf 1))) (.pivot 7 (.pivot 15 (.pivot 8 (.pivot 16 (.leaf 10) (.leaf 25)) (.leaf 82)) (.leaf 59)) (.leaf 45)))))) (.pivot 7 (.pivot 1 (.leaf 0) (.pivot 8 (.pivot 2 (.leaf 35) (.pivot 3 (.pivot 17 (.pivot 15 (.leaf 108) (.pivot 16 (.leaf 121) (.leaf 67))) (.leaf 34)) (.pivot 15 (.pivot 16 (.leaf 10) (.leaf 83)) (.leaf 58)))) (.pivot 3 (.pivot 17 (.pivot 15 (.leaf 108) (.pivot 2 (.pivot 16 (.leaf 25) (.leaf 48)) (.leaf 89))) (.leaf 34)) (.pivot 2 (.pivot 16 (.pivot 15 (.leaf 92) (.leaf 58)) (.leaf 48)) (.leaf 2))))) (.pivot 8 (.pivot 2 (.leaf 35) (.pivot 3 (.pivot 17 (.pivot 16 (.leaf 121) (.pivot 1 (.pivot 15 (.leaf 59) (.leaf 65)) (.leaf 54))) (.leaf 34)) (.pivot 1 (.pivot 15 (.pivot 16 (.leaf 100) (.leaf 83)) (.leaf 65)) (.leaf 3)))) (.pivot 17 (.pivot 3 (.pivot 15 (.pivot 1 (.leaf 59) (.pivot 2 (.pivot 16 (.leaf 25) (.leaf 48)) (.leaf 1))) (.leaf 65)) (.pivot 1 (.pivot 15 (.pivot 5 (.pivot 2 (.pivot 14 (.leaf 93) (.pivot 16 (.leaf 67) (.leaf 48))) (.leaf 2)) (.pivot 12 (.leaf 117) (.leaf 114))) (.leaf 65)) (.leaf 3))) (.leaf 34))))) (.pivot 14 (.pivot 9 (.pivot 7 (.pivot 1 (.pivot 3 (.leaf 3) (.pivot 2 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 63) (.leaf 48))) (.pivot 17 (.leaf 20) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 25)) (.leaf 82))))) (.pivot 8 (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 20) (.pivot 15 (.leaf 7) (.leaf 59)))) (.pivot 15 (.leaf 7) (.pivot 16 (.leaf 12) (.leaf 67)))) (.pivot 15 (.leaf 7) (.pivot 2 (.pivot 16 (.pivot 3 (.leaf 21) (.pivot 17 (.leaf 20) (.leaf 59))) (.leaf 48)) (.leaf 89))))) (.pivot 8 (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 20) (.pivot 1 (.pivot 15 (.leaf 70) (.leaf 65)) (.leaf 45)))) (.pivot 16 (.leaf 12) (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 80) (.pivot 17 (.leaf 20) (.leaf 25))) (.leaf 65)) (.leaf 54)))) (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 80) (.pivot 16 (.pivot 2 (.leaf 67) (.pivot 17 (.leaf 20) (.leaf 82))) (.leaf 48))) (.leaf 65)) (.pivot 2 (.pivot 16 (.pivot 3 (.leaf 21) (.pivot 17 (.leaf 20) (.leaf 45))) (.leaf 48)) (.leaf 1))))) (.pivot 7 (.pivot 1 (.pivot 8 (.pivot 2 (.leaf 1) (.pivot 17 (.pivot 3 (.leaf 76) (.pivot 5 (.pivot 15 (.leaf 7) (.pivot 12 (.leaf 68) (.pivot 16 (.leaf 12) (.leaf 83)))) (.pivot 12 (.leaf 68) (.leaf 114)))) (.leaf 34))) (.pivot 17 (.pivot 3 (.leaf 76) (.pivot 5 (.pivot 2 (.pivot 16 (.leaf 63) (.leaf 48)) (.leaf 2)) (.pivot 12 (.leaf 68) (.leaf 114)))) (.leaf 34))) (.pivot 8 (.pivot 15 (.leaf 7) (.pivot 3 (.pivot 2 (.pivot 17 (.leaf 44) (.leaf 34)) (.pivot 16 (.leaf 12) (.leaf 67))) (.leaf 58))) (.pivot 3 (.pivot 17 (.pivot 16 (.pivot 2 (.leaf 25) (.pivot 15 (.leaf 7) (.leaf 89))) (.leaf 48)) (.leaf 34)) (.pivot 15 (.leaf 7) (.leaf 58))))) (.pivot 17 (.pivot 3 (.pivot 8 (.pivot 2 (.leaf 44) (.pivot 1 (.pivot 15 (.leaf 59) (.leaf 65)) (.pivot 16 (.leaf 12) (.leaf 54)))) (.pivot 15 (.pivot 1 (.leaf 59) (.pivot 2 (.pivot 16 (.leaf 25) (.leaf 48)) (.leaf 1))) (.leaf 65))) (.pivot 1 (.pivot 15 (.pivot 2 (.pivot 8 (.leaf 70) (.pivot 16 (.leaf 67) (.leaf 48))) (.pivot 5 (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 83)) (.leaf 2)) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 83)) (.leaf 2)))) (.leaf 65)) (.leaf 3))) (.leaf 34)))) (.pivot 9 (.pivot 7 (.pivot 1 (.pivot 3 (.leaf 3) (.pivot 2 (.pivot 8 (.leaf 1) (.pivot 17 (.pivot 16 (.leaf 41) (.leaf 48)) (.leaf 91))) (.pivot 17 (.pivot 8 (.pivot 16 (.leaf 40) (.leaf 32)) (.leaf 98)) (.leaf 91)))) (.pivot 2 (.pivot 8 (.pivot 3 (.leaf 2) (.pivot 17 (.pivot 15 (.leaf 71) (.leaf 93)) (.leaf 91))) (.pivot 3 (.pivot 15 (.pivot 16 (.leaf 84) (.leaf 48)) (.leaf 93)) (.pivot 17 (.pivot 15 (.leaf 71) (.leaf 93)) (.leaf 91)))) (.pivot 15 (.pivot 8 (.pivot 16 (.leaf 10) (.leaf 32)) (.leaf 98)) (.leaf 93)))) (.pivot 8 (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 17 (.pivot 15 (.leaf 90) (.leaf 65)) (.leaf 91))) (.pivot 3 (.pivot 15 (.pivot 16 (.leaf 55) (.leaf 32)) (.leaf 65)) (.pivot 17 (.pivot 16 (.leaf 40) (.leaf 32)) (.leaf 91)))) (.leaf 103)) (.pivot 1 (.pivot 2 (.pivot 15 (.pivot 16 (.leaf 67) (.leaf 48)) (.leaf 65)) (.leaf 98)) (.leaf 103)))) (.pivot 3 (.pivot 17 (.pivot 1 (.pivot 2 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 25) (.leaf 48))) (.pivot 15 (.leaf 59) (.leaf 65))) (.pivot 7 (.pivot 8 (.pivot 16 (.leaf 49) (.leaf 32)) (.leaf 98)) (.pivot 15 (.leaf 59) (.leaf 65)))) (.pivot 2 (.pivot 7 (.pivot 8 (.pivot 15 (.leaf 81) (.leaf 93)) (.pivot 16 (.leaf 25) (.leaf 48))) (.leaf 103)) (.pivot 7 (.pivot 8 (.pivot 15 (.pivot 16 (.leaf 10) (.leaf 32)) (.leaf 93)) (.leaf 98)) (.leaf 103)))) (.leaf 34)) (.leaf 115))))) 80 263168 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000420
#print axioms forces_000002
#print axioms forces_000742
#print axioms forces_001324

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001777 : MaskForcesClause (m := 22) fixedMasks 16 263232 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 7 (.pivot 8 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 3 (.leaf 3) (.pivot 16 (.pivot 17 (.leaf 40) (.pivot 0 (.pivot 14 (.leaf 101) (.leaf 22)) (.leaf 106))) (.pivot 0 (.pivot 14 (.pivot 17 (.leaf 110) (.leaf 25)) (.leaf 22)) (.leaf 95))))) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 17 (.pivot 15 (.leaf 71) (.pivot 0 (.pivot 14 (.leaf 97) (.leaf 22)) (.leaf 102))) (.pivot 0 (.pivot 14 (.pivot 15 (.leaf 99) (.leaf 59)) (.leaf 22)) (.leaf 106)))) (.pivot 16 (.pivot 15 (.leaf 10) (.pivot 0 (.pivot 3 (.pivot 14 (.leaf 122) (.leaf 22)) (.pivot 17 (.leaf 40) (.leaf 59))) (.leaf 102))) (.pivot 0 (.pivot 3 (.pivot 14 (.pivot 15 (.leaf 116) (.leaf 67)) (.leaf 22)) (.pivot 17 (.pivot 15 (.leaf 71) (.leaf 67)) (.leaf 25))) (.leaf 95))))) (.pivot 1 (.pivot 3 (.leaf 3) (.pivot 17 (.pivot 14 (.pivot 0 (.leaf 110) (.pivot 2 (.pivot 16 (.leaf 41) (.leaf 48)) (.leaf 35))) (.leaf 22)) (.pivot 0 (.pivot 14 (.pivot 2 (.pivot 16 (.leaf 32) (.leaf 48)) (.leaf 82)) (.leaf 22)) (.leaf 106)))) (.pivot 15 (.pivot 14 (.pivot 3 (.pivot 0 (.leaf 116) (.pivot 2 (.pivot 16 (.leaf 84) (.leaf 48)) (.leaf 35))) (.pivot 17 (.leaf 71) (.pivot 0 (.pivot 2 (.pivot 16 (.leaf 32) (.leaf 48)) (.leaf 82)) (.leaf 106)))) (.leaf 22)) (.pivot 0 (.pivot 14 (.pivot 2 (.pivot 16 (.leaf 32) (.leaf 48)) (.leaf 89)) (.leaf 22)) (.leaf 102))))) (.pivot 8 (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 17 (.pivot 14 (.pivot 0 (.leaf 97) (.pivot 1 (.pivot 15 (.leaf 90) (.leaf 65)) (.leaf 0))) (.leaf 22)) (.pivot 1 (.pivot 0 (.pivot 14 (.pivot 15 (.leaf 93) (.leaf 65)) (.leaf 22)) (.leaf 106)) (.leaf 45)))) (.pivot 1 (.pivot 15 (.pivot 3 (.pivot 16 (.leaf 55) (.pivot 14 (.pivot 0 (.leaf 93) (.leaf 95)) (.leaf 22))) (.pivot 0 (.pivot 14 (.leaf 93) (.leaf 22)) (.pivot 16 (.pivot 17 (.leaf 40) (.leaf 106)) (.leaf 95)))) (.leaf 65)) (.pivot 0 (.pivot 16 (.pivot 3 (.pivot 14 (.leaf 122) (.leaf 22)) (.pivot 17 (.leaf 40) (.leaf 45))) (.leaf 54)) (.leaf 0)))) (.pivot 1 (.pivot 15 (.pivot 14 (.pivot 0 (.leaf 93) (.pivot 3 (.pivot 2 (.pivot 16 (.leaf 67) (.leaf 48)) (.leaf 35)) (.pivot 2 (.pivot 16 (.leaf 67) (.leaf 48)) (.leaf 35)))) (.leaf 22)) (.leaf 65)) (.pivot 0 (.pivot 2 (.pivot 14 (.pivot 16 (.leaf 32) (.leaf 48)) (.leaf 22)) (.leaf 1)) (.leaf 0))))) (.pivot 3 (.pivot 17 (.pivot 1 (.pivot 7 (.pivot 8 (.pivot 2 (.leaf 1) (.pivot 16 (.leaf 49) (.pivot 14 (.pivot 0 (.leaf 91) (.leaf 95)) (.leaf 22)))) (.pivot 14 (.pivot 0 (.leaf 91) (.pivot 2 (.pivot 16 (.leaf 25) (.leaf 48)) (.leaf 35))) (.leaf 22))) (.pivot 15 (.leaf 59) (.leaf 65))) (.pivot 2 (.pivot 14 (.pivot 0 (.leaf 91) (.pivot 7 (.pivot 8 (.pivot 15 (.leaf 81) (.leaf 102)) (.pivot 16 (.leaf 25) (.leaf 48))) (.leaf 0))) (.leaf 22)) (.pivot 0 (.pivot 14 (.leaf 91) (.leaf 22)) (.pivot 7 (.pivot 8 (.pivot 16 (.pivot 15 (.leaf 10) (.leaf 102)) (.leaf 95)) (.leaf 35)) (.leaf 0))))) (.leaf 34)) (.pivot 17 (.pivot 1 (.pivot 2 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 5 (.pivot 14 (.pivot 0 (.pivot 16 (.leaf 32) (.leaf 48)) (.leaf 4)) (.leaf 22)) (.pivot 0 (.pivot 12 (.leaf 68) (.leaf 114)) (.leaf 4)))) (.pivot 14 (.pivot 0 (.pivot 15 (.leaf 93) (.leaf 65)) (.leaf 4)) (.leaf 22))) (.pivot 0 (.pivot 16 (.pivot 7 (.pivot 5 (.pivot 8 (.pivot 14 (.leaf 101) (.leaf 22)) (.leaf 2)) (.pivot 12 (.leaf 68) (.leaf 114))) (.pivot 14 (.pivot 15 (.leaf 93) (.leaf 65)) (.leaf 22))) (.leaf 83)) (.leaf 4))) (.pivot 15 (.pivot 0 (.pivot 2 (.pivot 5 (.pivot 8 (.pivot 7 (.pivot 14 (.leaf 99) (.leaf 22)) (.leaf 3)) (.pivot 14 (.pivot 16 (.leaf 32) (.leaf 48)) (.leaf 22))) (.pivot 7 (.pivot 8 (.pivot 12 (.leaf 36) (.leaf 114)) (.pivot 14 (.pivot 16 (.leaf 32) (.leaf 48)) (.leaf 22))) (.leaf 3))) (.pivot 16 (.pivot 7 (.pivot 8 (.leaf 10) (.leaf 2)) (.leaf 3)) (.leaf 83))) (.leaf 4)) (.leaf 58))) (.leaf 34)))) 16 263232 (by decide +kernel)
theorem forces_001323 : MaskForcesClause (m := 22) fixedMasks 16 263168 := by
  exact mask_tree_join 6 forces_001324 forces_001777
theorem forces_000741 : MaskForcesClause (m := 22) fixedMasks 16 262144 := by
  exact mask_tree_join 10 forces_000742 forces_001323
theorem forces_000001 : MaskForcesClause (m := 22) fixedMasks 16 0 := by
  exact mask_tree_join 18 forces_000002 forces_000741
theorem forces_002113 : MaskForcesClause (m := 22) fixedMasks 263232 16 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 3 (.pivot 17 (.leaf 34) (.pivot 1 (.pivot 15 (.leaf 58) (.pivot 0 (.leaf 4) (.pivot 2 (.pivot 16 (.leaf 83) (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 2) (.leaf 10)))) (.pivot 5 (.pivot 7 (.leaf 3) (.pivot 8 (.pivot 14 (.leaf 22) (.pivot 16 (.leaf 48) (.leaf 32))) (.pivot 12 (.leaf 114) (.leaf 36)))) (.pivot 8 (.pivot 14 (.leaf 22) (.pivot 16 (.leaf 48) (.leaf 32))) (.pivot 7 (.leaf 3) (.pivot 14 (.leaf 22) (.leaf 99)))))))) (.pivot 2 (.pivot 0 (.leaf 4) (.pivot 16 (.leaf 83) (.pivot 7 (.pivot 14 (.leaf 22) (.pivot 15 (.leaf 65) (.leaf 93))) (.pivot 5 (.pivot 12 (.leaf 114) (.leaf 68)) (.pivot 8 (.leaf 2) (.pivot 14 (.leaf 22) (.leaf 101))))))) (.pivot 7 (.pivot 14 (.leaf 22) (.pivot 0 (.leaf 4) (.pivot 15 (.leaf 65) (.leaf 93)))) (.pivot 8 (.pivot 5 (.pivot 0 (.leaf 4) (.pivot 12 (.leaf 114) (.leaf 68))) (.pivot 14 (.leaf 22) (.pivot 0 (.leaf 4) (.pivot 16 (.leaf 48) (.leaf 32))))) (.leaf 1)))))) (.pivot 17 (.leaf 34) (.pivot 1 (.pivot 2 (.pivot 0 (.pivot 7 (.leaf 0) (.pivot 8 (.leaf 35) (.pivot 16 (.leaf 95) (.pivot 15 (.leaf 102) (.leaf 10))))) (.pivot 14 (.leaf 22) (.leaf 91))) (.pivot 14 (.leaf 22) (.pivot 0 (.pivot 7 (.leaf 0) (.pivot 8 (.pivot 16 (.leaf 48) (.leaf 25)) (.pivot 15 (.leaf 102) (.leaf 81)))) (.leaf 91)))) (.pivot 7 (.pivot 15 (.leaf 65) (.leaf 59)) (.pivot 8 (.pivot 14 (.leaf 22) (.pivot 0 (.pivot 2 (.leaf 35) (.pivot 16 (.leaf 48) (.leaf 25))) (.leaf 91))) (.pivot 2 (.pivot 16 (.pivot 14 (.leaf 22) (.pivot 0 (.leaf 95) (.leaf 91))) (.leaf 49)) (.leaf 1))))))) (.pivot 7 (.pivot 8 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 2 (.leaf 1) (.pivot 14 (.leaf 22) (.pivot 16 (.leaf 48) (.leaf 32))))) (.pivot 15 (.leaf 65) (.pivot 14 (.leaf 22) (.pivot 0 (.pivot 3 (.pivot 2 (.leaf 35) (.pivot 16 (.leaf 48) (.leaf 67))) (.pivot 2 (.leaf 35) (.pivot 16 (.leaf 48) (.leaf 67)))) (.leaf 93))))) (.pivot 2 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 16 (.leaf 54) (.pivot 3 (.pivot 17 (.leaf 45) (.leaf 40)) (.pivot 14 (.leaf 22) (.leaf 122))))) (.pivot 15 (.leaf 65) (.pivot 3 (.pivot 0 (.pivot 16 (.leaf 95) (.pivot 17 (.leaf 106) (.leaf 40))) (.pivot 14 (.leaf 22) (.leaf 93))) (.pivot 16 (.pivot 14 (.leaf 22) (.pivot 0 (.leaf 95) (.leaf 93))) (.leaf 55))))) (.pivot 3 (.pivot 17 (.pivot 1 (.leaf 45) (.pivot 0 (.leaf 106) (.pivot 14 (.leaf 22) (.pivot 15 (.leaf 65) (.leaf 93))))) (.pivot 14 (.leaf 22) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 15 (.leaf 65) (.leaf 90))) (.leaf 97)))) (.leaf 2)))) (.pivot 8 (.pivot 1 (.pivot 15 (.pivot 0 (.leaf 102) (.pivot 14 (.leaf 22) (.pivot 2 (.leaf 89) (.pivot 16 (.leaf 48) (.leaf 32))))) (.pivot 14 (.leaf 22) (.pivot 3 (.pivot 17 (.pivot 0 (.leaf 106) (.pivot 2 (.leaf 82) (.pivot 16 (.leaf 48) (.leaf 32)))) (.leaf 71)) (.pivot 0 (.pivot 2 (.leaf 35) (.pivot 16 (.leaf 48) (.leaf 84))) (.leaf 116))))) (.pivot 3 (.pivot 17 (.pivot 0 (.leaf 106) (.pivot 14 (.leaf 22) (.pivot 2 (.leaf 82) (.pivot 16 (.leaf 48) (.leaf 32))))) (.pivot 14 (.leaf 22) (.pivot 0 (.pivot 2 (.leaf 35) (.pivot 16 (.leaf 48) (.leaf 41))) (.leaf 110)))) (.leaf 3))) (.pivot 1 (.pivot 2 (.pivot 16 (.pivot 0 (.leaf 95) (.pivot 3 (.pivot 17 (.leaf 25) (.pivot 15 (.leaf 67) (.leaf 71))) (.pivot 14 (.leaf 22) (.pivot 15 (.leaf 67) (.leaf 116))))) (.pivot 15 (.pivot 0 (.leaf 102) (.pivot 3 (.pivot 17 (.leaf 59) (.leaf 40)) (.pivot 14 (.leaf 22) (.leaf 122)))) (.leaf 10))) (.pivot 3 (.pivot 17 (.pivot 0 (.leaf 106) (.pivot 14 (.leaf 22) (.pivot 15 (.leaf 59) (.leaf 99)))) (.pivot 15 (.pivot 0 (.leaf 102) (.pivot 14 (.leaf 22) (.leaf 97))) (.leaf 71))) (.leaf 2))) (.pivot 2 (.pivot 3 (.pivot 16 (.pivot 0 (.leaf 95) (.pivot 14 (.leaf 22) (.pivot 17 (.leaf 25) (.leaf 110)))) (.pivot 17 (.pivot 0 (.leaf 106) (.pivot 14 (.leaf 22) (.leaf 101))) (.leaf 40))) (.leaf 3)) (.leaf 1)))))) 263232 16 (by decide +kernel)

#print axioms forces_001777
#print axioms forces_001323
#print axioms forces_000741
#print axioms forces_000001
#print axioms forces_002113

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002446 : MaskForcesClause (m := 22) fixedMasks 263168 80 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 14 (.pivot 9 (.pivot 3 (.leaf 115) (.pivot 17 (.leaf 34) (.pivot 1 (.pivot 2 (.pivot 7 (.leaf 103) (.pivot 8 (.leaf 98) (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 32) (.leaf 10))))) (.pivot 7 (.leaf 103) (.pivot 8 (.pivot 16 (.leaf 48) (.leaf 25)) (.pivot 15 (.leaf 93) (.leaf 81))))) (.pivot 2 (.pivot 7 (.pivot 15 (.leaf 65) (.leaf 59)) (.pivot 8 (.leaf 98) (.pivot 16 (.leaf 32) (.leaf 49)))) (.pivot 7 (.pivot 15 (.leaf 65) (.leaf 59)) (.pivot 8 (.pivot 16 (.leaf 48) (.leaf 25)) (.leaf 1))))))) (.pivot 7 (.pivot 8 (.pivot 1 (.leaf 103) (.pivot 2 (.leaf 98) (.pivot 15 (.leaf 65) (.pivot 16 (.leaf 48) (.leaf 67))))) (.pivot 1 (.leaf 103) (.pivot 2 (.pivot 3 (.pivot 17 (.leaf 91) (.pivot 16 (.leaf 32) (.leaf 40))) (.pivot 15 (.leaf 65) (.pivot 16 (.leaf 32) (.leaf 55)))) (.pivot 3 (.pivot 17 (.leaf 91) (.pivot 15 (.leaf 65) (.leaf 90))) (.leaf 2))))) (.pivot 1 (.pivot 2 (.pivot 15 (.leaf 93) (.pivot 8 (.leaf 98) (.pivot 16 (.leaf 32) (.leaf 10)))) (.pivot 8 (.pivot 3 (.pivot 17 (.leaf 91) (.pivot 15 (.leaf 93) (.leaf 71))) (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 48) (.leaf 84)))) (.pivot 3 (.pivot 17 (.leaf 91) (.pivot 15 (.leaf 93) (.leaf 71))) (.leaf 2)))) (.pivot 3 (.pivot 2 (.pivot 17 (.leaf 91) (.pivot 8 (.leaf 98) (.pivot 16 (.leaf 32) (.leaf 40)))) (.pivot 8 (.pivot 17 (.leaf 91) (.pivot 16 (.leaf 48) (.leaf 41))) (.leaf 1))) (.leaf 3))))) (.pivot 9 (.pivot 7 (.pivot 17 (.leaf 34) (.pivot 3 (.pivot 1 (.leaf 3) (.pivot 15 (.leaf 65) (.pivot 2 (.pivot 5 (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 83) (.leaf 12))) (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 83) (.leaf 12)))) (.pivot 8 (.pivot 16 (.leaf 48) (.leaf 67)) (.leaf 70))))) (.pivot 8 (.pivot 15 (.leaf 65) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 16 (.leaf 48) (.leaf 25))) (.leaf 59))) (.pivot 2 (.pivot 1 (.pivot 16 (.leaf 54) (.leaf 12)) (.pivot 15 (.leaf 65) (.leaf 59))) (.leaf 44))))) (.pivot 1 (.pivot 8 (.pivot 3 (.pivot 15 (.leaf 58) (.leaf 7)) (.pivot 17 (.leaf 34) (.pivot 16 (.leaf 48) (.pivot 2 (.pivot 15 (.leaf 89) (.leaf 7)) (.leaf 25))))) (.pivot 15 (.pivot 3 (.leaf 58) (.pivot 2 (.pivot 16 (.leaf 67) (.leaf 12)) (.pivot 17 (.leaf 34) (.leaf 44)))) (.leaf 7))) (.pivot 8 (.pivot 17 (.leaf 34) (.pivot 3 (.pivot 5 (.pivot 12 (.leaf 114) (.leaf 68)) (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 48) (.leaf 63)))) (.leaf 76))) (.pivot 2 (.pivot 17 (.leaf 34) (.pivot 3 (.pivot 5 (.pivot 12 (.leaf 114) (.leaf 68)) (.pivot 15 (.pivot 12 (.pivot 16 (.leaf 83) (.leaf 12)) (.leaf 68)) (.leaf 7))) (.leaf 76))) (.leaf 1))))) (.pivot 7 (.pivot 8 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 16 (.leaf 48) (.pivot 3 (.pivot 17 (.leaf 45) (.leaf 20)) (.leaf 21)))) (.pivot 15 (.leaf 65) (.pivot 3 (.pivot 16 (.leaf 48) (.pivot 2 (.pivot 17 (.leaf 82) (.leaf 20)) (.leaf 67))) (.leaf 80)))) (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 54) (.pivot 15 (.leaf 65) (.pivot 3 (.pivot 17 (.leaf 25) (.leaf 20)) (.leaf 80)))) (.leaf 12)) (.pivot 3 (.pivot 17 (.pivot 1 (.leaf 45) (.pivot 15 (.leaf 65) (.leaf 70))) (.leaf 20)) (.leaf 2)))) (.pivot 1 (.pivot 8 (.pivot 15 (.pivot 2 (.leaf 89) (.pivot 16 (.leaf 48) (.pivot 3 (.pivot 17 (.leaf 59) (.leaf 20)) (.leaf 21)))) (.leaf 7)) (.pivot 2 (.pivot 15 (.pivot 16 (.leaf 67) (.leaf 12)) (.leaf 7)) (.pivot 3 (.pivot 17 (.pivot 15 (.leaf 59) (.leaf 7)) (.leaf 20)) (.leaf 2)))) (.pivot 3 (.pivot 2 (.pivot 17 (.pivot 8 (.leaf 82) (.pivot 16 (.leaf 25) (.leaf 12))) (.leaf 20)) (.pivot 8 (.pivot 16 (.leaf 48) (.leaf 63)) (.leaf 1))) (.leaf 3)))))) (.pivot 9 (.pivot 7 (.pivot 8 (.pivot 17 (.leaf 34) (.pivot 3 (.pivot 1 (.leaf 3) (.pivot 15 (.leaf 65) (.pivot 5 (.pivot 12 (.leaf 114) (.leaf 117)) (.pivot 2 (.leaf 2) (.pivot 14 (.pivot 16 (.leaf 48) (.leaf 67)) (.leaf 93)))))) (.pivot 15 (.leaf 65) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 16 (.leaf 48) (.leaf 25))) (.leaf 59))))) (.pivot 2 (.pivot 3 (.pivot 1 (.leaf 3) (.pivot 15 (.leaf 65) (.pivot 16 (.leaf 83) (.leaf 100)))) (.pivot 17 (.leaf 34) (.pivot 16 (.pivot 1 (.leaf 54) (.pivot 15 (.leaf 65) (.leaf 59))) (.leaf 121)))) (.leaf 35))) (.pivot 1 (.pivot 8 (.pivot 3 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 48) (.pivot 15 (.leaf 58) (.leaf 92)))) (.pivot 17 (.leaf 34) (.pivot 15 (.pivot 2 (.leaf 89) (.pivot 16 (.leaf 48) (.leaf 25))) (.leaf 108)))) (.pivot 2 (.pivot 3 (.pivot 15 (.leaf 58) (.pivot 16 (.leaf 83) (.leaf 10))) (.pivot 17 (.leaf 34) (.pivot 15 (.pivot 16 (.leaf 67) (.leaf 121)) (.leaf 108)))) (.leaf 35))) (.leaf 0))) (.pivot 3 (.pivot 1 (.pivot 2 (.pivot 17 (.pivot 7 (.leaf 45) (.pivot 15 (.leaf 59) (.pivot 8 (.leaf 82) (.pivot 16 (.leaf 25) (.leaf 10))))) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 54) (.leaf 40))) (.pivot 15 (.pivot 8 (.leaf 89) (.pivot 16 (.leaf 67) (.leaf 40))) (.leaf 71)))) (.pivot 8 (.pivot 16 (.leaf 48) (.pivot 17 (.pivot 7 (.leaf 45) (.pivot 15 (.leaf 59) (.leaf 92))) (.leaf 94))) (.leaf 35))) (.pivot 7 (.pivot 15 (.leaf 65) (.pivot 8 (.pivot 17 (.pivot 2 (.leaf 82) (.pivot 16 (.leaf 48) (.leaf 67))) (.leaf 112)) (.pivot 2 (.pivot 14 (.pivot 17 (.pivot 16 (.leaf 25) (.leaf 100)) (.leaf 112)) (.leaf 93)) (.leaf 35)))) (.leaf 0))) (.leaf 4)))) 263168 80 (by decide +kernel)
theorem forces_002112 : MaskForcesClause (m := 22) fixedMasks 263168 16 := by
  exact mask_tree_join 6 forces_002113 forces_002446
theorem forces_002899 : MaskForcesClause (m := 22) fixedMasks 262144 1040 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 3 (.pivot 0 (.pivot 2 (.pivot 9 (.pivot 7 (.leaf 3) (.pivot 6 (.leaf 4) (.pivot 8 (.leaf 2) (.pivot 14 (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 32) (.leaf 10))) (.pivot 15 (.pivot 16 (.leaf 67) (.leaf 12)) (.leaf 7)))))) (.pivot 17 (.pivot 14 (.leaf 91) (.pivot 15 (.leaf 59) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 6 (.leaf 0) (.pivot 16 (.leaf 25) (.leaf 12)))) (.pivot 6 (.pivot 8 (.leaf 35) (.pivot 16 (.leaf 25) (.leaf 10))) (.leaf 7))))) (.pivot 7 (.pivot 6 (.leaf 0) (.pivot 14 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 32) (.leaf 40))) (.leaf 20))) (.pivot 15 (.pivot 14 (.leaf 93) (.pivot 6 (.pivot 8 (.leaf 35) (.pivot 16 (.leaf 67) (.leaf 40))) (.leaf 20))) (.leaf 71))))) (.pivot 8 (.pivot 9 (.pivot 6 (.leaf 4) (.pivot 14 (.pivot 7 (.leaf 3) (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 122) (.leaf 86)))) (.pivot 16 (.pivot 7 (.leaf 3) (.pivot 15 (.leaf 55) (.leaf 7))) (.leaf 13)))) (.pivot 17 (.pivot 14 (.leaf 91) (.pivot 6 (.pivot 7 (.leaf 0) (.pivot 15 (.leaf 59) (.pivot 16 (.leaf 121) (.leaf 86)))) (.pivot 16 (.pivot 7 (.leaf 49) (.pivot 15 (.leaf 59) (.leaf 7))) (.leaf 13)))) (.pivot 16 (.pivot 7 (.pivot 6 (.leaf 0) (.pivot 14 (.leaf 101) (.leaf 20))) (.pivot 15 (.pivot 6 (.leaf 100) (.pivot 14 (.leaf 93) (.leaf 20))) (.leaf 71))) (.leaf 85)))) (.leaf 11))) (.pivot 6 (.pivot 2 (.pivot 9 (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 2) (.pivot 14 (.pivot 15 (.leaf 80) (.pivot 16 (.leaf 21) (.leaf 10))) (.pivot 15 (.pivot 16 (.leaf 67) (.leaf 109)) (.leaf 9))))) (.pivot 17 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 76) (.pivot 16 (.leaf 25) (.leaf 109)))) (.pivot 15 (.leaf 59) (.pivot 14 (.pivot 8 (.leaf 44) (.pivot 16 (.leaf 25) (.leaf 10))) (.leaf 9)))) (.pivot 14 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 63) (.leaf 40))) (.pivot 15 (.pivot 8 (.leaf 70) (.pivot 16 (.leaf 67) (.leaf 40))) (.leaf 71))) (.leaf 111)))) (.pivot 8 (.pivot 9 (.pivot 7 (.leaf 3) (.pivot 14 (.pivot 15 (.leaf 80) (.pivot 16 (.leaf 12) (.leaf 86))) (.pivot 15 (.pivot 16 (.leaf 55) (.leaf 32)) (.leaf 9)))) (.pivot 17 (.pivot 7 (.pivot 14 (.leaf 76) (.pivot 16 (.leaf 49) (.leaf 32))) (.pivot 15 (.leaf 59) (.pivot 14 (.pivot 16 (.leaf 12) (.leaf 86)) (.leaf 9)))) (.pivot 14 (.pivot 16 (.leaf 12) (.leaf 85)) (.leaf 111)))) (.leaf 11))) (.leaf 6))) (.pivot 9 (.pivot 6 (.pivot 2 (.pivot 0 (.pivot 7 (.leaf 0) (.pivot 8 (.leaf 35) (.pivot 15 (.pivot 16 (.leaf 67) (.pivot 17 (.leaf 112) (.leaf 78))) (.pivot 16 (.pivot 17 (.leaf 94) (.leaf 73)) (.leaf 10))))) (.pivot 14 (.pivot 7 (.pivot 16 (.leaf 63) (.pivot 8 (.leaf 1) (.pivot 17 (.leaf 20) (.leaf 78)))) (.pivot 17 (.leaf 20) (.pivot 15 (.pivot 8 (.leaf 70) (.pivot 16 (.leaf 67) (.leaf 78))) (.leaf 73)))) (.pivot 17 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 41) (.leaf 109))) (.pivot 15 (.pivot 8 (.leaf 90) (.pivot 16 (.leaf 67) (.leaf 109))) (.leaf 9))) (.leaf 91)))) (.pivot 8 (.pivot 16 (.pivot 14 (.leaf 12) (.pivot 17 (.leaf 40) (.pivot 0 (.pivot 7 (.leaf 0) (.pivot 15 (.leaf 100) (.leaf 73))) (.leaf 91)))) (.pivot 17 (.pivot 7 (.pivot 0 (.leaf 0) (.pivot 14 (.leaf 20) (.leaf 32))) (.pivot 14 (.leaf 20) (.pivot 0 (.pivot 15 (.leaf 112) (.leaf 86)) (.leaf 32)))) (.leaf 25))) (.leaf 11))) (.pivot 0 (.pivot 2 (.pivot 14 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 32) (.pivot 17 (.leaf 110) (.leaf 78)))) (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 32) (.pivot 8 (.pivot 17 (.leaf 97) (.leaf 73)) (.leaf 10))))) (.pivot 17 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 41) (.leaf 12))) (.pivot 15 (.pivot 8 (.leaf 90) (.pivot 16 (.leaf 67) (.leaf 12))) (.leaf 7))) (.leaf 46))) (.pivot 8 (.pivot 14 (.pivot 7 (.pivot 16 (.leaf 101) (.pivot 17 (.leaf 110) (.leaf 25))) (.pivot 15 (.leaf 93) (.pivot 16 (.pivot 17 (.leaf 40) (.leaf 73)) (.leaf 86)))) (.pivot 16 (.pivot 17 (.leaf 40) (.leaf 46)) (.leaf 13))) (.leaf 11))) (.leaf 6))) (.leaf 5))) (.pivot 7 (.pivot 6 (.pivot 9 (.pivot 8 (.pivot 3 (.pivot 0 (.leaf 4) (.pivot 2 (.leaf 2) (.pivot 14 (.pivot 15 (.leaf 7) (.pivot 16 (.leaf 12) (.leaf 67))) (.pivot 15 (.pivot 16 (.leaf 10) (.leaf 32)) (.leaf 93))))) (.pivot 15 (.pivot 14 (.leaf 7) (.pivot 16 (.leaf 10) (.pivot 17 (.leaf 71) (.pivot 0 (.pivot 2 (.leaf 35) (.leaf 25)) (.leaf 91))))) (.pivot 17 (.pivot 14 (.leaf 20) (.pivot 0 (.pivot 2 (.leaf 35) (.pivot 16 (.leaf 40) (.leaf 67))) (.leaf 93))) (.leaf 59)))) (.pivot 2 (.pivot 15 (.pivot 3 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 7) (.pivot 16 (.leaf 84) (.leaf 109)))) (.pivot 17 (.leaf 71) (.pivot 14 (.leaf 7) (.pivot 0 (.pivot 16 (.leaf 92) (.leaf 78)) (.leaf 91))))) (.pivot 16 (.pivot 3 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 21) (.leaf 93))) (.pivot 17 (.pivot 0 (.leaf 94) (.pivot 14 (.leaf 20) (.leaf 93))) (.leaf 59))) (.leaf 57))) (.leaf 11))) (.pivot 3 (.pivot 17 (.pivot 8 (.pivot 15 (.pivot 0 (.leaf 108) (.pivot 2 (.leaf 81) (.pivot 14 (.leaf 7) (.pivot 16 (.leaf 10) (.leaf 32))))) (.pivot 0 (.pivot 2 (.leaf 35) (.pivot 16 (.leaf 121) (.leaf 67))) (.pivot 14 (.pivot 2 (.leaf 44) (.pivot 16 (.leaf 12) (.leaf 67))) (.leaf 93)))) (.pivot 2 (.pivot 16 (.leaf 25) (.pivot 15 (.pivot 0 (.leaf 108) (.pivot 14 (.leaf 7) (.leaf 109))) (.leaf 57))) (.leaf 11))) (.pivot 8 (.pivot 15 (.pivot 14 (.leaf 7) (.pivot 0 (.pivot 2 (.leaf 35) (.pivot 16 (.leaf 10) (.leaf 85))) (.leaf 111))) (.leaf 74)) (.pivot 2 (.pivot 15 (.pivot 14 (.leaf 7) (.pivot 0 (.pivot 16 (.leaf 92) (.leaf 40)) (.leaf 111))) (.leaf 74)) (.leaf 11)))) (.leaf 5))) (.pivot 0 (.pivot 14 (.pivot 3 (.pivot 2 (.pivot 17 (.leaf 91) (.pivot 9 (.pivot 8 (.leaf 2) (.pivot 15 (.leaf 116) (.pivot 16 (.leaf 32) (.leaf 57)))) (.pivot 15 (.pivot 8 (.leaf 99) (.pivot 16 (.leaf 32) (.leaf 40))) (.leaf 74)))) (.pivot 8 (.pivot 9 (.pivot 15 (.leaf 116) (.pivot 16 (.leaf 122) (.leaf 67))) (.pivot 17 (.leaf 91) (.pivot 15 (.pivot 16 (.leaf 10) (.leaf 85)) (.leaf 74)))) (.leaf 11))) (.pivot 9 (.pivot 2 (.pivot 8 (.pivot 15 (.leaf 99) (.pivot 17 (.leaf 97) (.leaf 59))) (.pivot 16 (.leaf 32) (.pivot 15 (.pivot 17 (.leaf 71) (.leaf 78)) (.leaf 57)))) (.pivot 8 (.pivot 15 (.pivot 16 (.leaf 10) (.pivot 17 (.leaf 71) (.leaf 25))) (.pivot 16 (.pivot 17 (.leaf 40) (.leaf 59)) (.leaf 67))) (.leaf 11))) (.leaf 5))) (.pivot 15 (.pivot 9 (.pivot 2 (.pivot 3 (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 84) (.leaf 12))) (.pivot 17 (.leaf 71) (.leaf 46))) (.pivot 8 (.pivot 16 (.leaf 10) (.leaf 13)) (.leaf 11))) (.pivot 3 (.pivot 2 (.pivot 17 (.pivot 8 (.leaf 81) (.pivot 16 (.leaf 25) (.leaf 12))) (.leaf 20)) (.pivot 16 (.pivot 8 (.leaf 10) (.leaf 11)) (.leaf 13))) (.leaf 5))) (.leaf 60))) (.leaf 6))) (.leaf 8))) 262144 1040 (by decide +kernel)
theorem forces_002111 : MaskForcesClause (m := 22) fixedMasks 262144 16 := by
  exact mask_tree_join 10 forces_002112 forces_002899
theorem forces_003481 : MaskForcesClause (m := 22) fixedMasks 64 262160 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 3 (.pivot 1 (.pivot 9 (.pivot 7 (.leaf 3) (.pivot 14 (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 21) (.pivot 15 (.leaf 80) (.leaf 10)))) (.pivot 0 (.leaf 4) (.leaf 96)))) (.pivot 17 (.pivot 14 (.pivot 7 (.leaf 76) (.pivot 16 (.leaf 25) (.pivot 15 (.leaf 59) (.pivot 8 (.leaf 44) (.leaf 10))))) (.pivot 0 (.pivot 7 (.leaf 0) (.pivot 16 (.leaf 25) (.pivot 8 (.leaf 35) (.pivot 15 (.leaf 59) (.leaf 10))))) (.leaf 96))) (.pivot 7 (.pivot 0 (.leaf 0) (.pivot 14 (.pivot 16 (.leaf 63) (.pivot 8 (.leaf 1) (.leaf 40))) (.leaf 96))) (.pivot 15 (.pivot 16 (.leaf 67) (.pivot 8 (.pivot 0 (.leaf 35) (.pivot 14 (.leaf 70) (.leaf 96))) (.leaf 40))) (.leaf 71))))) (.pivot 7 (.pivot 15 (.pivot 0 (.pivot 9 (.leaf 4) (.pivot 17 (.leaf 108) (.pivot 16 (.leaf 92) (.pivot 8 (.leaf 35) (.leaf 40))))) (.pivot 14 (.leaf 7) (.leaf 96))) (.leaf 56)) (.pivot 9 (.pivot 0 (.leaf 4) (.pivot 14 (.pivot 16 (.leaf 21) (.pivot 8 (.leaf 2) (.leaf 47))) (.leaf 96))) (.pivot 17 (.pivot 16 (.leaf 25) (.pivot 8 (.pivot 0 (.leaf 35) (.pivot 14 (.leaf 44) (.leaf 96))) (.leaf 47))) (.leaf 24))))) (.pivot 9 (.pivot 17 (.pivot 1 (.pivot 0 (.pivot 7 (.leaf 0) (.pivot 15 (.leaf 112) (.pivot 16 (.leaf 94) (.pivot 8 (.leaf 35) (.leaf 10))))) (.pivot 14 (.leaf 20) (.leaf 96))) (.pivot 7 (.pivot 15 (.leaf 71) (.leaf 56)) (.pivot 10 (.pivot 14 (.leaf 20) (.pivot 0 (.pivot 8 (.leaf 35) (.pivot 16 (.leaf 94) (.leaf 47))) (.leaf 96))) (.leaf 8)))) (.leaf 23)) (.pivot 1 (.pivot 10 (.pivot 7 (.pivot 0 (.leaf 0) (.pivot 14 (.pivot 16 (.leaf 63) (.pivot 8 (.leaf 1) (.leaf 77))) (.leaf 96))) (.pivot 15 (.pivot 14 (.pivot 16 (.leaf 67) (.pivot 8 (.leaf 70) (.leaf 77))) (.pivot 0 (.pivot 8 (.leaf 35) (.pivot 16 (.leaf 67) (.leaf 77))) (.leaf 96))) (.leaf 72))) (.leaf 5)) (.pivot 7 (.pivot 10 (.pivot 15 (.pivot 14 (.leaf 7) (.pivot 0 (.pivot 8 (.leaf 35) (.pivot 16 (.leaf 92) (.leaf 77))) (.leaf 96))) (.leaf 56)) (.leaf 5)) (.leaf 3))))) (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 17 (.leaf 40) (.pivot 3 (.pivot 1 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 12) (.leaf 96))) (.pivot 7 (.pivot 14 (.leaf 12) (.pivot 0 (.leaf 4) (.leaf 96))) (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 12) (.leaf 96))))) (.leaf 23))) (.pivot 3 (.pivot 7 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 14 (.leaf 12) (.leaf 96))) (.pivot 15 (.leaf 10) (.leaf 56))) (.pivot 1 (.pivot 17 (.pivot 0 (.leaf 121) (.pivot 14 (.leaf 12) (.leaf 96))) (.pivot 10 (.pivot 14 (.leaf 12) (.pivot 0 (.pivot 15 (.leaf 100) (.leaf 71)) (.leaf 96))) (.leaf 34))) (.pivot 17 (.pivot 0 (.leaf 121) (.pivot 14 (.leaf 12) (.leaf 96))) (.leaf 24)))) (.pivot 7 (.pivot 10 (.pivot 14 (.leaf 12) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 15 (.leaf 10) (.leaf 56))) (.leaf 96))) (.leaf 5)) (.pivot 1 (.pivot 10 (.pivot 15 (.pivot 0 (.leaf 100) (.pivot 14 (.leaf 12) (.leaf 96))) (.leaf 72)) (.leaf 5)) (.leaf 3))))) (.leaf 33)) (.pivot 9 (.pivot 7 (.pivot 3 (.pivot 1 (.leaf 3) (.pivot 15 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 7) (.leaf 96))) (.leaf 56))) (.pivot 17 (.pivot 10 (.pivot 14 (.leaf 20) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 15 (.leaf 71) (.leaf 56))) (.leaf 96))) (.leaf 11)) (.leaf 23))) (.pivot 1 (.pivot 15 (.pivot 3 (.pivot 0 (.leaf 4) (.pivot 14 (.leaf 80) (.leaf 96))) (.pivot 17 (.pivot 0 (.leaf 112) (.pivot 14 (.leaf 20) (.leaf 96))) (.leaf 23))) (.leaf 87)) (.leaf 1))) (.pivot 3 (.pivot 7 (.pivot 17 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 14 (.leaf 76) (.leaf 96))) (.pivot 15 (.pivot 0 (.leaf 108) (.pivot 14 (.leaf 7) (.leaf 96))) (.leaf 56))) (.leaf 88)) (.pivot 1 (.pivot 17 (.pivot 15 (.leaf 59) (.leaf 87)) (.leaf 88)) (.leaf 1))) (.leaf 2))))) 64 262160 (by decide +kernel)

#print axioms forces_002446
#print axioms forces_002112
#print axioms forces_002899
#print axioms forces_002111
#print axioms forces_003481

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003802 : MaskForcesClause (m := 22) fixedMasks 0 262224 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 14 (.pivot 3 (.pivot 2 (.pivot 1 (.pivot 9 (.pivot 7 (.leaf 3) (.pivot 16 (.leaf 32) (.pivot 8 (.leaf 2) (.pivot 15 (.leaf 93) (.leaf 10))))) (.pivot 17 (.leaf 91) (.pivot 15 (.leaf 93) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 32) (.leaf 40))) (.leaf 71))))) (.pivot 7 (.pivot 15 (.pivot 9 (.leaf 116) (.pivot 17 (.leaf 91) (.pivot 8 (.leaf 99) (.pivot 16 (.leaf 32) (.leaf 40))))) (.leaf 56)) (.pivot 17 (.leaf 91) (.pivot 9 (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 32) (.leaf 47))) (.leaf 24))))) (.pivot 8 (.pivot 1 (.pivot 16 (.pivot 9 (.leaf 122) (.pivot 17 (.leaf 91) (.pivot 7 (.leaf 101) (.pivot 15 (.leaf 93) (.leaf 71))))) (.leaf 33)) (.pivot 7 (.pivot 15 (.pivot 9 (.leaf 116) (.pivot 16 (.leaf 10) (.leaf 33))) (.leaf 56)) (.pivot 10 (.pivot 9 (.pivot 16 (.leaf 122) (.leaf 33)) (.pivot 17 (.leaf 91) (.leaf 24))) (.leaf 8)))) (.pivot 1 (.pivot 17 (.leaf 91) (.pivot 9 (.pivot 7 (.leaf 3) (.pivot 15 (.leaf 93) (.leaf 87))) (.leaf 88))) (.pivot 7 (.pivot 15 (.pivot 9 (.leaf 116) (.pivot 17 (.leaf 91) (.leaf 88))) (.leaf 56)) (.leaf 1))))) (.pivot 9 (.pivot 2 (.pivot 1 (.pivot 17 (.pivot 7 (.leaf 110) (.pivot 15 (.leaf 93) (.pivot 8 (.leaf 97) (.pivot 16 (.leaf 32) (.leaf 10))))) (.leaf 23)) (.pivot 7 (.pivot 17 (.pivot 15 (.leaf 71) (.leaf 56)) (.leaf 23)) (.pivot 17 (.pivot 8 (.leaf 97) (.pivot 16 (.leaf 32) (.leaf 47))) (.leaf 23)))) (.pivot 8 (.pivot 17 (.pivot 1 (.pivot 7 (.leaf 110) (.pivot 16 (.leaf 40) (.leaf 33))) (.pivot 7 (.pivot 15 (.leaf 71) (.leaf 56)) (.pivot 16 (.leaf 40) (.leaf 33)))) (.leaf 23)) (.pivot 1 (.pivot 17 (.pivot 7 (.leaf 110) (.pivot 15 (.leaf 93) (.leaf 87))) (.leaf 23)) (.pivot 7 (.pivot 17 (.pivot 15 (.leaf 71) (.leaf 56)) (.leaf 23)) (.leaf 1))))) (.pivot 10 (.pivot 2 (.pivot 1 (.pivot 15 (.leaf 93) (.pivot 7 (.pivot 12 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 32) (.leaf 77))) (.leaf 50)) (.leaf 72))) (.pivot 7 (.pivot 15 (.pivot 8 (.leaf 99) (.pivot 16 (.leaf 32) (.leaf 77))) (.leaf 56)) (.leaf 3))) (.pivot 8 (.pivot 1 (.pivot 16 (.pivot 7 (.leaf 101) (.pivot 15 (.leaf 93) (.leaf 72))) (.leaf 33)) (.pivot 7 (.pivot 15 (.pivot 16 (.leaf 10) (.leaf 33)) (.leaf 56)) (.leaf 3))) (.leaf 2))) (.leaf 5)))) (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 9 (.pivot 7 (.leaf 3) (.pivot 15 (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 67) (.leaf 12))) (.leaf 7))) (.pivot 17 (.pivot 15 (.leaf 59) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 25) (.leaf 12))) (.leaf 7))) (.leaf 20))) (.pivot 9 (.pivot 17 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 41) (.leaf 12))) (.pivot 15 (.pivot 8 (.leaf 90) (.pivot 16 (.leaf 67) (.leaf 12))) (.leaf 7))) (.leaf 23)) (.leaf 53))) (.pivot 7 (.pivot 3 (.pivot 15 (.pivot 9 (.pivot 8 (.leaf 2) (.pivot 16 (.leaf 84) (.leaf 12))) (.pivot 17 (.pivot 8 (.leaf 81) (.pivot 16 (.leaf 25) (.leaf 12))) (.leaf 20))) (.leaf 56)) (.pivot 9 (.pivot 15 (.pivot 17 (.leaf 71) (.leaf 23)) (.leaf 56)) (.leaf 53))) (.leaf 69))) (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 1 (.pivot 3 (.pivot 7 (.leaf 3) (.pivot 15 (.leaf 55) (.leaf 7))) (.pivot 17 (.leaf 40) (.leaf 23))) (.pivot 7 (.pivot 15 (.leaf 10) (.leaf 56)) (.leaf 69))) (.pivot 3 (.pivot 1 (.pivot 17 (.pivot 7 (.leaf 49) (.pivot 15 (.leaf 59) (.leaf 7))) (.leaf 20)) (.pivot 7 (.pivot 15 (.leaf 10) (.leaf 56)) (.leaf 69))) (.leaf 53))) (.leaf 33)) (.leaf 39)))) (.pivot 10 (.pivot 9 (.pivot 8 (.pivot 7 (.pivot 3 (.pivot 1 (.leaf 3) (.pivot 15 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 10) (.leaf 33))) (.leaf 56))) (.pivot 17 (.pivot 16 (.leaf 40) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 15 (.leaf 71) (.leaf 56))) (.leaf 33))) (.leaf 23))) (.pivot 1 (.pivot 3 (.pivot 15 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 55) (.leaf 33))) (.leaf 104)) (.pivot 17 (.pivot 16 (.leaf 40) (.pivot 2 (.pivot 15 (.leaf 90) (.leaf 104)) (.leaf 33))) (.leaf 23))) (.leaf 0))) (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 7 (.leaf 3) (.pivot 15 (.pivot 16 (.leaf 67) (.leaf 105)) (.leaf 104))) (.pivot 17 (.pivot 16 (.pivot 7 (.leaf 41) (.pivot 15 (.leaf 67) (.leaf 104))) (.leaf 105)) (.leaf 23))) (.pivot 7 (.pivot 15 (.pivot 17 (.leaf 71) (.pivot 3 (.pivot 16 (.leaf 84) (.leaf 105)) (.leaf 23))) (.leaf 56)) (.leaf 0))) (.leaf 35))) (.pivot 3 (.pivot 2 (.pivot 1 (.pivot 17 (.pivot 15 (.leaf 59) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 16 (.leaf 25) (.leaf 105))) (.leaf 104))) (.leaf 113)) (.pivot 7 (.pivot 15 (.pivot 17 (.pivot 8 (.leaf 81) (.pivot 16 (.leaf 25) (.leaf 105))) (.leaf 113)) (.leaf 56)) (.leaf 0))) (.pivot 8 (.pivot 1 (.pivot 16 (.pivot 17 (.pivot 7 (.leaf 49) (.pivot 15 (.leaf 59) (.leaf 104))) (.leaf 113)) (.leaf 33)) (.pivot 7 (.pivot 16 (.pivot 15 (.leaf 10) (.leaf 56)) (.leaf 33)) (.leaf 0))) (.leaf 35))) (.leaf 4))) (.leaf 6))) 0 262224 (by decide +kernel)
theorem forces_003480 : MaskForcesClause (m := 22) fixedMasks 0 262160 := by
  exact mask_tree_join 6 forces_003481 forces_003802
theorem forces_002110 : MaskForcesClause (m := 22) fixedMasks 0 16 := by
  exact mask_tree_join 18 forces_002111 forces_003480
theorem forces_000000 : MaskForcesClause (m := 22) fixedMasks 0 0 := by
  exact mask_tree_join 4 forces_000001 forces_002110

#print axioms forces_003802
#print axioms forces_003480
#print axioms forces_002110
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1792, 1984, 1984, 1536, 1792, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 264, 400, 416, 513, 514, 516, 520, 592, 608, 656, 672, 1025, 1026, 1028, 1032, 1104, 1120, 1168, 1184]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[257], [258], [260], [264], [513], [514], [520], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨195, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨390, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨780, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨650, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨585, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1560, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨1105, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨49344, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1170, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨50321, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨98688, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1300, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨82240, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨83028, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨52322, ⟨[(4,6), (5,6), (1,8), (5,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨3624, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85092, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨525864, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨607332, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨2226, ⟨[(4,7), (5,7), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨148032, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨82508, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨279616, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨393240, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393874, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨196620, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨86100, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨264273, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨346196, ⟨[(4,6), (5,6), (2,8), (4,8), (0,9), (5,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨794705, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨876628, ⟨[(4,6), (5,6), (2,8), (4,8), (0,9), (5,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨656896, ⟨[(4,6), (5,6), (3,9), (4,9), (3,10), (5,10)], [520]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨81925, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨327700, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨394752, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨325, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨4372, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨264468, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨794900, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨278868, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197376, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨197254, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨8468, ⟨[(4,7), (5,7), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨2356, ⟨[(4,7), (5,7), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨147788, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨394378, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨148568, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨328082, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328960, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨197002, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨4632, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨264728, ⟨[(4,6), (5,6), (3,8), (4,8), (3,9), (5,9)], [264]⟩⟩,
  .edge ⟨795160, ⟨[(4,6), (5,6), (3,8), (4,8), (3,9), (5,9)], [264]⟩⟩,
  .edge ⟨279128, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [264]⟩⟩,
  .edge ⟨328838, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨99082, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨294930, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨99602, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨296458, ⟨[(1,8), (3,8), (3,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨163850, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨50258, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨397352, ⟨[(4,7), (5,7), (3,8), (5,8), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨8338, ⟨[(4,7), (5,7), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨82118, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57426, ⟨[(4,7), (5,7), (1,8), (4,8), (0,9), (5,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨296064, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨51314, ⟨[(4,7), (5,7), (1,8), (4,8), (0,9), (5,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨98310, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4242, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨278738, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨49478, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨164480, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295576, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩,
  .edge ⟨165016, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨165394, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨3234, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨147658, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨328472, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [264]⟩⟩,
  .edge ⟨197912, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨268840, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49738, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨164236, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨394508, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨329228, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨98956, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨198164, ⟨[(2,8), (4,8), (3,9), (4,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨99476, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨295316, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394004, ⟨[(2,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨296198, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨164614, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨147465, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨98501, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨49155, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨197189, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨328773, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278545, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨148229, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨279813, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨49541, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨98627, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨82307, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨296003, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨279683, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295121, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨328017, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨394313, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨3169, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨164041, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨83217, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨148099, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨149009, ⟨[(0,8), (4,8), (3,9), (4,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164419, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨393809, ⟨[(0,8), (4,8), (0,9), (3,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨4648, ⟨[(4,7), (5,7), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨280073, ⟨[(0,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨49801, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4177, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨8273, ⟨[(4,7), (5,7), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨2161, ⟨[(4,7), (5,7), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4258, ⟨[(4,7), (5,7), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨196937, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨82697, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Ag-JALllAGkNAB9BAAGVAAAMAA0TAAJHAAAIAAdFAAMRAABGAAUDAAPPAAAAAARhAABCAATfAABwAAAUAAWhAABCAAYjAADiAAcPAAbfAADQAAB2AABiAApDAAgPAAAAAAifAABwAAkjAADiAAoRAAnhAADSAAAyAACiAArjAADiAAzfAAuPAADQAAyRAAxhAADSAAAyAAACAAB2ABURAA3FAABGABDDAA6PAAAAAA8fAABwABCjAA_HAAAuABBhAADSAACoAACOABNHABGjAAAuABIhAADSABMPABLfAADQAACGAABSABTPABQfAADQABShAADSAACGAAAGABoPABXDAAAAABhHABajAAAuABghABdFAABCABffAADQAAC0AABQABjfAADQABnFABmhAABCAABuAAAEAB0HABrjAAAuABzhABuFAABCAByDABxfAABwAACOAAACAABQAB8DAB3fAABwAB7FAB6hAABCAAAUAAAEAAAGADjdACiFACBRAABOACDhAABCACTTACGHAABqACMDACJPAACKACLfAABwAAAUACOjAAAoACSPACRfAAAOAAB2AABiACZDACWPAACKACYfAABwAAAUACdHACcjAAAuAABQAChPACgfAAAOAABuAAAGAC8DAClPAACKACtHACoTAABqACqfAABwACsjAAAuAACOACvfAABwAC3TACyjAAAoAC2RAC1hAAAYAAAyAACiAC7RAC6hAAAYAACoAAAEADOHAC_TAABqADBjAAAuADJPADEfAAAOADIRADHhAAAYAACGAAC0ADNRADMhAAAYAABSAAACADaTADRjAAAoADZfADUPAAAOADYRADXhAAAYAAAyAAACAAB2ADiPADdfAAAOADhRADghAAAYAACGAAAEAAAGAFHHAEOTADnVAAAKAD5FADqRAAAEADyDADtPAAAGADvfAABwADxhAABCAAAUAD0hAABCAD4PAD3fAACQAAC6AADKAEDDAD8PAAAGAD-fAABwAECRAEBhAACaAABAAADGAENfAEGPAACQAEIZAABkAEMRAELhAACaAABAAAACAAC6AEuFAEfRAEYDAETPAAACAEVjAAAuAEXfAABwAACOAEajAAAuAEePAEdfAACuAAC6AADcAEhjAAAuAEpDAEmPAElhAABCAABQAEofAABwAACOAEtPAEshAABCAABQAADcAE8DAE3PAEyjAAAuAE2RAE1hAABeAABAAADCAE5jAAAuAE7fAABwAACOAE-jAAAuAFGPAFFfAFERAFDhAAAUAABAAADCAAC6AADcAF5FAFcRAFTDAFMPAAACAFOfAABwAFSTAFRjAACwAAC2AADoAFbjAFWTAACwAFaPAFZfAACuAAC6AAAGAAC2AFuDAFnPAFgVAAAQAFkTAFjjAAAwAAC2AFmhAABCAAD0AFpfAABwAFtTAFshAABCAAAUAADoAFwhAABCAF4TAF3jAF2PAF1fAACOAAC6AADKAAC2AAD0AGPDAGEPAGDjAF-TAAAwAGCRAGBhAABeAABAAAAEAAC2AGGfAABwAGOTAGNjAGMRAGLhAABQAABAAADGAAC2AADoAGbTAGajAGZfAGUPAACOAGYRAGXhAABQAABAAAACAAC6AAC2AGjPAGihAGhRAGgfAAAUAAC6AAAEAABAAAAGAI6FAHpRAHATAGpHAAAEAGxPAGsDAAACAGujAACwAGwfAACuAAB2AGzjAACwAG7DAG2fAABwAG6BAG5dAADAAAAOAADYAG_BAG-dAADAAACYAAAAAHSPAHDDAAACAHFfAACuAHNHAHIjAAAuAHMBAHLdAADAAAAoAADgAHRBAHQdAADAAACgAAAIAHgHAHVjAAAuAHXVAAAWAHfdAHaBAADAAHeDAHdfAABwAACOAAAAAAAoAHoDAHjfAABwAHnBAHmdAADAAAAOAAAIAAAGAHrhAABCAIlTAIEHAH5PAHwDAAAGAHyVAAAKAH0fAACQAH4BAH3dAADAAAAYAADIAH7VAAAKAIDdAH-BAADAAICDAIBfAABwAAAUAAAAAAAYAIcPAINDAIIjAAAwAIMBAILdAADAAAAYAADyAIXjAIQVAABEAIWdAITBAADAAIVfAACOAADIAAAYAIbBAIadAADAAAAYAADyAIgDAIffAABwAAAUAIkBAIjdAADAAAAYAAAAAI5jAIoHAAAuAI0DAIvPAIuBAItdAADAAAAYAAAIAIzdAIyBAADAAAAIAAAYAI4BAI3dAADAAAAYAAAIAABQAKGHAJnTAJMDAI_PAAAGAJBVAAAKAJDfAABwAJLdAJGBAADAAJKRAJJhAACaAAC4AABGAAAOAJOVAAAKAJePAJRfAACQAJZdAJUBAADAAJYRAJXhAACaAACGAABGAJdhAJcRAACaAACMAACGAJmBAJhdAADAAJlhAJkRAACaAAACAAB-AAAAAJpjAAAuAJ5DAJ2PAJtVAAAQAJ1dAJwBAADAAJ0RAJzhAABeAAC8AABGAAAoAJ4fAABwAACOAJ9BAJ8dAADAAAAoAKFPAKEfAKDhAKCRAAAUAABGAAC8AADgAAAAAKsDAKdPAKUTAKLjAAAwAKThAKORAABeAKSBAKRdAADAAABYAABGAAAyAKcBAKXdAADAAKbhAKaRAABeAAAEAAAqAAAIAKffAABwAKjBAKidAADAAAAOAKrTAKqjAKphAKoRAABQAABGAAC4AADYAAAIALYTALDjAK6PAKxfAACOAK5hAK0RAABQAK4BAK3dAADAAACMAABGAACGALCBAK9dAADAALBhALARAABQAAACAAB-AAAAALPdALGBAADAALOPALNhALMRALLfAAAUAAB2AABGAAAyAAAAALXPALWhALVfALURAAAUAABYAAB2AAAyAACYALkPALddALcBAADAAAAIALjRALihALhfAAAUAACgAAAqAAAEAAAGAUrVAPWDALpPAAAQANNNALsBAAAMAMOdALvfAAB4AL_TALyHAAAKAL4FAL1hAAAaAL3RAAAWAAAUAL6jAAAoAL-RAL9hAAAYAAAyAACiAMFFAMCRAAAWAMEhAAAaAAAUAMJHAMIjAABcAACOAMNRAMMhAAAYAACoAAAEAMsHAMRTAAAKAMfFAMURAAAWAMafAMXhAACGAMZjAAB2AABQAMehAMdjAAAyAACOAAAUAMnRAMmhAMjfAAByAMljAACcAACOAABAAMrfAMqjAAB2AADCAADGAM8FAMvRAAAWAM3TAM2jAMzfAACUAM1hAACqAAAUAAC2AM7fAM6hAACGAAD0AADoANMjANFTANAfAACUANERANDhAABQAABAAADGANLRANKfANJhAAByAABAAADoAAAEAAC2AOLTANQHAAAKANojANdRANUFAAAWANWfAACUANcdANZBAADeANbhAABQAAC4AAAOANffAACUANndANiBAADeANmFANlhAACqAAAUAABGAAAOAN0RANrFAAAWANzhANufAAByANyBANxdAADaAAAOAADYAAAyAOCfAN9BAN4dAAC6AN8FAN7hAACGAAAYAABYAOBFAOAhAACGAADyAABGAOKBAOJFAOIdAOHhAABAAAAUAAAOAACiAADYAOvRAOOFAAAWAOefAORhAAByAOZHAOUjAAB2AOYBAOXdAAC6AAAoAAC8AOdBAOcdAAC6AAAqAAAIAOoHAOnjAOmdAOjBAAC2AOlhAACcAAC4AAAOAACOAOuBAOtdAOshAADaAACoAAAOAAAIAPHHAO8fAOzjAAB2AO7dAO2BAAC6AO6FAO5hAACGAABQAABGAAAoAPGdAPFhAPEjAPBBAAC2APDFAAAyAABGAACOAAAUAAAOAPVBAPUFAPPdAPMfAAC6APOhAABAAAAUAPTfAPShAACGAAAYAAAOAAAEAAAIARiHAPZTAAAKAQTNAPcBAAAMAPyFAPfRAAAWAPldAPihAAAaAPkjAABcAABQAPtPAPsfAPphAACsAPrjAACSAABQAAC6APxhAPwjAAAyAADcAADKAQCdAP1jAABcAP9PAP4fAAAOAP8RAP7hAAAYAACGAAC0AQBRAQAhAAAYAABSAAACAQMPAQLfAQKhAQHRAAAUAQJjAACSAADCAABAAAC6AQSRAQRhAQQjAACcAADcAABAAAACAQxFAQWRAAAWAQmhAQZjAAAyAQhPAQgdAQdBAABAAQffAACsAADgAAAoAQlBAQkdAABAAAAoAAAAAQwdAQvjAQqBAAC2AQuPAQtfAACSAADIAAAAAABQAAAYARTBARCdAQ1jAAC2AQ9PAQ4fAAASAQ8RAQ7hAADaAACGAAC0ARBRARAhAADaAABSAAACARMPARLjARGfAACSARKRARJhAACcAACGAACMAAAoARShARRRARQjAACcAAAoAAACAAB-ARhPARgRARbfARYhAAAUARajAACSAAC8ARfhARejAACcAADgAACGAABGAAAAAS6BARlNAAAMASJFARoRAAAWAR8TARvjARsdAADeARuhAACqAAAYAR3PAR2fARzdAAASAR1hAACsAAAYAAB2AR7dAR6hAABAAABiAACYASIPASDdASAfAAASASChAABAAABuASHfASGhAACsAAAYAACgAAAGASrTASajASNdAADeASVPASQfAACOASURASThAABQAACGAACMASZRASYhAABQAAB-AAACASkPASjfASedAAASASiRAShhAAAUAAAyAABYAAB2ASqRASpdASohAADaAAAyAACYAAACAS5PAS4RASzdASwfAAASASyhAADaAACGAS3fAS2hAAAUAAAqAACgAAAEAAAGATwFAS9RAAAWATfTATOjATBhAACqATJPATEfAACOATINATHdAAAoAAC6AADIATNNATMdAAAoAADKAAAAATedATXNATShAAAaATWPATVfAAAOAAB2AABiATdPATcfATbhAACsAADyAAB2AAAAAAC2ATvNATodATjhAAAaATnPATmfAAAOAABuAAAGATuPATtfATshAACsAAD0AAC6AAAGAAAIAUaTAUHjAT-PAT1fAACOAT9dAT4NAAAoAT8RAT7hAABQAACGAABGAAC6AUGNAUBdAAAoAUFRAUEhAABQAABAAAACAAAAAUZdAUYfAURPAUMNAAAOAUQRAUPhAAAUAAAyAABGAUXRAUWNAUVhAAAYAAAyAAAAAAACAAB2AAC2AUqPAUpNAUoRAUjdAUgfAAAOAUihAAAYAACGAUnfAUmhAAAUAABAAAC6AAAEAAAIAAAGAbxNAW8BAVpTAUwHAAAIAVGDAUzPAAAAAVFfAU-RAU3FAABGAU5dAAC6AU7jAADgAU9hAADIAAAyAVAjAADgAVEFAVDhAACGAABgAACkAACCAVSFAVJRAABGAVRhAVMjAAC8AVQPAVPfAAC4AAB2AABaAABgAVgjAVbPAVWfAACOAVaRAVZhAABQAACGAACyAVfRAVehAABQAABsAAACAVoPAVnfAVmRAVlhAAAUAAAyAACkAAB2AABaAWNPAVsDAAAAAV8RAVvFAABGAV3HAV2jAVzfAADYAV1hAADyAACGAABEAV7fAV6hAAAUAACmAAB0AWGHAWFjAWAfAADYAWEFAWDhAAAyAABgAACyAABEAWMFAWLhAWKfAAC4AAB0AABgAAAEAWhRAWQFAABGAWaHAWZjAWUhAADyAWYDAWXfAAB2AACCAABsAABEAWgDAWffAWehAADIAACmAACCAAAGAW7jAWsHAWrfAWmDAAB2AWqFAWphAAAyAABgAAACAACCAW6DAW5fAW2LAW1FAWydAAC6AW0hAACGAABgAAAEAW4ZAADqAADkAACCAAAGAABEAZ4dAYTTAXoPAXPDAXCHAAAGAXIFAXFRAAACAXHhAAB-AABgAXKjAAAoAXORAXNhAAAYAAAyAACkAXdRAXYFAXTHAAAEAXVjAAAoAXXfAAAOAAB2AXafAAAOAXchAAAYAACGAXffAAAOAXnFAXmhAXjHAAAqAXljAAAoAAB2AABgAACyAX-RAXzFAXsHAAAEAXujAAAoAXyDAXxfAACMAACCAABaAX1hAAAYAX9DAX8fAX5HAACgAX7jAAAoAAAyAACCAABsAYKDAYJfAYCHAACgAYIhAYFFAACGAYHjAAAoAACkAABgAACCAYSFAYRhAYOHAAAqAYQjAAAoAABaAABgAAACAZNPAY0DAYnRAYYFAAACAYmjAYbHAACYAYjLAYefAAAOAYgZAACIAYihAAAYAACmAYlZAACIAADkAABEAYzjAYqHAACYAYwLAYvFAYuhAAB-AABgAAAEAYyZAACIAADkAABEAZARAY3fAAAOAY_HAY8FAY7jAABYAABEAY-hAAAYAACGAAB0AZKHAZJjAZIhAZFFAAAyAZHfAAAOAACyAABgAABEAZMfAAAOAAB0AZ3jAZiHAZZRAZSFAABYAZWDAZVfAAB2AACCAZYhAAAYAABsAZhfAZcDAAB2AZgFAZfhAAAyAABgAAACAACCAZ2DAZ1fAZqFAZnRAACMAZphAACGAABgAZwLAZvRAZuhAAAYAACmAAAEAZ0RAZzhAAAYAACmAAAEAACCAAAGAABEAbGTAanPAaMDAZ9HAAAGAaFFAaARAAACAaEjAaDhAABSAABgAAC2AaLjAaKRAaJhAABQAABAAADEAAC2AagFAaVRAaQHAAAEAaUjAaTfAACOAAC6AAC2AabHAaafAaZhAACoAABgAAC6AafjAaefAACOAAC6AAC2AamfAalRAakhAAAUAABAAADEAAC6Aa9RAa8DAaxFAasHAAAEAawjAavfAAC0AACCAAC2Aa3HAa2fAa1hAABuAABAAACCAa7jAa6hAABQAABAAAC2AADOAbFDAbEFAbDfAbChAACGAABgAACCAADEAADOAbwHAbvjAbcDAbTFAbQPAbNRAAACAbPhAAAyAABgAbSfAAB2AACCAbZPAbYRAbXhAABiAABAAADEAbbfAAB2AACCAbmFAblPAbiRAbhfAACiAAC6AbkhAAAyAABgAADOAbuPAbtRAbsfAbrhAAAUAABAAAC6AADEAADOAABEAADmAe3TAdmPAczRAcIDAb3FAAACAb5HAAAGAcBhAb8jAABQAcABAb_dAADKAAAsAADUAcHBAcGdAcFjAADcAAAyAAAsAAC-AcaFAcLHAAAEAcTjAcOfAACOAcSBAcRdAADCAAAsAADMAcZBAcYdAcXfAADGAAB2AAAsAADUAcmhAcdfAAAUAclBAciHAchdAAD0AAAsAckjAABQAAB2AADMAcyBActHAcsdAcrfAADoAACGAAAsAcxjAcwfAACOAACGAAAyAAC-AdJDAc2HAAAGAdAjAc_dAc6BAADcAc-FAc9hAABSAABgAABGAAAsAdIBAdHdAdGFAdFhAABAAABgAACkAAAsAADUAddfAdcdAdTHAdOBAADoAdSFAdRhAACoAABgAABGAdVjAACOAdbBAdaFAdZhAABAAABgAACkAADUAAAsAdlBAdkdAdjFAdihAABAAABgAACyAAAsAADMAecRAd9FAdqHAAAEAd0jAdzdAduBAADCAdyDAdxfAAC0AACCAAAAAAAsAd8DAd7BAd6dAd5fAAC6AACCAAAsAADUAABaAeRDAeQfAeHHAeChAABuAeGdAeFBAAC6AAC-AAAsAeLBAeKdAAC6AAAsAePhAeOjAABQAADUAAC-AACCAebBAeahAeXHAeWdAAD0AAAsAeZjAABQAABaAABsAAAAAeuDAetfAesdAehBAAC6AenHAemFAelhAACGAABgAABGAerFAeqhAACGAABgAABGAAAsAACCAe2BAe1FAe0dAezhAABAAABgAAAsAAACAAAAAftHAfsjAfRDAfOPAfFRAe-FAAACAfAhAABiAfEdAfDBAAC2AAC-AAAsAfNdAfIBAAC2AfMFAfLhAAAyAABgAABGAAAsAfQfAAB2AACCAffFAfedAfVBAAC2AfdPAfaRAfZfAACiAADMAfchAAAyAABgAAAAAAAsAfjBAfidAAC2AAAsAfrPAfqRAfphAfofAAAUAADMAAC-AABGAAAAAABEAg9jAgaDAgHFAgAPAfzRAAACAf7LAf6dAf5BAf4hAABAAABgAAAIAAAsAf_BAf-ZAACIAADkAAAIAgGdAgFBAgEfAAC6AACCAAAIAAAsAgZBAgYhAgTPAgQLAgPRAgOdAADKAAAsAAAEAgSZAACIAADkAgXdAgWfAAC6AACCAAAsAACmAAAIAg8fAg7BAg0FAgpLAgkRAgjPAgidAADGAAAsAAAGAgodAgnhAABAAABgAAAsAgzPAguRAgtZAABIAADkAgydAgxhAABAAABgAAAsAAAGAg6hAg5PAg4RAAAUAAAEAAAGAACmAAAIAAB0AABEA2YlAtTVAmONAjJTAiUHAhFjAABEAhpDAhIfAAB0AhKBAAAIAhSFAhNhAACmAhPPAAAGAhRRAAAEAAAUAheLAhVPAAAGAhbRAhYdAAAsAhahAABgAABAAhdZAADkAABIAhkRAhhdAAAsAhjhAABgAABAAhmPAAAGAhodAAAsAADGAh9FAhsBAAAIAhuhAACmAh0PAhxdAAAsAhzfAACCAAC6Ah4LAh3ZAADkAACIAh6RAAAEAh8dAAAsAADKAiFPAiAdAAAsAiCBAAAIAiEfAACCAAC6AiTRAiMLAiJBAAAIAiLZAADkAACIAiOdAAAsAiQBAAAIAiShAABgAABAAAACAiWjAABEAiyDAilFAiiBAibPAAAAAidRAABGAifhAAC-AihfAADMAAAUAikdAAAsAAC2AindAAAsAixBAiqPAAAAAiuRAithAABgAAAyAiwfAADMAACiAAC2Ai2PAi1fAACCAAB2AjARAi5dAAAsAi_BAi8FAABGAi-hAABgAAAyAAC2AjIFAjHhAjEdAAAsAjGBAAC-AAC2AABiAAACAkbPAjmRAjVDAjOBAAAAAjQFAAACAjSdAAAsAjUhAABgAABAAjXfAACCAjZdAAAsAjlBAjgHAjdFAABGAjfhAABgAACGAjiFAABGAjkhAABgAACGAAC6AkGFAjzDAjqBAAAAAjshAABsAjwHAjvjAABaAABQAjydAAAsAAD0Aj1fAACCAj_HAj8BAj5hAAC-Aj7jAADUAABQAj-dAAAsAAC6AkFhAkCdAAAsAkEBAAC-AAC6AABuAkaHAkRjAkKDAABaAkMBAADUAkOdAAAsAkQfAACCAAC6AkTdAAAsAkZBAkWDAAAAAkYfAACCAAC0AADCAAAEAlPRAk6DAknfAkgBAADMAkidAAAsAkkFAACyAkmhAABgAABAAkpdAAAsAkzHAkyjAktBAADUAkvFAACkAkxhAABgAABAAACOAk5BAk2FAABGAk4hAABgAACoAADoAlOHAlFjAk-BAADUAlAdAAAsAlCFAACkAlEhAABgAABAAlHdAAAsAlNBAlKFAABGAlMhAABgAABSAADcAAAGAl7DAlqFAlfhAlUBAAC-AlaHAlXjAAAyAlZfAACGAACOAlcdAAAsAlefAACGAADoAlpfAliBAADMAlmHAlljAAB2AABQAlodAAAsAAD0AAAUAl6HAlzjAluBAADUAlwdAAAsAlyfAAB2AADGAl5fAl2BAADMAl4dAAAsAADCAACOAAAEAmNFAmMHAmFhAmABAAC-AmCdAAAsAmEjAAAyAADcAmLjAmIBAADUAmKdAAAsAADKAABQAAAGAAACArEBAoJdAm8TAmTHAADmAmVjAABEAmpDAmgFAmZPAADOAmbRAADEAmdfAAC6AmfhAABAAAAUAmiPAADOAmmRAmlhAABgAAAyAmofAAC6AACiAmzFAmuPAmtfAACCAAB2AmwRAADEAmyhAABAAABiAm3PAm2fAACCAAB2Am7RAm6hAABgAAAyAAACAncPAnHRAnADAADOAnCFAADEAnEfAACCAnGhAABgAACGAnJDAADOAnVFAnQHAnNjAAC2AnPhAABAAABQAnSfAACCAnUhAABAAABuAnbHAnYjAAC2AnafAACCAAC0AAAEAn4DAnlFAngfAAC6AniRAADEAnkhAABAAAAUAnxRAnsHAnpjAAC2AnrfAAC6AACOAnufAAC6AnwhAABgAACoAn3HAn0jAAC2An2fAAC6AACOAAAEAoIHAoBFAn8jAAC2An-RAADEAoAhAABAAABQAoHRAoEjAAC2AoGhAABgAABSAAACAAAGApvTAo2PAoNjAABEAojHAoQDAAAGAoSfAACCAoeFAoZLAoWRAAAEAoYhAACmAAAYAobRAAAEAodhAACmAAAYAoiRAohhAABgAACGAACMAotRAomfAACCAosDAopFAAACAorhAABgAAAyAAB2Ao1FAoyDAoxhAABsAAAYAo0fAACCAAB2AABYApQDApFRAo8HAo7fAAB0AAAOAo-jAABEApAhAABgApEFApDfAACyAAAOAAAyApPfApIHAAB0ApMFApLhAACGAAAYApOjAABEAABYAAAOApeRApTjAABEApdHApYLApXZAADkAACIApaFAAAEApchAABgAAB-AACYApuFAphjAABEAptHApmLAplZAADkAACIApsfAprZApqhAACmAAAYAACIAAAOAACYAAACAqbPAqGRAp7DAp0FAAACAp2hAABgAp6HAp5jAABaAAAoAAAqAp9fAACCAqFHAqAhAABgAqEFAqDjAACkAAAoAACGAACgAqSFAqRhAqKDAABsAqMfAACCAqQHAqPjAAAyAAAoAACgAAAYAqaHAqZjAqWDAABaAqYfAACCAACMAAAoAAAEAq1DAqoRAqnfAqgFAACyAqihAABgAqmHAqljAAB2AAAoAAAqAAAOAquFAqtfAqshAACGAAAYAAAOAq0HAqzjAqyfAAB2AAAOAAAoAAAEArDHAq-FAq9jAq6RAACkAq8hAAAyAAAYAAAoArCRArBhAABgAAB-AAACAAAGAsYTAr1PAriRArJjAABEArZHArMDAAAGArOfAACCArSLArRZAADkAADqArUFAAAEArYdArXhAABgAACGAAC6ArbfAACCArhDAreFAAACArghAABgAAAyAAB2Ar0FArrHArmDAAAGArofAACCArqhAACmAADIArtjAABEArzhArwDAABsAryfAACCAAB2AADyAABGAsXDAsIRAr_HAr6FAAAEAr8hAABgAr-fAAB0AAC4AsBjAABEAsHfAsEFAACyAsGhAABgAAAyAADYAsWFAsPHAsMfAAB0AsOhAACmAAAUAsRjAABEAsVfAsUhAACGAADyAADYAABGAAAAAtSHAs9DAsyFAsljAsePAABaAsgfAAB2AsiRAACkAskhAAAyAAAUAsrPAsoRAAACAsqhAABsAABQAsxfAsuRAACyAswhAACGAABQAACOAs8RAs1hAABgAs7jAs4PAABaAs6fAAB2AAC4AAC8AABGAtRPAtAfAACCAtIRAtHjAtEFAACkAtGhAABgAACGAADgAtQFAtPdAtOjAtNhAAAyAADIAADgAAC6AABGAAAAAAAIAypDAweHAvHBAuSFAtpTAtaPAAAGAtcNAAAIAteRAAAEAtkdAthfAAC6AtjhAABAAAAUAtofAtnhAACGAAAYAAAOAt9jAtsdAAC2AtufAAB2At2PAtxRAAACAtzNAAAAAt1hAAAyAAAYAt8NAt5RAABGAt7hAAAyAAAUAAAOAuHPAuANAAAAAuGdAuDRAAACAuFhAABAAABQAAAoAuRfAuKdAAC6AuQNAuNRAABGAuPhAACGAABQAAAoAACOAvGRAulTAuWNAAAIAuedAuZPAAAGAubfAAC6AudhAAD0AACsAukhAuhPAAAGAujfAABuAAAOAAAaAu3jAuodAAC2AuwNAurPAAAAAutfAAB2AuvhAADyAACsAu2hAuzPAABiAu1fAAB2AAAOAAAaAvFhAu-PAu7NAAAAAu9dAADKAAAoAvEfAvBNAADIAvDdAAC6AAAoAACOAACqAAAWAwdNAv6FAvZTAvMPAAAGAvORAAAEAvUdAvRfAACgAvThAAAqAAAUAvYfAvXhAACGAADaAAASAvrjAviPAvdRAAACAvfdAACYAvhhAAAyAADaAvkfAAB2AvqdAvnRAABYAvphAAAyAAAUAAASAv5dAvyPAvvRAAACAvxhAAB-AABQAv4fAv1RAACMAv3hAACGAABQAACOAADeAwcRAwJTAv-PAAAGAwEdAwBfAACgAwDhAAAYAACsAwIfAwHhAABuAABAAAASAwXjAwQPAwNdAACYAwPhAABiAABAAwSfAAB2AwWdAwVhAAAYAACsAAASAwbdAwahAAAYAACqAADeAAAWAAAMAyoTAxvNAxSFAwxBAwkPAAAAAwmRAABGAwsfAwphAACGAwrjAADgAACcAwwhAwvjAAC8AACSAAAUAxDdAw6PAw1hAAB-Aw3RAAACAw5jAAAoAACcAw8jAAAoAxCfAw_RAACMAxBhAACGAACcAACSAxRjAxKPAxHRAAACAxJhAABSAADaAxQfAxNRAAC0AxPhAACGAADaAAASAAC2AxuRAxfhAxWdAAAYAxYjAABQAxeBAxbPAAAAAxdfAADIAACSAAC2AxtjAxmPAxjBAAAAAxldAAAoAABAAxodAAAoAxsBAxrfAADgAACsAABAAAAyAAAWAynBAySFAyDdAx6PAx1RAAACAx3hAABAAx5jAADcAACcAx8fAAC6Ax-hAABAAyCRAyBjAADCAACSAAAUAyRjAyKPAyHRAAACAyJhAABSAAAYAyQfAyNRAAC0AyPhAACGAAAYAAAOAABcAymRAyhdAyaPAyXhAADKAyZjAADcAAAyAycfAAC6AyghAyfjAABQAACSAACsAylhAykjAABQAABcAAAaAAAWAAAMAAAKA2XPA00NAz3TAzURAy9HAywBAAAIAyyFAAAEAy4dAy1fAAAOAy3hAAAYAACGAy8fAy7hAAAUAABAAAC6AzJfAzAdAAAOAzChAAAUAzEjAACOAzIBAzHFAABGAAAyAAC2AzTjAzMdAAAoAzSBAzPFAABGAzRhAABQAACGAAC6AAB2Az2FAznfAzeHAzZBAAAIAzbdAAAOAzdhAACoAADaAzgjAACOAzidAAAOAzmBAzlhAAC4AACcAAC2Az1hAzuHAzrBAAAIAztdAAAqAAC6Az0jAzxBAAC8AzzdAAAoAAC6AAB2AAByAAAWA0zHA0cjA0RRA0EfAz9BAADYAz_FAACiA0BdAAAOA0DhAAAUAABAA0KBA0HFAABGA0JhAADyAACGA0QdA0NFAABYA0PhAAAYAACGAAC6A0bFA0UhAAAyA0afA0XBAADYA0ZdAAAOAADaAAByAAAWA0oRA0nfA0gdAAAOA0mBA0jFAABGA0lhAAAUAACqAADeAACUA0yFA0xfA0sdAAAOA0wBA0vhAAC4AABQAADeAACUAAAWAAAKA2WBA11dA1YHA1JFA06jAAC2A1CTA09RAAAEA0_fAADoA1BhAABAAAByA1IfA1FRAADGA1HhAABAAABQAACUA1XRA1QTA1NfAADoA1PhAAD0AACGA1SjAAC2A1WfA1VhAAAUAACqAACUAAAWA10TA1nFA1gRA1dfAADGA1fjAADCAAB2A1ihAABAA1mfA1ljAACOAACcAAByA1zRA1ufA1rhAAAUA1tjAACOAAAyA1yhA1xjAABQAAB2AACGAAAWAAAKA2VfA2GTA2BFA1-HA17RAAAEA19hAACoAAAYA2AjAACOAABcA2FRA2EhAAAUAAAaAAAWA2UHA2PFA2OjA2LRAACiA2NhAAAyAAAYAAAoA2ThA2SRAAAUAAAWAAAaAAAKAAB4AAAMAAAQA7aNA5FFA36HA3VDA2qTA2fPAAAGA2ndA2iRAAAEA2khAAAqA2mfAACgAAAUA2pBAAAIAADAA3AjA21dA2uPAACYA2whAAAyA2yfAAB2A20RAABYAAAUA2_BA24PAAAAA26hAAAyA28RAABGA2-fAAB2AAAUAADAA3KPA3DBAAAAA3JdA3GhAAB-A3IRAAACAABQAADAA3UfA3NhAACGA3TRA3QBAABGA3SdAACMAADAAABQAACOA3lPA3kfA3hBA3aTAAAIA3cjAADYA3ehAAC4A3gRAABGAABQA3jdAAAOAADAAABwA3vTA3oBAAAIA3udA3rhAAAqA3tRAAAEAABeAADAA35jA3yhAAAyA34RA31BAABGA33dAABYAADAAABeAAAwA4aTA4ZjA4KDA4HBA4APAAAAA4CfAADgA4EhAAC8A4GRAABGAAAUA4JdAAAoAADAA4OPA4NfAACOAABwA4YVA4RdAAAoA4XBA4URAABGA4WhAAC8AABeAADAAAAQAAAuA42DA41VA4mPA4fBAAAAA4ldA4ihAAB-A4kRAAACAACaAADAA40fA4tdA4qhAACGA4sRAACMAACaA4zBA4wRAABGA4yhAACGAACaAADAAACQAAAKA5EPA5DVA5CfA47dAAAOA5BBA4-RAABGA5AhAAC4AACaAADAAABwAAAKAAAGA6XRA6WhA5dTA5KjAABQA5cHA5RDA5OBAAAIA5QdAAAYAADAA5XPA5UdAAAYA5WBAAAIAADAA5ZBAAAIA5bdAAAYAADAAAAuA5_HA5oPA5lDA5iBAAAAA5kdAAAYAADAA5nfAAAUAABwA54DA5vjA5sBAADyA5udAAAYAADAA53VA5ydAAAYA52BA51fAADIAACOAADAAABEA5-jA57BAADyA59dAAAYAADAAAAwA6LPA6KVA6DdAAAYA6JBA6GDAAAAA6IfAAAUAABwAADAAAAKA6VDA6UVA6TfA6QBAADIA6SdAAAYAADAAACQAAAKAAAGAABCA7BTA6wPA6jHA6cDAAAGA6ifA6fBAAAIA6hdAAAOAADAAABwA6vjA6uVA6ndAAAoA6tBA6qDAAAAA6sfAACOAABwAADAAAAWAAAuA7ADA6_fA64HA61BAAAIA63dAACgAADAA6-jA67BAADgA69dAAAoAADAAAAuAACuAAACA7ZHA7SPA7RjA7KDA7HBAAAAA7JdAACYAADAA7QfA7NBAADYA7PdAAAOAADAAABwAACwA7YDA7XjA7WfAAB2AACuAACwAAACAAAEBACBA-ddA86HA8JFA70DA7pTA7iPAAAGA7khAABAA7mRAAAEA7ofAAC6AAAUA7rjAAC2A7tfAAC6A7zPA7wRAAACA7yhAABAAABQAACOA8APA7_fA74TAADoA76jAAC2A78RAADGA7-hAABAAABQAABwA8CjAAC2A8ITA8FRAAAEA8HhAABAAABeAAAwA8nRA8WDA8VhA8OTAAD0A8QjAAC2A8SPAADKA8UfAAC6AACOAABCA8ePA8dfA8aTAADoA8chAAAUAABCAABwA8mVA8jTA8ihAAD0AABCA8ljAAC2AAAwAAAQA8xDA8qjAAC2A8wTA8tPAAAGA8vfAAC6AACuAACwA85PA84fA81TAADoA83jAAC2AACwAABwAAACA90TA9VFA9IDA9HjA9APAADcA9CfAAC6A9ERAADCA9GhAABAAAAUAAAuA9OPA9NjA9MfAACOAABwAAAuA9UjA9RRAADCA9ThAABAAABeAAAuA9lRA9kjA9dDA9aPAADcA9chAABQAABCA9hPA9gfAACOAABwA9jhAABQAABCAAAuA9tDA9sjA9pPAADcA9rfAAC6AACuAAAuA9zPA9yjA9xfAACOAABwAAAuAAACA-cVA-LFA-CDA95fAAC6A-BPA-AZA99RAAACA9_hAABAAACaAABkAACQA-KPA-JfA-GRAADGA-IhAABAAACaAABwAAAGA-bRA-UDA-ThA-QPAADKA-SfAAC6AACQAABCA-aPA-ZfA-YhAAAUAABCAABwAAAGAAAEAAAKA_fFA_GDA-1HA-qTA-jPAAAGA-pfA-mRAAAEA-ohAACGAAAYAAAOA-0jA-tfAAB2A-zPA-wRAAACA-yhAAAyAAAYAAAOAAAoA_FTA_EjA-9PA-6RAAACA-8hAABSAAAYA_DfA_ARAAC0A_ChAACGAAAYAAAOAAAuAABqA_ePA_XHA_WfA_PTA_MRAAAEA_OhAACoAAAYA_VjA_SRAACiA_UhAAAyAAAYAAAoAABwA_dTA_cfA_bjAACOAAAuAABwAABqAACKBABRBAAhA_xTA_sDA_pHA_mPAAAGA_ofAABuAAAOA_rjAABQAAAuA_wPA_vfAAAUAABwAACKA__HA_6DA_5jA_2PAABiA_4fAAB2AAAOAAAoA_-PA_9fAAAUAABwAACKAABqAABCAABOBB6VBBNTBAuRBAbPBAQHBAJDAAAGBAPfBAMFAAAEBAOhAAAUAABCAABwBAajBAThAABQBAZFBAWDAAACBAYfAACOAABwAABCAAAuBAtDBAkHBAjfBAgFAAAEBAihAABuAABCAADQBAsjBAnhAABQBArFBAqfAAC0AADQAABCAAAuAAAABBMFBBBDBA4HBAzPAAAGBA3fBA2hAACGAADSAADQBBAjBA_hBA8PAABSBA-fAACGAADQAADSAAAuBBLPBBKfBBFjAACOBBJHBBIhAACoAADSAAAuAABwAAAAAABGBB5HBBmFBBbDBBajBBTfAAB2BBZPBBWRAAACBBYhAAAyAADSAADQAADiBBlPBBkfBBjjBBgRAACiBBihAAAyAADSAADiAABwAAAABB4RBBxDBBwhBBvjBBsPAABiBBufAAB2AADQAADiAABCBB3PBB2hBB1fAAAUAABwAABCAAAAAABGAAAIAAAM"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 9), (4, 6, 10), (4, 7, 8), (4, 7, 9), (4, 7, 10), (5, 6, 9), (5, 6, 10), (5, 7, 8), (5, 7, 9), (5, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00065
