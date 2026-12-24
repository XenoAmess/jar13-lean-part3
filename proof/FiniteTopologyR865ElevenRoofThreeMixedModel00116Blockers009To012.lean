module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[1560, 262680, 195, 390, 325, 780, 585, 24672, 1105, 393240, 41120, 49344, 98688, 99988, 164480, 262737, 147465, 262802, 50833, 132364, 49155, 557696, 295552, 147788, 196620, 82508, 183441, 395540, 444561, 328204, 50321, 53393, 409617, 49541, 166016, 164992, 81925, 328448, 197376, 197888, 163850, 24739, 541315, 279171, 1682, 6290, 1050770, 82307, 458772, 1050648, 49801, 1572888, 278545, 1064977, 51337, 540681, 1973760, 197652, 296064, 1812, 1300, 2316, 24869, 279813, 426002, 4372, 164882, 25129, 279049, 650, 6168, 3096, 25649, 83217, 98310, 1170, 2121, 26665, 84233, 74016, 328960, 279683, 164614, 262932, 165126, 2186, 4242, 4632, 82697, 86289, 148497, 148229, 295434, 589836, 528652, 296198, 1081362, 557066, 294930, 786456, 1081748, 557452, 295316, 1114132, 102548, 100492, 99476, 98956, 327700, 148032, 98501, 82240, 149568, 148544, 164041, 541248, 279104, 426193, 395345, 4177, 459089, 397385, 196937, 279616, 1065170, 540874, 278738, 53330, 51274, 50258, 296003, 1081553, 557257, 295121, 86100, 84044, 83028, 102674, 100618, 99602, 98627, 73894, 197254, 1114449, 590153, 328017, 73829, 197189, 82118, 328838, 41059, 164419, 1065300, 541004, 1114514, 590218, 328082, 49738, 99082, 198725, 197701, 164236, 49478, 1082890, 1083008, 590592, 132234, 328261, 328773, 278868, 147658, 197002]


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 21) fixedMasks 536 0 := by
  exact ColourTree.checkMasks_sound (.pivot 18 (.leaf 1) (.pivot 10 (.leaf 0) (.pivot 7 (.pivot 1 (.leaf 69) (.pivot 15 (.pivot 14 (.pivot 0 (.leaf 50) (.pivot 2 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 107) (.leaf 80))) (.pivot 6 (.leaf 11) (.pivot 16 (.pivot 8 (.leaf 12) (.leaf 4)) (.leaf 168))))) (.pivot 2 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 107) (.leaf 80))) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 36)) (.leaf 63))) (.leaf 123)))) (.pivot 8 (.pivot 2 (.leaf 5) (.pivot 0 (.pivot 14 (.pivot 16 (.leaf 88) (.leaf 74)) (.pivot 6 (.leaf 6) (.leaf 123))) (.pivot 6 (.pivot 14 (.pivot 16 (.leaf 111) (.leaf 74)) (.leaf 20)) (.leaf 130)))) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 2 (.pivot 16 (.pivot 14 (.leaf 25) (.leaf 20)) (.leaf 80)) (.leaf 95))) (.pivot 14 (.pivot 0 (.pivot 16 (.pivot 2 (.leaf 36) (.leaf 95)) (.leaf 80)) (.leaf 130)) (.leaf 123)))))) (.pivot 6 (.pivot 8 (.pivot 14 (.pivot 2 (.leaf 5) (.pivot 0 (.leaf 6) (.pivot 15 (.pivot 1 (.leaf 157) (.pivot 16 (.leaf 111) (.leaf 149))) (.leaf 58)))) (.pivot 0 (.leaf 6) (.pivot 2 (.leaf 5) (.pivot 15 (.pivot 1 (.pivot 16 (.leaf 158) (.leaf 36)) (.leaf 81)) (.leaf 58))))) (.pivot 15 (.pivot 14 (.pivot 1 (.leaf 157) (.pivot 16 (.pivot 2 (.leaf 25) (.leaf 3)) (.leaf 80))) (.pivot 0 (.leaf 6) (.pivot 1 (.pivot 16 (.pivot 2 (.leaf 74) (.leaf 63)) (.leaf 80)) (.leaf 81)))) (.leaf 58))) (.pivot 14 (.pivot 0 (.pivot 8 (.pivot 16 (.leaf 88) (.pivot 2 (.leaf 5) (.pivot 15 (.pivot 1 (.leaf 20) (.leaf 149)) (.leaf 58)))) (.pivot 15 (.pivot 1 (.leaf 20) (.pivot 16 (.pivot 2 (.leaf 36) (.leaf 3)) (.leaf 80))) (.leaf 58))) (.pivot 15 (.pivot 2 (.pivot 8 (.leaf 5) (.pivot 16 (.pivot 1 (.leaf 74) (.leaf 2)) (.leaf 80))) (.pivot 16 (.pivot 1 (.pivot 8 (.leaf 158) (.leaf 4)) (.leaf 2)) (.leaf 168))) (.leaf 58))) (.leaf 123)))))) 536 0 (by decide +kernel)
theorem forces_000164 : MaskForcesClause (m := 21) fixedMasks 154 512 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 14 (.pivot 0 (.leaf 20) (.pivot 6 (.leaf 11) (.pivot 16 (.pivot 2 (.leaf 74) (.pivot 8 (.leaf 12) (.leaf 4))) (.pivot 17 (.leaf 40) (.pivot 2 (.pivot 8 (.leaf 3) (.leaf 38)) (.leaf 147)))))) (.pivot 17 (.leaf 40) (.pivot 16 (.pivot 8 (.leaf 12) (.pivot 6 (.pivot 0 (.leaf 2) (.pivot 2 (.leaf 74) (.leaf 91))) (.leaf 109))) (.pivot 6 (.pivot 8 (.pivot 0 (.leaf 2) (.pivot 2 (.leaf 3) (.leaf 36))) (.leaf 38)) (.leaf 109))))) (.pivot 14 (.pivot 6 (.pivot 0 (.leaf 2) (.pivot 16 (.pivot 2 (.leaf 148) (.pivot 11 (.leaf 85) (.pivot 8 (.leaf 111) (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 126) (.pivot 19 (.leaf 125) (.pivot 12 (.leaf 86) (.pivot 17 (.leaf 170) (.pivot 20 (.leaf 124) (.leaf 56)))))))))) (.pivot 8 (.pivot 2 (.leaf 3) (.pivot 11 (.leaf 85) (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 126) (.pivot 19 (.leaf 125) (.pivot 12 (.leaf 86) (.pivot 17 (.leaf 170) (.pivot 20 (.leaf 124) (.leaf 56))))))))) (.pivot 17 (.leaf 170) (.leaf 38))))) (.pivot 0 (.pivot 16 (.pivot 8 (.leaf 47) (.pivot 17 (.leaf 16) (.pivot 11 (.leaf 85) (.pivot 2 (.leaf 36) (.pivot 18 (.leaf 52) (.pivot 19 (.leaf 55) (.pivot 10 (.leaf 75) (.pivot 12 (.leaf 86) (.pivot 20 (.leaf 53) (.leaf 56)))))))))) (.pivot 10 (.leaf 75) (.pivot 8 (.pivot 11 (.leaf 85) (.pivot 18 (.leaf 52) (.pivot 2 (.leaf 3) (.pivot 19 (.leaf 55) (.pivot 12 (.leaf 86) (.pivot 17 (.leaf 16) (.pivot 20 (.leaf 53) (.leaf 56)))))))) (.pivot 18 (.leaf 52) (.leaf 37))))) (.pivot 16 (.pivot 2 (.pivot 8 (.leaf 3) (.pivot 11 (.leaf 85) (.pivot 17 (.leaf 24) (.pivot 18 (.leaf 108) (.pivot 19 (.leaf 93) (.pivot 10 (.leaf 75) (.pivot 12 (.leaf 86) (.pivot 20 (.leaf 103) (.leaf 56))))))))) (.pivot 8 (.pivot 11 (.leaf 85) (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 156) (.pivot 19 (.leaf 155) (.pivot 12 (.leaf 86) (.pivot 17 (.leaf 171) (.pivot 20 (.leaf 154) (.leaf 56)))))))) (.leaf 4))) (.pivot 8 (.pivot 2 (.leaf 3) (.pivot 11 (.leaf 85) (.pivot 17 (.pivot 18 (.leaf 9) (.leaf 167)) (.leaf 147)))) (.pivot 11 (.leaf 85) (.pivot 17 (.pivot 18 (.leaf 9) (.leaf 37)) (.leaf 38))))))) (.pivot 6 (.pivot 8 (.pivot 16 (.pivot 2 (.leaf 3) (.pivot 0 (.leaf 2) (.pivot 11 (.leaf 85) (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 156) (.pivot 19 (.leaf 155) (.pivot 12 (.leaf 86) (.pivot 17 (.leaf 171) (.pivot 20 (.leaf 154) (.leaf 56)))))))))) (.pivot 11 (.leaf 85) (.pivot 2 (.leaf 3) (.pivot 0 (.leaf 2) (.leaf 36))))) (.pivot 16 (.pivot 11 (.leaf 85) (.pivot 2 (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 108) (.pivot 0 (.leaf 2) (.pivot 19 (.leaf 93) (.pivot 12 (.leaf 86) (.pivot 17 (.leaf 24) (.pivot 20 (.leaf 103) (.leaf 56)))))))) (.pivot 0 (.leaf 2) (.pivot 10 (.leaf 75) (.pivot 18 (.pivot 17 (.leaf 9) (.leaf 91)) (.leaf 63)))))) (.pivot 11 (.leaf 85) (.pivot 10 (.leaf 75) (.pivot 18 (.pivot 17 (.leaf 9) (.leaf 38)) (.leaf 37)))))) (.pivot 16 (.pivot 17 (.pivot 2 (.leaf 24) (.pivot 8 (.leaf 171) (.pivot 11 (.leaf 85) (.pivot 18 (.leaf 9) (.leaf 116))))) (.leaf 109)) (.pivot 8 (.pivot 11 (.leaf 85) (.pivot 17 (.pivot 2 (.leaf 3) (.pivot 18 (.leaf 9) (.leaf 116))) (.leaf 109))) (.leaf 111)))))) 154 512 (by decide +kernel)
theorem forces_000433 : MaskForcesClause (m := 21) fixedMasks 152 514 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 14 (.pivot 6 (.pivot 15 (.leaf 11) (.pivot 16 (.pivot 2 (.leaf 36) (.pivot 8 (.leaf 111) (.pivot 17 (.leaf 16) (.leaf 82)))) (.pivot 17 (.leaf 16) (.pivot 8 (.pivot 2 (.leaf 4) (.leaf 74)) (.leaf 38))))) (.pivot 2 (.pivot 16 (.leaf 36) (.pivot 8 (.pivot 15 (.leaf 33) (.pivot 10 (.leaf 60) (.pivot 18 (.leaf 52) (.pivot 11 (.leaf 61) (.pivot 19 (.leaf 55) (.pivot 12 (.leaf 65) (.pivot 17 (.leaf 16) (.pivot 20 (.leaf 53) (.leaf 56))))))))) (.pivot 17 (.leaf 16) (.leaf 38)))) (.pivot 17 (.leaf 16) (.pivot 15 (.pivot 11 (.leaf 54) (.pivot 8 (.pivot 10 (.leaf 30) (.pivot 19 (.leaf 55) (.pivot 12 (.leaf 31) (.pivot 18 (.leaf 52) (.pivot 20 (.leaf 53) (.leaf 56)))))) (.pivot 16 (.pivot 18 (.leaf 52) (.pivot 19 (.leaf 55) (.pivot 10 (.leaf 30) (.pivot 12 (.leaf 31) (.pivot 20 (.leaf 53) (.leaf 56)))))) (.leaf 38)))) (.pivot 8 (.pivot 16 (.pivot 11 (.leaf 78) (.pivot 18 (.leaf 52) (.pivot 19 (.leaf 55) (.pivot 10 (.leaf 73) (.pivot 12 (.leaf 89) (.pivot 20 (.leaf 53) (.leaf 56))))))) (.leaf 74)) (.leaf 82)))))) (.pivot 6 (.pivot 15 (.pivot 16 (.pivot 2 (.leaf 110) (.pivot 17 (.leaf 114) (.pivot 8 (.leaf 12) (.pivot 11 (.leaf 76) (.pivot 18 (.leaf 133) (.pivot 19 (.leaf 132) (.pivot 10 (.leaf 8) (.pivot 12 (.leaf 119) (.pivot 20 (.leaf 131) (.leaf 56)))))))))) (.pivot 8 (.pivot 2 (.leaf 4) (.pivot 17 (.leaf 114) (.pivot 11 (.leaf 76) (.pivot 18 (.leaf 133) (.pivot 19 (.leaf 132) (.pivot 10 (.leaf 8) (.pivot 12 (.leaf 119) (.pivot 20 (.leaf 131) (.leaf 56))))))))) (.pivot 17 (.leaf 114) (.leaf 38)))) (.pivot 16 (.pivot 2 (.pivot 8 (.leaf 4) (.pivot 17 (.leaf 24) (.pivot 11 (.leaf 76) (.pivot 18 (.leaf 108) (.pivot 19 (.leaf 93) (.pivot 10 (.leaf 8) (.pivot 12 (.leaf 119) (.pivot 20 (.leaf 103) (.leaf 56))))))))) (.pivot 8 (.pivot 18 (.leaf 145) (.pivot 11 (.leaf 76) (.pivot 10 (.leaf 8) (.pivot 19 (.leaf 144) (.pivot 12 (.leaf 119) (.pivot 17 (.leaf 122) (.pivot 20 (.leaf 143) (.leaf 56)))))))) (.pivot 11 (.leaf 76) (.pivot 17 (.pivot 18 (.leaf 9) (.pivot 10 (.leaf 8) (.leaf 95))) (.leaf 82))))) (.pivot 8 (.pivot 2 (.leaf 4) (.leaf 74)) (.pivot 17 (.pivot 18 (.leaf 9) (.leaf 37)) (.leaf 38))))) (.pivot 17 (.pivot 2 (.pivot 16 (.leaf 24) (.pivot 8 (.pivot 18 (.leaf 9) (.leaf 116)) (.leaf 111))) (.pivot 18 (.leaf 9) (.leaf 116))) (.leaf 109)))) (.pivot 2 (.pivot 8 (.pivot 15 (.pivot 16 (.leaf 12) (.pivot 17 (.leaf 161) (.pivot 19 (.leaf 101) (.pivot 6 (.pivot 11 (.leaf 61) (.pivot 14 (.leaf 11) (.pivot 10 (.leaf 60) (.pivot 12 (.leaf 65) (.pivot 18 (.leaf 102) (.pivot 20 (.leaf 100) (.leaf 56))))))) (.pivot 14 (.pivot 11 (.leaf 61) (.pivot 10 (.leaf 60) (.pivot 12 (.leaf 65) (.pivot 18 (.leaf 102) (.pivot 20 (.leaf 100) (.leaf 56)))))) (.leaf 109)))))) (.pivot 6 (.pivot 14 (.pivot 16 (.leaf 111) (.pivot 11 (.leaf 61) (.pivot 10 (.leaf 60) (.pivot 19 (.leaf 153) (.pivot 17 (.leaf 23) (.pivot 12 (.leaf 65) (.pivot 18 (.leaf 169) (.pivot 20 (.leaf 152) (.leaf 56))))))))) (.leaf 20)) (.pivot 17 (.pivot 10 (.leaf 19) (.pivot 18 (.leaf 9) (.leaf 130))) (.leaf 151)))) (.pivot 16 (.pivot 17 (.leaf 24) (.pivot 6 (.pivot 14 (.pivot 11 (.leaf 135) (.pivot 15 (.leaf 11) (.pivot 18 (.leaf 108) (.pivot 19 (.leaf 93) (.pivot 10 (.leaf 136) (.pivot 12 (.leaf 134) (.pivot 20 (.leaf 103) (.leaf 56)))))))) (.pivot 15 (.pivot 11 (.leaf 105) (.pivot 18 (.leaf 108) (.pivot 19 (.leaf 93) (.pivot 10 (.leaf 106) (.pivot 12 (.leaf 104) (.pivot 20 (.leaf 103) (.leaf 56))))))) (.leaf 20))) (.pivot 14 (.pivot 15 (.pivot 11 (.leaf 105) (.pivot 18 (.leaf 108) (.pivot 19 (.leaf 93) (.pivot 10 (.leaf 106) (.pivot 12 (.leaf 104) (.pivot 20 (.leaf 103) (.leaf 56))))))) (.leaf 151)) (.leaf 109)))) (.pivot 17 (.pivot 18 (.leaf 9) (.leaf 37)) (.leaf 38)))) (.pivot 6 (.pivot 14 (.pivot 15 (.leaf 11) (.pivot 17 (.pivot 10 (.leaf 113) (.pivot 18 (.leaf 9) (.pivot 8 (.pivot 16 (.leaf 111) (.leaf 74)) (.leaf 95)))) (.pivot 8 (.pivot 16 (.leaf 111) (.leaf 74)) (.leaf 82)))) (.pivot 15 (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 36)) (.pivot 17 (.pivot 18 (.leaf 9) (.pivot 16 (.pivot 10 (.leaf 35) (.leaf 63)) (.leaf 36))) (.leaf 91))) (.leaf 20))) (.pivot 16 (.pivot 14 (.pivot 15 (.pivot 8 (.leaf 12) (.leaf 4)) (.pivot 8 (.pivot 10 (.pivot 17 (.leaf 39) (.leaf 151)) (.pivot 18 (.pivot 17 (.leaf 9) (.leaf 151)) (.leaf 130))) (.leaf 4))) (.pivot 17 (.pivot 15 (.pivot 18 (.leaf 9) (.leaf 116)) (.leaf 20)) (.leaf 109))) (.pivot 17 (.pivot 18 (.leaf 9) (.leaf 167)) (.leaf 147)))))) 152 514 (by decide +kernel)
theorem forces_000163 : MaskForcesClause (m := 21) fixedMasks 152 512 := by
  exact mask_tree_join 1 forces_000164 forces_000433
theorem forces_000816 : MaskForcesClause (m := 21) fixedMasks 24 640 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 1 (.pivot 17 (.leaf 40) (.pivot 14 (.pivot 16 (.pivot 0 (.leaf 20) (.pivot 2 (.leaf 74) (.pivot 6 (.pivot 11 (.leaf 128) (.pivot 8 (.leaf 111) (.pivot 18 (.leaf 98) (.pivot 19 (.leaf 97) (.pivot 10 (.leaf 129) (.pivot 12 (.leaf 127) (.pivot 20 (.leaf 96) (.leaf 56)))))))) (.pivot 8 (.pivot 11 (.leaf 138) (.pivot 18 (.leaf 98) (.pivot 19 (.leaf 97) (.pivot 10 (.leaf 139) (.pivot 12 (.leaf 137) (.pivot 20 (.leaf 96) (.leaf 56))))))) (.leaf 4))))) (.pivot 8 (.pivot 6 (.pivot 0 (.leaf 20) (.pivot 2 (.leaf 162) (.pivot 11 (.leaf 128) (.pivot 18 (.leaf 98) (.pivot 19 (.leaf 97) (.pivot 10 (.leaf 129) (.pivot 12 (.leaf 127) (.pivot 20 (.leaf 96) (.leaf 56))))))))) (.pivot 0 (.leaf 20) (.pivot 2 (.pivot 11 (.leaf 61) (.pivot 19 (.leaf 97) (.pivot 10 (.leaf 60) (.pivot 12 (.leaf 65) (.pivot 18 (.leaf 98) (.pivot 20 (.leaf 96) (.leaf 56))))))) (.leaf 147)))) (.leaf 38))) (.pivot 6 (.pivot 8 (.pivot 16 (.pivot 0 (.leaf 140) (.pivot 2 (.leaf 74) (.pivot 11 (.leaf 138) (.pivot 18 (.leaf 98) (.pivot 19 (.leaf 97) (.pivot 10 (.leaf 139) (.pivot 12 (.leaf 137) (.pivot 20 (.leaf 96) (.leaf 56))))))))) (.pivot 0 (.pivot 11 (.leaf 76) (.pivot 2 (.leaf 4) (.pivot 18 (.leaf 98) (.pivot 19 (.leaf 97) (.pivot 10 (.leaf 8) (.pivot 12 (.leaf 119) (.pivot 20 (.leaf 96) (.leaf 56)))))))) (.pivot 2 (.pivot 11 (.leaf 61) (.pivot 19 (.leaf 97) (.pivot 10 (.leaf 60) (.pivot 12 (.leaf 65) (.pivot 18 (.leaf 98) (.pivot 20 (.leaf 96) (.leaf 56))))))) (.leaf 36)))) (.pivot 16 (.pivot 2 (.leaf 74) (.pivot 0 (.pivot 11 (.leaf 76) (.pivot 18 (.leaf 98) (.pivot 19 (.leaf 97) (.pivot 10 (.leaf 8) (.pivot 12 (.leaf 119) (.pivot 20 (.leaf 96) (.leaf 56))))))) (.leaf 91))) (.leaf 38))) (.leaf 109)))) (.pivot 0 (.pivot 14 (.pivot 16 (.pivot 2 (.leaf 36) (.pivot 8 (.pivot 6 (.leaf 111) (.pivot 10 (.leaf 73) (.pivot 18 (.leaf 52) (.pivot 11 (.leaf 78) (.pivot 19 (.leaf 55) (.pivot 12 (.leaf 89) (.pivot 17 (.leaf 16) (.pivot 20 (.leaf 53) (.leaf 56))))))))) (.leaf 3))) (.pivot 17 (.leaf 16) (.pivot 8 (.pivot 2 (.pivot 6 (.leaf 4) (.pivot 11 (.leaf 61) (.pivot 19 (.leaf 55) (.pivot 10 (.leaf 60) (.pivot 12 (.leaf 65) (.pivot 18 (.leaf 52) (.pivot 20 (.leaf 53) (.leaf 56)))))))) (.leaf 142)) (.leaf 38)))) (.pivot 6 (.pivot 16 (.pivot 2 (.pivot 8 (.leaf 4) (.pivot 17 (.leaf 24) (.pivot 11 (.leaf 76) (.pivot 18 (.leaf 108) (.pivot 19 (.leaf 93) (.pivot 10 (.leaf 8) (.pivot 12 (.leaf 119) (.pivot 20 (.leaf 103) (.leaf 56))))))))) (.pivot 8 (.pivot 18 (.leaf 145) (.pivot 11 (.leaf 76) (.pivot 10 (.leaf 8) (.pivot 19 (.leaf 144) (.pivot 12 (.leaf 119) (.pivot 17 (.leaf 122) (.pivot 20 (.leaf 143) (.leaf 56)))))))) (.leaf 3))) (.pivot 8 (.pivot 2 (.leaf 4) (.pivot 11 (.leaf 76) (.pivot 17 (.pivot 18 (.leaf 9) (.pivot 10 (.leaf 8) (.leaf 149))) (.leaf 142)))) (.pivot 18 (.pivot 17 (.leaf 9) (.leaf 38)) (.leaf 37)))) (.pivot 16 (.pivot 2 (.pivot 17 (.leaf 24) (.leaf 109)) (.pivot 17 (.pivot 18 (.leaf 9) (.leaf 116)) (.leaf 109))) (.pivot 8 (.pivot 2 (.pivot 11 (.leaf 61) (.pivot 17 (.pivot 18 (.leaf 9) (.leaf 116)) (.leaf 109))) (.leaf 148)) (.leaf 111))))) (.pivot 2 (.pivot 16 (.pivot 14 (.pivot 6 (.pivot 8 (.leaf 111) (.pivot 17 (.leaf 24) (.pivot 11 (.leaf 135) (.pivot 18 (.leaf 108) (.pivot 19 (.leaf 93) (.pivot 10 (.leaf 136) (.pivot 12 (.leaf 134) (.pivot 20 (.leaf 103) (.leaf 56))))))))) (.leaf 2)) (.pivot 18 (.leaf 108) (.leaf 43))) (.pivot 8 (.pivot 14 (.pivot 6 (.pivot 11 (.leaf 61) (.pivot 10 (.leaf 60) (.pivot 19 (.leaf 153) (.pivot 17 (.leaf 23) (.pivot 12 (.leaf 65) (.pivot 18 (.leaf 169) (.pivot 20 (.leaf 152) (.leaf 56)))))))) (.leaf 2)) (.pivot 18 (.pivot 19 (.leaf 99) (.leaf 42)) (.leaf 43))) (.pivot 14 (.pivot 18 (.pivot 17 (.leaf 9) (.leaf 38)) (.leaf 37)) (.leaf 47)))) (.pivot 14 (.pivot 6 (.pivot 8 (.pivot 16 (.leaf 111) (.pivot 17 (.pivot 10 (.leaf 113) (.pivot 18 (.leaf 9) (.leaf 149))) (.leaf 142))) (.leaf 3)) (.leaf 2)) (.pivot 6 (.pivot 8 (.pivot 18 (.pivot 16 (.pivot 19 (.leaf 99) (.leaf 42)) (.leaf 36)) (.leaf 43)) (.leaf 3)) (.leaf 2)))))) (.pivot 17 (.pivot 18 (.leaf 9) (.leaf 22)) (.leaf 14))) 24 640 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000164
#print axioms forces_000433
#print axioms forces_000163
#print axioms forces_000816

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000162 : MaskForcesClause (m := 21) fixedMasks 24 512 := by
  exact mask_tree_join 7 forces_000163 forces_000816
theorem forces_000002 : MaskForcesClause (m := 21) fixedMasks 24 0 := by
  exact mask_tree_join 9 forces_000003 forces_000162
theorem forces_001173 : MaskForcesClause (m := 21) fixedMasks 146 8 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 0 (.pivot 14 (.leaf 20) (.pivot 6 (.leaf 2) (.pivot 2 (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 98) (.leaf 123))) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 17 (.leaf 14) (.leaf 113))) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 25)) (.leaf 5)))))) (.pivot 2 (.pivot 16 (.leaf 74) (.pivot 8 (.leaf 3) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 18 (.leaf 17) (.leaf 80))) (.pivot 14 (.pivot 6 (.leaf 11) (.leaf 6)) (.leaf 88))))) (.pivot 9 (.pivot 17 (.leaf 14) (.pivot 16 (.pivot 8 (.leaf 12) (.pivot 14 (.pivot 6 (.leaf 11) (.leaf 4)) (.leaf 16))) (.leaf 24))) (.pivot 6 (.pivot 14 (.leaf 11) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 36)) (.leaf 5))) (.leaf 6))))) (.pivot 0 (.pivot 14 (.pivot 6 (.leaf 2) (.pivot 2 (.pivot 8 (.leaf 3) (.pivot 16 (.leaf 36) (.pivot 18 (.leaf 52) (.pivot 10 (.leaf 75) (.leaf 80))))) (.pivot 18 (.leaf 52) (.pivot 8 (.pivot 16 (.leaf 47) (.pivot 10 (.leaf 75) (.pivot 9 (.pivot 19 (.leaf 42) (.leaf 93)) (.leaf 29)))) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 16 (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 19 (.leaf 42) (.leaf 94))) (.leaf 61)) (.leaf 80))) (.leaf 5)))))) (.pivot 6 (.leaf 2) (.pivot 2 (.pivot 8 (.leaf 3) (.pivot 16 (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 108) (.leaf 123))) (.leaf 111))) (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 18 (.leaf 17) (.leaf 123))) (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 156) (.leaf 116)))) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 17 (.pivot 18 (.leaf 17) (.leaf 123)) (.leaf 24))) (.leaf 135))) (.leaf 25))) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 17 (.pivot 16 (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 18 (.leaf 17) (.leaf 123))) (.leaf 61)) (.leaf 111)) (.leaf 19))) (.leaf 5)))))) (.pivot 2 (.pivot 8 (.leaf 3) (.pivot 16 (.pivot 14 (.pivot 6 (.leaf 148) (.pivot 18 (.leaf 108) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 17 (.leaf 142) (.leaf 121))) (.leaf 76))) (.leaf 6)))) (.pivot 18 (.leaf 108) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 17 (.leaf 142) (.leaf 16))) (.leaf 68)))) (.pivot 14 (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 18 (.leaf 17) (.leaf 80))) (.pivot 10 (.leaf 75) (.pivot 18 (.leaf 126) (.leaf 37)))) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 17 (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 18 (.leaf 17) (.leaf 80))) (.leaf 76)) (.leaf 39))) (.leaf 6))) (.pivot 9 (.pivot 6 (.pivot 10 (.leaf 44) (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 17 (.pivot 18 (.leaf 17) (.leaf 80)) (.leaf 16))) (.leaf 78))) (.leaf 111)) (.leaf 88))))) (.pivot 6 (.pivot 14 (.pivot 9 (.pivot 18 (.leaf 17) (.pivot 10 (.leaf 44) (.pivot 8 (.pivot 16 (.leaf 111) (.pivot 17 (.leaf 109) (.leaf 24))) (.pivot 17 (.leaf 109) (.leaf 19))))) (.pivot 8 (.pivot 16 (.leaf 111) (.pivot 18 (.leaf 126) (.leaf 29))) (.leaf 5))) (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 18 (.leaf 17) (.pivot 10 (.leaf 44) (.pivot 17 (.leaf 38) (.leaf 16)))) (.pivot 18 (.leaf 156) (.leaf 68))) (.leaf 36)) (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 16 (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 17 (.pivot 18 (.leaf 17) (.leaf 63)) (.leaf 16))) (.leaf 61)) (.leaf 36))) (.leaf 5)))) (.pivot 16 (.pivot 8 (.pivot 9 (.pivot 18 (.leaf 17) (.pivot 10 (.leaf 44) (.pivot 14 (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 17 (.leaf 38) (.leaf 121))) (.leaf 76)) (.leaf 123)))) (.leaf 6)) (.leaf 4)) (.pivot 14 (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 44) (.pivot 17 (.pivot 11 (.pivot 12 (.leaf 45) (.pivot 18 (.leaf 17) (.leaf 168))) (.leaf 76)) (.leaf 24))) (.leaf 6)) (.leaf 4)) (.leaf 36))))))) 146 8 (by decide +kernel)
theorem forces_001482 : MaskForcesClause (m := 21) fixedMasks 18 136 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 2 (.pivot 0 (.pivot 6 (.pivot 14 (.leaf 20) (.pivot 16 (.leaf 74) (.pivot 8 (.leaf 4) (.pivot 18 (.leaf 98) (.pivot 10 (.leaf 8) (.leaf 80)))))) (.pivot 14 (.leaf 20) (.pivot 16 (.leaf 74) (.pivot 8 (.pivot 10 (.leaf 60) (.pivot 18 (.leaf 98) (.leaf 123))) (.leaf 111))))) (.pivot 8 (.pivot 16 (.leaf 74) (.pivot 14 (.pivot 6 (.leaf 162) (.pivot 10 (.leaf 60) (.pivot 18 (.leaf 98) (.pivot 9 (.pivot 12 (.leaf 65) (.pivot 17 (.leaf 82) (.leaf 121))) (.leaf 6))))) (.pivot 17 (.pivot 18 (.leaf 64) (.pivot 9 (.leaf 82) (.leaf 68))) (.leaf 16)))) (.pivot 16 (.leaf 74) (.pivot 14 (.pivot 6 (.pivot 10 (.leaf 129) (.pivot 18 (.leaf 98) (.leaf 80))) (.pivot 17 (.pivot 18 (.leaf 64) (.pivot 9 (.pivot 10 (.leaf 66) (.leaf 80)) (.leaf 6))) (.leaf 122))) (.pivot 6 (.pivot 9 (.pivot 17 (.pivot 18 (.leaf 64) (.pivot 10 (.leaf 66) (.leaf 80))) (.leaf 16)) (.leaf 88)) (.leaf 111)))))) (.pivot 0 (.pivot 14 (.leaf 20) (.pivot 6 (.pivot 8 (.pivot 16 (.leaf 140) (.pivot 18 (.leaf 98) (.pivot 17 (.pivot 9 (.leaf 151) (.leaf 29)) (.leaf 24)))) (.pivot 18 (.leaf 98) (.pivot 16 (.pivot 10 (.leaf 8) (.pivot 9 (.pivot 17 (.leaf 151) (.leaf 19)) (.leaf 5))) (.pivot 9 (.pivot 10 (.leaf 8) (.leaf 80)) (.leaf 5))))) (.pivot 8 (.pivot 16 (.pivot 10 (.leaf 139) (.pivot 18 (.leaf 98) (.leaf 123))) (.pivot 17 (.pivot 18 (.leaf 64) (.pivot 9 (.pivot 10 (.leaf 66) (.leaf 123)) (.leaf 25))) (.leaf 24))) (.pivot 17 (.pivot 18 (.leaf 64) (.pivot 16 (.pivot 9 (.pivot 10 (.leaf 66) (.leaf 123)) (.leaf 5)) (.leaf 111))) (.leaf 23))))) (.pivot 6 (.pivot 14 (.pivot 17 (.pivot 10 (.leaf 66) (.pivot 9 (.leaf 109) (.pivot 8 (.pivot 16 (.leaf 111) (.pivot 18 (.leaf 64) (.leaf 29))) (.leaf 5)))) (.pivot 8 (.pivot 16 (.leaf 111) (.leaf 24)) (.pivot 16 (.pivot 10 (.leaf 129) (.leaf 19)) (.leaf 24)))) (.pivot 8 (.pivot 16 (.pivot 17 (.pivot 10 (.leaf 39) (.pivot 18 (.leaf 64) (.pivot 9 (.leaf 38) (.leaf 68)))) (.leaf 16)) (.leaf 36)) (.pivot 16 (.pivot 17 (.pivot 18 (.leaf 64) (.pivot 9 (.pivot 10 (.leaf 66) (.leaf 63)) (.leaf 5))) (.leaf 16)) (.leaf 36)))) (.pivot 16 (.pivot 8 (.pivot 9 (.pivot 17 (.leaf 38) (.pivot 18 (.leaf 37) (.pivot 14 (.pivot 12 (.leaf 137) (.leaf 121)) (.leaf 16)))) (.leaf 6)) (.leaf 4)) (.pivot 14 (.pivot 17 (.pivot 18 (.leaf 64) (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 66) (.leaf 168)) (.leaf 6)) (.leaf 4))) (.leaf 24)) (.leaf 36)))))) (.pivot 2 (.pivot 0 (.pivot 6 (.pivot 16 (.pivot 18 (.leaf 108) (.pivot 10 (.leaf 8) (.leaf 58))) (.pivot 8 (.leaf 4) (.leaf 12))) (.pivot 14 (.pivot 16 (.leaf 36) (.pivot 8 (.pivot 10 (.leaf 60) (.pivot 18 (.leaf 52) (.leaf 58))) (.leaf 12))) (.leaf 11))) (.pivot 14 (.pivot 6 (.pivot 8 (.pivot 9 (.pivot 18 (.leaf 83) (.pivot 10 (.leaf 59) (.leaf 58))) (.pivot 10 (.leaf 60) (.pivot 18 (.leaf 169) (.leaf 22)))) (.pivot 16 (.pivot 17 (.pivot 10 (.leaf 57) (.pivot 18 (.leaf 48) (.leaf 58))) (.pivot 9 (.pivot 10 (.leaf 136) (.leaf 35)) (.leaf 14))) (.leaf 12))) (.pivot 17 (.pivot 16 (.pivot 18 (.leaf 48) (.pivot 9 (.pivot 8 (.leaf 38) (.pivot 10 (.leaf 57) (.leaf 58))) (.leaf 6))) (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 59) (.pivot 18 (.leaf 83) (.leaf 58))) (.leaf 6)) (.leaf 12))) (.leaf 114))) (.pivot 9 (.pivot 8 (.pivot 17 (.pivot 16 (.leaf 38) (.pivot 10 (.leaf 59) (.pivot 18 (.leaf 83) (.leaf 58)))) (.leaf 16)) (.pivot 16 (.pivot 17 (.pivot 18 (.leaf 48) (.pivot 6 (.pivot 10 (.leaf 57) (.leaf 58)) (.leaf 11))) (.leaf 16)) (.leaf 12))) (.leaf 50)))) (.pivot 0 (.pivot 8 (.pivot 16 (.pivot 6 (.pivot 18 (.leaf 145) (.pivot 10 (.leaf 8) (.leaf 58))) (.pivot 14 (.pivot 10 (.leaf 73) (.pivot 9 (.pivot 18 (.leaf 37) (.leaf 58)) (.pivot 18 (.leaf 52) (.leaf 22)))) (.leaf 11))) (.pivot 9 (.pivot 6 (.pivot 14 (.pivot 17 (.leaf 109) (.leaf 24)) (.pivot 17 (.pivot 18 (.leaf 15) (.pivot 10 (.leaf 8) (.leaf 58))) (.leaf 24))) (.pivot 14 (.pivot 17 (.pivot 18 (.leaf 32) (.pivot 10 (.leaf 90) (.leaf 58))) (.leaf 24)) (.leaf 11))) (.leaf 107))) (.pivot 17 (.pivot 14 (.pivot 9 (.pivot 6 (.leaf 109) (.pivot 18 (.leaf 32) (.pivot 10 (.leaf 90) (.leaf 58)))) (.leaf 5)) (.pivot 6 (.pivot 9 (.pivot 16 (.pivot 18 (.leaf 15) (.pivot 10 (.leaf 8) (.leaf 58))) (.leaf 12)) (.leaf 5)) (.leaf 11))) (.leaf 161))) (.pivot 6 (.pivot 14 (.pivot 9 (.pivot 17 (.leaf 109) (.pivot 8 (.pivot 16 (.leaf 111) (.leaf 24)) (.leaf 161))) (.pivot 8 (.pivot 16 (.leaf 111) (.leaf 107)) (.leaf 5))) (.pivot 8 (.pivot 9 (.pivot 16 (.pivot 17 (.leaf 38) (.leaf 16)) (.leaf 36)) (.leaf 50)) (.leaf 33))) (.pivot 14 (.pivot 16 (.pivot 8 (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 114)) (.leaf 6)) (.leaf 4)) (.leaf 110)) (.leaf 11)))))) 18 136 (by decide +kernel)
theorem forces_001172 : MaskForcesClause (m := 21) fixedMasks 18 8 := by
  exact mask_tree_join 7 forces_001173 forces_001482

#print axioms forces_000162
#print axioms forces_000002
#print axioms forces_001173
#print axioms forces_001482
#print axioms forces_001172

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001885 : MaskForcesClause (m := 21) fixedMasks 16 10 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 2 (.pivot 6 (.pivot 16 (.pivot 14 (.leaf 36) (.pivot 18 (.leaf 108) (.pivot 15 (.pivot 7 (.leaf 110) (.pivot 8 (.leaf 4) (.pivot 10 (.leaf 8) (.pivot 17 (.pivot 9 (.leaf 147) (.leaf 69)) (.leaf 166))))) (.pivot 17 (.pivot 10 (.leaf 8) (.pivot 9 (.leaf 147) (.leaf 92))) (.leaf 40))))) (.pivot 8 (.leaf 4) (.pivot 15 (.pivot 7 (.pivot 14 (.leaf 11) (.pivot 18 (.leaf 133) (.pivot 9 (.pivot 10 (.leaf 8) (.leaf 80)) (.leaf 37)))) (.pivot 17 (.pivot 14 (.pivot 18 (.leaf 32) (.pivot 10 (.leaf 8) (.leaf 80))) (.pivot 9 (.pivot 18 (.leaf 15) (.pivot 10 (.leaf 8) (.leaf 80))) (.leaf 69))) (.leaf 171))) (.pivot 9 (.pivot 17 (.pivot 14 (.leaf 109) (.pivot 7 (.pivot 18 (.leaf 15) (.pivot 10 (.leaf 8) (.leaf 80))) (.leaf 12))) (.leaf 40)) (.leaf 158))))) (.pivot 14 (.pivot 8 (.pivot 16 (.leaf 36) (.pivot 15 (.pivot 7 (.leaf 33) (.pivot 10 (.leaf 60) (.pivot 17 (.pivot 18 (.leaf 32) (.pivot 9 (.leaf 91) (.leaf 69))) (.leaf 166)))) (.pivot 10 (.leaf 60) (.pivot 7 (.pivot 18 (.leaf 52) (.pivot 9 (.pivot 17 (.leaf 91) (.leaf 40)) (.leaf 92))) (.pivot 17 (.pivot 9 (.leaf 91) (.leaf 69)) (.leaf 35)))))) (.pivot 16 (.leaf 36) (.pivot 15 (.pivot 7 (.pivot 10 (.leaf 30) (.pivot 18 (.leaf 52) (.leaf 80))) (.pivot 17 (.pivot 18 (.leaf 32) (.pivot 9 (.pivot 10 (.leaf 90) (.leaf 80)) (.leaf 37))) (.leaf 171))) (.pivot 7 (.pivot 9 (.pivot 17 (.pivot 18 (.leaf 32) (.pivot 10 (.leaf 90) (.leaf 80))) (.leaf 40)) (.leaf 158)) (.leaf 12))))) (.pivot 15 (.pivot 7 (.pivot 16 (.pivot 10 (.leaf 106) (.pivot 18 (.leaf 108) (.leaf 123))) (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 59) (.pivot 18 (.leaf 22) (.leaf 123))) (.pivot 17 (.pivot 18 (.leaf 102) (.leaf 116)) (.leaf 109))) (.leaf 111))) (.pivot 17 (.pivot 16 (.pivot 18 (.leaf 48) (.pivot 9 (.pivot 8 (.leaf 38) (.pivot 10 (.leaf 57) (.leaf 123))) (.leaf 69))) (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 59) (.pivot 18 (.leaf 83) (.leaf 123))) (.leaf 69)) (.leaf 111))) (.leaf 170))) (.pivot 9 (.pivot 8 (.pivot 17 (.pivot 16 (.leaf 38) (.pivot 10 (.leaf 59) (.pivot 18 (.leaf 83) (.leaf 123)))) (.leaf 40)) (.pivot 7 (.pivot 16 (.pivot 17 (.pivot 18 (.leaf 48) (.pivot 10 (.leaf 57) (.leaf 123))) (.leaf 40)) (.leaf 111)) (.leaf 11))) (.leaf 157))))) (.pivot 15 (.pivot 7 (.pivot 14 (.pivot 6 (.leaf 11) (.pivot 10 (.leaf 30) (.pivot 8 (.pivot 16 (.leaf 12) (.pivot 17 (.pivot 18 (.leaf 32) (.pivot 9 (.leaf 14) (.leaf 29))) (.leaf 24))) (.pivot 17 (.pivot 18 (.leaf 32) (.pivot 9 (.leaf 14) (.leaf 5))) (.leaf 19))))) (.pivot 6 (.pivot 18 (.leaf 133) (.pivot 8 (.pivot 16 (.leaf 12) (.pivot 17 (.pivot 9 (.leaf 14) (.leaf 29)) (.leaf 24))) (.pivot 9 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 14) (.leaf 19))) (.leaf 5)))) (.pivot 9 (.pivot 17 (.leaf 14) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 24)) (.leaf 23))) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 25)) (.leaf 5))))) (.pivot 8 (.pivot 16 (.pivot 6 (.pivot 14 (.leaf 111) (.pivot 18 (.leaf 145) (.pivot 9 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 38) (.leaf 166))) (.leaf 69)))) (.pivot 14 (.pivot 10 (.leaf 73) (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 166)) (.leaf 69))) (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 170)) (.leaf 69)))) (.pivot 14 (.pivot 17 (.pivot 18 (.leaf 32) (.pivot 10 (.leaf 90) (.leaf 149))) (.leaf 24)) (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 8) (.pivot 17 (.pivot 18 (.leaf 15) (.leaf 149)) (.leaf 24))) (.leaf 69)) (.leaf 148)))) (.leaf 3))) (.pivot 8 (.pivot 16 (.pivot 6 (.pivot 18 (.leaf 145) (.pivot 9 (.pivot 14 (.leaf 111) (.pivot 17 (.leaf 38) (.leaf 40))) (.leaf 92))) (.pivot 14 (.pivot 17 (.pivot 10 (.leaf 39) (.pivot 9 (.leaf 38) (.pivot 18 (.leaf 32) (.leaf 92)))) (.leaf 40)) (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 40)) (.leaf 157)))) (.leaf 74)) (.pivot 7 (.pivot 16 (.pivot 14 (.pivot 17 (.pivot 18 (.leaf 32) (.pivot 10 (.leaf 90) (.leaf 95))) (.leaf 40)) (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 8) (.pivot 17 (.pivot 18 (.leaf 15) (.leaf 95)) (.leaf 19))) (.leaf 5)) (.leaf 162))) (.leaf 74)) (.leaf 3))))) (.pivot 2 (.pivot 14 (.pivot 6 (.pivot 8 (.pivot 16 (.leaf 111) (.pivot 9 (.pivot 18 (.leaf 83) (.pivot 10 (.leaf 59) (.pivot 7 (.pivot 15 (.leaf 11) (.pivot 17 (.leaf 109) (.leaf 40))) (.pivot 17 (.leaf 109) (.leaf 166))))) (.pivot 7 (.pivot 15 (.leaf 11) (.pivot 18 (.leaf 169) (.leaf 92))) (.leaf 69)))) (.pivot 16 (.pivot 17 (.pivot 10 (.leaf 57) (.pivot 9 (.leaf 109) (.pivot 7 (.pivot 15 (.leaf 11) (.pivot 18 (.leaf 48) (.leaf 92))) (.leaf 69)))) (.pivot 15 (.pivot 7 (.leaf 11) (.pivot 10 (.leaf 136) (.leaf 166))) (.leaf 40))) (.pivot 9 (.pivot 17 (.leaf 109) (.pivot 7 (.pivot 15 (.leaf 11) (.leaf 40)) (.leaf 171))) (.pivot 15 (.pivot 7 (.leaf 11) (.leaf 69)) (.leaf 158))))) (.pivot 15 (.pivot 7 (.pivot 16 (.pivot 8 (.leaf 12) (.pivot 9 (.pivot 10 (.leaf 13) (.pivot 18 (.leaf 22) (.pivot 17 (.leaf 14) (.pivot 12 (.leaf 104) (.leaf 121))))) (.leaf 6))) (.pivot 8 (.pivot 9 (.pivot 18 (.leaf 22) (.pivot 10 (.leaf 59) (.pivot 17 (.leaf 14) (.pivot 12 (.leaf 65) (.leaf 121))))) (.leaf 6)) (.pivot 9 (.pivot 17 (.leaf 14) (.leaf 122)) (.leaf 6)))) (.leaf 2)) (.pivot 7 (.pivot 8 (.pivot 9 (.pivot 16 (.pivot 18 (.leaf 37) (.pivot 10 (.leaf 59) (.leaf 130))) (.pivot 10 (.leaf 59) (.pivot 18 (.leaf 83) (.leaf 130)))) (.leaf 6)) (.pivot 16 (.pivot 17 (.pivot 18 (.leaf 48) (.pivot 9 (.pivot 10 (.leaf 57) (.leaf 130)) (.leaf 6))) (.leaf 40)) (.leaf 140))) (.leaf 2)))) (.pivot 7 (.pivot 15 (.pivot 9 (.pivot 8 (.pivot 16 (.leaf 12) (.pivot 18 (.leaf 22) (.pivot 10 (.leaf 59) (.pivot 17 (.leaf 14) (.leaf 16))))) (.pivot 16 (.pivot 17 (.leaf 14) (.leaf 16)) (.pivot 17 (.leaf 14) (.leaf 16)))) (.pivot 16 (.pivot 18 (.leaf 108) (.leaf 68)) (.pivot 8 (.pivot 6 (.pivot 18 (.leaf 102) (.leaf 68)) (.leaf 6)) (.leaf 88)))) (.leaf 20)) (.pivot 15 (.pivot 6 (.pivot 9 (.pivot 8 (.pivot 10 (.leaf 59) (.pivot 18 (.leaf 83) (.leaf 81))) (.pivot 16 (.pivot 17 (.pivot 18 (.leaf 48) (.pivot 10 (.leaf 57) (.leaf 81))) (.leaf 16)) (.leaf 47))) (.leaf 69)) (.leaf 2)) (.leaf 20)))) (.pivot 14 (.pivot 6 (.pivot 15 (.pivot 7 (.leaf 11) (.pivot 8 (.pivot 16 (.leaf 111) (.pivot 9 (.pivot 17 (.leaf 109) (.leaf 24)) (.leaf 69))) (.leaf 3))) (.pivot 9 (.pivot 17 (.leaf 109) (.leaf 40)) (.pivot 7 (.pivot 8 (.pivot 16 (.leaf 111) (.leaf 74)) (.leaf 5)) (.leaf 69)))) (.pivot 16 (.pivot 8 (.pivot 7 (.pivot 15 (.leaf 12) (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 40)) (.leaf 6))) (.leaf 2)) (.leaf 4)) (.pivot 8 (.pivot 15 (.pivot 7 (.pivot 9 (.pivot 17 (.leaf 14) (.leaf 24)) (.leaf 6)) (.leaf 2)) (.leaf 74)) (.leaf 4)))) (.pivot 6 (.pivot 7 (.pivot 15 (.pivot 9 (.pivot 17 (.leaf 14) (.leaf 16)) (.pivot 8 (.pivot 16 (.leaf 12) (.leaf 36)) (.leaf 5))) (.leaf 20)) (.pivot 15 (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 16)) (.leaf 69)) (.leaf 36)) (.leaf 3)) (.leaf 20))) (.pivot 16 (.pivot 15 (.pivot 7 (.pivot 8 (.leaf 12) (.leaf 4)) (.leaf 2)) (.leaf 20)) (.leaf 36)))))) 16 10 (by decide +kernel)
theorem forces_001171 : MaskForcesClause (m := 21) fixedMasks 16 8 := by
  exact mask_tree_join 1 forces_001172 forces_001885
theorem forces_000001 : MaskForcesClause (m := 21) fixedMasks 16 0 := by
  exact mask_tree_join 3 forces_000002 forces_001171
theorem forces_002488 : MaskForcesClause (m := 21) fixedMasks 10 16 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 2 (.pivot 14 (.pivot 6 (.pivot 16 (.leaf 36) (.pivot 15 (.leaf 20) (.pivot 7 (.leaf 2) (.pivot 8 (.leaf 4) (.leaf 12))))) (.pivot 7 (.pivot 15 (.leaf 20) (.pivot 8 (.leaf 3) (.pivot 16 (.leaf 36) (.pivot 9 (.leaf 69) (.pivot 17 (.leaf 16) (.leaf 38)))))) (.pivot 15 (.leaf 20) (.pivot 9 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 36) (.leaf 12))) (.pivot 17 (.leaf 16) (.leaf 14)))))) (.pivot 6 (.pivot 16 (.pivot 8 (.leaf 4) (.pivot 15 (.leaf 74) (.pivot 7 (.leaf 2) (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 24) (.leaf 14)))))) (.pivot 8 (.leaf 4) (.pivot 7 (.leaf 2) (.pivot 15 (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 40) (.leaf 38))) (.leaf 12))))) (.pivot 15 (.pivot 9 (.pivot 7 (.leaf 69) (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 74) (.leaf 111)))) (.pivot 17 (.leaf 40) (.leaf 109))) (.pivot 7 (.pivot 8 (.leaf 3) (.pivot 16 (.pivot 9 (.leaf 69) (.pivot 17 (.leaf 24) (.leaf 109))) (.leaf 111))) (.leaf 11))))) (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 20) (.pivot 6 (.leaf 2) (.pivot 9 (.leaf 69) (.pivot 8 (.pivot 16 (.leaf 47) (.pivot 17 (.leaf 16) (.pivot 18 (.pivot 10 (.leaf 81) (.leaf 57)) (.leaf 48)))) (.pivot 10 (.pivot 18 (.leaf 81) (.leaf 83)) (.leaf 59)))))) (.pivot 15 (.leaf 20) (.pivot 9 (.pivot 16 (.pivot 8 (.leaf 88) (.pivot 6 (.leaf 6) (.pivot 18 (.leaf 68) (.leaf 102)))) (.pivot 18 (.leaf 68) (.leaf 108))) (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 16) (.leaf 14)) (.pivot 17 (.leaf 16) (.leaf 14))) (.pivot 16 (.pivot 18 (.pivot 10 (.pivot 17 (.leaf 16) (.leaf 14)) (.leaf 59)) (.leaf 22)) (.leaf 12)))))) (.pivot 6 (.pivot 15 (.pivot 7 (.leaf 2) (.pivot 8 (.pivot 16 (.leaf 140) (.pivot 17 (.leaf 40) (.pivot 18 (.pivot 9 (.leaf 6) (.pivot 10 (.leaf 130) (.leaf 57))) (.leaf 48)))) (.pivot 9 (.leaf 6) (.pivot 16 (.pivot 10 (.pivot 18 (.leaf 130) (.leaf 83)) (.leaf 59)) (.pivot 18 (.pivot 10 (.leaf 130) (.leaf 59)) (.leaf 37)))))) (.pivot 7 (.leaf 2) (.pivot 16 (.pivot 8 (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 122) (.leaf 14))) (.pivot 9 (.leaf 6) (.pivot 18 (.pivot 10 (.pivot 17 (.pivot 12 (.leaf 121) (.leaf 65)) (.leaf 14)) (.leaf 59)) (.leaf 22)))) (.pivot 8 (.pivot 9 (.leaf 6) (.pivot 10 (.pivot 18 (.pivot 17 (.pivot 12 (.leaf 121) (.leaf 104)) (.leaf 14)) (.leaf 22)) (.leaf 13))) (.leaf 12))))) (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 15 (.leaf 158) (.pivot 7 (.leaf 69) (.leaf 11))) (.pivot 17 (.pivot 7 (.leaf 171) (.pivot 15 (.leaf 40) (.leaf 11))) (.leaf 109))) (.pivot 17 (.pivot 15 (.leaf 40) (.pivot 7 (.pivot 10 (.leaf 166) (.leaf 136)) (.leaf 11))) (.pivot 10 (.pivot 9 (.pivot 7 (.leaf 69) (.pivot 15 (.pivot 18 (.leaf 92) (.leaf 48)) (.leaf 11))) (.leaf 109)) (.leaf 57)))) (.pivot 16 (.pivot 9 (.pivot 7 (.leaf 69) (.pivot 15 (.pivot 18 (.leaf 92) (.leaf 169)) (.leaf 11))) (.pivot 18 (.pivot 10 (.pivot 7 (.pivot 17 (.leaf 166) (.leaf 109)) (.pivot 15 (.pivot 17 (.leaf 40) (.leaf 109)) (.leaf 11))) (.leaf 59)) (.leaf 83))) (.leaf 111)))))) (.pivot 2 (.pivot 15 (.pivot 8 (.pivot 7 (.leaf 3) (.pivot 16 (.leaf 74) (.pivot 14 (.pivot 6 (.leaf 162) (.pivot 9 (.leaf 5) (.pivot 10 (.pivot 17 (.leaf 19) (.pivot 18 (.leaf 95) (.leaf 15))) (.leaf 8)))) (.pivot 17 (.leaf 40) (.pivot 18 (.pivot 10 (.leaf 95) (.leaf 90)) (.leaf 32)))))) (.pivot 16 (.leaf 74) (.pivot 6 (.pivot 14 (.pivot 9 (.leaf 157) (.pivot 17 (.leaf 40) (.leaf 38))) (.pivot 17 (.leaf 40) (.pivot 10 (.pivot 9 (.pivot 18 (.leaf 92) (.leaf 32)) (.leaf 38)) (.leaf 39)))) (.pivot 18 (.pivot 9 (.leaf 92) (.pivot 14 (.pivot 17 (.leaf 40) (.leaf 38)) (.leaf 111))) (.leaf 145))))) (.pivot 7 (.pivot 8 (.leaf 3) (.pivot 16 (.pivot 14 (.pivot 6 (.leaf 148) (.pivot 9 (.leaf 69) (.pivot 10 (.pivot 17 (.leaf 24) (.pivot 18 (.leaf 149) (.leaf 15))) (.leaf 8)))) (.pivot 17 (.leaf 24) (.pivot 18 (.pivot 10 (.leaf 149) (.leaf 90)) (.leaf 32)))) (.pivot 6 (.pivot 14 (.pivot 9 (.leaf 69) (.pivot 17 (.leaf 170) (.leaf 38))) (.pivot 10 (.pivot 9 (.leaf 69) (.pivot 17 (.leaf 166) (.leaf 38))) (.leaf 73))) (.pivot 14 (.pivot 18 (.pivot 9 (.leaf 69) (.pivot 10 (.pivot 17 (.leaf 166) (.leaf 38)) (.leaf 8))) (.leaf 145)) (.leaf 111))))) (.pivot 14 (.pivot 6 (.pivot 9 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 25) (.leaf 12))) (.pivot 17 (.pivot 8 (.leaf 23) (.pivot 16 (.leaf 24) (.leaf 12))) (.leaf 14))) (.pivot 18 (.pivot 8 (.pivot 9 (.leaf 5) (.pivot 10 (.pivot 17 (.leaf 19) (.leaf 14)) (.leaf 8))) (.pivot 16 (.pivot 17 (.leaf 24) (.pivot 9 (.leaf 29) (.leaf 14))) (.leaf 12))) (.leaf 133))) (.pivot 6 (.pivot 10 (.pivot 8 (.pivot 17 (.leaf 19) (.pivot 18 (.pivot 9 (.leaf 5) (.leaf 14)) (.leaf 32))) (.pivot 16 (.pivot 17 (.leaf 24) (.pivot 18 (.pivot 9 (.leaf 29) (.leaf 14)) (.leaf 32))) (.leaf 12))) (.leaf 30)) (.leaf 11))))) (.pivot 6 (.pivot 14 (.pivot 15 (.pivot 9 (.leaf 157) (.pivot 8 (.pivot 7 (.leaf 11) (.pivot 16 (.leaf 111) (.pivot 17 (.leaf 40) (.pivot 18 (.pivot 10 (.leaf 123) (.leaf 57)) (.leaf 48))))) (.pivot 17 (.leaf 40) (.pivot 16 (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 83)) (.leaf 59)) (.leaf 38))))) (.pivot 7 (.pivot 17 (.leaf 170) (.pivot 16 (.pivot 8 (.leaf 111) (.pivot 9 (.leaf 69) (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 83)) (.leaf 59)))) (.pivot 18 (.pivot 9 (.leaf 69) (.pivot 8 (.pivot 10 (.leaf 123) (.leaf 57)) (.leaf 38))) (.leaf 48)))) (.pivot 16 (.pivot 8 (.leaf 111) (.pivot 9 (.pivot 17 (.leaf 109) (.pivot 18 (.leaf 116) (.leaf 102))) (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 22)) (.leaf 59)))) (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 108)) (.leaf 106))))) (.pivot 8 (.pivot 16 (.pivot 15 (.pivot 7 (.leaf 12) (.pivot 9 (.leaf 158) (.pivot 17 (.leaf 40) (.pivot 18 (.pivot 10 (.leaf 80) (.leaf 90)) (.leaf 32))))) (.pivot 7 (.pivot 17 (.leaf 171) (.pivot 18 (.pivot 9 (.leaf 37) (.pivot 10 (.leaf 80) (.leaf 90))) (.leaf 32))) (.pivot 10 (.pivot 18 (.leaf 80) (.leaf 52)) (.leaf 30)))) (.leaf 36)) (.pivot 16 (.pivot 15 (.pivot 10 (.pivot 7 (.pivot 17 (.leaf 35) (.pivot 9 (.leaf 69) (.leaf 91))) (.pivot 18 (.pivot 9 (.leaf 92) (.pivot 17 (.leaf 40) (.leaf 91))) (.leaf 52))) (.leaf 60)) (.pivot 7 (.pivot 10 (.pivot 17 (.leaf 166) (.pivot 18 (.pivot 9 (.leaf 69) (.leaf 91)) (.leaf 32))) (.leaf 60)) (.leaf 33))) (.leaf 36)))) (.pivot 16 (.pivot 8 (.pivot 15 (.pivot 9 (.leaf 158) (.pivot 17 (.leaf 40) (.pivot 14 (.pivot 7 (.leaf 12) (.pivot 18 (.pivot 10 (.leaf 80) (.leaf 8)) (.leaf 15))) (.leaf 109)))) (.pivot 7 (.pivot 17 (.leaf 171) (.pivot 14 (.pivot 9 (.leaf 69) (.pivot 18 (.pivot 10 (.leaf 80) (.leaf 8)) (.leaf 15))) (.pivot 18 (.pivot 10 (.leaf 80) (.leaf 8)) (.leaf 32)))) (.pivot 14 (.pivot 18 (.pivot 9 (.leaf 37) (.pivot 10 (.leaf 80) (.leaf 8))) (.leaf 133)) (.leaf 11)))) (.leaf 4)) (.pivot 14 (.pivot 18 (.pivot 15 (.pivot 17 (.leaf 40) (.pivot 10 (.pivot 9 (.leaf 92) (.leaf 147)) (.leaf 8))) (.pivot 7 (.pivot 8 (.pivot 10 (.pivot 17 (.leaf 166) (.pivot 9 (.leaf 69) (.leaf 147))) (.leaf 8)) (.leaf 4)) (.leaf 110))) (.leaf 108)) (.leaf 36)))))) 10 16 (by decide +kernel)
theorem forces_003090 : MaskForcesClause (m := 21) fixedMasks 136 18 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 2 (.pivot 0 (.pivot 6 (.pivot 14 (.leaf 11) (.pivot 16 (.leaf 110) (.pivot 8 (.leaf 4) (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 114) (.leaf 38)))))) (.pivot 14 (.pivot 8 (.leaf 33) (.pivot 9 (.leaf 50) (.pivot 16 (.leaf 36) (.pivot 17 (.leaf 16) (.leaf 38))))) (.pivot 9 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 107) (.leaf 111))) (.pivot 17 (.pivot 8 (.leaf 161) (.pivot 16 (.leaf 24) (.leaf 111))) (.leaf 109))))) (.pivot 8 (.pivot 17 (.leaf 161) (.pivot 14 (.pivot 6 (.leaf 11) (.pivot 9 (.leaf 5) (.pivot 16 (.leaf 12) (.pivot 18 (.pivot 10 (.leaf 58) (.leaf 8)) (.leaf 15))))) (.pivot 9 (.leaf 5) (.pivot 6 (.pivot 18 (.pivot 10 (.leaf 58) (.leaf 90)) (.leaf 32)) (.leaf 109))))) (.pivot 16 (.pivot 9 (.leaf 107) (.pivot 6 (.pivot 14 (.leaf 11) (.pivot 17 (.leaf 24) (.pivot 18 (.pivot 10 (.leaf 58) (.leaf 90)) (.leaf 32)))) (.pivot 14 (.pivot 17 (.leaf 24) (.pivot 18 (.pivot 10 (.leaf 58) (.leaf 8)) (.leaf 15))) (.pivot 17 (.leaf 24) (.leaf 109))))) (.pivot 6 (.pivot 14 (.leaf 11) (.pivot 10 (.pivot 9 (.pivot 18 (.leaf 22) (.leaf 52)) (.pivot 18 (.leaf 58) (.leaf 37))) (.leaf 73))) (.pivot 18 (.pivot 10 (.leaf 58) (.leaf 8)) (.leaf 145)))))) (.pivot 0 (.pivot 14 (.pivot 9 (.leaf 50) (.pivot 8 (.pivot 16 (.leaf 12) (.pivot 17 (.leaf 16) (.pivot 18 (.pivot 6 (.leaf 11) (.pivot 10 (.leaf 58) (.leaf 57))) (.leaf 48)))) (.pivot 17 (.leaf 16) (.pivot 16 (.pivot 10 (.pivot 18 (.leaf 58) (.leaf 83)) (.leaf 59)) (.leaf 38))))) (.pivot 6 (.pivot 17 (.leaf 114) (.pivot 16 (.pivot 8 (.leaf 12) (.pivot 9 (.leaf 6) (.pivot 10 (.pivot 18 (.leaf 58) (.leaf 83)) (.leaf 59)))) (.pivot 18 (.pivot 9 (.leaf 6) (.pivot 8 (.pivot 10 (.leaf 58) (.leaf 57)) (.leaf 38))) (.leaf 48)))) (.pivot 8 (.pivot 16 (.leaf 12) (.pivot 17 (.pivot 9 (.leaf 14) (.pivot 10 (.leaf 35) (.leaf 136))) (.pivot 10 (.pivot 18 (.leaf 58) (.leaf 48)) (.leaf 57)))) (.pivot 9 (.pivot 10 (.pivot 18 (.leaf 22) (.leaf 169)) (.leaf 60)) (.pivot 18 (.pivot 10 (.leaf 58) (.leaf 59)) (.leaf 83)))))) (.pivot 6 (.pivot 14 (.leaf 11) (.pivot 16 (.pivot 8 (.leaf 12) (.pivot 10 (.pivot 18 (.leaf 58) (.leaf 52)) (.leaf 60))) (.leaf 36))) (.pivot 16 (.pivot 8 (.leaf 12) (.leaf 4)) (.pivot 18 (.pivot 10 (.leaf 58) (.leaf 8)) (.leaf 108)))))) (.pivot 2 (.pivot 0 (.pivot 6 (.pivot 16 (.pivot 14 (.leaf 36) (.pivot 17 (.leaf 24) (.pivot 18 (.pivot 8 (.leaf 4) (.pivot 9 (.leaf 6) (.pivot 10 (.leaf 168) (.leaf 66)))) (.leaf 64)))) (.pivot 8 (.leaf 4) (.pivot 9 (.leaf 6) (.pivot 17 (.pivot 18 (.pivot 14 (.leaf 16) (.pivot 12 (.leaf 121) (.leaf 137))) (.leaf 37)) (.leaf 38))))) (.pivot 14 (.pivot 8 (.pivot 16 (.leaf 36) (.pivot 17 (.leaf 16) (.pivot 18 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 63) (.leaf 66))) (.leaf 64)))) (.pivot 16 (.leaf 36) (.pivot 17 (.leaf 16) (.pivot 10 (.pivot 18 (.pivot 9 (.leaf 68) (.leaf 38)) (.leaf 64)) (.leaf 39))))) (.pivot 17 (.pivot 8 (.pivot 16 (.leaf 24) (.pivot 10 (.leaf 19) (.leaf 129))) (.pivot 16 (.leaf 24) (.leaf 111))) (.pivot 10 (.pivot 9 (.pivot 8 (.leaf 5) (.pivot 16 (.pivot 18 (.leaf 29) (.leaf 64)) (.leaf 111))) (.leaf 109)) (.leaf 66))))) (.pivot 14 (.pivot 6 (.pivot 8 (.pivot 17 (.leaf 23) (.pivot 18 (.pivot 16 (.leaf 111) (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 123) (.leaf 66)))) (.leaf 64))) (.pivot 16 (.pivot 17 (.leaf 24) (.pivot 18 (.pivot 9 (.leaf 25) (.pivot 10 (.leaf 123) (.leaf 66))) (.leaf 64))) (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 98)) (.leaf 139)))) (.pivot 8 (.pivot 18 (.pivot 16 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 80) (.leaf 8))) (.pivot 10 (.pivot 9 (.leaf 5) (.pivot 17 (.leaf 19) (.leaf 151))) (.leaf 8))) (.leaf 98)) (.pivot 16 (.pivot 18 (.pivot 17 (.leaf 24) (.pivot 9 (.leaf 29) (.leaf 151))) (.leaf 98)) (.leaf 140)))) (.leaf 20))) (.pivot 0 (.pivot 8 (.pivot 16 (.pivot 14 (.pivot 6 (.leaf 111) (.pivot 9 (.leaf 88) (.pivot 17 (.leaf 16) (.pivot 18 (.pivot 10 (.leaf 80) (.leaf 66)) (.leaf 64))))) (.pivot 6 (.pivot 17 (.leaf 122) (.pivot 18 (.pivot 9 (.leaf 6) (.pivot 10 (.leaf 80) (.leaf 66))) (.leaf 64))) (.pivot 10 (.pivot 18 (.leaf 80) (.leaf 98)) (.leaf 129)))) (.leaf 74)) (.pivot 16 (.pivot 14 (.pivot 17 (.leaf 16) (.pivot 18 (.pivot 9 (.leaf 68) (.leaf 82)) (.leaf 64))) (.pivot 6 (.pivot 10 (.pivot 18 (.pivot 9 (.leaf 6) (.pivot 12 (.pivot 17 (.leaf 121) (.leaf 82)) (.leaf 65))) (.leaf 98)) (.leaf 60)) (.leaf 162))) (.leaf 74))) (.pivot 6 (.pivot 14 (.pivot 16 (.pivot 8 (.leaf 111) (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 98)) (.leaf 60))) (.leaf 74)) (.leaf 20)) (.pivot 14 (.pivot 16 (.pivot 8 (.pivot 18 (.pivot 10 (.leaf 80) (.leaf 8)) (.leaf 98)) (.leaf 4)) (.leaf 74)) (.leaf 20)))))) 136 18 (by decide +kernel)

#print axioms forces_001885
#print axioms forces_001171
#print axioms forces_000001
#print axioms forces_002488
#print axioms forces_003090

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003493 : MaskForcesClause (m := 21) fixedMasks 8 146 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 0 (.pivot 2 (.pivot 6 (.pivot 16 (.pivot 14 (.leaf 36) (.pivot 8 (.leaf 4) (.pivot 9 (.leaf 6) (.pivot 10 (.pivot 17 (.leaf 24) (.pivot 11 (.leaf 76) (.pivot 12 (.pivot 18 (.leaf 168) (.leaf 17)) (.leaf 45)))) (.leaf 44))))) (.pivot 8 (.leaf 4) (.pivot 9 (.leaf 6) (.pivot 18 (.pivot 10 (.pivot 14 (.leaf 123) (.pivot 11 (.leaf 76) (.pivot 12 (.pivot 17 (.leaf 121) (.leaf 38)) (.leaf 45)))) (.leaf 44)) (.leaf 17))))) (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 5) (.pivot 10 (.pivot 16 (.leaf 36) (.pivot 11 (.leaf 61) (.pivot 12 (.pivot 17 (.leaf 16) (.pivot 18 (.leaf 63) (.leaf 17))) (.leaf 45)))) (.leaf 44))) (.pivot 16 (.leaf 36) (.pivot 9 (.pivot 18 (.leaf 68) (.leaf 156)) (.pivot 18 (.pivot 10 (.pivot 17 (.leaf 16) (.leaf 38)) (.leaf 44)) (.leaf 17))))) (.pivot 9 (.pivot 8 (.leaf 5) (.pivot 16 (.pivot 18 (.leaf 29) (.leaf 126)) (.leaf 111))) (.pivot 18 (.pivot 10 (.pivot 8 (.pivot 17 (.leaf 19) (.leaf 109)) (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 109)) (.leaf 111))) (.leaf 44)) (.leaf 17))))) (.pivot 8 (.pivot 16 (.pivot 14 (.pivot 9 (.leaf 88) (.pivot 6 (.leaf 111) (.pivot 10 (.pivot 11 (.leaf 78) (.pivot 12 (.pivot 17 (.leaf 16) (.pivot 18 (.leaf 80) (.leaf 17))) (.leaf 45))) (.leaf 44)))) (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 10 (.pivot 17 (.leaf 39) (.pivot 11 (.leaf 76) (.pivot 12 (.pivot 18 (.leaf 80) (.leaf 17)) (.leaf 45)))) (.leaf 44))) (.pivot 9 (.pivot 10 (.pivot 18 (.leaf 37) (.leaf 126)) (.leaf 75)) (.pivot 10 (.pivot 18 (.leaf 80) (.leaf 17)) (.leaf 44))))) (.pivot 14 (.pivot 18 (.pivot 9 (.leaf 68) (.pivot 10 (.pivot 17 (.leaf 16) (.leaf 142)) (.leaf 44))) (.leaf 108)) (.pivot 6 (.pivot 18 (.pivot 9 (.leaf 6) (.pivot 10 (.pivot 11 (.leaf 76) (.pivot 12 (.pivot 17 (.leaf 121) (.leaf 142)) (.leaf 45))) (.leaf 44))) (.leaf 108)) (.leaf 148)))) (.leaf 3))) (.pivot 14 (.pivot 6 (.pivot 2 (.pivot 8 (.pivot 9 (.leaf 5) (.pivot 10 (.pivot 17 (.leaf 19) (.pivot 16 (.leaf 111) (.pivot 11 (.leaf 61) (.pivot 12 (.pivot 18 (.leaf 123) (.leaf 17)) (.leaf 45))))) (.leaf 44))) (.pivot 16 (.pivot 9 (.leaf 25) (.pivot 10 (.pivot 11 (.leaf 135) (.pivot 12 (.pivot 17 (.leaf 24) (.pivot 18 (.leaf 123) (.leaf 17))) (.leaf 45))) (.leaf 44))) (.pivot 9 (.pivot 10 (.pivot 18 (.leaf 116) (.leaf 156)) (.leaf 75)) (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 17)) (.leaf 44))))) (.pivot 8 (.pivot 16 (.leaf 111) (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 108)) (.leaf 75))) (.leaf 3))) (.leaf 2)) (.pivot 6 (.pivot 2 (.pivot 18 (.pivot 8 (.pivot 9 (.leaf 5) (.pivot 10 (.pivot 16 (.leaf 80) (.pivot 11 (.leaf 61) (.pivot 12 (.pivot 19 (.leaf 94) (.leaf 42)) (.leaf 45)))) (.leaf 44))) (.pivot 16 (.pivot 10 (.pivot 9 (.leaf 29) (.pivot 19 (.leaf 93) (.leaf 42))) (.leaf 75)) (.leaf 47))) (.leaf 52)) (.pivot 8 (.pivot 16 (.pivot 18 (.pivot 10 (.leaf 80) (.leaf 75)) (.leaf 52)) (.leaf 36)) (.leaf 3))) (.leaf 2)))) (.pivot 0 (.pivot 2 (.pivot 9 (.pivot 6 (.leaf 6) (.pivot 14 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 36) (.leaf 12))) (.leaf 11))) (.pivot 17 (.pivot 16 (.leaf 24) (.pivot 8 (.pivot 14 (.leaf 16) (.pivot 6 (.leaf 4) (.leaf 11))) (.leaf 12))) (.leaf 14))) (.pivot 16 (.pivot 8 (.pivot 9 (.pivot 14 (.leaf 88) (.pivot 6 (.leaf 6) (.leaf 11))) (.pivot 10 (.pivot 18 (.leaf 80) (.leaf 17)) (.leaf 44))) (.leaf 3)) (.leaf 74))) (.pivot 14 (.pivot 6 (.pivot 2 (.pivot 9 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 25) (.leaf 12))) (.pivot 10 (.pivot 17 (.leaf 113) (.leaf 14)) (.leaf 44))) (.pivot 10 (.pivot 18 (.leaf 123) (.leaf 98)) (.leaf 75))) (.leaf 2)) (.leaf 20)))) 8 146 (by decide +kernel)
theorem forces_003089 : MaskForcesClause (m := 21) fixedMasks 8 18 := by
  exact mask_tree_join 7 forces_003090 forces_003493
theorem forces_002487 : MaskForcesClause (m := 21) fixedMasks 8 16 := by
  exact mask_tree_join 1 forces_002488 forces_003089
theorem forces_003804 : MaskForcesClause (m := 21) fixedMasks 640 24 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 17 (.leaf 14) (.pivot 18 (.leaf 22) (.leaf 9))) (.pivot 1 (.pivot 0 (.pivot 2 (.pivot 14 (.pivot 6 (.leaf 2) (.pivot 8 (.leaf 3) (.pivot 18 (.leaf 43) (.pivot 16 (.leaf 36) (.pivot 19 (.leaf 42) (.leaf 99)))))) (.pivot 6 (.leaf 2) (.pivot 8 (.leaf 3) (.pivot 16 (.pivot 17 (.leaf 142) (.pivot 10 (.pivot 18 (.leaf 149) (.leaf 9)) (.leaf 113))) (.leaf 111))))) (.pivot 16 (.pivot 8 (.pivot 14 (.leaf 47) (.pivot 18 (.leaf 37) (.pivot 17 (.leaf 38) (.leaf 9)))) (.pivot 14 (.pivot 18 (.leaf 43) (.pivot 19 (.leaf 42) (.leaf 99))) (.pivot 6 (.leaf 2) (.pivot 11 (.pivot 10 (.pivot 19 (.pivot 17 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 56) (.leaf 152)) (.leaf 169)) (.leaf 65)) (.leaf 23)) (.leaf 153)) (.leaf 60)) (.leaf 61))))) (.pivot 14 (.pivot 18 (.leaf 43) (.leaf 108)) (.pivot 6 (.leaf 2) (.pivot 8 (.pivot 17 (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 103)) (.leaf 134)) (.leaf 136)) (.leaf 93)) (.leaf 108)) (.leaf 135)) (.leaf 24)) (.leaf 111)))))) (.pivot 14 (.pivot 6 (.pivot 16 (.pivot 8 (.leaf 111) (.pivot 2 (.leaf 148) (.pivot 11 (.pivot 17 (.leaf 109) (.pivot 18 (.leaf 116) (.leaf 9))) (.leaf 61)))) (.pivot 2 (.pivot 17 (.leaf 109) (.pivot 18 (.leaf 116) (.leaf 9))) (.pivot 17 (.leaf 109) (.leaf 24)))) (.pivot 16 (.pivot 8 (.pivot 18 (.leaf 37) (.pivot 17 (.leaf 38) (.leaf 9))) (.pivot 2 (.pivot 11 (.pivot 17 (.leaf 142) (.pivot 18 (.pivot 10 (.leaf 149) (.leaf 8)) (.leaf 9))) (.leaf 76)) (.leaf 4))) (.pivot 2 (.pivot 8 (.leaf 3) (.pivot 18 (.pivot 11 (.pivot 10 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 143)) (.leaf 122)) (.leaf 119)) (.leaf 144)) (.leaf 8)) (.leaf 76)) (.leaf 145))) (.pivot 8 (.pivot 17 (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 103)) (.leaf 119)) (.leaf 8)) (.leaf 93)) (.leaf 108)) (.leaf 76)) (.leaf 24)) (.leaf 4))))) (.pivot 16 (.pivot 17 (.pivot 8 (.leaf 38) (.pivot 2 (.leaf 142) (.pivot 6 (.pivot 11 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 56) (.leaf 53)) (.leaf 52)) (.leaf 65)) (.leaf 60)) (.leaf 55)) (.leaf 61)) (.leaf 4)))) (.leaf 16)) (.pivot 2 (.pivot 8 (.leaf 3) (.pivot 6 (.pivot 10 (.pivot 18 (.pivot 11 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 53)) (.leaf 16)) (.leaf 89)) (.leaf 55)) (.leaf 78)) (.leaf 52)) (.leaf 73)) (.leaf 111))) (.leaf 36))))) (.pivot 17 (.pivot 14 (.pivot 6 (.leaf 109) (.pivot 8 (.pivot 16 (.leaf 38) (.pivot 2 (.pivot 0 (.leaf 91) (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 96)) (.leaf 119)) (.leaf 8)) (.leaf 97)) (.leaf 98)) (.leaf 76))) (.leaf 74))) (.pivot 16 (.pivot 0 (.pivot 2 (.leaf 36) (.pivot 11 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 56) (.leaf 96)) (.leaf 98)) (.leaf 65)) (.leaf 60)) (.leaf 97)) (.leaf 61))) (.pivot 11 (.pivot 2 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 96)) (.leaf 119)) (.leaf 8)) (.leaf 97)) (.leaf 98)) (.leaf 4)) (.leaf 76))) (.pivot 0 (.pivot 2 (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 96)) (.leaf 137)) (.leaf 139)) (.leaf 97)) (.leaf 98)) (.leaf 138)) (.leaf 74)) (.leaf 140))))) (.pivot 16 (.pivot 8 (.leaf 38) (.pivot 6 (.pivot 0 (.pivot 2 (.leaf 147) (.pivot 11 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 56) (.leaf 96)) (.leaf 98)) (.leaf 65)) (.leaf 60)) (.leaf 97)) (.leaf 61))) (.leaf 20)) (.pivot 0 (.pivot 2 (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 96)) (.leaf 127)) (.leaf 129)) (.leaf 97)) (.leaf 98)) (.leaf 128)) (.leaf 162)) (.leaf 20)))) (.pivot 0 (.pivot 2 (.pivot 6 (.pivot 8 (.leaf 4) (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 96)) (.leaf 137)) (.leaf 139)) (.leaf 97)) (.leaf 98)) (.leaf 138))) (.pivot 11 (.pivot 8 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 96)) (.leaf 127)) (.leaf 129)) (.leaf 97)) (.leaf 98)) (.leaf 111)) (.leaf 128))) (.leaf 74)) (.leaf 20)))) (.leaf 40)))) 640 24 (by decide +kernel)
theorem forces_004160 : MaskForcesClause (m := 21) fixedMasks 514 152 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 2 (.pivot 6 (.pivot 16 (.pivot 17 (.leaf 147) (.pivot 18 (.leaf 167) (.leaf 9))) (.pivot 14 (.pivot 17 (.leaf 109) (.pivot 15 (.leaf 20) (.pivot 18 (.leaf 116) (.leaf 9)))) (.pivot 15 (.pivot 8 (.leaf 4) (.pivot 10 (.pivot 18 (.leaf 130) (.pivot 17 (.leaf 151) (.leaf 9))) (.pivot 17 (.leaf 151) (.leaf 39)))) (.pivot 8 (.leaf 4) (.leaf 12))))) (.pivot 14 (.pivot 15 (.leaf 20) (.pivot 8 (.pivot 17 (.leaf 91) (.pivot 18 (.pivot 16 (.leaf 36) (.pivot 10 (.leaf 63) (.leaf 35))) (.leaf 9))) (.pivot 16 (.leaf 36) (.leaf 12)))) (.pivot 15 (.pivot 17 (.pivot 8 (.leaf 82) (.pivot 16 (.leaf 74) (.leaf 111))) (.pivot 10 (.pivot 18 (.pivot 8 (.leaf 95) (.pivot 16 (.leaf 74) (.leaf 111))) (.leaf 9)) (.leaf 113))) (.leaf 11)))) (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 38) (.pivot 18 (.leaf 37) (.leaf 9))) (.pivot 17 (.pivot 6 (.pivot 14 (.leaf 109) (.pivot 15 (.leaf 151) (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 103)) (.leaf 104)) (.leaf 106)) (.leaf 93)) (.leaf 108)) (.leaf 105)))) (.pivot 14 (.pivot 15 (.leaf 20) (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 103)) (.leaf 104)) (.leaf 106)) (.leaf 93)) (.leaf 108)) (.leaf 105))) (.pivot 11 (.pivot 15 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 103)) (.leaf 134)) (.leaf 136)) (.leaf 93)) (.leaf 108)) (.leaf 11)) (.leaf 135)))) (.leaf 24))) (.pivot 15 (.pivot 6 (.pivot 17 (.leaf 151) (.pivot 10 (.pivot 18 (.leaf 130) (.leaf 9)) (.leaf 19))) (.pivot 14 (.leaf 20) (.pivot 16 (.pivot 11 (.pivot 10 (.pivot 19 (.pivot 17 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 56) (.leaf 152)) (.leaf 169)) (.leaf 65)) (.leaf 23)) (.leaf 153)) (.leaf 60)) (.leaf 61)) (.leaf 111)))) (.pivot 16 (.pivot 17 (.pivot 19 (.pivot 6 (.pivot 14 (.leaf 109) (.pivot 11 (.pivot 10 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 56) (.leaf 100)) (.leaf 102)) (.leaf 65)) (.leaf 60)) (.leaf 61))) (.pivot 11 (.pivot 14 (.pivot 10 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 56) (.leaf 100)) (.leaf 102)) (.leaf 65)) (.leaf 60)) (.leaf 11)) (.leaf 61))) (.leaf 101)) (.leaf 161)) (.leaf 12))))) (.pivot 14 (.pivot 6 (.pivot 17 (.leaf 109) (.pivot 2 (.pivot 18 (.leaf 116) (.leaf 9)) (.pivot 16 (.pivot 8 (.leaf 111) (.pivot 18 (.leaf 116) (.leaf 9))) (.leaf 24)))) (.pivot 15 (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 38) (.pivot 18 (.leaf 37) (.leaf 9))) (.pivot 2 (.leaf 74) (.leaf 4))) (.pivot 2 (.pivot 8 (.pivot 11 (.pivot 17 (.leaf 82) (.pivot 18 (.pivot 10 (.leaf 95) (.leaf 8)) (.leaf 9))) (.leaf 76)) (.pivot 18 (.pivot 11 (.pivot 10 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 143)) (.leaf 122)) (.leaf 119)) (.leaf 144)) (.leaf 8)) (.leaf 76)) (.leaf 145))) (.pivot 8 (.pivot 17 (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 103)) (.leaf 119)) (.leaf 8)) (.leaf 93)) (.leaf 108)) (.leaf 76)) (.leaf 24)) (.leaf 4)))) (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 38) (.leaf 114)) (.pivot 2 (.pivot 17 (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 131)) (.leaf 119)) (.leaf 8)) (.leaf 132)) (.leaf 133)) (.leaf 76)) (.leaf 114)) (.leaf 4))) (.pivot 2 (.pivot 17 (.pivot 8 (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 131)) (.leaf 119)) (.leaf 8)) (.leaf 132)) (.leaf 133)) (.leaf 76)) (.leaf 12)) (.leaf 114)) (.leaf 110))))) (.pivot 6 (.pivot 2 (.pivot 17 (.pivot 15 (.pivot 8 (.leaf 82) (.pivot 16 (.leaf 74) (.pivot 11 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 53)) (.leaf 89)) (.leaf 73)) (.leaf 55)) (.leaf 52)) (.leaf 78)))) (.pivot 11 (.pivot 8 (.pivot 16 (.leaf 38) (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 53)) (.leaf 31)) (.leaf 30)) (.leaf 55)) (.leaf 52))) (.pivot 10 (.pivot 19 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 56) (.leaf 53)) (.leaf 52)) (.leaf 31)) (.leaf 55)) (.leaf 30))) (.leaf 54))) (.leaf 16)) (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 38) (.leaf 16)) (.pivot 15 (.pivot 10 (.pivot 18 (.pivot 11 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 53)) (.leaf 16)) (.leaf 65)) (.leaf 55)) (.leaf 61)) (.leaf 52)) (.leaf 60)) (.leaf 33))) (.leaf 36))) (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 8 (.leaf 38) (.pivot 2 (.leaf 74) (.leaf 4))) (.leaf 16)) (.pivot 2 (.pivot 8 (.pivot 17 (.leaf 82) (.leaf 16)) (.leaf 111)) (.leaf 36))) (.leaf 11))))) 514 152 (by decide +kernel)

#print axioms forces_003493
#print axioms forces_003089
#print axioms forces_002487
#print axioms forces_003804
#print axioms forces_004160

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_004543 : MaskForcesClause (m := 21) fixedMasks 512 154 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 14 (.pivot 6 (.pivot 16 (.pivot 8 (.leaf 111) (.pivot 11 (.pivot 17 (.leaf 109) (.pivot 2 (.pivot 18 (.leaf 116) (.leaf 9)) (.leaf 3))) (.leaf 85))) (.pivot 17 (.leaf 109) (.pivot 2 (.pivot 8 (.pivot 11 (.pivot 18 (.leaf 116) (.leaf 9)) (.leaf 85)) (.leaf 171)) (.leaf 24)))) (.pivot 8 (.pivot 16 (.pivot 11 (.pivot 10 (.pivot 18 (.leaf 37) (.pivot 17 (.leaf 38) (.leaf 9))) (.leaf 75)) (.leaf 85)) (.pivot 11 (.pivot 2 (.pivot 0 (.pivot 10 (.pivot 18 (.leaf 63) (.pivot 17 (.leaf 91) (.leaf 9))) (.leaf 75)) (.leaf 2)) (.pivot 10 (.pivot 18 (.pivot 0 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 103)) (.leaf 24)) (.leaf 86)) (.leaf 93)) (.leaf 2)) (.leaf 108)) (.leaf 75))) (.leaf 85))) (.pivot 16 (.pivot 11 (.pivot 2 (.pivot 0 (.leaf 36) (.leaf 2)) (.leaf 3)) (.leaf 85)) (.pivot 2 (.pivot 0 (.pivot 11 (.pivot 10 (.pivot 18 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 154)) (.leaf 171)) (.leaf 86)) (.leaf 155)) (.leaf 156)) (.leaf 75)) (.leaf 85)) (.leaf 2)) (.leaf 3))))) (.pivot 6 (.pivot 0 (.pivot 16 (.pivot 8 (.pivot 11 (.pivot 17 (.leaf 38) (.pivot 18 (.leaf 37) (.leaf 9))) (.leaf 85)) (.pivot 2 (.pivot 11 (.pivot 17 (.leaf 147) (.pivot 18 (.leaf 167) (.leaf 9))) (.leaf 85)) (.leaf 3))) (.pivot 2 (.pivot 8 (.leaf 4) (.pivot 11 (.pivot 10 (.pivot 18 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 154)) (.leaf 171)) (.leaf 86)) (.leaf 155)) (.leaf 156)) (.leaf 75)) (.leaf 85))) (.pivot 8 (.pivot 11 (.pivot 17 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 103)) (.leaf 86)) (.leaf 75)) (.leaf 93)) (.leaf 108)) (.leaf 24)) (.leaf 85)) (.leaf 3)))) (.pivot 16 (.pivot 10 (.pivot 8 (.pivot 18 (.leaf 37) (.leaf 52)) (.pivot 11 (.pivot 18 (.pivot 2 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 53)) (.leaf 16)) (.leaf 86)) (.leaf 55)) (.leaf 3)) (.leaf 52)) (.leaf 85))) (.leaf 75)) (.pivot 8 (.pivot 17 (.pivot 11 (.pivot 2 (.pivot 18 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 53)) (.leaf 86)) (.leaf 75)) (.leaf 55)) (.leaf 52)) (.leaf 36)) (.leaf 85)) (.leaf 16)) (.leaf 47)))) (.pivot 0 (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 38) (.leaf 170)) (.pivot 2 (.pivot 11 (.pivot 10 (.pivot 18 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 124)) (.leaf 170)) (.leaf 86)) (.leaf 125)) (.leaf 126)) (.leaf 75)) (.leaf 85)) (.leaf 3))) (.pivot 2 (.pivot 11 (.pivot 8 (.pivot 10 (.pivot 18 (.pivot 19 (.pivot 12 (.pivot 17 (.pivot 20 (.leaf 56) (.leaf 124)) (.leaf 170)) (.leaf 86)) (.leaf 125)) (.leaf 126)) (.leaf 75)) (.leaf 111)) (.leaf 85)) (.leaf 148))) (.leaf 2)))) (.pivot 14 (.pivot 17 (.pivot 16 (.pivot 6 (.leaf 109) (.pivot 8 (.leaf 38) (.pivot 0 (.pivot 2 (.leaf 36) (.leaf 3)) (.leaf 2)))) (.pivot 8 (.pivot 6 (.leaf 109) (.pivot 0 (.pivot 2 (.leaf 91) (.leaf 74)) (.leaf 2))) (.leaf 12))) (.leaf 40)) (.pivot 0 (.pivot 6 (.pivot 16 (.pivot 17 (.pivot 2 (.leaf 147) (.pivot 8 (.leaf 38) (.leaf 3))) (.leaf 40)) (.pivot 2 (.pivot 8 (.leaf 4) (.leaf 12)) (.leaf 74))) (.leaf 11)) (.leaf 20)))) 512 154 (by decide +kernel)
theorem forces_004159 : MaskForcesClause (m := 21) fixedMasks 512 152 := by
  exact mask_tree_join 1 forces_004160 forces_004543
theorem forces_003803 : MaskForcesClause (m := 21) fixedMasks 512 24 := by
  exact mask_tree_join 7 forces_003804 forces_004159
theorem forces_004812 : MaskForcesClause (m := 21) fixedMasks 0 536 := by
  exact ColourTree.checkMasks_sound (.pivot 18 (.pivot 10 (.pivot 7 (.pivot 6 (.pivot 14 (.leaf 123) (.pivot 0 (.pivot 15 (.leaf 58) (.pivot 2 (.pivot 16 (.leaf 168) (.pivot 1 (.leaf 2) (.pivot 8 (.leaf 4) (.leaf 158)))) (.pivot 8 (.pivot 16 (.leaf 80) (.pivot 1 (.leaf 2) (.leaf 74))) (.leaf 5)))) (.pivot 8 (.pivot 15 (.leaf 58) (.pivot 1 (.pivot 16 (.leaf 80) (.pivot 2 (.leaf 3) (.leaf 36))) (.leaf 20))) (.pivot 16 (.pivot 2 (.pivot 15 (.leaf 58) (.pivot 1 (.leaf 149) (.leaf 20))) (.leaf 5)) (.leaf 88))))) (.pivot 8 (.pivot 15 (.leaf 58) (.pivot 14 (.pivot 0 (.pivot 1 (.leaf 81) (.pivot 16 (.leaf 80) (.pivot 2 (.leaf 63) (.leaf 74)))) (.leaf 6)) (.pivot 1 (.pivot 16 (.leaf 80) (.pivot 2 (.leaf 3) (.leaf 25))) (.leaf 157)))) (.pivot 14 (.pivot 0 (.pivot 2 (.pivot 15 (.leaf 58) (.pivot 1 (.leaf 81) (.pivot 16 (.leaf 36) (.leaf 158)))) (.leaf 5)) (.leaf 6)) (.pivot 2 (.pivot 0 (.pivot 15 (.leaf 58) (.pivot 1 (.pivot 16 (.leaf 149) (.leaf 111)) (.leaf 157))) (.leaf 6)) (.leaf 5))))) (.pivot 1 (.pivot 15 (.pivot 8 (.pivot 6 (.pivot 14 (.leaf 123) (.pivot 0 (.leaf 130) (.pivot 16 (.leaf 80) (.pivot 2 (.leaf 95) (.leaf 36))))) (.pivot 0 (.pivot 2 (.leaf 95) (.pivot 16 (.leaf 80) (.pivot 14 (.leaf 20) (.leaf 25)))) (.leaf 6))) (.pivot 2 (.pivot 0 (.pivot 6 (.leaf 130) (.pivot 14 (.leaf 20) (.pivot 16 (.leaf 74) (.leaf 111)))) (.pivot 14 (.pivot 6 (.leaf 123) (.leaf 6)) (.pivot 16 (.leaf 74) (.leaf 88)))) (.leaf 5))) (.pivot 14 (.pivot 2 (.pivot 6 (.leaf 123) (.pivot 0 (.pivot 8 (.leaf 63) (.pivot 16 (.leaf 36) (.leaf 12))) (.leaf 6))) (.pivot 8 (.pivot 16 (.leaf 80) (.leaf 107)) (.leaf 5))) (.pivot 0 (.pivot 2 (.pivot 6 (.pivot 16 (.leaf 168) (.pivot 8 (.leaf 4) (.leaf 12))) (.leaf 11)) (.pivot 8 (.pivot 16 (.leaf 80) (.leaf 107)) (.leaf 5))) (.leaf 50)))) (.leaf 69))) (.leaf 0)) (.leaf 1)) 0 536 (by decide +kernel)
theorem forces_003802 : MaskForcesClause (m := 21) fixedMasks 0 24 := by
  exact mask_tree_join 9 forces_003803 forces_004812

#print axioms forces_004543
#print axioms forces_004159
#print axioms forces_003803
#print axioms forces_004812
#print axioms forces_003802

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002486 : MaskForcesClause (m := 21) fixedMasks 0 16 := by
  exact mask_tree_join 3 forces_002487 forces_003802
theorem forces_000000 : MaskForcesClause (m := 21) fixedMasks 0 0 := by
  exact mask_tree_join 4 forces_000001 forces_002486

#print axioms forces_002486
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1536, 1792, 1792, 1792, 1984, 1984, 1536, 1536, 0, 0, 0]

def facets : List Nat := [258, 260, 264, 272, 288, 513, 514, 516, 520, 592, 608, 656, 672, 1025, 1026, 1028, 1032, 1104, 1120, 1168, 1184]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[80, 160, 544, 576, 1056, 1088], [258], [260], [264], [513], [514], [516], [520]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1560, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨262680, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨195, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨390, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨325, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨780, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨585, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨24672, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1105, ⟨[(1,8), (5,8), (1,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨393240, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨41120, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨49344, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨98688, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨99988, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨164480, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨262737, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147465, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨262802, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨50833, ⟨[(4,6), (5,6), (1,8), (5,8), (2,9), (4,9), (1,10), (2,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨132364, ⟨[(4,6), (5,6), (3,8), (4,8), (3,9), (5,9)], [264]⟩⟩,
  .edge ⟨49155, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨557696, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨295552, ⟨[(4,6), (5,6), (2,9), (4,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨147788, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196620, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨82508, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨183441, ⟨[(4,6), (5,6), (1,8), (5,8), (2,9), (4,9), (1,10), (2,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨395540, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨444561, ⟨[(4,6), (5,6), (1,8), (5,8), (2,9), (4,9), (1,10), (2,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨328204, ⟨[(4,6), (5,6), (3,8), (4,8), (3,10), (5,10)], [264]⟩⟩,
  .edge ⟨50321, ⟨[(1,8), (5,8), (2,9), (5,9), (1,10), (2,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨53393, ⟨[(1,8), (5,8), (2,9), (5,9), (1,10), (2,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨409617, ⟨[(4,6), (5,6), (1,8), (5,8), (1,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨49541, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨166016, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨164992, ⟨[(4,6), (5,6), (2,9), (5,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨81925, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨328448, ⟨[(4,6), (5,6), (3,9), (4,9), (3,10), (5,10)], [520]⟩⟩,
  .edge ⟨197376, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨197888, ⟨[(4,6), (5,6), (3,9), (5,9), (3,10), (4,10)], [520]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163850, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨24739, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨541315, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨279171, ⟨[(4,6), (5,6), (1,8), (2,8), (2,9), (4,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨1682, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨6290, ⟨[(4,7), (5,7), (2,8), (5,8), (2,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1050770, ⟨[(4,7), (5,7), (2,8), (5,8), (2,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨82307, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨458772, ⟨[(4,6), (5,6), (3,8), (5,8), (3,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1050648, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨49801, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1572888, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨278545, ⟨[(1,8), (5,8), (1,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1064977, ⟨[(1,8), (5,8), (1,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨51337, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨540681, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1973760, ⟨[(4,6,9), (5,6,9), (4,7,9), (5,7,9), (4,6,10), (5,6,10), (4,7,10), (5,7,10)], [592]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197652, ⟨[(4,6), (5,6), (3,8), (5,8), (3,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨296064, ⟨[(2,9), (5,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨1812, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1300, ⟨[(3,8), (5,8), (3,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨2316, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨24869, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨279813, ⟨[(1,8), (3,8), (3,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨426002, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4372, ⟨[(3,8), (5,8), (3,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨164882, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨25129, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨279049, ⟨[(4,6), (5,6), (1,8), (4,8), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨650, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨6168, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨3096, ⟨[(4,8), (5,8), (4,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨25649, ⟨[(1,8), (5,8), (0,9), (5,9), (0,10), (1,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83217, ⟨[(1,8), (5,8), (3,9), (5,9), (1,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98310, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1170, ⟨[(2,8), (5,8), (2,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨2121, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨26665, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨84233, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨74016, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨328960, ⟨[(3,9), (5,9), (3,10), (5,10)], [520]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279683, ⟨[(1,8), (2,8), (2,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨164614, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨262932, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨165126, ⟨[(4,6), (5,6), (2,8), (3,8), (3,9), (5,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨2186, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨4242, ⟨[(2,8), (5,8), (2,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨4632, ⟨[(4,8), (5,8), (4,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨82697, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86289, ⟨[(1,8), (5,8), (3,9), (5,9), (1,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨148497, ⟨[(4,6), (5,6), (1,8), (5,8), (1,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨148229, ⟨[(1,8), (3,8), (3,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨295434, ⟨[(4,6), (5,6), (2,8), (4,8), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨589836, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨528652, ⟨[(4,7), (5,7), (3,8), (4,8), (3,9), (5,9)], [264]⟩⟩,
  .edge ⟨296198, ⟨[(2,8), (3,8), (3,9), (5,9), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨1081362, ⟨[(2,8), (5,8), (2,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557066, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨294930, ⟨[(2,8), (5,8), (2,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786456, ⟨[(4,8), (5,8), (4,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1081748, ⟨[(3,8), (5,8), (2,9), (3,9), (2,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨557452, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [264]⟩⟩,
  .edge ⟨295316, ⟨[(3,8), (5,8), (2,9), (3,9), (2,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1114132, ⟨[(3,8), (5,8), (3,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨102548, ⟨[(3,8), (5,8), (2,9), (5,9), (2,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100492, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨99476, ⟨[(3,8), (5,8), (2,9), (5,9), (2,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98956, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨327700, ⟨[(3,8), (5,8), (3,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨148032, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨98501, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨82240, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨149568, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148544, ⟨[(4,6), (5,6), (1,9), (5,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨164041, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨541248, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨279104, ⟨[(4,6), (5,6), (1,9), (4,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨426193, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (2,9), (2,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨395345, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨4177, ⟨[(1,8), (5,8), (1,9), (5,9)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨459089, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (3,9), (3,10), (4,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨397385, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨196937, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨279616, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨1065170, ⟨[(2,8), (5,8), (1,9), (2,9), (1,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨540874, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨278738, ⟨[(2,8), (5,8), (1,9), (2,9), (1,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨53330, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨51274, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50258, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨296003, ⟨[(1,8), (2,8), (1,9), (5,9), (2,10), (5,10)], [258]⟩⟩,
  .edge ⟨1081553, ⟨[(1,8), (5,8), (1,9), (2,9), (2,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨557257, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨295121, ⟨[(1,8), (5,8), (1,9), (2,9), (2,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨86100, ⟨[(3,8), (5,8), (1,9), (5,9), (1,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨84044, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨83028, ⟨[(3,8), (5,8), (1,9), (5,9), (1,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102674, ⟨[(2,8), (5,8), (3,9), (5,9), (2,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨100618, ⟨[(2,8), (4,8), (3,9), (4,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨99602, ⟨[(2,8), (5,8), (3,9), (5,9), (2,10), (3,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98627, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨73894, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨197254, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨1114449, ⟨[(1,8), (5,8), (1,9), (3,9), (3,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨590153, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328017, ⟨[(1,8), (5,8), (1,9), (3,9), (3,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨73829, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨197189, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨82118, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨328838, ⟨[(2,8), (3,8), (2,9), (5,9), (3,10), (5,10)], [260]⟩⟩,
  .edge ⟨41059, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨164419, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨1065300, ⟨[(3,8), (5,8), (1,9), (3,9), (1,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541004, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩,
  .edge ⟨1114514, ⟨[(2,8), (5,8), (2,9), (3,9), (3,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨590218, ⟨[(2,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨328082, ⟨[(2,8), (5,8), (2,9), (3,9), (3,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨49738, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨99082, ⟨[(2,8), (4,8), (3,9), (4,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨198725, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨197701, ⟨[(4,6), (5,6), (1,8), (3,8), (1,9), (5,9), (3,10), (4,10)], [258]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164236, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [264]⟩⟩,
  .edge ⟨49478, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1082890, ⟨[(4,6), (5,6), (2,8), (4,8), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨1083008, ⟨[(4,6), (5,6), (2,9), (4,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨590592, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨132234, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨328261, ⟨[(4,6), (5,6), (1,8), (3,8), (1,9), (4,9), (3,10), (5,10)], [258]⟩⟩,
  .edge ⟨328773, ⟨[(1,8), (3,8), (1,9), (5,9), (3,10), (5,10)], [258]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278868, ⟨[(3,8), (5,8), (1,9), (3,9), (1,10), (5,10)], [80, 160, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨147658, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨197002, ⟨[(2,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Am2JASTHACiTAAFlAAACAAHVAAAAABPPAAKDAACKAAqfAAbdAAOBAABkAAUFAARRAAAKAAThAADWAACgAAWNAAAWAAahAAZRAAAYAAAIAAFQAAhFAAeRAAAKAAghAADWAACgAApNAAkBAAAMAAoRAAnhAAAYAABIAAB-AAD2AA8RAAtFAAAKAA1BAAydAAxhAACwAACUAA0NAAAMAAD2AA7NAA6dAA5hAADeAACUAAAoAAEEABGNAA_BAAAMABFFABEhABDdAAAyAAAoAACgAAC-ABOdABNBABMhABLFAABIAAC-AACgAAEEAAD2AB7NABoRABddABUFAAAKABWBAAAMABcfABZDAAE6ABbhAADeAAEqAAB0ABfBAAAMABhFAAAKABnfABmDABlhAAE8AABIAACiAAB0AB6fABxdABsDAAE6ABwhABvFAAAyAAAGAACgABzBAAAMAB5DAB4hAB3FAACUAAB-AACgAACiAAB0AChdACQBACHRACAhAACwACCFAAAKACGfACFDAAAoAAEqAAB0ACPfACKDAAAoACOhACNFAABIAAAGAACgAAB0ACgfACZFACURAAAKACYhACXDAACUAAAEAACgACfhACeDACdRAAE8AAAIAAAEAAFQAAB0AAD2AMwPAGxDADMfAC3dACoBAAAoACqNAAAWACwhACtFAACUACvRAAAYAAAIACyjAABQAC2FAC1RAAAGAABMAAEmAC5jAABQADDhAC8RAAAYADCNAC_BAAAEADBFAACUAAC2AADaADLNADKRADHBAAAEADJFAAAGAABIAABMAADaAFYdAD5NADQBAAAEADkhADTFAAEoADVXAACqADXRAADeADZVAACWADblAAD8ADdnAAD6ADfZAACsADhjAAFUADjpAAD4AABwAD2RADnFAAAGADpXAACqADrVAACWADtlAAD8ADvnAAD6ADxZAACsADzjAAFUAD1pAAD4AABwAD4jAAFUAABMAEjBAEOhAD9RAABeAD_jAAAgAEBXAACqAEDFAABIAEFlAABoAEHnAABuAEJVAACWAELZAACsAENpAABqAABwAEQVAACWAEgRAETXAACqAEVlAABoAEXFAAAGAEZnAABuAEbZAACsAEdjAAAgAEfpAABqAABwAEilAABoAABKAFHhAE2FAEnRAAAGAEpXAACqAErjAAAwAEtlAADYAEvnAAC6AExVAACWAEzZAACsAE1pAADOAABwAFGRAE5XAACqAE7VAACWAE9lAAE4AE_nAAE2AFBZAACsAFDjAAFWAFFpAAE0AABwAAAIAFRRAFKFAAAGAFMXAACqAFQjAFPlAAASAAFOAAEmAFTXAACqAFXjAFWlAAASAABKAABMAGaNAF1RAFuhAFdFAAAGAFfBAAAEAFhXAACqAFjVAACWAFllAAE4AFnnAAE2AFpZAACsAFrjAAFWAFtpAAE0AABwAFwXAACqAFyFAAAGAF0BAAAEAABIAGRhAF4XAACqAGIFAF7VAACWAF9lAADYAF_BAAAEAGBnAAC6AGDZAACsAGFjAAAwAGHpAADOAABwAGKBAAAEAGMVAACWAGQlAGPjAAASAAC2AAB-AGTXAACqAGVVAACWAGZlAGYjAAASAABMAABKAGmhAGljAGeFAAAwAGgRAAFWAGiXAACqAGklAAASAADoAADaAGwRAGpXAACqAGvjAGsFAAAGAGulAAASAADoAADaAADeAJ5BAIMdAHFNAG2fAAAWAG-hAG5FAABIAG7RAADeAG9jAAAgAACkAHAjAAAgAHERAHDFAAAIAACUAABMAHdFAHIhAABIAHaRAHLfAABCAHNVAAB4AHPlAABoAHRXAAB6AHTnAABuAHVZAACCAHXjAAAgAHZpAABqAABwAHcjAAAgAABMAHfjAAAgAH7fAHiXAABsAHuRAHlVAAA8AHnnAABuAHpZAAA-AHrlAABoAHtpAABqAABwAH6hAHxlAABoAHznAABuAH1VAAA8AH3ZAAA-AH5pAABqAABwAABMAILRAIKhAH_XAACcAIBlAABoAIDnAABuAIFVAACSAIHZAACyAIJpAABqAABwAACUAACkAJsNAI3fAIihAIRFAADcAITjAADkAIVRAAAYAIXXAACYAIZlAAEKAIbnAAEIAIdVAAAQAIfZAADuAIhpAAEGAABwAI0RAIlFAAAIAInjAADkAIpXAACYAIrlAAEKAItnAAEIAIvVAAAQAIxZAADuAIzpAAEGAABwAI2jAADkAABMAJjhAJKFAI7RAAAIAI9jAAAwAI_XAACYAJBlAADYAJDnAAC6AJFVAAAQAJHZAADuAJJpAADOAABwAJaRAJNlAAEiAJPXAACYAJRVAAAQAJTnAAEgAJVZAADuAJXjAAD0AJZpAAEeAABwAJcXAACYAJijAJflAAASAJhVAAAQAAC-AACkAJnRAJmFAAAIAACUAJrjAJqlAAASAABKAABMAJ4jAJ1FAJwhAAAwAJ0RAJzlAAASAADoAADeAJ3lAAASAADoAADaALxFAK4RAKdfAJ-hAAAYAKAjAAFCAKCnAADKAKQNAKFXAAB6AKHdAAAWAKJVAAB4AKLZAACCAKNlAADMAKPpAADIAABwAKcdAKTXAAB6AKVVAAB4AKXZAACCAKZlAADMAKbpAADIAABwAADaAKxNAKwdAKhhAADeAKjXAAB6AKlVAAB4AKnnAAEyAKpjAAAuAKrZAACCAKtlAAFSAKvpAAEwAABwAAAoAK3jAK0VAAAmAK2lAAASAAEEAAEuALshAK7jAAAwALbNALMdAK_XAAEOALBfAAAWALDlAADYALFnAAC6ALHVAAEQALJZAAEMALLpAADOAABwALafALPXAADSALRlAADYALTnAAC6ALVVAADUALXZAADQALZpAADOAABwAAAoALrdALqfALfXAADSALhlAADYALjnAAC6ALlVAADUALnZAADQALppAADOAABwAAEuAADaALwjALvlAAASAABKAABMAMTNAMEdAL1fAAAWAL_jAL4VAADiAL6lAAASAL-RAL9hAADeAACUAAC-AMDRAMChAADeAACUAACkAMSfAMJRAMIhAAAYAABIAMRjAMMlAAASAMQhAMPVAABGAAB-AABIAAC2AAAoAMrhAMkdAMZfAMYRAAAYAAAIAMjRAMeVAMdjAABOAAEuAMilAMhjAAASAAEuAAEEAAAIAMqjAMpfAMolAAASAADoAAAoAADaAMvjAMulAAASAAFOAAEmASOfAPFDAM0jAABQAN-dANZhAM4BAAAoAM6FAACUANKNAM9XAAEAAM_RAADeANBlAADEANDnAADCANFVAAECANHZAAD-ANJpAADAAABwANYRANNXAAEUANPlAADEANRnAADCANTVAAEWANVZAAESANXpAADAAABwAAAIAN9RANsNANdBAAAoANfFAAFEANhXAAEAANjlAADEANlnAADCANnVAAECANpZAAD-ANrpAADAAABwANuBAAAoAN8FANxXAAB6ANznAADCAN1VAAB4AN3ZAACCAN5lAADEAN7pAADAAABwAAEmAABMAPENAOxRAOShAODBAAEYAOFFAACUAOHXAAEUAOJlAADEAOLnAADCAONVAAEWAOPZAAESAORpAADAAABwAOiBAOVXAACYAOXFAAAIAOZlAADEAObnAADCAOdVAAAQAOfZAADuAOhpAADAAABwAOwFAOlXAAB6AOnnAADCAOpVAAB4AOrZAACCAOtlAADEAOvpAADAAABwAABIAPDhAO0FAACUAPCBAO3XAACYAO5lAADEAO7nAADCAO9VAAAQAO_ZAADuAPBpAADAAABwAAC2AABMAADaAQ9BAPydAPdhAPKFAABIAPcRAPNNAADeAPPVAACSAPRlAABoAPTXAACcAPVnAABuAPXZAACyAPZjAAAgAPbpAABqAABwAAAGAPfjAAAgAPxRAPwFAPjNAAAIAPlXAAB6APnnAABuAPpVAAB4APrZAACCAPtlAABoAPvpAABqAABwAAEcAABMAQoNAQXhAQGFAP3RAAAIAP5jAAAwAP7XAACYAP9lAADYAP_nAAC6AQBVAAAQAQDZAADuAQFpAADOAABwAQWRAQJlAAEiAQLXAACYAQNVAAAQAQPnAAEgAQRZAADuAQTjAAD0AQVpAAEeAABwAAAGAQjRAQaFAAAIAQcXAACYAQijAQflAAASAQhVAAAQAAEqAAEcAQnlAQmjAAASAABMAABKAQyhAQtFAQsjAAAwAADaAQxjAQwlAAASAADoAADaAQ8RAQ7FAQ2XAAB6AQ6jAQ5lAAASAADoAADaAAEoAADeAR1FARWhARTdARSNARDRAADeARFjAAAwARHXAAEOARJlAADYARLnAAC6ARNVAAEQARPZAAEMARRpAADOAABwAAAEARVlAADYAABWARuRARpdARoNARbXAAB6ARdVAAB4ARfnAAEyARhjAAAuARjZAACCARllAAFSARnpAAEwAABwAAAEARtlARsnAADGAABUAABWAR0dARzlARyjAAASAABMAABKAABeASDdASCNASBRAR6hAADeASAjAR9VAADiAR_lAAASAAEqAAEcAAAGAAAEASNNASMRASLlASKhASJnAADGAABUAABIAABWAAAGAAAEASSjASRlAAASAAAsAAAcAddDAXKPATRfASsBASZdAAAoASbNAAAEAShFASeVAACWASglAADEAAD2ASnTASkVAABYASmjAAAcAADiASrRASqhAAAYAAAyAAAKAS8FASvhAACUASxRAAAGAS3TAS0VAABYAS2lAAAiAACgAS7dAS6NAAAWAAAMAACwATITAS_jAAAcATHhATCRAAAYATGdATFNAAAWAAAIAAAgAAAwATQNATLdAAAWATPRATOhAAAYAABIAAAKAAAMAUtBAT4dATVNAAAEATfFATYRAAAGATahAABIATclAABoATeVAACWAACgAThlAABoATrRATkhAABeATmVAACWATqTATpnAABUAAC6AAA6AT3TATuVAABYAT2hAT1XATyZAABaAT0nAABUAAC8AAB6AACgAAAKAT6NAAAEAUEFAT9RAAAGAUDhAUAVAACWAUClAADYAAD2AADeAUeRAURhAUMTAUJVAABYAULlAAAiAAD2AUOVAACWAUQlAAE4AADoAUdTAUUVAABYAUcXAUXZAABaAUbjAUalAAAiAAD2AAAwAAEOAAAyAUsTAUhVAABYAUrjAUqhAUpXAUmZAABaAUolAAAiAAD2AAB6AADeAAAmAAAKAVzFAUwRAAAGAVKhAVBdAU0NAAEoAU2lAADYAVATAU5VAABYAU_XAU8ZAABaAU-jAAEcAADyAACYAAAMAVDlAADYAVJTAVGVAABYAVIjAAEcAAAgAACIAVkdAVXNAVSTAVPVAABYAVRlAAAiAACgAVUVAACWAVWlAAD8AABKAVjTAVaVAABYAVijAVhXAVeZAABaAVglAAAiAACgAACYAABOAAAMAVyTAVxNAVoVAABYAVwXAVrZAABaAVvjAVulAAAiAACgAAAgAACcAADeAACwAWnNAWKdAWDTAV4lAAAiAV6VAABYAWARAV9hAADeAV_jAADaAAAwAWCjAADaAAAmAWJRAWGhAADeAWIlAAD8AAA6AAAKAWYRAWXhAWUTAWPlAAAiAWRVAABYAWTjAABMAAAgAWWlAAE4AACIAABIAWmTAWbVAABYAWlhAWkXAWfZAABaAWjjAWilAAAiAAB-AAAgAAB6AABIAAAKAW5hAW4RAW3TAWslAAAiAWuVAABYAW2dAW1XAWyZAABaAW0jAABMAADyAACYAAD2AAAMAAAIAXJdAXIRAXHTAW-VAABYAXGjAXFXAXCZAABaAXElAAAiAAFQAACYAAAwAAAMAAAIAABIAaafAYZFAXkBAXZNAXQdAAAoAXShAACUAXURAAAIAXWlAADEAXYVAAAQAACgAXbdAAAoAXdhAACUAXjRAXgVAAB4AXilAADEAAD2AADeAX8RAXnhAACUAX1dAXqNAAFEAXsVAAB4AXulAADEAX0TAXxZAACCAXzjAACkAADyAAAMAX7jAX4lAACAAX6TAACkAACIAAAgAX-hAACUAYOdAYFNAYCVAAECAYElAADEAACgAYNjAYIlAACAAYMTAYLVAACEAACgAAAMAAD0AYYNAYXTAYWjAYTlAACAAYVVAACEAACgAAAgAACwAADeAZRBAYcdAAAoAY2NAYnRAYghAAEYAYilAADEAYmjAYlTAAEuAAA6AAAwAYplAADEAYxhAYsVAAAQAYwTAYvjAAEuAAAmAAAKAY1TAY0VAAAQAACgAAAKAZGRAY9hAY6VAAEWAY8lAADEAAD2AZFjAZAlAACAAZETAZDVAACEAAD2AAAyAAAwAZQjAZJlAACAAZPhAZOTAZNVAACEAAD2AAAKAADeAAAuAZ_NAZodAZfjAZWVAACEAZYTAADaAZeRAZbhAADeAZdlAACAAAA6AAAKAZjRAZihAADeAAAwAZnhAZmVAAECAAAmAAAwAZ0RAZzhAZyjAZtVAABOAZvlAACAAZxTAABMAACIAAAgAABIAZ-hAZ9jAZ4lAACAAZ8TAZ7VAACEAAB-AAAKAAAgAABIAaNhAaMRAaLTAaEjAABMAaGlAABKAaKdAaJZAAESAADyAAAgAAAMAAAIAaZdAaYjAaRlAACAAaXRAaWTAaVVAACEAAFQAAAMAAAIAAAwAABIAb4FAaxBAamNAajhAaglAADYAaiVAAAQAAB0AalRAAAIAAAYAawdAaphAABIAavRAasVAAB4AaulAABoAAB0AAAYAAAWAbhdAbMNAa_RAa6TAa3lAACmAa5VAAB2AAB0Aa8VAAB4Aa-lAAFSAAAsAbLhAbGjAbDVAAByAbFlAABgAAB0AbKTAbJVAAEQAABGAAAcAAAYAbgjAbXhAbQlAABgAbWTAbTRAABMAbVVAAByAAB0AAAMAbfRAbeTAbbVAAB2AbdlAACmAAB0AAAMAAAYAADkAb3TAbsRAbrjAbmhAABMAboVAAB2AbqlAACmAAB0AAAgAb2hAb1jAbwlAABgAb0NAbzVAAByAAB0AAAWAAAgAAAYAABkAc6BAcjRAcMhAcBNAb-lAAEiAcAVAAAQAAB0AcLdAcEVAACSAcITAcHlAABKAAB0AcKlAABoAAAsAAAWAciTAcZNAcSdAcRjAADaAAAwAcYjAcVlAAAeAcXVAAAQAAB0AAAwAchdAcgjAcdlAABAAcfVAAC0AAB0AAAwAAAWAADWAc5jAcudActTAcoNAADaAcqlAABAAcsVAAC0AAB0AAAKAc4NAc3TAc2hAczlAAAeAc1VAAAQAAB0AAAYAAAKAAAWAAFCAdSNAdJdAdETAc_jAADaAdDRAdChAADeAAAwAAFCAdIRAdHhAADeAADWAAAKAdRRAdQTAdPhAdOjAABMAAAgAABIAABkAABCAdcdAdbhAdaRAdZTAdYjAABMAADkAAAMAAAIAADcAAAWAi3BAgeFAehNAd4hAdjdAABIAdllAADYAdxfAdoPAADcAdqRAAAIAdsVAAAQAdwjAdvTAAEmAACKAAFMAd3jAd0VAAAQAd2TAAEmAAC4AABQAd6RAAAIAeUfAeFPAd-dAAAWAeAlAAEKAeETAeDVAAAQAACgAABKAeTjAeMdAeJlAABAAeLVAAAQAACgAeSTAePlAAAeAeRVAAAQAACgAACKAAFWAegTAefjAeYdAADaAeePAeblAAAeAedVAAAQAACgAAAYAABQAAE8AfddAfARAelhAABIAexfAeoPAABCAeqVAAB4AewjAetlAABAAevTAAC2AACKAAFMAezVAAB4Ae7PAe2lAABoAe6TAe5jAAC2AABQAAC4Ae_jAe-TAAC2AACKAABGAfChAABIAfSfAfJPAfGVAAA8AfIlAABoAACgAfRjAfMlAABAAfQTAfPVAAC0AACgAABKAAFWAfcPAfbTAfajAfXlAABAAfZVAAC0AACgAABQAAE8AAAYAgHfAfyPAflhAfiVAADUAfklAADYAAD2AfxRAfsTAfpVAAB2AfrlAAAsAAD2AfwjAfvlAADMAADoAADaAADeAgGjAf9hAf2lAABgAf8TAf5RAABMAf7VAAByAAD2AACKAgFRAgETAgBVAAB2AgDlAACmAAD2AACKAADeAAFUAgdTAgSRAgRjAgMhAABMAgOVAAB2AgQlAACmAAD2AABQAgcPAgbhAgajAgXlAABgAgZVAAByAAD2AABQAADeAAAWAAE6AiEfAhVPAg2dAgjNAAAWAglVAAA8AgvRAgohAAAYAgujAgrlAABAAgtTAAAcAAA6AAAwAg1jAgylAABAAg0TAAAcAAAKAAAmAhINAg5lAAEKAhBRAg8hAAAYAhAjAg_TAAAcAAA6AAAwAhHTAhEVAAAQAhGjAAAcAAAmAAAKAhQTAhLjAAAcAhPRAhOhAAAYAAAwAAAuAhURAhThAAAYAAAyAAAKAiDRAhwhAhjNAhadAADeAhclAAEiAhiTAhfVAAAQAhhjAABMAAFMAACKAhrdAhmVAACSAhqTAhpjAABMAAFMAACKAhvTAhujAABMAAFUAACKAh4dAh3jAh0lAABAAh2VAAC0AAEqAAAwAiCNAiBTAh8VAAAQAiAjAh_lAAAeAAEqAAAwAACKAAEoAAAGAigRAifhAiQNAiJlAAEiAiPTAiMdAADeAiOjAABMAABQAAC4AiadAiZjAiUVAABOAiWTAABMAiYlAABAAAC4AABQAieTAidjAABMAABQAAE6AACUAi2PAi1hAiqdAipjAimlAABAAioVAAC0AAC-AABQAi0NAizTAiuVAAAQAiyjAixlAAAeAAC-AAAmAAAKAAFEAACUAAAGAllFAkwdAjzNAjSRAi9hAADeAjLTAjAlAACmAjCVAAB2AjIPAjFfAAAWAjHjAADaAABQAjKjAADaAAFMAjRPAjOfAAAWAjQlAAFSAAC4AACKAjmhAjfjAjWVAAByAjYTAADaAjePAjbfAAAWAjdlAABgAAC4AACKAjlfAjiPAAAWAjkVAAEQAAFMAABQAjuTAjpjAADaAjtPAjsfAAAWAABQAAFWAjyfAjxPAAAWAACKAAE8AkVfAkUPAkDhAj4RAAAYAkCTAj7VAAAaAj9lAAAsAj_jAAAcAkBZAADQAADyAAAMAkPRAkOTAkHlAAAsAkJVAAB2AkLjAAAcAkNZAACCAADyAAAMAkTTAkSjAAAcAAD0AAAMAAAEAkvPAkkRAkjTAkehAkblAABKAkdVAAB2AAEEAkgVAAB2AkilAACmAAEEAAAMAkuhAktjAkolAABgAksTAkrVAAByAAEEAAAMAABQAAEYAAAEAlQPAlPfAlETAk9RAk2hAAAYAk4lAAAsAk6VAAB2Ak8jAAAcAAAgAlBhAlAjAAAcAAAgAlDjAAAcAAAgAlIhAlHlAADYAACIAlORAlNNAlMlAADMAACIAAAMAACwAAAoAlkfAljNAliTAlZRAlWVAAB2AlYlAACmAACiAlhhAlgjAldlAABgAlfVAAByAACiAAAgAABeAACKAAAEAAAoAmVdAl-NAlzfAlqPAAAWAlyRAlthAADeAlxTAlwjAADaAAAwAACKAAAGAl3TAl2jAADaAABQAl9PAl8RAl7hAADeAACUAAAKAACKAmKhAmJRAmIPAmDfAAAYAmHTAmGjAABMAABQAAAMAAAEAAAIAmURAmTfAmSPAmRTAmQjAAAcAAAwAAAMAAAEAACUAAAIAmtNAmiPAmhfAmcTAmbjAAAcAAAgAmgRAmfhAAAYAABIAAAKAAAoAmsfAmrRAmqhAmpTAmojAABMAAAgAACKAABIAAAGAAAoAm1hAm0fAmzPAmyRAAAYAAAIAAAEAAAoAABIA7aHAwRDAq4BAoLFAncdAnFNAm-hAABIAnAfAAAoAnCPAAAEAnERAAAIAAAYAnRPAnIfAAAoAnKRAAAGAnMhAABIAnOTAACKAnQjAAAgAABMAnTfAAAoAnZTAnWRAAAKAnYhAABIAAAYAnbjAAAgAAAcAn0NAnphAngRAAAIAnifAACUAnkPAAAEAnmTAAAMAnojAAAwAAAcAnrRAAAIAntPAAAEAnzfAnwTAAAMAnyjAABQAABMAAAYAoAfAn9TAn4PAACKAn6RAAAKAn8hAACUAADeAn_jAABQAADaAoKPAoDRAAAGAoJhAoGTAACKAoIjAAAwAADaAADeAAAWApBdAoiPAoPfAAAoAoRNAAAEAoTTAACKAodRAoWhAABeAoYjAAAgAoclAobVAACiAAByAABgAohVAoglAACiAACmAAB2AokfAAAoAowTAothAooRAACwAoqNAAAMAoslAACIAADMAovlAACIAADYAo4RAo1hAo0jAAAgAAAcAo3jAAAgAAAcApAhAo_lAo-VAo9jAAAgAAAcAAB2AAAsAAAYAp_NApefApFPAAAEApRRApIhAAEYApKjAABQApQlApNTAAAMApPVAAEEAAByAABgApTTAAAMApZhApYVApXlAAEEAACmAAB2ApdlApcVAAEEAAB2AABKApgPAAAEApyhApnRApkTAAAMApmjAAD0AAAcAppTAAAMApxlApwVApvjApuZAADyAACCAAAcAAB2AAAsAp-RAp1TAAAMAp9VAp8lAp7jAp6ZAADyAADQAAAcAAAsAAAaAAAYAqhRAqOhAqHTAqEfAAE8AqGPAACKAAAWAqNjAqKPAAFWAqMfAABQAAAWAADaAqWjAqRfAABQAqVPAqUVAAFMAAEQAAAWAqgVAqfTAqaPAACKAqefAqdlAAC4AABgAAAWAADaAAByAq3hAqqTAqlPAACKAqpfAqolAAC4AAFSAAAWAq2lAq1VAqwPAqvjAAFMAADaAq0fAqzjAABQAADaAAAWAAB2AACmAADeAtSFArtfArSRAq9PAAAGAq_hAACUArLdArCNAAFEArETAAAKArKVArHjAAAmArJlAAC-AAAeAAAQArNjAABQArRlArQVAAC-AAC0AABAArUhAACUArkNArbdArYTAAE6ArajAABQAABMArdjAABQArjVAriTArhlAAC4AABAAABMAABOArslArnTAAC4ArrdArqjAABQAABMAADeAAEiAsdPArwRAAAGAsEhAr9dAr0NAAEoAr2TAACKAr8VAr5jAAAwAr7lAAEqAAAeAAAQAr_jAAAwAsDlAsCVAAEqAAC0AABAAsSNAsLdAsITAACKAsKjAAFUAABMAsRVAsOTAACKAsQjAAFMAABMAACSAscdAsblAsWTAACKAsaVAsZjAAFMAABMAAAQAAEiAADeAs9dAssNAslTAsiRAAAKAskhAAAyAAAYAsrjAsoRAAAuAsqhAAAwAAAYAAAcAs8lAs1RAswTAAAKAs0VAszjAAAmAAAcAAAQAs7hAs4jAAAwAs6TAAA6AAAcAAAYAAEKAtRNAtQVAtHRAtCjAAAmAtGlAtFTAAAKAAAcAABAAtPhAtKjAAAwAtOlAtNTAAA6AAAcAABAAAAYAAA8AAAWAvQNAuVdAtsfAtXTAAE6AtjRAtaPAAAWAtchAADeAtejAABQAtilAthVAAD2AAByAABgAtljAABQAtrhAtqVAtplAAD2AACmAAB2AABMAuCPAtvjAAFUAt5hAtyRAADeAt0TAACKAt4VAt3lAAD2AACmAAB2AuBlAt8TAACKAuARAt_VAAD2AAByAABMAABgAuQhAuFRAADeAuLTAuIjAADaAuKlAADoAADMAuPVAuOlAAD2AAAsAAB2AuUVAuTlAAD2AADYAADUAuzRAuyhAujfAuaPAAAYAucTAAE8AuejAABQAuilAuhVAACgAAC0AABAAutPAumjAAFWAuslAupTAABKAurVAACgAAC0AABAAuxVAuwlAACgAABoAAA8AABIAvPhAvEfAvDVAu8PAu5jAABGAu7TAACKAAC2AvClAu_TAAC4AvBjAABQAAC2AABoAAB4AvOPAvNVAvIjAAFMAvMlAvLTAACKAAC2AABAAAB4AABCAABIAv6hAv5RAvgfAvVTAAE8AvXjAABQAvfdAvaPAAAYAvelAvdVAACgAAAQAAAeAADaAvwPAvjjAAFWAvrdAvmTAACKAvqlAvpVAACgAAAQAAAeAvvlAvuVAACgAAAQAABAAv4dAv3lAv0TAABKAv2VAACgAAAQAAEKAAAWAAAIAwQdAwPlAwEfAv_jAABQAwDVAwCTAAC4AAEmAAAQAwOPAwNRAwMVAwJjAAFMAwLTAACKAAEmAAAQAAAIAADcAADYAABIA2lPAzWfAx5FAw4BAwhNAwYdAAAWAwahAADcAwcRAAAIAweTAAAMAwgjAADkAABMAwrdAwkRAABCAwmTAABkAwohAABIAwqjAAAgAABMAwxTAwuRAAAKAwwhAADWAADeAw3jAw0RAAFCAw2hAAAwAADeAADaAxQRAw7jAAFCAxHdAw-NAAAWAxATAAAKAxChAAAYAxGlAxFVAAB0AAAQAAAeAxJTAAAKAxPNAxOlAxNVAAB0AAC0AABAAADaAxohAxTTAADWAxdNAxWdAAAWAxYjAAAwAxclAxbVAAB0AAC0AABAAxldAxgjAAAwAxklAxjVAAB0AAAQAAAeAxnjAAAwAADaAx0NAxrdAAAWAxzVAxwTAxvlAAAsAABoAxylAAB0AABKAACSAx4lAx3VAAB0AAAQAAEiAzBBAySdAx9TAABkAyJRAyAhAAAYAyCjAAAgAyIlAyFNAAAWAyHVAAB0AAByAABgAyLjAAAgAyRhAyQVAyPlAAB0AACmAAB2AABMAyoNAyVjAADkAyfhAyYRAAAYAyaTAAAMAyeVAydlAAB0AACmAAB2AynlAyiTAAAMAymRAylVAAB0AAByAABMAABgAy2RAyrhAAAYAyxjAyuTAAAcAywVAABGAAEQAy1VAy0lAAB0AABgAAByAy8TAy7VAy6lAAAsAAFSAAB4AzAlAy_VAAB0AAB2AACmAzNNAzEdAAAWAzMhAzHRAAAYAzLVAzKlAAB0AABoAAB4AABIAzRhAzQRAAAYAAAIAzVlAzUVAAB0AAAQAADYA1YFA0hBAz0NAznhAzcdAABIAzejAAAwAzmlAzhRAAAIAzjTAAAMAzlVAAFQAACEAACAAzpRAAAIAzrTAAAMAzzjAzylAzvdAAAgAzxZAADyAAESAABKAABMA0MdA0BRAz4hAABIAz6jAAAgA0AlAz9TAAAKAz_VAAB-AACEAACAA0DhAABIA0FjAAAgA0LVA0KlA0JTAACIAABMAACAAABOA0WjA0TRA0QhAAAwA0SVAAAmAAECA0VhAAAwAADeA0gVA0fTA0aRAAAKA0ehA0dlAAA6AACAAADeAADaAACEA1XdA0-NA0vRA0mjAAAuA0ulA0phAADeA0rTAAAKA0tVAAD2AACEAACAA05hA0yjAAAwA04lA01TAAAyA03VAAD2AACEAACAA09VA08lAAD2AADEAAEWA1ORA1NlA1GhA1DTAAAKA1FVAACgAAAQA1MVA1JTAAAKA1LjAAAmAAEuAAAQAADEA1WhA1VlA1SjAAAwA1UTAAA6AAEuAADEAAEYAAAoA2OBA13RA12hA1ndA1eNAADeA1gTAACwA1ijAAAgA1mlA1lVAACgAACEAACAA1xNA1qjAAD0A1wlA1tTAAAMA1vVAACgAACEAACAA11VA10lAACgAADEAAECAACUA2NhA2AdA17jAAAgA1_lA1-TAACIAACkAACAA2MNA2LVA2KlA2FTAAAMA2JZA2IjAADyAACkAACCAADEAAB4AAFEAACUA2aNA2ZdA2YhA2TRAADeA2XVA2WlAAD2AADEAAB4AACUAAAoA2kdA2jhA2iRA2hlA2gVAACgAAAQAADEAAAIAACUAAAoA6ffA5EBA3_FA3MNA27hA2sdAABIA2uRAAAIA2wTAAAMA26VA2zjAAAwA21XAACYA25ZA24lAAFQAAAiAABaAABYA29RAAAIA2_TAAAMA3LlA3KVA3DdAAD2A3FXAACYA3JZA3IjAADyAABMAABaAABYAAAiA3qdA3dRA3QTAAAKA3cVA3ThAABIA3VXAAB6A3bZA3YjAAAgA3alAAB-AAAiAABaAABYA3fhAABIA3jTA3ilAACIAAE4A3plA3oVA3njAAAgAABMAABYAAAiA3yTA3tRAAAKA3xhA3wlAAA6AAD8AADeA3-lA39VA34RA33jAAAmAADaA38hA37jAAAwAADaAADeAABYAAAiA5DRA4qhA4RdA4ETAACwA4GNAADeA4QVA4JXAACcA4PZA4MjAAAgA4OlAACgAAAiAABaAABYA4fNA4UTAAAMA4eVA4XjAABOA4ZXAACYA4dZA4clAACgAAAiAABaAABYA4lTA4kVA4jlAABKAAD8AACWA4pVA4olAACgAAAiAABYA40dA4zlA4uTAACIA4yVA4xjAAAgAAEcAABYAADYA5CNA5BlA44TAAAMA5AVA47XAACYA4_ZA4-jAADyAAEcAABaAABYAADYAAEoAAAGA56dA55NA5wFA5XRA5KTAAAKA5WVA5NjAAAmA5PhAADeA5RXAAB6A5VZA5UlAAD2AAAiAABaAABYA5lhA5aTAAAyA5kVA5dXAAEOA5jZA5gjAAAwA5ilAAD2AAAiAABaAABYA5rTA5qVA5plAADoAAE4AACWA5vVA5ulAAD2AAAiAABYA54RA5zhAADeA53VA52lAAD2AADYAACWAAAGAAAEA6eNA6VFA6UlA6LRA6ATAAAKA6KVA6DhAACgA6FXAAB6A6JZA6InAAC8AABUAABaAABYA6ThA6SVA6PTAAA6A6RnAAC6AABUAACWAABeAABoA6dRA6chA6blA6aVAACgAACWAABoAABIAAAGAAAEA7FBA62FA6rTA6kNAAAMA6qdA6nRAAAKA6phAABIAAAYAAAWA61jA6uhAAAwA60RA6xdAAAgA6zNAAAIAAAWAAAYAAAcA7EhA7DRA6-TA67dAACwA69NAAAMAAAWA7CVA7BlAACgAAAiAABYAAAGAACUA7ZdA7YNA7TFA7OTA7LRAAAKA7NhAAAyAAAYA7SVA7RjAADiAAAcAABYA7XVA7WlAAD2AADEAACWAAAEAAAoBLMTBA_PA7ifA7fjAAAcA7hlAAAsAAASA-sDA81BA7-FA7xdA7oNAAAEA7qRAAAGA7slAABWA7uhAABIA7wnAABUAADGA7zNAAAEA71RAAAGA79hA74jAAEcA78VA77lAAEqAAASAADiAADeA8ehA8HRA8CdAABeA8ElAABKA8GjAABMAAASA8NdA8KlAABWA8MnAABUAADGA8PNAAAEA8dXA8cVA8bnA8ajA8ZZA8YlA8XpAABwAAEwAAFSAACCAAAuAAEyAAB4AAB6A8idA8hlAABWAADYA8kNAAAEA80RA8zjA8yXA8xlA8wnA8vVA8uZA8tpAABwAADOAAEMAAEQAAC6AADYAAEOAAAwAADeA-BdA9MNA9DhA86RAADeA88FAAEoA9CXA8_jAADaA9BlAADoAAASAAB6A9JFA9GjAADaA9IlAADoAAASA9LjAADaAAAwA9ehA9TRA9QlAABKA9SjAABMAAASA9dFA9cXA9XjAAEcA9blA9aVAAEqAAAQAAASAACYAAAIA9wFA9hRAAAGA9vlA9uXA9tVA9snA9rZA9qjA9ppAABwAAEeAAD0AADuAAEgAAAQAACYAAEiA-ARA9_jA9-XA99lA98nA97VA96ZA95pAABwAADOAADuAAAQAAC6AADYAACYAAAwAAAIA-XhA-WjA-FRAABMA-HFAAEcA-VNA-UXA-TnA-SVA-RZA-QlA-PpAABwAABqAABoAACCAAB4AABuAAB6AAAIAAAgA-rFA-aRAAAGA-qNA-pVA-olA-nXA-mnA-lZA-kjA-jpAABwAABqAAAgAACyAABuAACcAABoAACSAADeAABIBA-jA_1dA-wNAADaA_ERA-zhAABMA_DFA-2BAAC2A_CXA_BlA_AnA-_VA--ZA-9pAABwAADAAADuAAAQAADCAADEAACYAACUA_khA_VBA_IFAABIA_UXA_TnA_SVA_RZA_QlA_PpAABwAADAAADEAACCAAB4AADCAAB6A_jXA_iFA_hlA_gnA_fVA_eZA_dpAABwAADAAADuAAAQAADCAADEAAAIAACYA_0BA_zFA_yXA_xlA_wnA_vVA_uZA_tpAABwAADAAAESAAEWAADCAADEAAEUAACUAAEYBAbhA_4RAABMBAKNBAJBA_8FAAEmBAIXBAHnBAGVBAFZBAElBADpAABwAADAAADEAACCAAB4AADCAAB6AAAoBAaBBAZFBAYXBAXlBAWnBAVVBAUZBATpAABwAADAAAD-AAECAADCAADEAAEAAAFEAAAoBA9BBA8FBAtNBAgRAAAIBAsXBArlBAqnBApVBAoZBAnpAABwAADAAAESAAEWAADCAADEAAEUBA7XBA6RBA5lBA4nBA3VBA2ZBA1pAABwAADAAAD-AAECAADCAADEAADeAAEAAACUAAAoAABQBG_DBD4BBCBFBBgNBBJhBBGjAAEmBBIlAAFOAAASBBRdBBMjAADaBBOfAAAoBBQlAADoAAASBBdfBBURAAAIBBaVBBXlAAEEBBZjAAEuAAASBBcjAAEuAABOBBfRAAAIAAAYBBwdBBjfAAAoBBtRBBmjAAC2BBslBBphAABIBBrVAAB-AABGAAASBBvhAABIAAAYBCAfBB3jBB0RAACkBB2hAACUAADeBB_VBB-lBB7RAAC-BB9hAACUAADeAAASAADiAAAWBC7RBCIhBCFjAABMBCHlAABKAAASBC6jBCbNBCMdAADaBCOfAAEuBCaXBCZlBCYnBCXVBCWZBCVpAABwAADOAADQAADUAAC6AADYAADSBCrdBCefAAAoBCqXBCplBConBCnVBCmZBClpAABwAADOAADQAADUAAC6AADYAADSBC5XBC4fBC3lBC2nBC1VBC0ZBCzpAABwAADOAAEMAAEQAAC6AADYAAAWAAEOAAAwBDXfBDENBC_jAAEuBDDVBDClAAEEAAASAAAmBDGdAAAoBDWhBDVXBDUVBDTnBDSjBDRZBDQlBDPpAABwAAEwAAFSAACCAAAuAAEyAAB4AAB6AADeBD3hBD2jBD1nBDoNBDddAADaBDnXBDmVBDlZBDklBDjpAABwAADIAADMAACCAAB4AAB6BD0XBDzdBDyVBDxZBDwlBDvpAABwAADIAADMAACCAAB4AAAWAAB6AADKAAFCAAAYBFmdBEHNBD8jAADaBEAFBD_lAADoAAASBEGhBEDRAADeBEFlAADoAAASAAAwBE9fBEShBEPRBEMjAABMBEOlAABKAAASBERFAACUAAAIBEsFBEdRBEcXBEXjAACkBEblBEaVAAC-AAAQAAASAACYBErlBEqXBEpVBEonBEnZBEmjBElpAABwAAEeAAD0AADuAAEgAAAQAACYAAEiBE8RBE7jBE6XBE5lBE4nBE3VBE2ZBE1pAABwAADOAADuAAAQAAC6AADYAACYAAAwAAAIBFThBFCRBFBjAABMAADkBFSFBFRjBFQXBFPlBFOnBFNVBFMZBFLpAABwAAEGAADuAAAQAAEIAAEKAACYAADkAAAIBFlFBFkjBFjRBFiXBFhlBFgnBFfVBFeZBFdpAABwAAEGAADuAAAQAAEIAAEKAACYAAAYAADkAADcBGuNBGXFBGWjBF7fBFsRAACkBFuhAACUBF6XBF5lBF4nBF3VBF2ZBF1pAABwAABqAACyAACSAABuAABoAACcBGVXBGKRBF_hAABMBGJlBGInBGHVBGGZBGFpAABwAABqAAA-AAA8AABuAABoBGUVBGTnBGSZBGRlBGQpAABwAABqAABoAAA-AABuAAA8AABsAAAgBGthBGcRBGbjAABMAAAgBGsfBGrVBGqlBGpXBGonBGnZBGmjBGlpAABwAABqAAAgAACCAABuAAB6AABoAAB4AABCAABIBG-fBG3hBG2jBGzRAABMBG1FAACUAAAIAAAgBG9FBG8RBG7jAACkAAAgAADeAABIAAAWBKlfBIadBHZNBHOhBHFRAADeBHNXBHIjAADaBHMFBHLlAADoAAASAAAGAACqBHQjAADaBHYFBHXRBHWXBHVlAADoAAASAACqAAFWAAAwBH_RBHkhBHjXBHiVBHflAABKBHhjAABMAAASAACWAACqBH-XBHvFBHuBBHtVBHqlAAB-BHsjAAC2AAASAACWAAAEBH9VBH8lBH7BBH6nBH5ZBH4jBH3pAABwAADOAAAwAACsAAC6AAAEAADYAACWAACqBIHhBIGXBIFFBIEBAABIAAAEAAAGAACqBIZFBIYBBIXXBIWVBIVlBIUnBITZBISjBIRpAABwAAE0AAFWAACsAAE2AAE4AACWAACqAAAEAAAGBJ6NBJRBBIuhBIlRBIkXBIhjAABMBIjlAABKAAASAACqBItFBIsXBIpjAAEmBIrlAAFOAAASAACqAAAGBJAFBIxRAAAIBI_XBI-VBI9lBI8nBI7ZBI6jBI5pAABwAAE0AAFWAACsAAE2AAE4AACWAACqBJQRBJPXBJOjBJNlBJMnBJLVBJKZBJJpAABwAADOAACsAACWAAC6AADYAAAwAACqAAAGBJnhBJmVBJXRBJWlAABKAABoBJlXBJklBJjFBJinBJhZBJgjBJfpAABwAABqAAAgAACsAABuAAAGAABoAACqAACWBJ5RBJ4jBJ3XBJ2FBJ1lBJ0nBJzVBJyZBJxpAABwAABqAACsAACWAABuAABoAABIAACqAAAgAABeBKkBBKRhBKARBJ_jAABMAAFUBKQFBKPXBKOVBKNlBKMnBKLZBKKjBKJpAABwAAD4AAFUAACsAAD6AAD8AACWAACqAAAGBKjFBKiXBKhRBKgVBKflBKenBKdZBKcjBKbpAABwAAD4AAFUAACsAAD6AAD8AACWAADeAACqAAEoAAAEBK7dBK6jBKxhBKqNAADaBKsRAABMBKwBBKvFAABIAAAGAAAEBK5RBK0NAADaBK4BBK3FAAC2AACUAAAEAAAYAABQBLLBBLKNBLFhBLEjBLBFAAEmBLDRAABMAAAGAABQBLJFBLIRAAAIAAAYAACUAAAWAAAoBNqlBNpVBMiPBL3NBLSdAAD2BLkBBLVfAAB0BLdFBLYhAAFQBLaDAAAEBLcRAAAIAAE8BLjRBLghAACgBLiDAAAEAACUAAAKBLuRBLnfAAB0BLtDBLqhAACgBLsFAAAGAABIAAAoBL2hBL1FBLyfAAB0BL0DAAEqAAAoAAAKAACwBMLRBL6fAAB0BMEdBMDBBL-DAACiBMAhAACgBMCFAAB-AACUAAAMBMKDBMHhAACgBMJFAAAGAAAyAAE6BMXdBMWBBMVFBMQfAAB0BMSDAACiBMUhAABIAAE8AAAKAAAMBMhFBMgBBMbfAAB0BMfDBMehAAEqAADeAAE6AAAMAAAKBNoDBNJfBM4RBMvNBModAAD2BMqBAAEEBMshAACgBMuFAAC-AABIBM3BBMyFAAC-BM0hAACgBM2dAAAoAAAyAAAMBNIFBNBBBM8NAAEEBM-dAAAoBNAhAACUAADeBNFdBNENAAD2AAAMBNHhAACUAACwAAAKBNZdBNUFBNNNAAD2BNTBBNQRAAB-BNShAABIAAAYAAAMBNYRBNXhAACgAADWAAAKBNnBBNiFBNhNBNehAAFQBNgRAAAIAAAYAAAWBNmRBNlhAACgAADWAAAKAABkAACKAAAAAAAC"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00116
