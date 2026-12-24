module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[771, 1542, 3084, 2313, 6168, 1285, 4369, 4626, 197376, 200978, 332052, 5188, 332100, 397892, 6216, 394752, 4674, 332865, 791624, 393222, 4642, 2570, 12930, 589833, 1577482, 788741, 1310740, 592387, 592128, 789504, 1579008, 1118464, 1118723, 329996, 327685, 786444, 659992, 4417, 660040, 4385, 660008, 12673, 668296, 1184256, 655370, 393989, 1577225, 1184003, 196611, 6184, 14472, 1185802, 1120265, 657920, 395788, 788998, 328454, 198149, 791576, 791592, 799880, 1315840, 592901, 658438, 197894, 5140, 5156, 13444, 1577996, 329219, 328960, 394499, 1315077, 1316876, 1119237, 657667, 1315334, 1184774, 656137, 199177, 330761, 787721, 787978, 590602, 198922, 396298, 656908, 591116, 1313816, 1182232, 1572888, 1116440, 17428, 9236, 33844, 1179666, 594200, 595985, 332817, 661522, 1114129, 1312017, 398354, 792596, 8465, 1575185, 1180433, 1181204, 1115412, 8722, 1312274, 1114898, 201233, 1575956, 16914, 33330, 1575442, 397844]


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000002 : MaskForcesClause (m := 24) fixedMasks 4112 0 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 1 (.leaf 7) (.pivot 2 (.pivot 10 (.leaf 65) (.pivot 17 (.pivot 18 (.leaf 117) (.pivot 3 (.pivot 19 (.leaf 36) (.pivot 11 (.leaf 4) (.leaf 29))) (.pivot 0 (.pivot 8 (.leaf 6) (.pivot 16 (.leaf 112) (.leaf 70))) (.pivot 8 (.pivot 16 (.leaf 8) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 23)) (.leaf 80))) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 81)) (.leaf 3)))))) (.pivot 0 (.pivot 8 (.leaf 6) (.pivot 3 (.pivot 11 (.leaf 4) (.pivot 16 (.pivot 18 (.leaf 34) (.pivot 19 (.leaf 23) (.leaf 29))) (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 28)) (.leaf 70)))) (.pivot 16 (.pivot 18 (.leaf 34) (.pivot 11 (.pivot 19 (.leaf 97) (.leaf 44)) (.leaf 85))) (.pivot 11 (.pivot 18 (.pivot 19 (.leaf 103) (.leaf 44)) (.leaf 70)) (.leaf 84))))) (.pivot 3 (.pivot 11 (.leaf 4) (.pivot 18 (.pivot 16 (.pivot 8 (.leaf 10) (.pivot 19 (.leaf 35) (.leaf 75))) (.leaf 48)) (.pivot 8 (.pivot 16 (.pivot 19 (.leaf 96) (.leaf 29)) (.leaf 48)) (.leaf 71)))) (.pivot 18 (.pivot 16 (.pivot 8 (.leaf 10) (.pivot 11 (.pivot 19 (.leaf 103) (.leaf 44)) (.leaf 3))) (.leaf 48)) (.pivot 8 (.pivot 16 (.pivot 11 (.pivot 19 (.leaf 28) (.leaf 44)) (.leaf 85)) (.leaf 48)) (.leaf 71))))))) (.pivot 3 (.pivot 0 (.pivot 8 (.leaf 6) (.pivot 11 (.leaf 4) (.pivot 19 (.pivot 17 (.leaf 36) (.pivot 18 (.pivot 10 (.leaf 58) (.pivot 16 (.leaf 23) (.leaf 64))) (.leaf 19))) (.pivot 16 (.pivot 17 (.leaf 112) (.pivot 10 (.pivot 18 (.leaf 98) (.leaf 19)) (.leaf 63))) (.leaf 28))))) (.pivot 17 (.pivot 19 (.leaf 36) (.pivot 11 (.leaf 4) (.pivot 8 (.pivot 16 (.leaf 8) (.pivot 10 (.pivot 18 (.leaf 15) (.leaf 34)) (.leaf 62))) (.pivot 10 (.pivot 18 (.leaf 15) (.leaf 25)) (.leaf 5))))) (.pivot 11 (.leaf 4) (.pivot 19 (.pivot 18 (.pivot 10 (.leaf 58) (.pivot 8 (.pivot 16 (.leaf 96) (.leaf 48)) (.leaf 5))) (.leaf 19)) (.pivot 8 (.pivot 16 (.pivot 10 (.pivot 18 (.leaf 70) (.leaf 19)) (.leaf 63)) (.leaf 48)) (.leaf 75)))))) (.pivot 0 (.pivot 8 (.leaf 6) (.pivot 17 (.pivot 16 (.leaf 112) (.pivot 10 (.pivot 18 (.leaf 15) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 35)) (.leaf 33))) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 87)) (.leaf 2)))) (.pivot 16 (.pivot 18 (.pivot 10 (.leaf 98) (.pivot 11 (.pivot 19 (.leaf 97) (.leaf 44)) (.leaf 2))) (.leaf 19)) (.pivot 10 (.pivot 18 (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 44)) (.leaf 84)) (.leaf 19)) (.leaf 64))))) (.pivot 17 (.pivot 8 (.pivot 16 (.leaf 8) (.pivot 18 (.pivot 10 (.leaf 15) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 23)) (.leaf 2))) (.leaf 34))) (.pivot 10 (.pivot 18 (.leaf 15) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 35)) (.leaf 3))) (.leaf 5))) (.pivot 16 (.pivot 18 (.pivot 8 (.pivot 10 (.leaf 70) (.pivot 11 (.pivot 19 (.leaf 28) (.leaf 44)) (.leaf 2))) (.pivot 11 (.pivot 10 (.pivot 19 (.leaf 29) (.leaf 44)) (.leaf 5)) (.leaf 3))) (.leaf 19)) (.leaf 48))))))) (.pivot 10 (.pivot 2 (.leaf 65) (.pivot 18 (.pivot 3 (.pivot 11 (.leaf 4) (.pivot 19 (.leaf 58) (.pivot 8 (.pivot 0 (.leaf 6) (.pivot 16 (.leaf 70) (.pivot 1 (.pivot 17 (.leaf 102) (.leaf 53)) (.leaf 27)))) (.pivot 16 (.pivot 0 (.leaf 98) (.pivot 1 (.pivot 17 (.leaf 102) (.leaf 53)) (.leaf 0))) (.leaf 28))))) (.pivot 0 (.pivot 8 (.leaf 6) (.pivot 16 (.leaf 98) (.pivot 17 (.pivot 1 (.leaf 102) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 83)) (.leaf 21))) (.leaf 8)))) (.pivot 1 (.pivot 17 (.leaf 102) (.pivot 8 (.pivot 16 (.leaf 70) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 23)) (.leaf 79))) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 78)) (.leaf 3)))) (.pivot 8 (.pivot 16 (.leaf 70) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 23)) (.leaf 21))) (.leaf 0))))) (.pivot 8 (.pivot 0 (.leaf 6) (.pivot 3 (.pivot 11 (.leaf 4) (.pivot 16 (.pivot 19 (.leaf 96) (.pivot 1 (.pivot 17 (.leaf 9) (.leaf 53)) (.leaf 55))) (.leaf 34))) (.pivot 16 (.pivot 19 (.pivot 11 (.leaf 28) (.pivot 1 (.pivot 17 (.leaf 9) (.leaf 54)) (.leaf 21))) (.leaf 35)) (.leaf 34)))) (.pivot 11 (.pivot 3 (.leaf 4) (.pivot 19 (.pivot 0 (.pivot 16 (.leaf 97) (.pivot 1 (.pivot 17 (.leaf 99) (.leaf 8)) (.leaf 56))) (.pivot 1 (.pivot 17 (.leaf 99) (.leaf 45)) (.leaf 0))) (.leaf 35))) (.pivot 0 (.pivot 16 (.pivot 1 (.pivot 17 (.leaf 48) (.pivot 3 (.pivot 19 (.leaf 23) (.leaf 53)) (.leaf 54))) (.pivot 3 (.pivot 19 (.leaf 23) (.leaf 55)) (.leaf 21))) (.pivot 1 (.pivot 17 (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 28)) (.leaf 33)) (.leaf 8)) (.leaf 56))) (.pivot 17 (.pivot 1 (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 25)) (.leaf 3)) (.leaf 0)) (.leaf 45))))))) (.pivot 8 (.pivot 0 (.leaf 6) (.pivot 11 (.pivot 3 (.leaf 4) (.pivot 16 (.pivot 19 (.leaf 28) (.pivot 2 (.pivot 18 (.leaf 10) (.pivot 1 (.pivot 17 (.leaf 9) (.leaf 15)) (.leaf 82))) (.pivot 1 (.pivot 17 (.leaf 9) (.leaf 86)) (.leaf 1)))) (.pivot 19 (.pivot 1 (.pivot 17 (.leaf 99) (.pivot 2 (.pivot 18 (.leaf 103) (.leaf 15)) (.leaf 57))) (.pivot 2 (.pivot 18 (.leaf 103) (.leaf 69)) (.leaf 1))) (.leaf 23)))) (.pivot 16 (.pivot 2 (.pivot 18 (.leaf 10) (.pivot 17 (.pivot 1 (.leaf 9) (.pivot 3 (.pivot 19 (.leaf 96) (.leaf 29)) (.leaf 21))) (.leaf 15))) (.pivot 1 (.pivot 17 (.leaf 9) (.pivot 3 (.pivot 19 (.leaf 96) (.leaf 53)) (.leaf 2))) (.leaf 1))) (.pivot 1 (.pivot 17 (.pivot 2 (.pivot 18 (.leaf 19) (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 29)) (.leaf 80))) (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 62)) (.leaf 2))) (.pivot 2 (.pivot 18 (.pivot 3 (.pivot 19 (.leaf 35) (.leaf 53)) (.leaf 79)) (.leaf 15)) (.leaf 57))) (.pivot 18 (.pivot 2 (.pivot 3 (.pivot 19 (.leaf 35) (.leaf 27)) (.leaf 21)) (.leaf 1)) (.leaf 69)))))) (.pivot 11 (.pivot 3 (.leaf 4) (.pivot 19 (.pivot 0 (.pivot 16 (.leaf 97) (.pivot 17 (.pivot 1 (.leaf 99) (.pivot 2 (.pivot 18 (.leaf 103) (.leaf 70)) (.leaf 1))) (.leaf 8))) (.pivot 1 (.pivot 17 (.leaf 99) (.pivot 2 (.pivot 18 (.leaf 103) (.leaf 15)) (.leaf 5))) (.leaf 0))) (.pivot 0 (.pivot 16 (.pivot 1 (.pivot 17 (.leaf 48) (.pivot 2 (.pivot 18 (.leaf 34) (.leaf 15)) (.leaf 86))) (.pivot 2 (.pivot 18 (.leaf 34) (.leaf 82)) (.leaf 1))) (.pivot 1 (.pivot 17 (.pivot 2 (.pivot 18 (.leaf 19) (.leaf 70)) (.leaf 87)) (.leaf 8)) (.leaf 83))) (.pivot 17 (.pivot 1 (.pivot 2 (.pivot 18 (.leaf 19) (.leaf 81)) (.leaf 5)) (.leaf 0)) (.leaf 78))))) (.pivot 0 (.pivot 16 (.pivot 1 (.pivot 17 (.leaf 48) (.pivot 18 (.pivot 2 (.leaf 34) (.pivot 3 (.pivot 19 (.leaf 23) (.leaf 53)) (.leaf 2))) (.leaf 15))) (.pivot 2 (.pivot 18 (.leaf 34) (.pivot 3 (.pivot 19 (.leaf 23) (.leaf 29)) (.leaf 21))) (.leaf 1))) (.pivot 17 (.pivot 18 (.pivot 1 (.pivot 2 (.leaf 19) (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 28)) (.leaf 2))) (.pivot 3 (.pivot 2 (.pivot 19 (.leaf 35) (.leaf 28)) (.leaf 1)) (.leaf 21))) (.leaf 70)) (.leaf 8))) (.pivot 1 (.pivot 2 (.pivot 17 (.pivot 18 (.leaf 19) (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 29)) (.leaf 3))) (.pivot 19 (.pivot 3 (.pivot 18 (.leaf 35) (.leaf 15)) (.leaf 3)) (.leaf 53))) (.leaf 5)) (.leaf 0))))))) 4112 0 (by decide +kernel)
theorem forces_000605 : MaskForcesClause (m := 24) fixedMasks 1053184 16 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 2 (.pivot 10 (.leaf 1) (.pivot 18 (.leaf 76) (.pivot 8 (.pivot 0 (.leaf 0) (.pivot 3 (.pivot 11 (.leaf 21) (.pivot 19 (.leaf 24) (.leaf 29))) (.pivot 16 (.leaf 31) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 23)) (.leaf 80))))) (.pivot 11 (.pivot 3 (.leaf 21) (.pivot 19 (.leaf 30) (.pivot 0 (.pivot 16 (.leaf 32) (.leaf 70)) (.leaf 81)))) (.pivot 19 (.pivot 3 (.leaf 24) (.pivot 0 (.pivot 16 (.leaf 32) (.leaf 70)) (.leaf 3))) (.leaf 29)))))) (.pivot 3 (.pivot 11 (.leaf 21) (.pivot 19 (.leaf 24) (.pivot 0 (.pivot 8 (.leaf 0) (.pivot 10 (.pivot 16 (.leaf 32) (.leaf 28)) (.pivot 16 (.leaf 32) (.leaf 28)))) (.pivot 10 (.pivot 18 (.leaf 61) (.pivot 8 (.pivot 16 (.leaf 31) (.leaf 34)) (.leaf 25))) (.pivot 8 (.pivot 16 (.leaf 31) (.leaf 62)) (.leaf 5)))))) (.pivot 0 (.pivot 8 (.leaf 0) (.pivot 10 (.pivot 18 (.leaf 61) (.pivot 16 (.leaf 32) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 35)) (.leaf 33)))) (.pivot 16 (.leaf 32) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 87)) (.leaf 2))))) (.pivot 10 (.pivot 18 (.leaf 61) (.pivot 16 (.pivot 8 (.leaf 31) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 35)) (.leaf 3))) (.leaf 34))) (.pivot 8 (.pivot 16 (.leaf 31) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 23)) (.leaf 2))) (.leaf 5)))))) (.pivot 17 (.leaf 43) (.pivot 10 (.pivot 2 (.pivot 0 (.pivot 8 (.leaf 5) (.pivot 3 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 68) (.pivot 16 (.leaf 74) (.leaf 28)))) (.pivot 16 (.leaf 74) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 44)) (.leaf 84))))) (.pivot 3 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 68) (.pivot 8 (.pivot 16 (.leaf 31) (.leaf 48)) (.leaf 75)))) (.pivot 16 (.pivot 8 (.leaf 31) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 44)) (.leaf 3))) (.leaf 48)))) (.pivot 18 (.leaf 61) (.leaf 19))) (.pivot 2 (.pivot 8 (.pivot 0 (.pivot 3 (.pivot 11 (.leaf 3) (.pivot 18 (.leaf 72) (.pivot 19 (.leaf 46) (.leaf 29)))) (.pivot 18 (.leaf 72) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 44)) (.leaf 85)))) (.pivot 16 (.leaf 31) (.leaf 48))) (.pivot 11 (.pivot 3 (.pivot 18 (.leaf 73) (.pivot 0 (.pivot 16 (.leaf 52) (.leaf 70)) (.leaf 71))) (.pivot 19 (.leaf 30) (.leaf 44))) (.pivot 0 (.pivot 16 (.pivot 18 (.leaf 34) (.pivot 3 (.pivot 19 (.leaf 23) (.leaf 29)) (.leaf 85))) (.pivot 3 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 28)) (.leaf 70)) (.leaf 84))) (.pivot 3 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 75)) (.leaf 71)) (.leaf 3))))) (.pivot 8 (.pivot 11 (.pivot 0 (.pivot 3 (.leaf 3) (.pivot 19 (.leaf 30) (.leaf 44))) (.pivot 16 (.leaf 31) (.leaf 48))) (.pivot 19 (.pivot 0 (.pivot 3 (.leaf 46) (.leaf 2)) (.pivot 16 (.leaf 31) (.leaf 48))) (.leaf 63))) (.pivot 11 (.pivot 0 (.pivot 3 (.pivot 16 (.leaf 52) (.leaf 64)) (.pivot 19 (.leaf 30) (.leaf 44))) (.leaf 5)) (.pivot 0 (.pivot 3 (.pivot 16 (.pivot 19 (.leaf 23) (.leaf 63)) (.leaf 64)) (.leaf 2)) (.leaf 5)))))))) 1053184 16 (by decide +kernel)
theorem forces_000854 : MaskForcesClause (m := 24) fixedMasks 1052672 528 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 2 (.pivot 8 (.pivot 0 (.leaf 5) (.pivot 3 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 68) (.pivot 1 (.pivot 17 (.leaf 77) (.leaf 53)) (.pivot 16 (.leaf 31) (.leaf 27))))) (.pivot 1 (.pivot 16 (.leaf 31) (.pivot 17 (.leaf 77) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 23)) (.leaf 79)))) (.pivot 16 (.leaf 31) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 23)) (.leaf 21)))))) (.pivot 11 (.pivot 3 (.leaf 2) (.pivot 1 (.pivot 17 (.leaf 77) (.pivot 19 (.leaf 30) (.pivot 0 (.pivot 16 (.leaf 74) (.leaf 8)) (.leaf 78)))) (.pivot 0 (.pivot 16 (.leaf 74) (.pivot 19 (.leaf 30) (.leaf 83))) (.leaf 0)))) (.pivot 1 (.pivot 17 (.leaf 77) (.pivot 19 (.pivot 3 (.leaf 68) (.pivot 0 (.pivot 16 (.leaf 74) (.leaf 8)) (.leaf 3))) (.leaf 53))) (.pivot 0 (.pivot 16 (.leaf 74) (.pivot 3 (.pivot 19 (.leaf 68) (.leaf 28)) (.leaf 21))) (.leaf 0))))) (.pivot 18 (.leaf 61) (.pivot 1 (.pivot 0 (.pivot 8 (.pivot 3 (.pivot 11 (.leaf 3) (.pivot 17 (.leaf 47) (.pivot 19 (.leaf 46) (.leaf 53)))) (.pivot 17 (.leaf 47) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 35)) (.leaf 54)))) (.pivot 3 (.pivot 11 (.pivot 16 (.leaf 52) (.pivot 17 (.leaf 51) (.leaf 8))) (.pivot 16 (.pivot 17 (.leaf 48) (.pivot 19 (.leaf 23) (.leaf 53))) (.pivot 17 (.pivot 19 (.leaf 44) (.leaf 28)) (.leaf 8)))) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 35)) (.pivot 16 (.pivot 17 (.leaf 48) (.leaf 54)) (.leaf 33))))) (.pivot 3 (.pivot 11 (.pivot 17 (.leaf 51) (.pivot 8 (.pivot 16 (.leaf 31) (.leaf 34)) (.leaf 45))) (.pivot 8 (.pivot 16 (.leaf 31) (.leaf 34)) (.pivot 17 (.pivot 19 (.leaf 44) (.leaf 25)) (.leaf 45)))) (.pivot 8 (.pivot 16 (.leaf 31) (.leaf 34)) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 35)) (.leaf 3))))) (.pivot 8 (.pivot 11 (.pivot 0 (.pivot 3 (.leaf 3) (.pivot 19 (.leaf 30) (.leaf 35))) (.pivot 16 (.leaf 31) (.leaf 34))) (.pivot 19 (.pivot 0 (.pivot 3 (.leaf 46) (.leaf 21)) (.pivot 16 (.leaf 31) (.leaf 34))) (.leaf 55))) (.pivot 11 (.pivot 0 (.pivot 3 (.pivot 16 (.leaf 52) (.leaf 56)) (.pivot 19 (.leaf 30) (.leaf 35))) (.leaf 0)) (.pivot 0 (.pivot 3 (.pivot 16 (.pivot 19 (.leaf 23) (.leaf 55)) (.leaf 56)) (.leaf 21)) (.leaf 0))))))) (.pivot 2 (.pivot 8 (.pivot 0 (.pivot 11 (.pivot 3 (.leaf 3) (.pivot 18 (.leaf 72) (.pivot 1 (.pivot 17 (.leaf 47) (.leaf 15)) (.pivot 19 (.leaf 30) (.leaf 82))))) (.pivot 18 (.leaf 72) (.pivot 1 (.pivot 17 (.leaf 47) (.leaf 15)) (.pivot 3 (.pivot 19 (.leaf 46) (.leaf 29)) (.leaf 21))))) (.pivot 11 (.pivot 3 (.pivot 18 (.leaf 73) (.pivot 1 (.pivot 17 (.leaf 51) (.leaf 15)) (.pivot 16 (.leaf 31) (.leaf 69)))) (.pivot 16 (.leaf 31) (.pivot 1 (.pivot 19 (.leaf 30) (.leaf 23)) (.pivot 19 (.leaf 30) (.leaf 23))))) (.pivot 1 (.pivot 18 (.pivot 16 (.leaf 31) (.pivot 17 (.leaf 19) (.pivot 3 (.pivot 19 (.leaf 35) (.leaf 53)) (.leaf 79)))) (.pivot 16 (.leaf 31) (.pivot 3 (.pivot 17 (.pivot 19 (.leaf 44) (.leaf 29)) (.leaf 15)) (.leaf 80)))) (.pivot 16 (.leaf 31) (.pivot 3 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 27)) (.leaf 69)) (.leaf 21)))))) (.pivot 1 (.pivot 11 (.pivot 3 (.pivot 17 (.leaf 51) (.pivot 18 (.leaf 73) (.leaf 15))) (.pivot 17 (.pivot 18 (.leaf 19) (.pivot 0 (.pivot 16 (.leaf 48) (.leaf 70)) (.pivot 19 (.leaf 30) (.leaf 81)))) (.pivot 16 (.pivot 0 (.pivot 18 (.leaf 34) (.leaf 15)) (.pivot 19 (.leaf 30) (.leaf 78))) (.leaf 8)))) (.pivot 17 (.pivot 18 (.leaf 19) (.pivot 16 (.pivot 0 (.leaf 48) (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 29)) (.leaf 3))) (.leaf 70))) (.pivot 16 (.pivot 18 (.pivot 0 (.leaf 34) (.pivot 3 (.pivot 19 (.leaf 35) (.leaf 53)) (.leaf 3))) (.leaf 15)) (.leaf 8)))) (.pivot 0 (.pivot 3 (.pivot 11 (.pivot 16 (.leaf 52) (.pivot 18 (.leaf 73) (.leaf 70))) (.pivot 16 (.pivot 18 (.leaf 34) (.pivot 19 (.leaf 23) (.leaf 29))) (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 28)) (.leaf 70)))) (.pivot 11 (.pivot 19 (.leaf 30) (.pivot 16 (.pivot 18 (.leaf 34) (.leaf 82)) (.leaf 83))) (.leaf 21))) (.leaf 0)))) (.pivot 1 (.pivot 8 (.pivot 0 (.pivot 3 (.pivot 11 (.leaf 3) (.pivot 17 (.leaf 47) (.pivot 19 (.leaf 46) (.leaf 53)))) (.pivot 17 (.leaf 47) (.pivot 11 (.pivot 19 (.leaf 30) (.leaf 86)) (.leaf 2)))) (.pivot 11 (.pivot 3 (.pivot 16 (.leaf 31) (.pivot 17 (.leaf 51) (.leaf 57))) (.pivot 16 (.leaf 31) (.pivot 19 (.leaf 30) (.leaf 23)))) (.pivot 16 (.leaf 31) (.pivot 3 (.pivot 17 (.pivot 19 (.leaf 44) (.leaf 62)) (.leaf 57)) (.leaf 2))))) (.pivot 0 (.pivot 3 (.pivot 11 (.pivot 16 (.leaf 52) (.pivot 17 (.leaf 51) (.leaf 8))) (.pivot 16 (.pivot 17 (.leaf 48) (.pivot 19 (.leaf 23) (.leaf 53))) (.pivot 17 (.pivot 19 (.leaf 44) (.leaf 28)) (.leaf 8)))) (.pivot 11 (.pivot 19 (.leaf 30) (.pivot 16 (.pivot 17 (.leaf 48) (.leaf 86)) (.leaf 87))) (.leaf 2))) (.leaf 5))) (.leaf 1)))) 1052672 528 (by decide +kernel)
theorem forces_000604 : MaskForcesClause (m := 24) fixedMasks 1052672 16 := by
  exact mask_tree_join 9 forces_000605 forces_000854
theorem forces_001266 : MaskForcesClause (m := 24) fixedMasks 4100 1048592 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 9 (.pivot 10 (.leaf 1) (.pivot 3 (.pivot 11 (.leaf 21) (.pivot 8 (.pivot 0 (.leaf 0) (.pivot 16 (.pivot 18 (.leaf 56) (.pivot 19 (.leaf 83) (.leaf 29))) (.leaf 100))) (.pivot 19 (.pivot 17 (.leaf 44) (.pivot 0 (.pivot 16 (.leaf 23) (.pivot 18 (.leaf 35) (.leaf 70))) (.pivot 18 (.leaf 35) (.leaf 101)))) (.pivot 0 (.pivot 18 (.pivot 16 (.leaf 34) (.leaf 28)) (.leaf 29)) (.leaf 105))))) (.pivot 0 (.pivot 8 (.leaf 0) (.pivot 18 (.pivot 16 (.leaf 34) (.pivot 11 (.pivot 19 (.leaf 55) (.leaf 90)) (.leaf 91))) (.pivot 11 (.pivot 16 (.pivot 19 (.leaf 27) (.leaf 90)) (.leaf 70)) (.leaf 88)))) (.pivot 18 (.pivot 16 (.pivot 8 (.leaf 56) (.pivot 11 (.pivot 19 (.leaf 55) (.leaf 90)) (.leaf 3))) (.leaf 100)) (.pivot 8 (.pivot 16 (.pivot 11 (.pivot 19 (.leaf 28) (.leaf 90)) (.leaf 88)) (.leaf 100)) (.leaf 101)))))) (.pivot 0 (.pivot 10 (.pivot 8 (.leaf 5) (.pivot 3 (.pivot 11 (.leaf 2) (.pivot 19 (.pivot 18 (.leaf 35) (.pivot 16 (.leaf 23) (.pivot 17 (.leaf 44) (.leaf 8)))) (.pivot 16 (.pivot 17 (.leaf 48) (.leaf 53)) (.leaf 28)))) (.pivot 16 (.pivot 17 (.leaf 48) (.pivot 11 (.pivot 19 (.leaf 62) (.leaf 90)) (.leaf 89))) (.pivot 11 (.pivot 17 (.pivot 19 (.leaf 63) (.leaf 90)) (.leaf 8)) (.leaf 91))))) (.pivot 3 (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 18 (.pivot 16 (.leaf 34) (.pivot 17 (.leaf 19) (.pivot 19 (.leaf 35) (.leaf 53)))) (.pivot 17 (.pivot 19 (.leaf 44) (.leaf 29)) (.leaf 15)))) (.pivot 16 (.pivot 17 (.leaf 48) (.pivot 18 (.leaf 34) (.leaf 15))) (.pivot 17 (.pivot 18 (.leaf 19) (.leaf 70)) (.leaf 8)))) (.pivot 18 (.pivot 17 (.leaf 19) (.pivot 8 (.pivot 11 (.pivot 19 (.leaf 25) (.leaf 90)) (.leaf 89)) (.pivot 16 (.leaf 34) (.leaf 8)))) (.pivot 11 (.pivot 8 (.pivot 17 (.pivot 19 (.leaf 75) (.leaf 90)) (.leaf 15)) (.pivot 16 (.pivot 17 (.leaf 48) (.leaf 15)) (.leaf 70))) (.leaf 88))))) (.pivot 3 (.pivot 10 (.pivot 11 (.leaf 2) (.pivot 19 (.pivot 18 (.leaf 35) (.pivot 8 (.pivot 16 (.leaf 87) (.leaf 100)) (.pivot 17 (.leaf 44) (.leaf 106)))) (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 64) (.leaf 53)) (.leaf 100)) (.leaf 105)))) (.pivot 8 (.pivot 11 (.pivot 16 (.pivot 18 (.leaf 33) (.pivot 17 (.leaf 84) (.leaf 15))) (.leaf 100)) (.pivot 18 (.pivot 17 (.leaf 19) (.pivot 19 (.leaf 35) (.leaf 53))) (.pivot 17 (.pivot 19 (.leaf 44) (.leaf 29)) (.leaf 15)))) (.pivot 17 (.pivot 18 (.leaf 19) (.leaf 101)) (.leaf 106)))) (.pivot 8 (.pivot 16 (.pivot 10 (.pivot 17 (.leaf 64) (.pivot 11 (.pivot 19 (.leaf 28) (.leaf 90)) (.leaf 89))) (.pivot 18 (.pivot 17 (.leaf 19) (.pivot 11 (.pivot 19 (.leaf 28) (.leaf 90)) (.leaf 89))) (.pivot 11 (.pivot 19 (.leaf 28) (.leaf 90)) (.leaf 88)))) (.leaf 100)) (.pivot 11 (.pivot 10 (.pivot 17 (.pivot 19 (.leaf 63) (.leaf 90)) (.leaf 106)) (.pivot 17 (.pivot 18 (.leaf 19) (.leaf 101)) (.leaf 106))) (.leaf 3)))))) (.pivot 9 (.pivot 17 (.pivot 3 (.pivot 10 (.pivot 19 (.leaf 86) (.pivot 11 (.leaf 2) (.pivot 0 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 57) (.leaf 28))) (.pivot 8 (.pivot 16 (.leaf 8) (.leaf 100)) (.leaf 105))))) (.pivot 11 (.pivot 0 (.pivot 8 (.leaf 3) (.pivot 19 (.leaf 53) (.pivot 18 (.leaf 54) (.pivot 16 (.leaf 79) (.leaf 70))))) (.pivot 18 (.leaf 54) (.pivot 8 (.pivot 19 (.leaf 53) (.pivot 16 (.leaf 8) (.leaf 100))) (.leaf 101)))) (.pivot 19 (.pivot 0 (.pivot 8 (.leaf 78) (.pivot 18 (.leaf 35) (.pivot 16 (.leaf 23) (.leaf 70)))) (.pivot 18 (.leaf 35) (.pivot 8 (.pivot 16 (.leaf 8) (.leaf 100)) (.leaf 101)))) (.pivot 8 (.pivot 0 (.pivot 18 (.leaf 45) (.leaf 29)) (.pivot 16 (.leaf 8) (.leaf 100))) (.pivot 0 (.pivot 18 (.pivot 16 (.leaf 34) (.leaf 28)) (.leaf 29)) (.leaf 105)))))) (.pivot 0 (.pivot 8 (.pivot 10 (.leaf 5) (.pivot 18 (.leaf 45) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 90)) (.leaf 88)))) (.pivot 10 (.pivot 16 (.leaf 57) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 90)) (.leaf 91))) (.pivot 18 (.pivot 16 (.leaf 34) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 90)) (.leaf 91))) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 90)) (.leaf 88))))) (.pivot 8 (.pivot 16 (.leaf 8) (.leaf 100)) (.pivot 10 (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 90)) (.leaf 3)) (.pivot 11 (.pivot 19 (.leaf 53) (.leaf 90)) (.leaf 3)))))) (.leaf 95)) (.pivot 0 (.pivot 3 (.pivot 10 (.pivot 8 (.leaf 5) (.pivot 11 (.leaf 2) (.pivot 19 (.pivot 16 (.leaf 23) (.leaf 111)) (.leaf 116)))) (.pivot 18 (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 35) (.leaf 116))) (.pivot 16 (.leaf 34) (.leaf 111))) (.leaf 110))) (.pivot 8 (.pivot 10 (.leaf 5) (.pivot 18 (.pivot 11 (.pivot 19 (.leaf 25) (.leaf 90)) (.leaf 21)) (.leaf 110))) (.pivot 16 (.pivot 10 (.pivot 11 (.pivot 19 (.leaf 62) (.leaf 90)) (.leaf 21)) (.pivot 18 (.leaf 34) (.leaf 110))) (.leaf 111)))) (.pivot 8 (.pivot 3 (.pivot 10 (.pivot 11 (.leaf 2) (.pivot 19 (.pivot 16 (.leaf 87) (.leaf 100)) (.leaf 116))) (.pivot 18 (.pivot 11 (.pivot 16 (.leaf 33) (.leaf 100)) (.pivot 19 (.leaf 35) (.leaf 116))) (.leaf 110))) (.pivot 11 (.pivot 16 (.pivot 10 (.pivot 19 (.leaf 28) (.leaf 90)) (.pivot 19 (.leaf 28) (.leaf 90))) (.leaf 100)) (.leaf 21))) (.leaf 0))))) 4100 1048592 (by decide +kernel)

#print axioms forces_000002
#print axioms forces_000605
#print axioms forces_000854
#print axioms forces_000604
#print axioms forces_001266

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001703 : MaskForcesClause (m := 24) fixedMasks 4096 1048596 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 18 (.pivot 3 (.pivot 19 (.pivot 9 (.pivot 1 (.leaf 82) (.pivot 17 (.leaf 15) (.leaf 95))) (.pivot 0 (.pivot 8 (.leaf 81) (.pivot 1 (.pivot 11 (.leaf 29) (.pivot 16 (.leaf 23) (.pivot 17 (.leaf 44) (.leaf 8)))) (.pivot 16 (.leaf 23) (.leaf 111)))) (.pivot 1 (.pivot 11 (.leaf 29) (.pivot 8 (.pivot 16 (.leaf 70) (.leaf 100)) (.pivot 17 (.leaf 44) (.leaf 106)))) (.pivot 8 (.pivot 16 (.leaf 70) (.leaf 100)) (.leaf 0))))) (.pivot 11 (.pivot 1 (.pivot 0 (.pivot 8 (.leaf 3) (.pivot 9 (.leaf 21) (.pivot 16 (.leaf 80) (.pivot 17 (.leaf 85) (.leaf 8))))) (.pivot 9 (.leaf 21) (.pivot 8 (.pivot 16 (.leaf 70) (.leaf 100)) (.pivot 17 (.leaf 85) (.leaf 106))))) (.pivot 0 (.pivot 8 (.leaf 3) (.pivot 9 (.pivot 17 (.leaf 15) (.leaf 95)) (.pivot 16 (.leaf 80) (.leaf 111)))) (.pivot 9 (.pivot 17 (.leaf 15) (.leaf 95)) (.pivot 8 (.pivot 16 (.leaf 70) (.leaf 100)) (.leaf 0))))) (.pivot 9 (.pivot 8 (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 17 (.leaf 15) (.leaf 95))) (.pivot 16 (.leaf 70) (.leaf 100))) (.pivot 0 (.pivot 1 (.pivot 16 (.leaf 69) (.leaf 28)) (.pivot 17 (.leaf 15) (.leaf 95))) (.leaf 105))) (.pivot 1 (.pivot 8 (.pivot 0 (.pivot 17 (.leaf 71) (.leaf 53)) (.pivot 16 (.leaf 70) (.leaf 100))) (.pivot 0 (.pivot 16 (.pivot 17 (.leaf 48) (.leaf 53)) (.leaf 28)) (.leaf 105))) (.leaf 116))))) (.pivot 9 (.pivot 0 (.pivot 1 (.pivot 8 (.leaf 0) (.pivot 16 (.leaf 69) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 90)) (.leaf 91)))) (.pivot 17 (.leaf 15) (.leaf 95))) (.pivot 16 (.pivot 8 (.leaf 70) (.pivot 19 (.pivot 11 (.leaf 29) (.leaf 3)) (.leaf 90))) (.leaf 100))) (.pivot 1 (.pivot 0 (.pivot 8 (.pivot 17 (.leaf 71) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 90)) (.leaf 89))) (.pivot 16 (.pivot 17 (.leaf 48) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 90)) (.leaf 89))) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 90)) (.leaf 91)))) (.pivot 8 (.pivot 16 (.leaf 70) (.leaf 100)) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 90)) (.leaf 3)))) (.pivot 8 (.pivot 19 (.pivot 11 (.leaf 29) (.leaf 21)) (.leaf 90)) (.pivot 11 (.pivot 0 (.pivot 19 (.leaf 29) (.leaf 90)) (.leaf 0)) (.leaf 21)))))) (.leaf 26)) (.pivot 9 (.pivot 8 (.pivot 11 (.pivot 3 (.pivot 0 (.leaf 3) (.pivot 1 (.leaf 21) (.pivot 17 (.pivot 16 (.leaf 8) (.leaf 100)) (.leaf 95)))) (.pivot 19 (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 17 (.leaf 53) (.leaf 95))) (.pivot 16 (.leaf 28) (.leaf 100))) (.leaf 90))) (.pivot 19 (.pivot 3 (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 17 (.leaf 78) (.leaf 95))) (.pivot 1 (.pivot 16 (.leaf 83) (.leaf 100)) (.pivot 17 (.pivot 16 (.leaf 8) (.leaf 100)) (.leaf 95)))) (.leaf 2)) (.leaf 113))) (.pivot 11 (.pivot 3 (.pivot 1 (.leaf 21) (.pivot 17 (.pivot 0 (.pivot 16 (.leaf 79) (.leaf 108)) (.leaf 5)) (.leaf 95))) (.pivot 0 (.pivot 1 (.pivot 16 (.pivot 19 (.leaf 27) (.leaf 90)) (.leaf 108)) (.pivot 17 (.pivot 19 (.leaf 53) (.leaf 90)) (.leaf 95))) (.leaf 5))) (.pivot 19 (.pivot 3 (.pivot 0 (.pivot 1 (.pivot 16 (.leaf 23) (.leaf 108)) (.pivot 17 (.pivot 16 (.leaf 23) (.leaf 108)) (.leaf 95))) (.leaf 5)) (.leaf 2)) (.leaf 113)))) (.pivot 1 (.pivot 0 (.pivot 3 (.pivot 17 (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 44) (.leaf 113))) (.pivot 16 (.leaf 48) (.leaf 108))) (.leaf 107)) (.pivot 11 (.pivot 8 (.pivot 17 (.pivot 19 (.leaf 75) (.leaf 90)) (.leaf 107)) (.pivot 16 (.pivot 17 (.leaf 48) (.leaf 107)) (.leaf 108))) (.leaf 2))) (.pivot 8 (.pivot 3 (.pivot 11 (.pivot 16 (.pivot 17 (.leaf 84) (.leaf 107)) (.leaf 100)) (.pivot 17 (.pivot 19 (.leaf 44) (.leaf 113)) (.leaf 107))) (.pivot 11 (.pivot 16 (.pivot 19 (.leaf 28) (.leaf 90)) (.leaf 100)) (.leaf 2))) (.leaf 5))) (.leaf 1)))) 4096 1048596 (by decide +kernel)
theorem forces_001265 : MaskForcesClause (m := 24) fixedMasks 4096 1048592 := by
  exact mask_tree_join 2 forces_001266 forces_001703
theorem forces_000603 : MaskForcesClause (m := 24) fixedMasks 4096 16 := by
  exact mask_tree_join 20 forces_000604 forces_001265
theorem forces_000001 : MaskForcesClause (m := 24) fixedMasks 4096 0 := by
  exact mask_tree_join 4 forces_000002 forces_000603
theorem forces_002023 : MaskForcesClause (m := 24) fixedMasks 1048596 4096 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 9 (.pivot 1 (.leaf 1) (.pivot 0 (.pivot 8 (.leaf 5) (.pivot 3 (.pivot 11 (.leaf 2) (.pivot 16 (.leaf 100) (.pivot 19 (.leaf 90) (.leaf 28)))) (.pivot 11 (.pivot 17 (.leaf 107) (.pivot 19 (.leaf 113) (.leaf 44))) (.pivot 16 (.leaf 100) (.pivot 17 (.leaf 107) (.leaf 84)))))) (.pivot 3 (.pivot 11 (.leaf 2) (.pivot 8 (.pivot 16 (.leaf 108) (.pivot 17 (.leaf 107) (.leaf 48))) (.pivot 17 (.leaf 107) (.pivot 19 (.leaf 90) (.leaf 75))))) (.pivot 17 (.leaf 107) (.pivot 8 (.pivot 16 (.leaf 108) (.leaf 48)) (.pivot 11 (.pivot 19 (.leaf 113) (.leaf 44)) (.leaf 3))))))) (.pivot 8 (.pivot 11 (.pivot 19 (.leaf 113) (.pivot 3 (.leaf 2) (.pivot 0 (.leaf 5) (.pivot 1 (.pivot 17 (.leaf 95) (.pivot 16 (.leaf 108) (.leaf 23))) (.pivot 16 (.leaf 108) (.leaf 23)))))) (.pivot 3 (.pivot 0 (.leaf 5) (.pivot 1 (.pivot 17 (.leaf 95) (.pivot 19 (.leaf 90) (.leaf 53))) (.pivot 16 (.leaf 108) (.pivot 19 (.leaf 90) (.leaf 27))))) (.pivot 1 (.pivot 17 (.leaf 95) (.pivot 0 (.leaf 5) (.pivot 16 (.leaf 108) (.leaf 79)))) (.leaf 21)))) (.pivot 11 (.pivot 19 (.leaf 113) (.pivot 3 (.leaf 2) (.pivot 0 (.pivot 1 (.pivot 17 (.leaf 95) (.pivot 16 (.leaf 100) (.leaf 8))) (.pivot 16 (.leaf 100) (.leaf 83))) (.pivot 1 (.pivot 17 (.leaf 95) (.leaf 78)) (.leaf 0))))) (.pivot 3 (.pivot 19 (.leaf 90) (.pivot 0 (.pivot 16 (.leaf 100) (.leaf 28)) (.pivot 1 (.pivot 17 (.leaf 95) (.leaf 53)) (.leaf 0)))) (.pivot 0 (.pivot 1 (.pivot 17 (.leaf 95) (.pivot 16 (.leaf 100) (.leaf 8))) (.leaf 21)) (.leaf 3)))))) (.pivot 18 (.leaf 26) (.pivot 3 (.pivot 9 (.pivot 1 (.pivot 8 (.pivot 11 (.leaf 21) (.pivot 0 (.leaf 0) (.pivot 19 (.leaf 90) (.leaf 29)))) (.pivot 19 (.leaf 90) (.pivot 11 (.leaf 21) (.leaf 29)))) (.pivot 0 (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 90) (.leaf 29))) (.pivot 16 (.leaf 100) (.leaf 70))) (.pivot 8 (.pivot 16 (.pivot 11 (.leaf 91) (.pivot 19 (.leaf 90) (.leaf 29))) (.pivot 17 (.pivot 11 (.leaf 89) (.pivot 19 (.leaf 90) (.leaf 29))) (.leaf 48))) (.pivot 17 (.pivot 11 (.leaf 89) (.pivot 19 (.leaf 90) (.leaf 29))) (.leaf 71))))) (.pivot 0 (.pivot 16 (.leaf 100) (.pivot 8 (.pivot 19 (.leaf 90) (.pivot 11 (.leaf 3) (.leaf 29))) (.leaf 70))) (.pivot 1 (.pivot 17 (.leaf 95) (.leaf 15)) (.pivot 8 (.pivot 16 (.pivot 11 (.leaf 91) (.pivot 19 (.leaf 90) (.leaf 29))) (.leaf 69)) (.leaf 0))))) (.pivot 19 (.pivot 11 (.pivot 9 (.pivot 1 (.leaf 116) (.pivot 8 (.pivot 0 (.leaf 105) (.pivot 16 (.leaf 28) (.pivot 17 (.leaf 53) (.leaf 48)))) (.pivot 0 (.pivot 16 (.leaf 100) (.leaf 70)) (.pivot 17 (.leaf 53) (.leaf 71))))) (.pivot 8 (.pivot 0 (.leaf 105) (.pivot 1 (.pivot 17 (.leaf 95) (.leaf 15)) (.pivot 16 (.leaf 28) (.leaf 69)))) (.pivot 0 (.pivot 16 (.leaf 100) (.leaf 70)) (.pivot 1 (.pivot 17 (.leaf 95) (.leaf 15)) (.leaf 0))))) (.pivot 1 (.pivot 0 (.pivot 9 (.pivot 8 (.leaf 0) (.pivot 16 (.leaf 100) (.leaf 70))) (.pivot 17 (.leaf 95) (.leaf 15))) (.pivot 8 (.pivot 9 (.pivot 16 (.leaf 111) (.leaf 80)) (.pivot 17 (.leaf 95) (.leaf 15))) (.leaf 3))) (.pivot 0 (.pivot 9 (.pivot 8 (.pivot 17 (.leaf 106) (.leaf 85)) (.pivot 16 (.leaf 100) (.leaf 70))) (.leaf 21)) (.pivot 8 (.pivot 9 (.pivot 16 (.pivot 17 (.leaf 8) (.leaf 85)) (.leaf 80)) (.leaf 21)) (.leaf 3))))) (.pivot 9 (.pivot 0 (.pivot 1 (.pivot 8 (.leaf 0) (.pivot 16 (.leaf 100) (.leaf 70))) (.pivot 11 (.pivot 8 (.pivot 17 (.leaf 106) (.leaf 44)) (.pivot 16 (.leaf 100) (.leaf 70))) (.leaf 29))) (.pivot 8 (.pivot 1 (.pivot 16 (.leaf 111) (.leaf 23)) (.pivot 11 (.pivot 16 (.pivot 17 (.leaf 8) (.leaf 44)) (.leaf 23)) (.leaf 29))) (.leaf 81))) (.pivot 1 (.pivot 17 (.leaf 95) (.leaf 15)) (.leaf 82))))))) 1048596 4096 (by decide +kernel)

#print axioms forces_001703
#print axioms forces_001265
#print axioms forces_000603
#print axioms forces_000001
#print axioms forces_002023

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002340 : MaskForcesClause (m := 24) fixedMasks 1048592 4100 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 9 (.pivot 0 (.pivot 8 (.leaf 0) (.pivot 3 (.pivot 11 (.leaf 21) (.pivot 16 (.leaf 100) (.pivot 10 (.pivot 19 (.leaf 90) (.leaf 28)) (.pivot 19 (.leaf 90) (.leaf 28))))) (.pivot 10 (.pivot 18 (.leaf 110) (.pivot 11 (.pivot 19 (.leaf 116) (.leaf 35)) (.pivot 16 (.leaf 100) (.leaf 33)))) (.pivot 11 (.pivot 19 (.leaf 116) (.pivot 16 (.leaf 100) (.leaf 87))) (.leaf 2))))) (.pivot 3 (.pivot 8 (.pivot 16 (.leaf 111) (.pivot 10 (.pivot 18 (.leaf 110) (.leaf 34)) (.pivot 11 (.leaf 21) (.pivot 19 (.leaf 90) (.leaf 62))))) (.pivot 10 (.pivot 18 (.leaf 110) (.pivot 11 (.leaf 21) (.pivot 19 (.leaf 90) (.leaf 25)))) (.leaf 5))) (.pivot 10 (.pivot 18 (.leaf 110) (.pivot 8 (.pivot 16 (.leaf 111) (.leaf 34)) (.pivot 11 (.pivot 19 (.leaf 116) (.leaf 35)) (.leaf 3)))) (.pivot 8 (.pivot 11 (.pivot 19 (.leaf 116) (.pivot 16 (.leaf 111) (.leaf 23))) (.leaf 2)) (.leaf 5))))) (.pivot 17 (.leaf 95) (.pivot 3 (.pivot 0 (.pivot 8 (.pivot 10 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 90) (.leaf 53))) (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 90) (.leaf 53)))) (.pivot 16 (.leaf 100) (.leaf 8))) (.pivot 8 (.pivot 10 (.pivot 18 (.pivot 11 (.leaf 88) (.pivot 19 (.leaf 90) (.leaf 53))) (.pivot 16 (.pivot 11 (.leaf 91) (.pivot 19 (.leaf 90) (.leaf 53))) (.leaf 34))) (.pivot 16 (.pivot 11 (.leaf 91) (.pivot 19 (.leaf 90) (.leaf 53))) (.leaf 57))) (.pivot 10 (.pivot 18 (.pivot 11 (.leaf 88) (.pivot 19 (.leaf 90) (.leaf 53))) (.leaf 45)) (.leaf 5)))) (.pivot 10 (.pivot 11 (.pivot 19 (.pivot 8 (.pivot 0 (.leaf 105) (.pivot 18 (.leaf 29) (.pivot 16 (.leaf 28) (.leaf 34)))) (.pivot 0 (.pivot 16 (.leaf 100) (.leaf 8)) (.pivot 18 (.leaf 29) (.leaf 45)))) (.pivot 0 (.pivot 18 (.pivot 8 (.leaf 101) (.pivot 16 (.leaf 100) (.leaf 8))) (.leaf 35)) (.pivot 8 (.pivot 18 (.pivot 16 (.leaf 70) (.leaf 23)) (.leaf 35)) (.leaf 78)))) (.pivot 0 (.pivot 18 (.pivot 8 (.leaf 101) (.pivot 19 (.pivot 16 (.leaf 100) (.leaf 8)) (.leaf 53))) (.leaf 54)) (.pivot 8 (.pivot 19 (.pivot 18 (.pivot 16 (.leaf 70) (.leaf 79)) (.leaf 54)) (.leaf 53)) (.leaf 3)))) (.pivot 19 (.pivot 11 (.pivot 0 (.pivot 8 (.leaf 105) (.pivot 16 (.leaf 100) (.leaf 8))) (.pivot 8 (.pivot 16 (.leaf 28) (.leaf 57)) (.leaf 5))) (.leaf 2)) (.leaf 86)))))) (.pivot 9 (.pivot 0 (.pivot 3 (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 10 (.pivot 17 (.leaf 106) (.pivot 18 (.leaf 101) (.leaf 19))) (.pivot 17 (.leaf 106) (.pivot 19 (.leaf 90) (.leaf 63))))) (.pivot 16 (.leaf 100) (.pivot 10 (.pivot 18 (.pivot 11 (.leaf 88) (.pivot 19 (.leaf 90) (.leaf 28))) (.pivot 17 (.pivot 11 (.leaf 89) (.pivot 19 (.leaf 90) (.leaf 28))) (.leaf 19))) (.pivot 17 (.pivot 11 (.leaf 89) (.pivot 19 (.leaf 90) (.leaf 28))) (.leaf 64))))) (.pivot 10 (.pivot 8 (.pivot 17 (.leaf 106) (.pivot 18 (.leaf 101) (.leaf 19))) (.pivot 11 (.pivot 18 (.pivot 17 (.leaf 15) (.pivot 19 (.leaf 29) (.leaf 44))) (.pivot 17 (.pivot 19 (.leaf 53) (.leaf 35)) (.leaf 19))) (.pivot 16 (.leaf 100) (.pivot 18 (.pivot 17 (.leaf 15) (.leaf 84)) (.leaf 33))))) (.pivot 11 (.pivot 19 (.pivot 8 (.leaf 105) (.pivot 16 (.leaf 100) (.pivot 17 (.leaf 53) (.leaf 64)))) (.pivot 18 (.pivot 8 (.pivot 17 (.leaf 106) (.leaf 44)) (.pivot 16 (.leaf 100) (.leaf 87))) (.leaf 35))) (.leaf 2)))) (.pivot 10 (.pivot 3 (.pivot 18 (.pivot 11 (.leaf 88) (.pivot 8 (.pivot 16 (.leaf 70) (.pivot 17 (.leaf 15) (.leaf 48))) (.pivot 17 (.leaf 15) (.pivot 19 (.leaf 90) (.leaf 75))))) (.pivot 17 (.pivot 8 (.pivot 16 (.leaf 8) (.leaf 34)) (.pivot 11 (.leaf 89) (.pivot 19 (.leaf 90) (.leaf 25)))) (.leaf 19))) (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 8) (.pivot 18 (.leaf 70) (.leaf 19))) (.pivot 17 (.pivot 18 (.leaf 15) (.leaf 34)) (.leaf 48))) (.pivot 11 (.pivot 18 (.pivot 17 (.leaf 15) (.pivot 19 (.leaf 29) (.leaf 44))) (.pivot 16 (.pivot 17 (.pivot 19 (.leaf 53) (.leaf 35)) (.leaf 19)) (.leaf 34))) (.leaf 3)))) (.pivot 8 (.pivot 3 (.pivot 16 (.pivot 11 (.leaf 91) (.pivot 17 (.leaf 8) (.pivot 19 (.leaf 90) (.leaf 63)))) (.pivot 17 (.pivot 11 (.leaf 89) (.pivot 19 (.leaf 90) (.leaf 62))) (.leaf 48))) (.pivot 11 (.pivot 19 (.pivot 16 (.leaf 28) (.pivot 17 (.leaf 53) (.leaf 48))) (.pivot 18 (.pivot 16 (.pivot 17 (.leaf 8) (.leaf 44)) (.leaf 23)) (.leaf 35))) (.leaf 2))) (.leaf 5)))) (.pivot 10 (.pivot 3 (.pivot 0 (.pivot 18 (.pivot 8 (.leaf 101) (.pivot 16 (.leaf 100) (.pivot 11 (.leaf 88) (.pivot 19 (.leaf 90) (.leaf 28))))) (.pivot 16 (.leaf 100) (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 90) (.leaf 55))) (.leaf 56)))) (.pivot 8 (.pivot 18 (.pivot 11 (.leaf 88) (.pivot 16 (.leaf 70) (.pivot 19 (.leaf 90) (.leaf 27)))) (.pivot 16 (.pivot 11 (.leaf 91) (.pivot 19 (.leaf 90) (.leaf 55))) (.leaf 34))) (.leaf 0))) (.pivot 11 (.pivot 8 (.pivot 19 (.pivot 0 (.leaf 105) (.pivot 18 (.leaf 29) (.pivot 16 (.leaf 28) (.leaf 34)))) (.pivot 17 (.pivot 0 (.pivot 18 (.leaf 101) (.leaf 35)) (.pivot 16 (.pivot 18 (.leaf 70) (.leaf 35)) (.leaf 23))) (.leaf 44))) (.pivot 0 (.pivot 16 (.leaf 100) (.pivot 18 (.pivot 19 (.leaf 29) (.leaf 83)) (.leaf 56))) (.leaf 0))) (.leaf 21))) (.leaf 1)))) 1048592 4100 (by decide +kernel)
theorem forces_002022 : MaskForcesClause (m := 24) fixedMasks 1048592 4096 := by
  exact mask_tree_join 2 forces_002023 forces_002340
theorem forces_002778 : MaskForcesClause (m := 24) fixedMasks 528 1052672 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 8 (.pivot 0 (.leaf 5) (.pivot 3 (.pivot 11 (.leaf 2) (.pivot 19 (.pivot 16 (.leaf 87) (.pivot 17 (.leaf 86) (.leaf 48))) (.leaf 30))) (.pivot 11 (.pivot 16 (.pivot 17 (.leaf 8) (.pivot 19 (.leaf 28) (.leaf 44))) (.pivot 17 (.pivot 19 (.leaf 53) (.leaf 23)) (.leaf 48))) (.pivot 16 (.pivot 17 (.leaf 8) (.leaf 51)) (.leaf 52))))) (.pivot 0 (.pivot 11 (.pivot 16 (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 57) (.pivot 19 (.leaf 62) (.leaf 44)))) (.leaf 31)) (.pivot 3 (.pivot 16 (.pivot 19 (.leaf 23) (.leaf 30)) (.leaf 31)) (.pivot 16 (.pivot 17 (.leaf 57) (.leaf 51)) (.leaf 31)))) (.pivot 3 (.pivot 17 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 86) (.leaf 30))) (.leaf 47)) (.pivot 11 (.pivot 17 (.pivot 19 (.leaf 53) (.leaf 46)) (.leaf 47)) (.leaf 3)))))) (.pivot 8 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 3 (.pivot 11 (.leaf 21) (.pivot 19 (.pivot 16 (.leaf 83) (.pivot 18 (.leaf 82) (.leaf 34))) (.leaf 30))) (.pivot 11 (.pivot 16 (.pivot 18 (.leaf 70) (.pivot 19 (.leaf 28) (.leaf 35))) (.pivot 18 (.pivot 19 (.leaf 29) (.leaf 23)) (.leaf 34))) (.pivot 16 (.pivot 18 (.leaf 70) (.leaf 73)) (.leaf 52))))) (.pivot 11 (.pivot 17 (.pivot 16 (.leaf 8) (.pivot 18 (.leaf 15) (.pivot 0 (.pivot 3 (.leaf 3) (.pivot 19 (.leaf 53) (.leaf 35))) (.leaf 34)))) (.pivot 18 (.pivot 16 (.leaf 70) (.pivot 0 (.pivot 3 (.leaf 3) (.pivot 19 (.leaf 29) (.leaf 44))) (.leaf 48))) (.leaf 19))) (.pivot 3 (.pivot 17 (.pivot 16 (.leaf 8) (.pivot 0 (.pivot 19 (.leaf 78) (.leaf 30)) (.pivot 18 (.leaf 15) (.leaf 34)))) (.pivot 18 (.pivot 0 (.pivot 19 (.leaf 81) (.leaf 30)) (.pivot 16 (.leaf 70) (.leaf 48))) (.leaf 19))) (.pivot 17 (.pivot 18 (.leaf 15) (.leaf 73)) (.leaf 51))))) (.pivot 0 (.pivot 11 (.pivot 1 (.pivot 16 (.pivot 3 (.leaf 21) (.pivot 18 (.leaf 69) (.pivot 19 (.leaf 27) (.leaf 35)))) (.leaf 31)) (.pivot 18 (.pivot 16 (.pivot 3 (.leaf 80) (.pivot 17 (.leaf 15) (.pivot 19 (.leaf 29) (.leaf 44)))) (.leaf 31)) (.pivot 16 (.pivot 17 (.pivot 3 (.leaf 79) (.pivot 19 (.leaf 53) (.leaf 35))) (.leaf 19)) (.leaf 31)))) (.pivot 3 (.pivot 16 (.pivot 1 (.pivot 19 (.leaf 23) (.leaf 30)) (.pivot 19 (.leaf 23) (.leaf 30))) (.leaf 31)) (.pivot 18 (.pivot 1 (.pivot 16 (.leaf 69) (.leaf 31)) (.pivot 17 (.leaf 15) (.leaf 51))) (.leaf 73)))) (.pivot 11 (.pivot 18 (.pivot 1 (.pivot 3 (.leaf 21) (.pivot 19 (.leaf 29) (.leaf 46))) (.pivot 17 (.leaf 15) (.leaf 47))) (.leaf 72)) (.pivot 3 (.pivot 18 (.pivot 1 (.pivot 19 (.leaf 82) (.leaf 30)) (.pivot 17 (.leaf 15) (.leaf 47))) (.leaf 72)) (.leaf 3)))))) (.pivot 2 (.pivot 18 (.pivot 1 (.pivot 8 (.pivot 11 (.pivot 0 (.leaf 0) (.pivot 3 (.leaf 21) (.pivot 16 (.leaf 56) (.pivot 19 (.leaf 55) (.leaf 23))))) (.pivot 0 (.leaf 0) (.pivot 3 (.pivot 19 (.leaf 35) (.leaf 30)) (.pivot 16 (.leaf 56) (.leaf 52))))) (.pivot 11 (.pivot 19 (.leaf 55) (.pivot 0 (.pivot 16 (.leaf 34) (.leaf 31)) (.pivot 3 (.leaf 21) (.leaf 46)))) (.pivot 0 (.pivot 16 (.leaf 34) (.leaf 31)) (.pivot 3 (.pivot 19 (.leaf 35) (.leaf 30)) (.leaf 3))))) (.pivot 0 (.pivot 3 (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 35) (.leaf 30))) (.pivot 16 (.leaf 34) (.leaf 31))) (.pivot 11 (.pivot 8 (.pivot 17 (.leaf 45) (.pivot 19 (.leaf 25) (.leaf 44))) (.pivot 16 (.leaf 34) (.leaf 31))) (.pivot 17 (.pivot 8 (.leaf 45) (.pivot 16 (.leaf 34) (.leaf 31))) (.leaf 51)))) (.pivot 8 (.pivot 3 (.pivot 11 (.pivot 16 (.leaf 33) (.pivot 17 (.leaf 54) (.leaf 48))) (.pivot 19 (.leaf 35) (.leaf 30))) (.pivot 11 (.pivot 16 (.pivot 17 (.leaf 8) (.pivot 19 (.leaf 28) (.leaf 44))) (.pivot 17 (.pivot 19 (.leaf 53) (.leaf 23)) (.leaf 48))) (.pivot 16 (.pivot 17 (.leaf 8) (.leaf 51)) (.leaf 52)))) (.pivot 3 (.pivot 17 (.pivot 11 (.leaf 54) (.pivot 19 (.leaf 35) (.leaf 30))) (.leaf 47)) (.pivot 11 (.pivot 17 (.pivot 19 (.leaf 53) (.leaf 46)) (.leaf 47)) (.leaf 3)))))) (.leaf 61)) (.pivot 8 (.pivot 11 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 16 (.pivot 3 (.leaf 21) (.pivot 19 (.leaf 28) (.leaf 68))) (.leaf 74))) (.pivot 17 (.pivot 19 (.leaf 53) (.pivot 3 (.pivot 0 (.leaf 3) (.pivot 16 (.leaf 8) (.leaf 74))) (.leaf 68))) (.leaf 77))) (.pivot 3 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 16 (.pivot 19 (.leaf 83) (.leaf 30)) (.leaf 74))) (.pivot 17 (.pivot 19 (.pivot 0 (.leaf 78) (.pivot 16 (.leaf 8) (.leaf 74))) (.leaf 30)) (.leaf 77))) (.leaf 2))) (.pivot 0 (.pivot 3 (.pivot 1 (.pivot 16 (.pivot 11 (.leaf 21) (.pivot 19 (.leaf 23) (.leaf 30))) (.leaf 31)) (.pivot 16 (.pivot 17 (.pivot 11 (.leaf 79) (.pivot 19 (.leaf 23) (.leaf 30))) (.leaf 77)) (.leaf 31))) (.pivot 11 (.pivot 19 (.pivot 1 (.pivot 16 (.leaf 27) (.leaf 31)) (.pivot 17 (.leaf 53) (.leaf 77))) (.leaf 68)) (.leaf 2))) (.leaf 5))))) 528 1052672 (by decide +kernel)
theorem forces_003189 : MaskForcesClause (m := 24) fixedMasks 16 1053184 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 17 (.pivot 10 (.pivot 2 (.pivot 8 (.pivot 11 (.pivot 0 (.leaf 5) (.pivot 3 (.leaf 2) (.pivot 16 (.leaf 64) (.pivot 19 (.leaf 63) (.leaf 23))))) (.pivot 0 (.leaf 5) (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 30)) (.pivot 16 (.leaf 64) (.leaf 52))))) (.pivot 11 (.pivot 19 (.leaf 63) (.pivot 0 (.pivot 16 (.leaf 48) (.leaf 31)) (.pivot 3 (.leaf 2) (.leaf 46)))) (.pivot 0 (.pivot 16 (.leaf 48) (.leaf 31)) (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 30)) (.leaf 3))))) (.pivot 8 (.pivot 11 (.pivot 0 (.pivot 3 (.leaf 3) (.pivot 18 (.leaf 71) (.pivot 19 (.leaf 75) (.leaf 35)))) (.pivot 16 (.pivot 3 (.leaf 84) (.pivot 18 (.leaf 70) (.pivot 19 (.leaf 28) (.leaf 35)))) (.pivot 18 (.pivot 3 (.leaf 85) (.pivot 19 (.leaf 29) (.leaf 23))) (.leaf 34)))) (.pivot 3 (.pivot 19 (.leaf 44) (.leaf 30)) (.pivot 18 (.pivot 0 (.leaf 71) (.pivot 16 (.leaf 70) (.leaf 52))) (.leaf 73)))) (.pivot 0 (.pivot 16 (.leaf 48) (.leaf 31)) (.pivot 3 (.pivot 18 (.pivot 11 (.leaf 85) (.pivot 19 (.leaf 44) (.leaf 30))) (.leaf 72)) (.pivot 11 (.pivot 18 (.pivot 19 (.leaf 29) (.leaf 46)) (.leaf 72)) (.leaf 3)))))) (.pivot 2 (.pivot 18 (.leaf 19) (.leaf 61)) (.pivot 0 (.pivot 3 (.pivot 16 (.leaf 48) (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 44) (.leaf 30))) (.leaf 31))) (.pivot 11 (.pivot 19 (.pivot 8 (.leaf 75) (.pivot 16 (.leaf 48) (.leaf 31))) (.leaf 68)) (.leaf 2))) (.pivot 8 (.pivot 3 (.pivot 16 (.pivot 11 (.leaf 84) (.pivot 19 (.leaf 44) (.leaf 30))) (.leaf 74)) (.pivot 11 (.pivot 19 (.pivot 16 (.leaf 28) (.leaf 74)) (.leaf 68)) (.leaf 2))) (.leaf 5))))) (.leaf 43)) (.pivot 2 (.pivot 3 (.pivot 0 (.pivot 10 (.pivot 8 (.leaf 5) (.pivot 16 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 23) (.leaf 30))) (.leaf 31))) (.pivot 18 (.pivot 16 (.leaf 34) (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 35) (.leaf 30))) (.leaf 31))) (.leaf 61))) (.pivot 8 (.pivot 10 (.pivot 16 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 87) (.leaf 30))) (.leaf 32)) (.pivot 18 (.pivot 16 (.pivot 11 (.leaf 33) (.pivot 19 (.leaf 35) (.leaf 30))) (.leaf 32)) (.leaf 61))) (.leaf 0))) (.pivot 11 (.pivot 19 (.pivot 0 (.pivot 10 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 62) (.leaf 31))) (.pivot 18 (.pivot 8 (.leaf 25) (.pivot 16 (.leaf 34) (.leaf 31))) (.leaf 61))) (.pivot 8 (.pivot 10 (.pivot 16 (.leaf 28) (.leaf 32)) (.pivot 16 (.leaf 28) (.leaf 32))) (.leaf 0))) (.leaf 24)) (.leaf 21))) (.pivot 10 (.pivot 18 (.pivot 8 (.pivot 11 (.pivot 19 (.leaf 29) (.pivot 3 (.pivot 0 (.leaf 3) (.pivot 16 (.leaf 70) (.leaf 32))) (.leaf 24))) (.pivot 3 (.pivot 19 (.pivot 0 (.leaf 81) (.pivot 16 (.leaf 70) (.leaf 32))) (.leaf 30)) (.leaf 21))) (.pivot 0 (.pivot 3 (.pivot 16 (.pivot 11 (.leaf 80) (.pivot 19 (.leaf 23) (.leaf 30))) (.leaf 31)) (.pivot 11 (.pivot 19 (.leaf 29) (.leaf 24)) (.leaf 21))) (.leaf 0))) (.leaf 76)) (.leaf 1)))) 16 1053184 (by decide +kernel)
theorem forces_002777 : MaskForcesClause (m := 24) fixedMasks 16 1052672 := by
  exact mask_tree_join 9 forces_002778 forces_003189

#print axioms forces_002340
#print axioms forces_002022
#print axioms forces_002778
#print axioms forces_003189
#print axioms forces_002777

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002021 : MaskForcesClause (m := 24) fixedMasks 16 4096 := by
  exact mask_tree_join 20 forces_002022 forces_002777
theorem forces_003438 : MaskForcesClause (m := 24) fixedMasks 0 4112 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 10 (.pivot 8 (.pivot 11 (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 2 (.leaf 5) (.pivot 17 (.pivot 19 (.leaf 53) (.pivot 3 (.leaf 3) (.pivot 18 (.leaf 15) (.leaf 35)))) (.pivot 18 (.pivot 3 (.leaf 3) (.pivot 19 (.leaf 29) (.leaf 44))) (.leaf 19))))) (.pivot 16 (.pivot 17 (.leaf 8) (.pivot 18 (.leaf 70) (.pivot 1 (.pivot 3 (.leaf 21) (.pivot 2 (.leaf 1) (.pivot 19 (.leaf 28) (.leaf 35)))) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 19 (.leaf 28) (.leaf 44))) (.leaf 19))))) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 18 (.pivot 3 (.leaf 21) (.pivot 19 (.leaf 29) (.leaf 23))) (.leaf 34))) (.pivot 17 (.pivot 18 (.leaf 15) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 19 (.leaf 53) (.leaf 23))) (.leaf 34))) (.leaf 48))))) (.pivot 3 (.pivot 19 (.pivot 0 (.pivot 17 (.leaf 78) (.pivot 1 (.leaf 0) (.pivot 2 (.leaf 5) (.pivot 18 (.leaf 81) (.leaf 19))))) (.pivot 16 (.pivot 1 (.leaf 83) (.pivot 17 (.leaf 8) (.pivot 2 (.leaf 87) (.pivot 18 (.leaf 70) (.leaf 19))))) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 18 (.leaf 82) (.leaf 34))) (.pivot 17 (.pivot 2 (.leaf 86) (.pivot 18 (.leaf 15) (.leaf 34))) (.leaf 48))))) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 17 (.pivot 2 (.leaf 5) (.pivot 18 (.leaf 15) (.leaf 103))) (.leaf 99))) (.pivot 16 (.pivot 17 (.leaf 8) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 18 (.leaf 70) (.leaf 103))) (.leaf 99))) (.leaf 97)))) (.leaf 4))) (.pivot 0 (.pivot 11 (.pivot 16 (.pivot 1 (.pivot 18 (.leaf 69) (.pivot 2 (.leaf 1) (.pivot 3 (.leaf 21) (.pivot 19 (.leaf 27) (.leaf 35))))) (.pivot 17 (.pivot 2 (.leaf 57) (.pivot 18 (.leaf 15) (.pivot 3 (.leaf 79) (.pivot 19 (.leaf 53) (.leaf 35))))) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 19 (.leaf 62) (.leaf 44))) (.pivot 18 (.pivot 3 (.leaf 80) (.pivot 19 (.leaf 29) (.leaf 44))) (.leaf 19))))) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 17 (.pivot 3 (.leaf 2) (.pivot 19 (.leaf 53) (.leaf 96))) (.leaf 9))) (.pivot 18 (.pivot 17 (.leaf 15) (.pivot 1 (.pivot 3 (.leaf 21) (.pivot 19 (.leaf 29) (.leaf 96))) (.leaf 9))) (.leaf 10)))) (.pivot 3 (.pivot 16 (.pivot 19 (.leaf 23) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 18 (.leaf 69) (.leaf 103))) (.pivot 17 (.pivot 2 (.leaf 57) (.pivot 18 (.leaf 15) (.leaf 103))) (.leaf 99)))) (.pivot 19 (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 17 (.leaf 86) (.leaf 9))) (.pivot 18 (.pivot 1 (.leaf 82) (.pivot 17 (.leaf 15) (.leaf 9))) (.leaf 10))) (.leaf 28))) (.leaf 4))) (.leaf 6))) (.pivot 2 (.pivot 18 (.pivot 8 (.pivot 11 (.pivot 0 (.pivot 17 (.leaf 45) (.pivot 1 (.leaf 0) (.pivot 3 (.leaf 3) (.pivot 19 (.leaf 25) (.leaf 44))))) (.pivot 16 (.pivot 1 (.leaf 56) (.pivot 17 (.leaf 8) (.pivot 3 (.leaf 33) (.pivot 19 (.leaf 28) (.leaf 44))))) (.pivot 1 (.pivot 3 (.leaf 21) (.pivot 19 (.leaf 55) (.leaf 23))) (.pivot 17 (.pivot 3 (.leaf 54) (.pivot 19 (.leaf 53) (.leaf 23))) (.leaf 48))))) (.pivot 3 (.pivot 19 (.leaf 35) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 17 (.leaf 45) (.leaf 99))) (.pivot 16 (.pivot 1 (.leaf 56) (.pivot 17 (.leaf 8) (.leaf 99))) (.leaf 97)))) (.leaf 4))) (.pivot 0 (.pivot 3 (.pivot 16 (.leaf 34) (.pivot 19 (.leaf 35) (.pivot 11 (.pivot 1 (.leaf 21) (.pivot 17 (.leaf 54) (.leaf 9))) (.leaf 28)))) (.pivot 11 (.pivot 16 (.leaf 34) (.pivot 19 (.pivot 1 (.leaf 55) (.pivot 17 (.leaf 53) (.leaf 9))) (.leaf 96))) (.leaf 4))) (.leaf 6))) (.pivot 3 (.pivot 0 (.pivot 1 (.pivot 8 (.leaf 0) (.pivot 16 (.pivot 11 (.leaf 21) (.pivot 19 (.leaf 23) (.leaf 29))) (.leaf 70))) (.pivot 17 (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 78) (.leaf 29))) (.pivot 16 (.pivot 11 (.leaf 79) (.pivot 19 (.leaf 23) (.leaf 29))) (.leaf 70))) (.leaf 102))) (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 8) (.pivot 1 (.pivot 11 (.leaf 21) (.pivot 19 (.leaf 83) (.leaf 29))) (.leaf 102))) (.leaf 98)) (.leaf 6))) (.pivot 11 (.pivot 19 (.pivot 8 (.pivot 16 (.leaf 28) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 17 (.leaf 53) (.leaf 102))) (.leaf 98))) (.pivot 0 (.pivot 16 (.pivot 1 (.leaf 27) (.pivot 17 (.leaf 53) (.leaf 102))) (.leaf 70)) (.leaf 6))) (.leaf 58)) (.leaf 4)))) (.leaf 65))) (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 0 (.pivot 17 (.pivot 16 (.leaf 48) (.pivot 18 (.leaf 19) (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 10 (.leaf 5) (.pivot 19 (.leaf 44) (.leaf 29)))) (.pivot 10 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 44) (.leaf 28))) (.leaf 70))))) (.pivot 8 (.pivot 10 (.leaf 5) (.pivot 18 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 35) (.leaf 53))) (.leaf 15))) (.pivot 16 (.pivot 18 (.leaf 34) (.pivot 10 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 23) (.leaf 53))) (.leaf 15))) (.leaf 8)))) (.pivot 8 (.pivot 17 (.pivot 16 (.pivot 10 (.leaf 64) (.pivot 18 (.leaf 19) (.pivot 11 (.leaf 84) (.pivot 19 (.leaf 44) (.leaf 29))))) (.pivot 18 (.leaf 19) (.pivot 10 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 44) (.leaf 97))) (.leaf 98)))) (.pivot 16 (.pivot 10 (.pivot 11 (.leaf 2) (.pivot 19 (.leaf 87) (.leaf 53))) (.pivot 18 (.pivot 11 (.leaf 33) (.pivot 19 (.leaf 35) (.leaf 53))) (.leaf 15))) (.leaf 112))) (.leaf 6))) (.pivot 0 (.pivot 17 (.pivot 11 (.pivot 19 (.pivot 8 (.leaf 75) (.pivot 16 (.leaf 48) (.pivot 10 (.leaf 63) (.pivot 18 (.leaf 19) (.leaf 70))))) (.pivot 18 (.leaf 19) (.pivot 10 (.pivot 8 (.leaf 5) (.pivot 16 (.leaf 48) (.leaf 96))) (.leaf 58)))) (.leaf 4)) (.pivot 19 (.pivot 11 (.pivot 8 (.pivot 10 (.leaf 5) (.pivot 18 (.leaf 25) (.leaf 15))) (.pivot 16 (.pivot 10 (.leaf 62) (.pivot 18 (.leaf 34) (.leaf 15))) (.leaf 8))) (.leaf 4)) (.leaf 36))) (.pivot 8 (.pivot 11 (.pivot 19 (.pivot 16 (.leaf 28) (.pivot 17 (.pivot 10 (.leaf 63) (.pivot 18 (.leaf 19) (.leaf 98))) (.leaf 112))) (.pivot 17 (.pivot 18 (.leaf 19) (.pivot 10 (.pivot 16 (.leaf 64) (.leaf 23)) (.leaf 58))) (.leaf 36))) (.leaf 4)) (.leaf 6)))) (.pivot 10 (.pivot 17 (.pivot 0 (.pivot 3 (.pivot 18 (.pivot 8 (.leaf 71) (.pivot 16 (.leaf 48) (.pivot 11 (.leaf 85) (.pivot 19 (.leaf 44) (.leaf 28))))) (.pivot 16 (.leaf 48) (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 44) (.leaf 103))) (.leaf 10)))) (.pivot 11 (.pivot 18 (.pivot 8 (.leaf 71) (.pivot 16 (.leaf 48) (.pivot 19 (.leaf 29) (.leaf 96)))) (.pivot 16 (.leaf 48) (.pivot 8 (.pivot 19 (.leaf 75) (.leaf 35)) (.leaf 10)))) (.leaf 4))) (.pivot 8 (.pivot 3 (.pivot 16 (.pivot 11 (.leaf 84) (.pivot 18 (.leaf 70) (.pivot 19 (.leaf 44) (.leaf 103)))) (.pivot 18 (.pivot 11 (.leaf 85) (.pivot 19 (.leaf 44) (.leaf 97))) (.leaf 34))) (.pivot 11 (.pivot 16 (.pivot 18 (.leaf 70) (.pivot 19 (.leaf 28) (.leaf 35))) (.pivot 18 (.pivot 19 (.leaf 29) (.leaf 23)) (.leaf 34))) (.leaf 4))) (.leaf 6))) (.pivot 18 (.pivot 3 (.pivot 0 (.pivot 8 (.pivot 11 (.leaf 3) (.pivot 19 (.leaf 81) (.leaf 53))) (.pivot 16 (.pivot 11 (.leaf 80) (.pivot 19 (.leaf 23) (.leaf 53))) (.leaf 8))) (.pivot 8 (.pivot 16 (.leaf 70) (.leaf 112)) (.leaf 6))) (.pivot 19 (.pivot 11 (.leaf 29) (.leaf 4)) (.leaf 36))) (.leaf 117))) (.leaf 65))) (.leaf 7))) 0 4112 (by decide +kernel)
theorem forces_002020 : MaskForcesClause (m := 24) fixedMasks 0 4096 := by
  exact mask_tree_join 4 forces_002021 forces_003438
theorem forces_000000 : MaskForcesClause (m := 24) fixedMasks 0 0 := by
  exact mask_tree_join 12 forces_000001 forces_002020

#print axioms forces_002021
#print axioms forces_003438
#print axioms forces_002020
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1792, 1984, 1984, 1792, 1792, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 264, 336, 352, 400, 416, 513, 514, 516, 520, 592, 608, 656, 672, 1025, 1026, 1028, 1032, 1104, 1120, 1168, 1184]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[257], [258], [260], [264], [513], [514], [516], [520]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨771, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1542, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨3084, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2313, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨6168, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨1285, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨4369, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨4626, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197376, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨200978, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨332052, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨5188, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨332100, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨397892, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨6216, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨394752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4674, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨332865, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨791624, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨393222, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4642, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2570, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨12930, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨589833, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1577482, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨788741, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1310740, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨592387, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨592128, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨789504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1579008, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨1118464, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1118723, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨329996, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨327685, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨786444, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨659992, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨4417, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨660040, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨4385, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨660008, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨12673, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨668296, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨1184256, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨655370, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨393989, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1577225, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨1184003, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196611, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨6184, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨14472, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨1185802, ⟨[(1,8), (3,8), (3,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1120265, ⟨[(0,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨657920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨395788, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨788998, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328454, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨198149, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨791576, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨791592, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨799880, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨1315840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨592901, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨658438, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197894, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨5140, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨5156, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨13444, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨1577996, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨329219, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨328960, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨394499, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1315077, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨1316876, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨1119237, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨657667, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1315334, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨1184774, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨656137, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨199177, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330761, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨787721, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨787978, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨590602, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨198922, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨396298, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨656908, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨591116, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1313816, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [264]⟩⟩,
  .edge ⟨1182232, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩,
  .edge ⟨1572888, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨1116440, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [264]⟩⟩,
  .edge ⟨17428, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨9236, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨33844, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨1179666, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594200, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨595985, ⟨[(0,8), (4,8), (3,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨332817, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨661522, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1114129, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1312017, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨398354, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨792596, ⟨[(2,8), (4,8), (3,9), (4,9), (2,10), (3,10)], [260]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8465, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨1575185, ⟨[(0,8), (4,8), (0,9), (3,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨1180433, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨1181204, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨1115412, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨8722, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨1312274, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨1114898, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201233, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1575956, ⟨[(2,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨16914, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨33330, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨1575442, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨397844, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AfkZAJbJAD4TAAFDAAAOABpFAAIVAACCAAkjAALlAADqAARHAAOnAABIAAQXAAAIAAA6AAXBAAURAAAMAAWhAADgAACMAAfRAAahAAAQAAeXAAdnAABqAAAuAACgAAjXAAinAABqAACiAAAGABEBAAnRAAAMAA1HAAqXAAAIAAwhAAtlAABEAAvnAAAuAAA6AA0lAAznAABGAAA4AACMAA9hAA4lAABEAA8XAA7nAADCAABYAACqABDXABClABBnAADOAABYAACMAACoABWHABHXAAAIABPlABOhABLRAAAUABNnAABGAACWAABgABVRABUhABTnAADAAAA6AABgAACOABglABfhABaRAAAUABeXABdnAADOAABYAAAGAABgABoRABnhABmXABlnAAA4AABYAACqAABgAACOACpHACCBABtRAAAMABvXAAAIAB5nAByjAABIAB4lAB1VAAB0AB3hAAAuAACAAAAmACBhAB8jAADgACAVAB_lAADEAAAmAAB-AAA4ACUjACFnAABIACHXAAAIACPRACKhAAAQACOVACNlAAAeAABEAAB8ACTVACSlAAAeAAAyAAAKACWXAAAIACgnACflACaVAAB0ACeRACdhAADAAABgAAAKAAAmACoRACnhACmVACllAACMAAAmAAB-AABgAACWADPBACsRAAAMAC8jACvhAADgAC3VACylAAAeAC2XAC1nAABqAABGAABCAC7XAC6nAABqAACuAAAEADGhADFlADAVAADEADEXADDnAADCAABYAAAEAAAmADOVADNlADMXADLnAAA6AABYAACoAAAmAACAADljADcRADThAAAQADblADWVAAAeADaXADZnAABqAAAuAAAEAABEADkVADflAAAeADjXADinAABqAABGAAAGAAAKAD3hAD2lADvRADqVAACMADuXADtnAAA4AABYAAAEAD1XAD0VADznAAA6AABYAAAKAAAGAAAmAABgAGIVAD7FAACCAE7lAEUHAD_XAAAIAEBnAAB0AELRAEEBAAAMAEGhAACMAEKDAEJjAADMAABqAAA2AEThAEOBAADEAESDAERjAADMAABqAAAAAAA4AEiBAEXRAAAMAEZhAADEAEhjAEcDAADMAEgXAEfnAAA6AACmAAAqAAAQAEyDAEljAADMAEtRAEohAACMAEsXAErnAAA6AAAuAACeAExXAEwnAAA6AACcAAAGAE6RAE1hAACMAE5XAE4nAAA6AAAuAAAqAAAAAFVRAE-BAAAMAFKHAFBXAAAIAFJhAFEnAADAAFIDAFHjAAASAABqAABuAABEAFUhAFTnAFOXAAA4AFSDAFRjAAASAABsAAAqAABGAABEAFnXAFYHAAAIAFmnAFhBAFchAADCAFgDAFfjAADGAAAQAABwAFlDAFkjAADGAABaAAAAAABGAF_BAF2hAFxDAFsjAABgAFwHAFvnAAAuAABqAABsAF1HAF0nAAAuAABuAAAqAF-DAF9jAF8HAF7nAABYAAA4AABCAAAQAABwAGHjAGGDAGFHAGEnAABYAAAyAAAGAAAAAABaAHkRAGLBAAAMAGtXAGOHAAAIAGehAGRnAAA4AGZFAGUlAAAUAGYDAGXjAAASAAAeAACkAGdDAGcjAAASAACsAAACAGsnAGnDAGijAADGAGmFAGllAADOAAAeAAByAGrFAGqlAADOAACKAAACAAAuAHDhAG6FAGxlAAAUAG5jAG0DAAASAG4HAG3nAADAAAA6AAAqAAAeAHCDAG9jAAASAHBHAHAnAADAAABqAAAEAAACAHbDAHSjAHNFAHIlAAAmAHMHAHLnAABYAAA6AACgAHRHAHQnAABYAAB8AAAEAHaFAHZlAHYHAHXnAABGAABqAACeAAAeAAByAHjlAHiFAHhHAHgnAABGAAA2AAAqAAACAACKAIeXAHnHAAAIAH9nAH0BAHrhAADCAHzjAHuDAADGAHyFAHxlAADOAACMAAACAAAQAH8DAH3jAADGAH7FAH6lAADOAAAeAAAKAAAAAIVBAIMhAIHDAICjAABgAIGFAIFlAABEAAAeAACsAILFAIKlAABEAACkAAACAIUDAITjAISFAIRlAAAmAACMAACuAAAQAACmAIdjAIcDAIbFAIalAAAmAACiAAAKAAAAAACcAJIBAI1hAIsDAIjjAABgAIrlAImFAABEAIqHAIpnAAAuAABqAAAEAAAeAI0FAIvlAABEAIzHAIynAAAuAAA6AAAqAAACAJHjAJGlAI_DAI6FAAAmAI-HAI9nAABYAAA4AAAEAJFHAJEFAJDnAABGAAA4AAACAAAqAACMAAAQAJaDAJZFAJSjAJNlAAAmAJRHAJQnAABYAAA6AAAGAJYnAJXHAJWlAABGAAAeAAAGAABqAAAKAAAAATxpANWTALLDAKGFAJhVAAACAJjlAACYAJzRAJmBAAAAAJsHAJpXAAAqAJrnAAAwAAA6AJuhAAA-AJyXAJxnAAA8AAAuAACgAJ9XAJ2HAAAqAJ4nAAA8AJ8BAJ7hAABAAACMAACiAKFnAKAHAAAwAKEBAKDhAABAAACMAAAGAAA6AKiHAKJXAAAqAKLnAAAwAKVBAKORAAAAAKSVAKRhAABAAAA4AKUhAABAAAA4AKdVAKYlAAB6AKcRAKbhAAA-AABEAAAyAKhRAKghAAA-AAB8AAAKAK2BAKlRAAAAAKvVAKolAAB6AKqhAABAAKuXAKtnAAA8AABGAABCAKxhAABAAK1XAK0nAAA8AACuAAAEALCVAK5lAAB6ALBhAK8RAAA-ALAXAK_nAAA8AABGAAAGAABEALKRALFhAAA-ALJXALInAAA8AAAuAAAEAAAKALNjAABWAL3VAL0FALhBALSRAAAKALaHALVXAAAEALXnAACIALZhAACUAAA4ALchAACUALgXALfnAAA8AABYAACoALrHALkXAAAEALmnAACIALqRALphAAA-AABgAACWALzhALuRAAA-ALyXALxnAAA8AABYAAAGAABgAL2lAAB6AAAmAMvFAMMRAMJBAMCHAL9XAAAGAL_lAACQAMBnAABcAAA6AMElAACQAMIXAMHnAAA8AABYAACqAMLhAAA-AABgAMYXAMVHAMQlAACSAMUBAMThAABoAACMAACOAMXnAAA8AABYAMoBAMhhAMclAABEAMgHAMfnAAAuAAA6AACqAMnHAMmlAMlnAABGAAA4AACMAACoAMuHAMtlAMsnAABGAACWAACOAAAGANDRAM6XAM3BAM0HAAAGAM2nAAA8AABYAM5hAAA-AABgANCnAM_BAM-HAABcAAAEANBhAAA-AABgAAB-ANNXANMBANJHANIhAABoAACAANLnAAA8AABYAAAKANVBANUHANThANSnAAAuAAB-AACAAAAEAAAKAQSVAOhFAN4RANbBAAAKANnHANeXAAAEANgnAACIANkDANjjAACaAABqANmhAAA-AAA2ANxDANqhAAA-ANsjAACaANwXANvnAAA8AAAuAACeANzhAAA-AN3XAN2nAAA8AAAuAAAqAOMXAN7HAAAEAOFDAN-jAACaAOAnAAA8AOEBAODhAACUAAAQAACcAOLBAOIhAACUAOKnAAA8AACmAAAAAOYDAOPjAACaAOXnAOSHAACIAOWBAOVhAACUAAAQAAAGAABqAOgBAObhAACUAOfHAOenAACIAAA4AAAqAAAAAOjlAAB6APrDAPQBAO1RAOuHAOpXAAAGAOrjAABeAOtnAABcAABqAOwjAABeAO0XAOznAAA8AABGAABsAPHHAO8XAO5hAABoAO7jAABmAAAQAPChAO_jAABgAPBnAAAuAABqAPGjAPFnAABYAAA4AAAQAPLXAPKnAAA8AABGAPPhAPOjAABgAABsAABCAPiHAPZXAPUjAABmAPYRAPXhAAA-AABEAABaAPdRAPchAAA-AABEAPhjAPgnAABYAAAyAABaAPmRAPlhAAA-AABEAPqXAPpnAAA8AABGAAAGAP_RAP2XAPzBAPwHAAAGAPynAAA8AABGAP1hAAA-AABEAP-nAP7BAP6HAABcAAAqAP9hAAA-AABEAABuAQJXAQIBAQFHAQEhAABoAABwAQHnAAA8AABGAAAAAQRBAQQHAQPhAQOnAAAuAABuAABwAAAqAAAAASsFARdRAQsBAQhXAQYHAAAGAQalAACQAQeDAQdjAABeAAAeAQgnAAA8AACkAQjlAACQAQnDAQmjAABeAAAeAQrHAQqnAABcAAA6AAAqARAXAQ3HAQwlAACSAQ0DAQzjAABmAAAeAQ2hAAA-AACKAQ5hAAA-AQ9DAQ8nAAA8AAAuAQ_nAAA8AAAuARUDARLlAREhAAA-ARGjAAAmARKHARJnAABGAABqAACeARNhAAA-ARTHARSjARRnAABYAAA6AAAeAACgARWhAAA-ARcHARblARanAABGAAA2AACKAAAqASPDAR4XARlHARijAABmARklAACSAAAeARvjARolAAAmARsBARrhAABgAACMARunAAA8AACiAR3hAR0BARzlAABEAAAeAR2nAAA8AACcAAAQASEjAR7lAAAmASDhAR-BAABgASCHASBnAABYAAA6AAAGAACMASOhASNlASIBAABEASMHASLnAABGAABqAAAGAAAeAAAQASrBASiHASXXASUhAABoASWlAACSAACMASdhASalAABEAScnAAAuAAA6AShlASgnAABGAAA4AACMASqXASlnAAA8ASphASolAABEAACkAACmAAAqAAAAATwDATTRAS-BAS3HASyXAAAGAS0jAABeAS2nAABcAABqAS5jAABeAS9XAS8nAAA8AACsAAAEATKXATFHATChAAA-ATEjAABmAAByATHhAAA-ATJnAAA8AAAuATMhAAA-ATSHATRjATQnAABYAAB8AAByAAAEATvBATmHATbXATYhAABoATajAABmAAAQAThhATejAABgATgnAAAuAABqATljATknAABYAAA4AAAQATuXATpnAAA8ATthATsjAABgAACsAACuAAAEAAAKAAACAanFAXmDAU7TAT2VAAACAUWHAT5XAAAqAUDRAT8BAAAAAUChAT_lAABwAUBnAACmAAA6AADIAUPnAUGjAABYAUMBAUJhAAAuAULlAABGAACMAUOlAABGAADKAUVBAUUlAUThAABEAAA4AAA6AADSAUoBAUZRAAAAAUhlAUchAABEAUgXAUfnAABuAAC0AAC2AUnXAUmhAUlnAAA2AAC0AACMAACwAUylAUxhAUsRAABwAUwXAUvnAABuAAC0AAAGAADIAU6RAU5hAU4XAU3nAAA4AAC0AACwAADIAADKAWTBAVeVAU_RAAAKAVPHAVCXAAAEAVKnAVFlAABGAVHhAAAuAVJjAABYAAAQAVOhAVNjAABgAABqAAA4AVXhAVSjAABgAVWXAVVnAAB8AAC0AACyAVdXAVcjAVbnAAB-AAC0AAAQAAC2AV6HAVvRAViXAAAGAVqlAVlhAABEAVnjAAAmAVpnAABGAABqAVujAVtnAABYAAA6AAAeAV1hAVyjAABgAV0lAABEAAAeAV5jAV4lAAAmAACMAAAQAWGlAV9jAAAmAWDRAWCXAWBnAAAyAAC0AACyAWFhAABEAAAQAWSXAWNRAWMjAWLnAACWAAC0AAAeAWRhAWQjAABgAAAeAACMAACwAXBHAWoVAWXXAAAEAWhnAWalAABGAWeRAWdhAACuAADIAWgjAABYAADUAWnRAWmhAWljAACAAABqAADIAADSAW8RAWxXAWwhAWtlAABCAWvjAACoAAAeAADIAW3lAW0jAAAmAW2nAABGAABqAW7jAW6nAABYAAA6AAAeAXAjAW_lAAAmAADKAADUAXZRAXYhAXLVAXGjAACAAXKXAXJnAAA4AAC0AACyAXTlAXOjAAAmAXSXAXRnAAA4AAC0AACyAXXXAXWnAAA4AAC0AACwAADIAXlXAXgVAXfjAXenAAB-AAC0AADUAXkjAXjlAAAmAADKAADUAAAGAZcTAZbjAYsHAX5VAXsnAACsAXuXAAAEAX0BAXxRAAAKAXzhAAByAAA4AX4RAX3hAAAQAADIAADSAYNXAYEBAX9RAAAGAX_nAABqAYBlAABsAYDhAACeAACMAYGlAABsAYMRAYJnAABqAYLhAAAQAADIAADKAYdnAYWBAYRRAACcAYTlAABGAYVhAAAuAACMAYYlAABGAYcRAYbhAAAQAADIAADKAYlRAYiBAYhlAABaAAA6AYkhAAAQAADIAYrBAYqlAYphAABEAAA4AAA6AADSAZMBAY3RAYwVAAAKAYylAABaAY2XAY1nAABqAAC0AACwAY_VAY6hAAByAY-XAY9nAABqAAC0AAC2AZHlAZChAABEAZGXAZFnAABqAAC0AAC2AZLXAZKnAABqAAC0AACwAZQRAZPhAAAQAADIAZWVAZVXAZUnAABqAAC0AAAGAZaXAZZnAABqAAC0AAAGAAC-AaIBAZzHAZoVAZhRAAAKAZjXAAAEAZnnAZmhAAAuAADeAADoAZylAZvRAZsXAAAGAZunAABGAADoAZxhAABEAADeAADcAZ9RAZ2VAAAKAZ8lAZ7XAZ6nAAAyAAC0AAAqAADcAaHhAaEVAaDXAaCnAAB8AAC0AAAqAaGlAABEAADcAADeAamRAabHAaSVAaNXAAAEAaRnAaQhAACuAADIAADoAaalAaXXAaWhAABCAADIAaZnAABGAADoAADcAalXAakhAahVAagnAAA4AAC0AajnAAA4AAC0AADIAAAqAAAAAdhVAdglAcbHAbOnAaxTAauDAACkAawjAAAeAAC-Aa_BAa0RAACiAa8DAa3XAAA6Aa5hAAAuAa7jAABYAAAQAa-hAAAuAADeAbJDAbCXAAA6AbGRAbFhAACMAADIAbIjAABYAADUAbNRAbMhAACMAADIAAAAAb2XAbjDAbaBAbTRAAAGAbVTAAAqAbXhAACgAbZjAACqAAAQAbcTAAAqAbgRAbfhAACMAADIAbijAACqAADUAbtBAbmRAAAGAbqTAbpjAAAeAAC-AbshAACgAADeAbxTAbwjAAAeAAC-Ab1RAb0hAACMAADIAAAAAcKTAcBRAb-BAb7DAAAAAb9jAAAeAAC-AcAhAACMAADIAcJBAcGDAcFhAACKAAA4AcIjAAAeAAC-AADSAcaDAcTRAcQBAcPjAACOAABqAcShAACMAADIAcZBAcYhAcXjAABgAABqAAA4AADSAADoAczTAcqBAcnDAcgRAAAAAcihAACKAcmXAclnAAA6AAC0AAC2AcpjAAAeAAC-AcyhActRAACMAcxnAcwXAAA6AAAGAAC0AADIAdTDAdKBAc9RAc4jAACOAc8XAc7nAAA6AAC0AACyAdFhAdAjAABgAdEXAdDnAAA6AAC0AACyAdJXAdInAAA6AAC0AAC2AdORAdNhAACMAADIAdSXAdRnAAA6AAC0AAAGAdZRAdYnAdXXAAA6AAAqAAC0AdfXAdeBAddnAAA6AAC0AAAAAAAqAAA0AezTAeMRAd5XAduHAdnBAAAGAdpDAAAqAdtjAdshAAAQAADIAAC-Ad4nAd1BAdyDAAAAAd0jAABqAAC-Ad3hAAA4AADIAAC0AeLnAeKHAeBBAd-DAAAAAeAjAACcAAC-AeFDAeEhAACmAADIAeJjAeIhAAAQAADIAAC-AAAEAADiAekXAeXHAeQDAAAqAeWjAeVBAeUhAACeAADYAAAKAAC-AejBAeeDAedhAecnAAA2AAC0AADYAeijAehnAABqAAC0AAC-AAAKAeynAexHAewBAerDAeqhAAAuAADYAevjAeuhAAAuAADYAAC-AAAKAAAEAADiAfjDAfOBAfBHAfAjAe9RAe6XAAAGAe8nAABYAADiAe_hAABgAADYAADWAfNXAfIRAfHjAfGnAACWAAC0AADWAfMhAfLjAABgAADWAADYAAAEAfiRAfbHAfWXAfVhAfUjAACoAADWAADIAfajAfZnAABYAADiAADWAfhXAfghAffnAAA4AAC0AADIAAAEAAAKAAACA1uJArZpAkkFAhrVAgaTAfrDAAACAgBBAfuRAAAKAf2HAfxXAAAEAfzhAADIAf1nAAC0AAA4Af8XAf5jAADWAf7nAADiAABYAf-hAADIAgAjAADWAACoAgPHAgEXAAAEAgKRAgHhAADYAgJjAADWAABgAgMjAADWAgOnAAC0AACWAgRjAADWAgVRAgUhAADYAABgAgZXAgYnAADiAABYAAAGAhCRAgrXAgenAADiAggHAAAEAgiBAAAKAgoDAgljAAC-AgnhAADYAAAuAgqhAADYAAAuAg5HAguBAAAKAg0DAgxjAAC-AgznAAC0AABqAg2hAADYAg4nAAC0AAA2AhBDAg8jAAC-Ag-BAAAKAhAhAADYAACeAAAqAhWXAhFnAADiAhHHAAAEAhRBAhODAhLjAAC-AhNhAADIAAAQAhQhAADIAACmAhVDAhUjAAC-AACcAAAAAhiHAhZnAAC0AhdBAhchAADIAAA4AhhDAhgjAAC-AABqAAAAAhqBAhpDAhmjAAC-AhohAADIAAAQAAAqAAAGAhtlAAA0AizHAicTAh9DAh4RAhzXAAAqAh1BAAAAAh3nAAC0AAA6Ah6nAAC0Ah8XAAAqAAA6AiHBAiERAiBXAAAGAiDnAAC0AAA6AiGhAADIAACMAiVRAiOhAiLXAAC2AiNnAAC0AAA6AiUjAiRXAACyAiTnAAC0AAA6AABgAibjAiYXAACyAianAAC0AAA6AACOAimBAifhAADIAilRAiinAAC0AikXAAAGAAA6AACMAiqDAipjAAC-AAAeAiyRAixhAiuXAAC2AiwnAAC0AAA6AACKAAAAAkBnAjaXAjHTAi4DAADoAjARAi7BAADSAi9hAAA4Ai_jAABqAABgAjEBAjDhAADIAACMAjGjAABqAACOAjRRAjKBAADSAjODAjNjAAC-AAAeAjQhAAA4AACKAjVBAjUhAADIAACMAjZDAjYjAAC-AAAeAAAAAjuDAjlBAjiTAjfRAAAAAjhhAADIAACMAjkjAAC-AAAeAjtRAjqTAjphAADeAACgAjsjAAC-AAAeAAAGAj4BAj3TAj0RAjzjAADUAACqAj2hAADIAACMAAAqAkARAj_TAj-hAj9jAAAQAACqAACgAAAqAAAGAkfTAkSBAkJDAkGRAAAAAkIhAADIAACMAkRXAkORAkNjAADUAABYAkQhAADIAACMAAA6AkeRAkXDAkWhAADeAAAuAkdXAkchAkbjAAAQAABYAAAuAAA6AACiAkjDAkijAAC-AAAeAACkAnmDAlxTAlGBAkpRAAAAAk1HAksXAAAqAkuhAADIAkyVAkxnAAC0AAA4Ak0nAAC0AAA4Ak_VAk4lAADcAk8XAk7nAADoAABGAk-hAADIAABCAlFXAlCnAADoAlEhAADIAACuAAAEAlcHAlTRAlKhAADeAlOVAlNlAADcAABEAlQXAAAqAlSnAAC0AAB8AlbVAlWlAADcAlYXAAAqAlanAAC0AAAyAAAKAloVAlflAADcAljRAlihAADeAABEAlnXAlmnAADoAABGAAAGAlwRAlvXAlsnAADoAluhAADeAAAuAAAEAAAKAlzjAAC-AmjHAmEBAmBRAl8VAl5XAAAGAl7nAAC0AABqAl-XAAAGAmAnAAC0AABqAmDhAADIAAAQAmaRAmTVAmMlAmJXAACwAmLnAAC0AABqAmShAmPXAAC2AmRnAAC0AABqAABEAmZhAmWXAAC2AmYnAAC0AABqAAByAmiVAmhlAmeXAACwAmgnAAC0AABqAABaAAAKAnXVAnEXAm1nAmuRAmpBAADSAmrlAAA6AmthAAA4AABEAmyBAmxhAADIAAAQAm0lAAA6AABaAm9BAm8lAm5RAADKAm7hAADIAAAQAABGAnDRAnClAnBhAACMAAAuAABGAACcAnOBAnNlAnIRAADKAnMnAnLhAADIAAAQAABqAABsAnWRAnVnAnUlAnThAACMAACeAABsAABqAAAGAnlnAnkXAnfBAncRAADSAnehAADIAAAQAnjRAnihAAA4AAByAAAKAAAEAACsAqSTAo7BAoOHAn3RAnsXAAAGAnyVAnvjAADUAnxlAADKAAAmAn0jAADUAn2nAAC0AAB-An5hAADIAoHVAoAlAn9XAACwAn_nAAC0AAA4AoGjAoDXAACyAoFnAAC0AAA4AAAmAoNjAoKXAACyAoMnAAC0AAA4AACAAooVAoVRAoSjAADUAoUlAADKAAAmAohXAoclAoZjAAAeAobnAAA6AABYAogjAofnAABqAABGAAAmAojhAADIAonlAomjAAAeAACoAABCAo6XAoxnAosRAADSAouhAADIAowjAABqAACAAo5lAo2RAo1jAADUAABYAo4hAADIAACuAABGAAAEApxVApWHApLlApAXAACwApGRApDhAACMApFjAAAeAABgApIjAAAeApKnAAC0AACWApVjApQRApPhAAAQAABEApSXAACyApUnAAC0AAAyAAAmApiRApdhApajAAAQApclAACMAAAmAphjApglAAAeAABEAABgApwXApplApmjAAAeAponAAA6AABYApvhApujAptnAABqAABGAAAmAABEAAAGAqRRAqCHAp7hAp2XAAC2Ap4jAAAQAp6nAAC0AAB-AqBjAp-XAACyAqAnAAC0AAB8AABgAqQXAqJnAqGhAAA4AqIjAABqAABgAqPlAqOhAqNjAAAQAABYAAAuAABGAAAEAAAKArYVAq5HAqoBAqflAqYRAADKAqahAADIAqcXAACwAqenAAC0AAA4AqhhAADIAqnRAqkXAAAGAqmnAAC0AABuAABwAq4RAqxlAqsXAACwAquhAACMAqwnAAC0AAA2Aq3hAq0XAAC2Aq2nAAC0AABuAABEAAAAArXXArORArDnAq-BAADSArAlAAA6ArChAAA4AABEArNjArIBArHlAADKAABGArMhArLlAACMAABGAAAuAABYArWBArRhAADIArVlArUnAAA6AACmAABwAAAAAAAqAAACAx1TAu6VAshFAreDAAACAr8RArhBAAAKArrHArkXAAAEArqnArnhAACuArpjAACsAABgAAA8Ar3XAryhArvjAAAQArxnAAA4AABYAr2jAr1nAABqAAAuAABgAr7hAr6jAAAQAABmAABoAsSBAsHXAsGhAsBHAAAEAsDjAAByAsFnAAB8AABYAAA-AsNHAsMhAsLnAAAuAAA8AAA-AsRhAsQjAAByAABmAAA-AsaHAsZjAsWXAAAEAsYnAACsAAA8AABeAsgXAsfjAsenAABqAABcAABeAAAGAtxRAtADAslBAAAAAsvHAsoXAAAqAsunAsrhAACmAstlAACkAABEAAA8As7XAs2hAszlAACMAs1nAAA4AABGAs6lAs5nAAA6AAAuAABEAs_hAs-lAACMAACSAABoAtYXAtNjAtEhAAAQAtGlAAAeAtMBAtJHAAAGAtLnAABqAABGAABEAtXlAtQhAACMAtWBAtTHAAAGAtVnAAA6AABYAABgAAAmAtsHAtjjAtchAAAQAtgBAtfnAACcAAA8AtilAAAeAABEAtrlAtoBAtnnAACiAAA8AtqhAACMAABgAAAmAtwjAtvlAAAeAACSAABmAujBAuQXAt9DAt8hAt3HAAAqAt5lAACKAt7nAAA2AABGAAA-AuHlAuGhAuBHAACgAuDjAAAeAuFnAAA6AABYAAA-AuPhAuOjAuLHAACeAuNnAABqAABGAAAmAAA-AuaHAuZhAuWDAuVnAAAuAAA8AuYnAAAuAAA8AAA-AuilAufDAuehAACKAAA-AuhjAAAeAABmAACSAuvXAuulAurDAuoHAAAqAuqnAAA6AABcAutjAAAeAABeAACQAu5HAu4lAu1DAu0nAACkAAA8Au3jAAAeAABeAACQAAAGAwsFAwrlAvkDAvRRAvIXAvBBAAAAAvDHAAAqAvFhAABwAvHnAABuAAAuAvKBAAAAAvOHAvNnAABGAAA8AvQhAABwAABoAvbXAvUnAABuAvYBAvXhAABEAAA-AvaHAAAqAABcAvfBAvehAABEAAA-AvjHAvinAABGAAA8AAAGAwABAvvHAvsRAvpXAAAGAvrnAABGAAA8AvuhAABEAAA-Av5XAv2RAvzjAABaAv1nAAAyAABYAv4hAABEAAA-Av_jAv8RAABaAv-hAABEAAA-AABmAwcRAwLHAwIXAwFhAABCAwHjAABsAABgAwKnAABGAAA8AwXXAwShAwPjAAAQAwRnAAA4AABYAwWjAwVnAABqAAAuAABgAwbhAwajAAAQAABmAABoAwkHAwjjAwgXAABsAwinAABGAAA8AABeAwqXAwpjAwonAABqAABcAABeAAAGAAB6AxWRAxDXAw4DAwxBAAAAAw3hAw0HAAAqAw2nAAA4AACIAACUAxCjAw7nAABqAxBHAw-BAAAGAxAhAAAQAACUAACIAACaAxVHAxMDAxHBAAAAAxLhAxKnAACmAAA8AACUAxUjAxTnAxQBAACcAxShAAAQAACUAAA8AACaAAAEAx0BAxpHAxgDAxfhAxcXAAAqAxenAAAuAAA8AAA-AxohAxnjAxkXAACeAxmnAAAuAAA8AACaAAA-AxzXAxynAxvDAxuhAAA2AAA-AxxjAABqAACaAACIAAAEAAAKA0BDA0AjAzXVAygFAyNRAyEXAx9BAAAKAx_HAAAEAyBhAACAAyDnAAB-AAAuAyGBAAAKAyKHAyJnAABYAAA8AyMhAACAAABoAyXXAyQnAAB-AyUBAyThAABgAAA-AyWHAAAEAABcAybBAyahAABgAAA-AyfHAyenAABYAAA8AAAGAzERAy5XAyqBAylHAAAGAynlAACOAypnAACWAABGAyyhAytHAACoAyvlAACMAyxnAAA4AABGAy4lAy1HAACqAy3nAAA6AAAuAABEAy9HAy8nAABYAAA8AzDlAzABAACOAzChAACMAABoAACSAzIBAzHhAABgAAA-AzQHAzPlAzMXAACqAzOnAABYAAA8AACQAzWXAzVlAzUnAAA6AABcAACQAAAGAzbFAzalAAAmAAB6AzvBAzmHAzfhAABgAzlRAziXAAAGAzknAABYAAA8AAA-AzuXAztnAzqRAACWAzshAABgAAA-AACIAAAEAz_RAz4HAz3hAz0XAACoAz2nAABYAAA8AACUAz-XAz9nAz8hAAA4AACUAACIAAAEAAAKAABWA1HFA0sHA0ZBA0OVA0HRAAAKA0NhA0KXAAAEA0MnAAAuAAA8AAA-A0YlA0RhAABEA0XRA0UXAAAGA0WnAABGAAA8AAA-AAB6A0rRA0iVA0hhA0eXAAAEA0gnAACuAAA8AABAA0qlA0phA0mXAABCA0onAABGAAA8AABAAAB6AAAAA1GXA1FnA08BA01VA0yRAAAKA00hAAB8AAA-A07lA04RAAAyA06hAABEAAA-AAB6A1ERA1BVA1AhAAA4AABAA1DhAAA4AABAAAAAAAAwAAAqA1tVA1slA1dRA1UXA1NnAAA6A1THA1QBAAAGA1ShAACMAABAAAAwA1cHA1bnA1YBAACiA1ahAACMAABAAAA8AAAqA1rBA1mHA1lhA1iXAACgA1knAAAuAAA8AAA-A1qXA1pnAAA6AAAwAAAqAAAAAACYAAACA7STA5DVA3oRA2vXA2GBA11DAAAAA13FAAAKA1_jA16nAABqA18HAAAGA1-lAAAeAABGA2FlA2CHAAAGA2EnAAA6AABYAAAmA2ahA2JjAAAQA2LlAACMA2TDA2OHAAAqA2QFAAACA2SnAAA4AABGA2ZFA2WHAAAEA2YnAAA4AABYAAAmA2kDA2dFAAACA2jlA2gHAAAqA2inAAA6AAAuAABEA2ujA2nlAAAeA2tFA2qHAAAEA2snAABqAAAuAABEAABgA3nHA3SnA27BA20jAACcA22DAAAAA24FAAAKA26lAACiAAAmA3FhA2-DAACmA3AjAAAQA3CFAACuA3ElAACMAAAmA3LDA3IFAAACA3KlAACkAABEA3RjA3OFAACsA3QlAAAeAABEAABgA3cBA3VDAAAAA3bjA3YFAAAKA3alAAAeAADOAADGA3mhA3fjAAAQA3lDA3iFAAACA3klAACMAADOAADGAADCAAAIA5CBA4hXA4MhA31DA3ulAACKA3wFAAACA3yHAAAqA30nAAA2AABGA3_jA34FAAByA36lAAAeA38HAACeA3-nAABqAABGA4FFA4CHAAAEA4EnAAB8AABYA4LlA4IHAACgA4KnAAA6AABYAAAmA4WFA4PDAAACA4VjA4SHAAAEA4UnAABqAADAAAASA4glA4ZjAAAeA4fDA4cHAAAqA4enAAA6AADAAAASAAAUA5BHA4yhA4lnAAAuA4rDA4oFAAACA4qlAACKAADOA4xjA4uFAAByA4wlAAAeAADOAADGA5AnA45FA42DAAACA44jAACsAAASA4_lA48DAACkA4-jAAAeAAASAAAUAAA4AAAIAAAMA7RFA6SlA55RA5oXA5RBA5KjAABaA5MDAAAAA5OHAAAGA5QnAAAyAABYA5bhA5UDAABwA5WjAAAQA5YHAABCA5anAAA4AABYA5hDA5eHAAAqA5gnAABuAAAuA5njA5kHAABsA5mnAABqAAAuAABgA54HA5rnAABGA5xBA5uDAAAAA5wjAABaAADGA53hA50DAABwA52jAAAQAADGAADCAAAIA6RBA6GHA59hAABEA5_nAABGA6FXA6CDAAAqA6EjAABsAAASAAA4A6QXA6JhAABEA6PnA6MDAABuA6OjAABqAAASAADAAAAIAAAMA66HA6tBA6eDA6XRAAAAA6dhA6aXAAAqA6cnAAAuAAA6AACMA6sjA6lRA6iXAAAGA6knAACcAAA6A6rhA6oXAACeA6qnAAAuAAA6AACMAADMA65RA64hA6xjAAAQA63DA60XAAAqA62nAACmAAA6AADMAADEAAAMA7QXA7PnA7GRA6_hAAA4A7FBA7CDAAAAA7EjAABqAADMAADEA7OBA7NhA7KDAAA2A7MjAABqAADMAACMAAAMAAB0AAAIAACCA_GDA9jFA8kHA7_BA7qjA7ZhAABgA7blAAAmA7jRA7eXAAAGA7gVAAAKA7inAABYAAA6A7pVA7mXAAAEA7onAABYAAA4AACMA70RA7tVAAAKA7zlA7wXAAAGA7ynAABGAABqAAAeA7-hA73lAABEA79VA76XAAAEA78nAAAuAABqAAAeAAAQA8jRA8UjA8LhA8EVAACAA8GlAAAmA8IXAACoA8KnAABYAAA6A8NlAAAmA8TVA8QXAAAEA8SnAABYAADCAADEA8ihA8bVA8YXAAAEA8anAACuAABqA8hlA8eXAABCA8gnAABGAABqAAAeAADgAAAMA9MBA87jA86XA8xnA8qRAACWA8shAABgA8uVAAB-A8wlAAAmAACMA8zlAAAmA85VA82RAAAKA84hAABgAADAAAB0AAAIA9LnA9KXA9DRA9AVAAAKA9ClAAAyAAAeA9JhA9GVAAB8A9IlAABEAAAeAAAQAAAIAABIA9iRA9hXA9YnA9RhAAA4A9XjA9UVAAB-A9WlAAAmAADEAADgA9gjA9blAAAmA9fVA9ehAACAAAAuAAB0AABIAAAIAAAMA_FVA-qjA-LBA96HA9xlA9qRAACOA9shAABgA9uXAACqA9wnAABYAAA4A9zhAABgA95RA92XAAAGA94nAABYAADOAAAUA-KXA-DlA9-RAACOA-AhAABgA-CnAAA6AADAA-FhAABgA-JRA-InAACWAABGAAAUAAAIA-pRA-cHA-VhA-QXAACoA-SlAACMA-UnAABYAADOA-blA-YXAACqA-anAABYAADCAABEA-oXA-jhA-glAACMA-inAAA4AABGA-nlA-mnAAA6AAAuAABEAAAIAAAMA_ElA-_HA-6BA-zRA-wXAAAGA-ynAACiAABqA-5hA-2XAACgA-4nAAAuAABqAAAQA--RA-9hAACMAADgAAAMA_DnA_CXAAA6AAAIAABIAADqAACCAAAO"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 8), (4, 6, 9), (4, 6, 10), (4, 7, 8), (4, 7, 9), (4, 7, 10), (5, 6, 8), (5, 6, 9), (5, 6, 10), (5, 7, 8), (5, 7, 9), (5, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054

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
      simp only [maskClauses, Array.map_map, Function.comp_def] <;> rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00054
