module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[12384, 532576, 1572960, 387, 774, 645, 1548, 1161, 3096, 2193, 2322, 2580, 6192, 49536, 51473, 534576, 12481, 8385, 99072, 49155, 84497, 51346, 100882, 82560, 198144, 84116, 14416, 148608, 164620, 196620, 165120, 13384, 5160, 279704, 297216, 81925, 12868, 4644, 165382, 394772, 147465, 280835, 396288, 278545, 294930, 278930, 280704, 148997, 297091, 295313, 163850, 98310, 297478, 281093, 164233, 147850, 148739, 164995, 395788, 50314, 1290, 50441, 295700, 393240, 148108, 279188, 49925, 49798, 166930, 166168, 149656, 150545, 395530, 395401, 394514, 394385, 281609, 296216, 297994, 102692, 110916, 327700, 197257, 197386, 197894, 197765, 12610, 328466, 329240, 98693, 4257, 328337, 82310, 98947, 83084, 83465, 99850, 82691, 99596, 199192, 329990, 4386, 330240, 199700, 330764, 329861, 100628]


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 21) fixedMasks 16513 0 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 11 (.leaf 9) (.pivot 18 (.leaf 43) (.pivot 8 (.pivot 1 (.leaf 3) (.pivot 15 (.leaf 13) (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 16 (.leaf 35) (.leaf 102))) (.pivot 9 (.pivot 16 (.leaf 23) (.leaf 51)) (.leaf 52))))) (.pivot 9 (.pivot 10 (.pivot 2 (.leaf 5) (.pivot 16 (.leaf 23) (.pivot 1 (.pivot 15 (.leaf 19) (.leaf 34)) (.leaf 100)))) (.pivot 2 (.leaf 5) (.pivot 16 (.leaf 23) (.pivot 1 (.pivot 15 (.leaf 19) (.leaf 34)) (.leaf 100))))) (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 17 (.leaf 27) (.pivot 2 (.pivot 16 (.leaf 35) (.leaf 102)) (.leaf 58)))) (.pivot 15 (.pivot 1 (.leaf 19) (.pivot 2 (.pivot 16 (.leaf 35) (.leaf 102)) (.leaf 4))) (.leaf 34))))))) (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 16 (.leaf 35) (.pivot 1 (.pivot 8 (.leaf 3) (.pivot 15 (.leaf 19) (.leaf 18))) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 40) (.leaf 24))) (.pivot 11 (.pivot 18 (.leaf 46) (.pivot 8 (.pivot 15 (.leaf 13) (.leaf 44)) (.leaf 87))) (.pivot 8 (.pivot 10 (.pivot 15 (.leaf 13) (.leaf 22)) (.leaf 8)) (.leaf 10))))))) (.pivot 1 (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 15 (.leaf 19) (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 40) (.leaf 30))))) (.pivot 8 (.leaf 3) (.pivot 15 (.leaf 19) (.pivot 11 (.pivot 18 (.leaf 46) (.pivot 9 (.pivot 16 (.leaf 23) (.leaf 81)) (.leaf 62))) (.pivot 16 (.pivot 9 (.leaf 23) (.leaf 11)) (.leaf 106)))))) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 40) (.pivot 11 (.pivot 18 (.leaf 46) (.pivot 8 (.pivot 15 (.leaf 13) (.leaf 44)) (.leaf 74))) (.pivot 8 (.pivot 9 (.pivot 15 (.leaf 13) (.leaf 68)) (.leaf 11)) (.leaf 10))))) (.pivot 11 (.pivot 18 (.leaf 46) (.pivot 15 (.pivot 8 (.leaf 13) (.pivot 9 (.pivot 16 (.leaf 23) (.leaf 81)) (.leaf 4))) (.leaf 44))) (.pivot 8 (.pivot 9 (.pivot 15 (.leaf 13) (.pivot 10 (.pivot 16 (.leaf 23) (.leaf 51)) (.leaf 8))) (.leaf 11)) (.leaf 10))))))) 16513 0 (by decide +kernel)
theorem forces_000167 : MaskForcesClause (m := 21) fixedMasks 145 16384 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.leaf 9) (.pivot 18 (.pivot 8 (.pivot 15 (.leaf 49) (.pivot 1 (.leaf 3) (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 17 (.pivot 3 (.leaf 63) (.pivot 10 (.leaf 75) (.pivot 16 (.leaf 81) (.leaf 96)))) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 16 (.leaf 81) (.leaf 24))) (.leaf 50)))) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 16 (.pivot 9 (.leaf 91) (.pivot 17 (.leaf 63) (.leaf 38))) (.leaf 51))) (.pivot 16 (.pivot 9 (.leaf 91) (.pivot 10 (.pivot 17 (.leaf 75) (.leaf 50)) (.leaf 6))) (.leaf 51)))))) (.pivot 9 (.pivot 10 (.pivot 16 (.leaf 91) (.pivot 2 (.leaf 5) (.pivot 3 (.leaf 7) (.pivot 17 (.leaf 75) (.leaf 29))))) (.pivot 16 (.leaf 91) (.pivot 2 (.leaf 5) (.pivot 1 (.pivot 15 (.leaf 44) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 30)) (.leaf 98))) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 84)) (.leaf 60)))))) (.pivot 10 (.pivot 17 (.leaf 75) (.pivot 3 (.leaf 7) (.pivot 2 (.pivot 16 (.leaf 81) (.pivot 1 (.pivot 15 (.leaf 44) (.leaf 18)) (.leaf 83))) (.pivot 1 (.pivot 15 (.leaf 44) (.leaf 28)) (.leaf 4))))) (.pivot 2 (.pivot 16 (.leaf 81) (.pivot 15 (.pivot 1 (.leaf 44) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 24)) (.leaf 60))) (.leaf 18))) (.pivot 1 (.pivot 15 (.leaf 44) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 30)) (.leaf 6))) (.leaf 4)))))) (.pivot 8 (.pivot 1 (.leaf 3) (.pivot 9 (.pivot 2 (.leaf 5) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 17 (.pivot 15 (.leaf 54) (.pivot 16 (.leaf 82) (.leaf 51))) (.leaf 42))) (.pivot 10 (.pivot 15 (.pivot 16 (.leaf 18) (.pivot 17 (.leaf 30) (.leaf 29))) (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 50)) (.leaf 51))) (.pivot 15 (.pivot 16 (.leaf 18) (.leaf 104)) (.leaf 78))))) (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 2 (.pivot 16 (.pivot 15 (.leaf 89) (.pivot 17 (.leaf 85) (.leaf 50))) (.leaf 102)) (.pivot 15 (.pivot 17 (.leaf 30) (.leaf 58)) (.leaf 52)))) (.pivot 2 (.pivot 16 (.pivot 15 (.leaf 89) (.pivot 3 (.pivot 17 (.leaf 29) (.leaf 42)) (.leaf 78))) (.leaf 102)) (.pivot 3 (.pivot 15 (.pivot 17 (.leaf 54) (.leaf 42)) (.leaf 52)) (.leaf 6)))))) (.pivot 9 (.pivot 10 (.pivot 2 (.leaf 5) (.pivot 3 (.leaf 7) (.pivot 1 (.pivot 15 (.pivot 16 (.leaf 93) (.pivot 17 (.leaf 57) (.leaf 29))) (.leaf 34)) (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 72)) (.leaf 100))))) (.pivot 2 (.leaf 5) (.pivot 15 (.pivot 1 (.pivot 16 (.leaf 93) (.pivot 3 (.pivot 17 (.leaf 50) (.leaf 42)) (.leaf 104))) (.pivot 3 (.pivot 16 (.pivot 17 (.leaf 82) (.leaf 42)) (.leaf 100)) (.leaf 60))) (.leaf 34)))) (.pivot 10 (.pivot 15 (.pivot 1 (.pivot 3 (.leaf 7) (.pivot 16 (.pivot 2 (.leaf 51) (.pivot 17 (.leaf 57) (.leaf 58))) (.leaf 102))) (.pivot 2 (.pivot 3 (.leaf 7) (.pivot 16 (.pivot 17 (.leaf 85) (.leaf 72)) (.leaf 102))) (.leaf 4))) (.leaf 34)) (.pivot 15 (.pivot 1 (.pivot 16 (.pivot 2 (.leaf 51) (.pivot 3 (.pivot 17 (.leaf 50) (.leaf 42)) (.leaf 6))) (.leaf 102)) (.pivot 2 (.pivot 17 (.pivot 12 (.pivot 3 (.pivot 16 (.leaf 29) (.leaf 102)) (.leaf 60)) (.pivot 3 (.pivot 16 (.leaf 29) (.leaf 102)) (.leaf 60))) (.leaf 42)) (.leaf 4))) (.leaf 34))))))) 145 16384 (by decide +kernel)
theorem forces_000432 : MaskForcesClause (m := 21) fixedMasks 129 16400 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 16 (.pivot 8 (.pivot 15 (.leaf 89) (.pivot 1 (.leaf 3) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 11 (.pivot 18 (.leaf 105) (.leaf 44)) (.pivot 17 (.leaf 29) (.leaf 68)))) (.pivot 17 (.pivot 10 (.leaf 85) (.pivot 11 (.pivot 18 (.leaf 105) (.leaf 44)) (.leaf 8))) (.leaf 50))))) (.pivot 11 (.pivot 18 (.leaf 105) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 29) (.pivot 1 (.pivot 15 (.leaf 51) (.leaf 30)) (.leaf 74)))) (.pivot 1 (.pivot 15 (.leaf 51) (.pivot 10 (.pivot 17 (.leaf 85) (.leaf 63)) (.leaf 77))) (.pivot 10 (.pivot 17 (.leaf 85) (.leaf 63)) (.leaf 60))))) (.pivot 1 (.pivot 15 (.leaf 51) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 29) (.leaf 30))) (.pivot 10 (.pivot 17 (.leaf 85) (.leaf 69)) (.leaf 8)))) (.leaf 10)))) (.pivot 11 (.pivot 8 (.pivot 1 (.leaf 3) (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 17 (.pivot 15 (.leaf 54) (.pivot 18 (.leaf 73) (.leaf 44))) (.leaf 24))) (.pivot 10 (.pivot 15 (.pivot 17 (.leaf 30) (.pivot 18 (.leaf 34) (.leaf 63))) (.pivot 17 (.pivot 18 (.leaf 42) (.leaf 44)) (.leaf 50))) (.pivot 15 (.pivot 18 (.leaf 34) (.leaf 88)) (.leaf 96))))) (.pivot 10 (.pivot 3 (.leaf 7) (.pivot 1 (.pivot 15 (.pivot 17 (.leaf 57) (.pivot 18 (.leaf 48) (.leaf 63))) (.leaf 18)) (.pivot 17 (.pivot 18 (.leaf 42) (.leaf 87)) (.leaf 83)))) (.pivot 1 (.pivot 15 (.pivot 17 (.pivot 3 (.leaf 50) (.pivot 18 (.leaf 48) (.leaf 88))) (.leaf 24)) (.leaf 18)) (.pivot 3 (.pivot 17 (.pivot 18 (.leaf 73) (.leaf 87)) (.leaf 24)) (.leaf 60))))) (.pivot 1 (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 10 (.leaf 7) (.pivot 15 (.pivot 17 (.leaf 50) (.leaf 24)) (.leaf 18)))) (.pivot 10 (.pivot 8 (.leaf 3) (.pivot 15 (.pivot 17 (.leaf 57) (.leaf 99)) (.leaf 18))) (.leaf 8))) (.pivot 8 (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 15 (.pivot 17 (.leaf 54) (.leaf 24)) (.leaf 22))) (.pivot 10 (.pivot 15 (.pivot 17 (.leaf 30) (.leaf 99)) (.leaf 22)) (.leaf 8))) (.leaf 10)))))) (.pivot 1 (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 15 (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 50) (.pivot 11 (.pivot 18 (.leaf 48) (.pivot 9 (.pivot 16 (.leaf 93) (.leaf 81)) (.leaf 39))) (.pivot 9 (.pivot 16 (.leaf 93) (.leaf 103)) (.leaf 11))))) (.pivot 11 (.pivot 10 (.leaf 7) (.pivot 9 (.pivot 17 (.pivot 16 (.leaf 82) (.pivot 18 (.leaf 73) (.leaf 81))) (.leaf 30)) (.pivot 17 (.pivot 18 (.leaf 73) (.leaf 62)) (.leaf 30)))) (.pivot 16 (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 82) (.leaf 30))) (.leaf 11)) (.leaf 106))))) (.pivot 11 (.pivot 18 (.pivot 15 (.leaf 48) (.pivot 8 (.leaf 3) (.pivot 9 (.pivot 16 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 29)) (.leaf 98))) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 28)) (.leaf 6))))) (.pivot 8 (.leaf 3) (.pivot 16 (.pivot 9 (.pivot 15 (.leaf 93) (.pivot 10 (.pivot 17 (.leaf 24) (.leaf 63)) (.leaf 77))) (.pivot 10 (.pivot 15 (.pivot 17 (.leaf 57) (.leaf 63)) (.leaf 62)) (.leaf 6))) (.leaf 81)))) (.pivot 9 (.pivot 10 (.pivot 8 (.leaf 3) (.pivot 15 (.pivot 16 (.leaf 93) (.pivot 17 (.leaf 57) (.leaf 29))) (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 69)) (.leaf 106)))) (.leaf 8)) (.leaf 11)))) (.pivot 11 (.pivot 18 (.pivot 3 (.pivot 17 (.leaf 73) (.pivot 10 (.leaf 7) (.pivot 8 (.pivot 15 (.leaf 34) (.pivot 9 (.pivot 16 (.leaf 102) (.leaf 51)) (.leaf 38))) (.pivot 9 (.pivot 16 (.leaf 102) (.leaf 84)) (.leaf 4))))) (.pivot 8 (.pivot 15 (.leaf 34) (.pivot 16 (.pivot 9 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 50)) (.leaf 6))) (.leaf 51))) (.pivot 9 (.pivot 16 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 29)) (.leaf 60))) (.leaf 4)))) (.pivot 3 (.pivot 15 (.pivot 8 (.pivot 10 (.leaf 7) (.pivot 16 (.pivot 9 (.leaf 18) (.pivot 17 (.leaf 54) (.leaf 39))) (.leaf 81))) (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 16 (.pivot 17 (.leaf 82) (.leaf 74)) (.leaf 81))) (.leaf 4))) (.leaf 44)) (.pivot 15 (.pivot 8 (.pivot 16 (.pivot 9 (.leaf 18) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 63)) (.leaf 6))) (.leaf 81)) (.pivot 9 (.pivot 17 (.pivot 12 (.pivot 5 (.leaf 90) (.pivot 6 (.pivot 13 (.leaf 16) (.pivot 10 (.pivot 16 (.leaf 24) (.leaf 81)) (.leaf 60))) (.pivot 10 (.pivot 16 (.leaf 24) (.leaf 81)) (.leaf 60)))) (.pivot 10 (.pivot 16 (.leaf 24) (.leaf 81)) (.leaf 60))) (.leaf 63)) (.leaf 4))) (.leaf 44)))) (.pivot 8 (.pivot 9 (.pivot 3 (.pivot 10 (.leaf 7) (.pivot 15 (.pivot 16 (.leaf 18) (.pivot 17 (.leaf 54) (.leaf 103))) (.pivot 16 (.pivot 17 (.leaf 82) (.leaf 68)) (.leaf 51)))) (.pivot 10 (.pivot 15 (.pivot 16 (.leaf 18) (.pivot 17 (.leaf 30) (.leaf 29))) (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 50)) (.leaf 51))) (.leaf 8))) (.leaf 11)) (.leaf 10))))) 129 16400 (by decide +kernel)
theorem forces_000166 : MaskForcesClause (m := 21) fixedMasks 129 16384 := by
  exact mask_tree_join 4 forces_000167 forces_000432
theorem forces_000002 : MaskForcesClause (m := 21) fixedMasks 129 0 := by
  exact mask_tree_join 14 forces_000003 forces_000166

#print axioms forces_000003
#print axioms forces_000167
#print axioms forces_000432
#print axioms forces_000166
#print axioms forces_000002

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000837 : MaskForcesClause (m := 21) fixedMasks 16401 128 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 18 (.leaf 43) (.pivot 8 (.pivot 15 (.leaf 14) (.pivot 1 (.leaf 10) (.pivot 2 (.pivot 9 (.leaf 11) (.pivot 17 (.pivot 3 (.leaf 40) (.pivot 10 (.leaf 71) (.pivot 16 (.leaf 35) (.leaf 96)))) (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 16 (.leaf 35) (.leaf 24))) (.leaf 50)))) (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 16 (.pivot 9 (.leaf 20) (.pivot 17 (.leaf 40) (.leaf 38))) (.leaf 51))) (.pivot 16 (.pivot 9 (.leaf 20) (.pivot 10 (.pivot 17 (.leaf 71) (.leaf 50)) (.leaf 6))) (.leaf 51)))))) (.pivot 9 (.pivot 10 (.pivot 16 (.leaf 20) (.pivot 2 (.leaf 11) (.pivot 3 (.leaf 8) (.pivot 17 (.leaf 71) (.leaf 29))))) (.pivot 16 (.leaf 20) (.pivot 2 (.leaf 11) (.pivot 1 (.pivot 15 (.leaf 19) (.pivot 3 (.pivot 17 (.leaf 40) (.leaf 30)) (.leaf 98))) (.pivot 3 (.pivot 17 (.leaf 40) (.leaf 84)) (.leaf 60)))))) (.pivot 10 (.pivot 17 (.leaf 71) (.pivot 3 (.leaf 8) (.pivot 2 (.pivot 16 (.leaf 35) (.pivot 1 (.pivot 15 (.leaf 19) (.leaf 18)) (.leaf 83))) (.pivot 1 (.pivot 15 (.leaf 19) (.leaf 28)) (.leaf 4))))) (.pivot 2 (.pivot 16 (.leaf 35) (.pivot 15 (.pivot 1 (.leaf 19) (.pivot 3 (.pivot 17 (.leaf 40) (.leaf 24)) (.leaf 60))) (.leaf 18))) (.pivot 1 (.pivot 15 (.leaf 19) (.pivot 3 (.pivot 17 (.leaf 40) (.leaf 30)) (.leaf 6))) (.leaf 4))))))) (.pivot 18 (.leaf 43) (.pivot 15 (.pivot 1 (.leaf 19) (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 66) (.pivot 10 (.pivot 3 (.leaf 61) (.pivot 16 (.leaf 18) (.pivot 17 (.leaf 30) (.leaf 29)))) (.pivot 16 (.leaf 18) (.pivot 3 (.pivot 17 (.leaf 40) (.leaf 42)) (.leaf 104))))) (.pivot 10 (.pivot 3 (.leaf 61) (.pivot 16 (.pivot 2 (.leaf 35) (.pivot 17 (.leaf 30) (.leaf 58))) (.leaf 102))) (.pivot 16 (.pivot 2 (.leaf 35) (.pivot 3 (.pivot 17 (.leaf 40) (.leaf 42)) (.leaf 6))) (.leaf 102)))) (.pivot 2 (.pivot 3 (.pivot 16 (.leaf 35) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 40) (.leaf 42))) (.leaf 102))) (.pivot 10 (.pivot 16 (.leaf 35) (.pivot 9 (.pivot 17 (.leaf 47) (.leaf 72)) (.leaf 102))) (.leaf 60))) (.pivot 3 (.pivot 9 (.pivot 16 (.pivot 10 (.leaf 95) (.pivot 17 (.leaf 40) (.leaf 42))) (.leaf 100)) (.leaf 4)) (.pivot 9 (.pivot 10 (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 72)) (.leaf 100)) (.leaf 60)) (.leaf 4)))))) (.pivot 8 (.pivot 1 (.pivot 9 (.pivot 10 (.pivot 2 (.leaf 4) (.pivot 3 (.leaf 60) (.pivot 16 (.leaf 97) (.pivot 17 (.leaf 56) (.leaf 29))))) (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 97) (.pivot 3 (.pivot 17 (.leaf 40) (.leaf 42)) (.leaf 104))))) (.pivot 10 (.pivot 3 (.leaf 60) (.pivot 16 (.pivot 2 (.leaf 35) (.pivot 17 (.leaf 56) (.leaf 58))) (.leaf 102))) (.pivot 16 (.pivot 2 (.leaf 35) (.pivot 3 (.pivot 17 (.leaf 40) (.leaf 42)) (.leaf 6))) (.leaf 102)))) (.pivot 2 (.pivot 3 (.pivot 16 (.leaf 35) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 40) (.leaf 42))) (.leaf 102))) (.pivot 10 (.pivot 16 (.leaf 35) (.pivot 9 (.pivot 17 (.leaf 47) (.leaf 50)) (.leaf 102))) (.leaf 78))) (.pivot 9 (.pivot 3 (.pivot 16 (.pivot 10 (.leaf 95) (.pivot 17 (.leaf 40) (.leaf 42))) (.leaf 51)) (.pivot 10 (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 50)) (.leaf 51)) (.leaf 78))) (.leaf 52)))) (.leaf 34))))) 16401 128 (by decide +kernel)
theorem forces_001110 : MaskForcesClause (m := 21) fixedMasks 16385 144 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 1 (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.leaf 35) (.pivot 3 (.pivot 10 (.leaf 60) (.pivot 17 (.leaf 40) (.leaf 24))) (.pivot 11 (.pivot 18 (.leaf 41) (.pivot 10 (.pivot 17 (.leaf 56) (.leaf 63)) (.leaf 88))) (.pivot 10 (.pivot 17 (.leaf 56) (.leaf 99)) (.leaf 8)))))) (.pivot 15 (.leaf 19) (.pivot 3 (.pivot 16 (.leaf 35) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 40) (.leaf 30))) (.leaf 18))) (.pivot 11 (.pivot 9 (.pivot 18 (.leaf 53) (.pivot 10 (.pivot 17 (.leaf 47) (.leaf 63)) (.leaf 77))) (.pivot 16 (.leaf 35) (.leaf 18))) (.pivot 10 (.pivot 17 (.pivot 9 (.leaf 47) (.pivot 16 (.leaf 35) (.leaf 18))) (.leaf 69)) (.leaf 8)))))) (.pivot 3 (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 40) (.pivot 11 (.pivot 18 (.leaf 53) (.pivot 8 (.pivot 15 (.leaf 66) (.leaf 44)) (.leaf 74))) (.pivot 8 (.pivot 15 (.leaf 66) (.leaf 68)) (.leaf 10))))) (.pivot 16 (.leaf 35) (.pivot 11 (.pivot 8 (.pivot 10 (.pivot 15 (.leaf 61) (.pivot 18 (.leaf 76) (.leaf 44))) (.pivot 17 (.leaf 40) (.leaf 24))) (.pivot 18 (.pivot 10 (.leaf 76) (.pivot 17 (.leaf 40) (.leaf 24))) (.leaf 87))) (.pivot 8 (.pivot 15 (.pivot 10 (.leaf 61) (.pivot 17 (.leaf 40) (.leaf 24))) (.leaf 22)) (.leaf 10))))) (.pivot 11 (.pivot 18 (.pivot 9 (.leaf 53) (.pivot 8 (.pivot 15 (.leaf 34) (.pivot 16 (.leaf 35) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 50)) (.leaf 96)))) (.pivot 10 (.pivot 16 (.leaf 35) (.pivot 17 (.leaf 42) (.leaf 83))) (.leaf 60)))) (.pivot 15 (.pivot 8 (.pivot 9 (.leaf 66) (.pivot 16 (.leaf 35) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 63)) (.leaf 88)))) (.pivot 10 (.pivot 16 (.leaf 35) (.pivot 9 (.pivot 17 (.leaf 47) (.leaf 63)) (.leaf 87))) (.leaf 60))) (.leaf 44))) (.pivot 8 (.pivot 15 (.pivot 9 (.leaf 66) (.pivot 16 (.leaf 35) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 99)) (.leaf 8)))) (.pivot 10 (.pivot 17 (.pivot 9 (.leaf 47) (.pivot 16 (.leaf 35) (.leaf 22))) (.leaf 50)) (.leaf 8))) (.leaf 10))))) (.pivot 1 (.pivot 3 (.pivot 8 (.pivot 10 (.leaf 60) (.pivot 17 (.leaf 40) (.pivot 11 (.pivot 18 (.leaf 41) (.pivot 9 (.pivot 16 (.leaf 97) (.leaf 81)) (.leaf 39))) (.pivot 9 (.pivot 16 (.leaf 97) (.leaf 103)) (.leaf 11))))) (.pivot 15 (.leaf 19) (.pivot 11 (.pivot 9 (.pivot 10 (.pivot 16 (.leaf 95) (.pivot 18 (.leaf 76) (.leaf 81))) (.pivot 17 (.leaf 40) (.leaf 30))) (.pivot 18 (.pivot 10 (.leaf 76) (.pivot 17 (.leaf 40) (.leaf 30))) (.leaf 62))) (.pivot 16 (.pivot 9 (.pivot 10 (.leaf 95) (.pivot 17 (.leaf 40) (.leaf 30))) (.leaf 11)) (.leaf 106))))) (.pivot 11 (.pivot 18 (.pivot 8 (.leaf 41) (.pivot 15 (.leaf 19) (.pivot 9 (.pivot 16 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 29)) (.leaf 98))) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 28)) (.leaf 6))))) (.pivot 16 (.pivot 9 (.pivot 8 (.leaf 97) (.pivot 15 (.leaf 19) (.pivot 10 (.pivot 17 (.leaf 24) (.leaf 63)) (.leaf 77)))) (.pivot 10 (.pivot 15 (.leaf 19) (.pivot 8 (.pivot 17 (.leaf 56) (.leaf 63)) (.leaf 62))) (.leaf 6))) (.leaf 81))) (.pivot 9 (.pivot 10 (.pivot 8 (.pivot 16 (.leaf 97) (.pivot 17 (.leaf 56) (.leaf 29))) (.pivot 15 (.leaf 19) (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 69)) (.leaf 106)))) (.leaf 8)) (.leaf 11)))) (.pivot 11 (.pivot 18 (.pivot 3 (.pivot 10 (.leaf 76) (.pivot 8 (.pivot 15 (.leaf 34) (.pivot 16 (.pivot 9 (.leaf 102) (.pivot 17 (.leaf 40) (.leaf 38))) (.leaf 51))) (.pivot 9 (.pivot 16 (.leaf 102) (.pivot 17 (.leaf 40) (.leaf 84))) (.leaf 4)))) (.pivot 8 (.pivot 15 (.leaf 34) (.pivot 16 (.pivot 9 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 50)) (.leaf 6))) (.leaf 51))) (.pivot 9 (.pivot 16 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 29)) (.leaf 60))) (.leaf 4)))) (.pivot 3 (.pivot 15 (.pivot 8 (.pivot 10 (.leaf 61) (.pivot 16 (.pivot 9 (.leaf 18) (.pivot 17 (.leaf 40) (.leaf 39))) (.leaf 81))) (.pivot 9 (.pivot 16 (.pivot 10 (.leaf 95) (.pivot 17 (.leaf 40) (.leaf 74))) (.leaf 81)) (.leaf 4))) (.leaf 44)) (.pivot 15 (.pivot 8 (.pivot 16 (.pivot 9 (.leaf 18) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 63)) (.leaf 6))) (.leaf 81)) (.pivot 9 (.pivot 17 (.pivot 10 (.pivot 16 (.leaf 24) (.leaf 81)) (.leaf 60)) (.leaf 63)) (.leaf 4))) (.leaf 44)))) (.pivot 8 (.pivot 9 (.pivot 3 (.pivot 10 (.pivot 15 (.leaf 61) (.pivot 16 (.leaf 95) (.leaf 51))) (.pivot 17 (.leaf 40) (.pivot 15 (.pivot 16 (.leaf 18) (.leaf 103)) (.leaf 68)))) (.pivot 10 (.pivot 15 (.pivot 16 (.leaf 18) (.pivot 17 (.leaf 30) (.leaf 29))) (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 50)) (.leaf 51))) (.leaf 8))) (.leaf 11)) (.leaf 10))))) 16385 144 (by decide +kernel)
theorem forces_000836 : MaskForcesClause (m := 21) fixedMasks 16385 128 := by
  exact mask_tree_join 4 forces_000837 forces_001110
theorem forces_001504 : MaskForcesClause (m := 21) fixedMasks 2049 16512 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 4 (.pivot 1 (.leaf 10) (.pivot 15 (.pivot 16 (.pivot 2 (.leaf 106) (.pivot 9 (.leaf 18) (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 69) (.leaf 27))) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 64)) (.leaf 6))))) (.pivot 10 (.pivot 3 (.leaf 8) (.pivot 17 (.leaf 30) (.pivot 2 (.pivot 9 (.leaf 11) (.leaf 23)) (.leaf 29)))) (.pivot 9 (.pivot 2 (.leaf 11) (.pivot 3 (.pivot 17 (.leaf 69) (.leaf 27)) (.leaf 94))) (.leaf 23)))) (.pivot 2 (.pivot 9 (.leaf 11) (.pivot 10 (.pivot 3 (.leaf 8) (.pivot 16 (.pivot 17 (.leaf 103) (.leaf 50)) (.leaf 23))) (.pivot 3 (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 27)) (.leaf 23)) (.leaf 59)))) (.pivot 9 (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 16 (.pivot 17 (.leaf 99) (.leaf 27)) (.leaf 51))) (.pivot 10 (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 50)) (.leaf 51)) (.leaf 59))) (.leaf 67))))) (.pivot 18 (.pivot 9 (.pivot 10 (.pivot 15 (.leaf 34) (.pivot 1 (.pivot 2 (.leaf 4) (.pivot 17 (.leaf 42) (.pivot 3 (.leaf 60) (.pivot 16 (.leaf 102) (.leaf 29))))) (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 42) (.leaf 50))) (.leaf 51))))) (.pivot 15 (.leaf 34) (.pivot 1 (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 102) (.pivot 3 (.pivot 17 (.leaf 72) (.leaf 27)) (.leaf 94)))) (.pivot 3 (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 17 (.leaf 58) (.leaf 27)) (.leaf 51))) (.leaf 59))))) (.pivot 10 (.pivot 15 (.leaf 34) (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 16 (.pivot 2 (.leaf 100) (.pivot 17 (.leaf 42) (.leaf 64))) (.leaf 23))) (.pivot 2 (.pivot 16 (.pivot 3 (.leaf 104) (.pivot 17 (.leaf 42) (.leaf 50))) (.leaf 23)) (.leaf 67)))) (.pivot 16 (.pivot 2 (.pivot 1 (.leaf 100) (.pivot 15 (.leaf 34) (.pivot 3 (.pivot 17 (.leaf 29) (.leaf 27)) (.leaf 59)))) (.pivot 3 (.pivot 15 (.leaf 34) (.pivot 1 (.pivot 17 (.leaf 72) (.leaf 27)) (.leaf 67))) (.leaf 6))) (.leaf 23)))) (.pivot 2 (.pivot 3 (.pivot 1 (.pivot 9 (.leaf 4) (.pivot 16 (.pivot 10 (.leaf 60) (.pivot 17 (.leaf 29) (.leaf 27))) (.leaf 23))) (.pivot 15 (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 28) (.leaf 27))) (.pivot 16 (.pivot 10 (.leaf 98) (.pivot 17 (.leaf 29) (.leaf 27))) (.leaf 23))) (.leaf 44))) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 30) (.pivot 1 (.pivot 9 (.leaf 4) (.pivot 16 (.leaf 84) (.leaf 23))) (.leaf 44))) (.leaf 63)) (.leaf 33))) (.pivot 9 (.pivot 16 (.pivot 10 (.pivot 15 (.leaf 18) (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 24) (.leaf 63))) (.leaf 44))) (.pivot 3 (.pivot 15 (.leaf 18) (.pivot 1 (.pivot 17 (.leaf 83) (.leaf 27)) (.leaf 44))) (.leaf 33))) (.leaf 81)) (.leaf 65))))) (.pivot 9 (.pivot 10 (.pivot 4 (.pivot 2 (.leaf 11) (.pivot 16 (.pivot 3 (.leaf 8) (.pivot 17 (.leaf 24) (.pivot 1 (.pivot 15 (.leaf 22) (.leaf 13)) (.leaf 55)))) (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 8) (.pivot 17 (.leaf 68) (.leaf 29))) (.leaf 13)) (.leaf 92)))) (.pivot 18 (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 15 (.pivot 1 (.leaf 52) (.pivot 17 (.leaf 42) (.leaf 55))) (.leaf 13))) (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 78) (.pivot 17 (.leaf 42) (.leaf 29))) (.leaf 13)) (.leaf 92)))) (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 15 (.pivot 17 (.leaf 38) (.leaf 63)) (.leaf 13))) (.pivot 16 (.pivot 15 (.pivot 3 (.leaf 96) (.pivot 17 (.leaf 24) (.leaf 63))) (.leaf 13)) (.leaf 81))) (.leaf 45)))) (.pivot 1 (.pivot 15 (.pivot 4 (.pivot 2 (.leaf 11) (.pivot 16 (.leaf 22) (.pivot 3 (.pivot 17 (.leaf 50) (.leaf 27)) (.leaf 94)))) (.pivot 2 (.pivot 18 (.leaf 52) (.pivot 3 (.pivot 17 (.leaf 50) (.leaf 27)) (.leaf 33))) (.pivot 3 (.pivot 17 (.leaf 50) (.leaf 27)) (.pivot 16 (.pivot 18 (.leaf 102) (.leaf 33)) (.leaf 94))))) (.leaf 13)) (.pivot 3 (.pivot 17 (.pivot 4 (.pivot 2 (.leaf 11) (.pivot 16 (.leaf 99) (.leaf 92))) (.pivot 18 (.pivot 2 (.leaf 58) (.pivot 16 (.leaf 102) (.leaf 92))) (.leaf 45))) (.leaf 27)) (.leaf 60)))) (.pivot 2 (.pivot 16 (.pivot 10 (.pivot 4 (.pivot 3 (.leaf 8) (.pivot 17 (.leaf 103) (.pivot 1 (.pivot 15 (.leaf 51) (.leaf 13)) (.leaf 55)))) (.pivot 1 (.pivot 15 (.leaf 51) (.leaf 13)) (.pivot 18 (.pivot 3 (.leaf 104) (.pivot 17 (.leaf 42) (.leaf 55))) (.leaf 45)))) (.pivot 15 (.pivot 1 (.leaf 51) (.pivot 3 (.pivot 17 (.leaf 29) (.leaf 27)) (.leaf 60))) (.leaf 13))) (.leaf 23)) (.pivot 1 (.pivot 15 (.pivot 3 (.pivot 4 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 50) (.leaf 27))) (.pivot 18 (.pivot 10 (.leaf 78) (.pivot 17 (.leaf 50) (.leaf 27))) (.leaf 65))) (.pivot 10 (.pivot 17 (.pivot 4 (.leaf 68) (.pivot 18 (.leaf 42) (.leaf 65))) (.leaf 64)) (.leaf 6))) (.leaf 13)) (.leaf 4))))) 2049 16512 (by decide +kernel)
theorem forces_001903 : MaskForcesClause (m := 21) fixedMasks 1 18560 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 18 (.pivot 15 (.pivot 1 (.leaf 44) (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 62) (.pivot 10 (.pivot 3 (.leaf 77) (.pivot 16 (.leaf 18) (.pivot 17 (.leaf 30) (.leaf 29)))) (.pivot 16 (.leaf 18) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 27)) (.leaf 94))))) (.pivot 10 (.pivot 3 (.leaf 77) (.pivot 16 (.pivot 2 (.leaf 81) (.pivot 17 (.leaf 30) (.leaf 64))) (.leaf 23))) (.pivot 16 (.pivot 2 (.leaf 81) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 27)) (.leaf 6))) (.leaf 23)))) (.pivot 2 (.pivot 3 (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 63) (.leaf 27))) (.leaf 23))) (.pivot 10 (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 17 (.leaf 39) (.leaf 55)) (.leaf 23))) (.leaf 60))) (.pivot 3 (.pivot 9 (.pivot 16 (.pivot 10 (.leaf 88) (.pivot 17 (.leaf 63) (.leaf 27))) (.leaf 92)) (.leaf 4)) (.pivot 9 (.pivot 10 (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 55)) (.leaf 92)) (.leaf 60)) (.leaf 4)))))) (.pivot 8 (.pivot 1 (.pivot 9 (.pivot 10 (.pivot 2 (.leaf 4) (.pivot 3 (.leaf 60) (.pivot 16 (.leaf 87) (.pivot 17 (.leaf 74) (.leaf 29))))) (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 87) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 27)) (.leaf 94))))) (.pivot 10 (.pivot 3 (.leaf 60) (.pivot 16 (.pivot 2 (.leaf 81) (.pivot 17 (.leaf 74) (.leaf 64))) (.leaf 23))) (.pivot 16 (.pivot 2 (.leaf 81) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 27)) (.leaf 6))) (.leaf 23)))) (.pivot 2 (.pivot 3 (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 63) (.leaf 27))) (.leaf 23))) (.pivot 10 (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 17 (.leaf 39) (.leaf 50)) (.leaf 23))) (.leaf 59))) (.pivot 9 (.pivot 3 (.pivot 16 (.pivot 10 (.leaf 88) (.pivot 17 (.leaf 63) (.leaf 27))) (.leaf 51)) (.pivot 10 (.pivot 16 (.pivot 17 (.leaf 24) (.leaf 50)) (.leaf 51)) (.leaf 59))) (.leaf 67)))) (.leaf 13))) (.leaf 46)) (.pivot 18 (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.pivot 10 (.leaf 60) (.pivot 17 (.leaf 29) (.leaf 27))) (.leaf 23))) (.pivot 15 (.pivot 16 (.leaf 51) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 50) (.leaf 27))) (.leaf 23))) (.leaf 13))) (.pivot 17 (.pivot 10 (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.leaf 84) (.leaf 23))) (.pivot 15 (.pivot 9 (.leaf 38) (.pivot 16 (.leaf 51) (.leaf 23))) (.leaf 13))) (.leaf 8)) (.leaf 70))) (.pivot 3 (.pivot 15 (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 28) (.leaf 27))) (.pivot 16 (.pivot 10 (.leaf 98) (.pivot 17 (.leaf 29) (.leaf 27))) (.leaf 23))) (.leaf 10)) (.leaf 21)) (.pivot 15 (.pivot 8 (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 70)) (.leaf 8)) (.leaf 10)) (.leaf 21)))) (.pivot 16 (.pivot 9 (.pivot 8 (.pivot 10 (.pivot 15 (.leaf 18) (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 24) (.leaf 70))) (.leaf 21))) (.pivot 3 (.pivot 15 (.leaf 18) (.pivot 1 (.pivot 17 (.leaf 83) (.leaf 27)) (.leaf 21))) (.leaf 8))) (.pivot 1 (.pivot 17 (.pivot 10 (.leaf 24) (.pivot 3 (.pivot 15 (.leaf 50) (.leaf 13)) (.leaf 8))) (.pivot 3 (.pivot 10 (.pivot 15 (.leaf 96) (.leaf 13)) (.leaf 27)) (.leaf 70))) (.leaf 10))) (.leaf 11)) (.leaf 25))) (.leaf 46))) 1 18560 (by decide +kernel)

#print axioms forces_000837
#print axioms forces_001110
#print axioms forces_000836
#print axioms forces_001504
#print axioms forces_001903

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001503 : MaskForcesClause (m := 21) fixedMasks 1 16512 := by
  exact mask_tree_join 11 forces_001504 forces_001903
theorem forces_000835 : MaskForcesClause (m := 21) fixedMasks 1 128 := by
  exact mask_tree_join 14 forces_000836 forces_001503
theorem forces_000001 : MaskForcesClause (m := 21) fixedMasks 1 0 := by
  exact mask_tree_join 7 forces_000002 forces_000835
theorem forces_002179 : MaskForcesClause (m := 21) fixedMasks 18560 1 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 18 (.leaf 46) (.pivot 2 (.pivot 16 (.leaf 25) (.pivot 9 (.leaf 11) (.pivot 8 (.pivot 1 (.leaf 10) (.pivot 17 (.pivot 3 (.leaf 70) (.pivot 10 (.leaf 27) (.pivot 15 (.leaf 13) (.leaf 96)))) (.pivot 10 (.pivot 3 (.leaf 8) (.pivot 15 (.leaf 13) (.leaf 50))) (.leaf 24)))) (.pivot 10 (.pivot 3 (.leaf 8) (.pivot 15 (.pivot 1 (.leaf 21) (.pivot 17 (.leaf 27) (.leaf 83))) (.leaf 18))) (.pivot 15 (.pivot 1 (.leaf 21) (.pivot 3 (.pivot 17 (.leaf 70) (.leaf 24)) (.leaf 60))) (.leaf 18)))))) (.pivot 1 (.pivot 3 (.pivot 15 (.leaf 21) (.pivot 8 (.leaf 10) (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 70) (.leaf 30))))) (.pivot 15 (.leaf 21) (.pivot 8 (.leaf 10) (.pivot 9 (.pivot 16 (.leaf 23) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 29)) (.leaf 98))) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 28)) (.leaf 6)))))) (.pivot 3 (.pivot 17 (.leaf 70) (.pivot 10 (.leaf 8) (.pivot 8 (.pivot 15 (.leaf 13) (.pivot 9 (.pivot 16 (.leaf 23) (.leaf 51)) (.leaf 38))) (.pivot 9 (.pivot 16 (.leaf 23) (.leaf 84)) (.leaf 4))))) (.pivot 8 (.pivot 15 (.leaf 13) (.pivot 16 (.pivot 9 (.leaf 23) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 50)) (.leaf 6))) (.leaf 51))) (.pivot 9 (.pivot 16 (.leaf 23) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 29)) (.leaf 60))) (.leaf 4))))))) (.pivot 18 (.leaf 46) (.pivot 15 (.pivot 8 (.leaf 13) (.pivot 1 (.pivot 2 (.pivot 9 (.leaf 67) (.pivot 3 (.pivot 10 (.leaf 59) (.pivot 16 (.leaf 51) (.pivot 17 (.leaf 50) (.leaf 24)))) (.pivot 16 (.leaf 51) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 63)) (.leaf 88))))) (.pivot 3 (.pivot 10 (.leaf 59) (.pivot 16 (.pivot 9 (.leaf 23) (.pivot 17 (.leaf 50) (.leaf 39))) (.leaf 81))) (.pivot 16 (.pivot 9 (.leaf 23) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 63)) (.leaf 6))) (.leaf 81)))) (.pivot 9 (.pivot 10 (.pivot 16 (.leaf 23) (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 27) (.leaf 63))) (.leaf 81))) (.pivot 3 (.pivot 16 (.leaf 23) (.pivot 2 (.pivot 17 (.leaf 64) (.leaf 74)) (.leaf 81))) (.leaf 60))) (.pivot 10 (.pivot 2 (.pivot 16 (.pivot 3 (.leaf 94) (.pivot 17 (.leaf 27) (.leaf 63))) (.leaf 87)) (.leaf 4)) (.pivot 2 (.pivot 3 (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 74)) (.leaf 87)) (.leaf 60)) (.leaf 4)))))) (.pivot 1 (.pivot 8 (.pivot 2 (.pivot 3 (.pivot 9 (.leaf 4) (.pivot 10 (.leaf 60) (.pivot 16 (.leaf 92) (.pivot 17 (.leaf 55) (.leaf 24))))) (.pivot 9 (.leaf 4) (.pivot 16 (.leaf 92) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 63)) (.leaf 88))))) (.pivot 3 (.pivot 10 (.leaf 60) (.pivot 16 (.pivot 9 (.leaf 23) (.pivot 17 (.leaf 55) (.leaf 39))) (.leaf 81))) (.pivot 16 (.pivot 9 (.leaf 23) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 63)) (.leaf 6))) (.leaf 81)))) (.pivot 9 (.pivot 10 (.pivot 16 (.leaf 23) (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 27) (.leaf 63))) (.leaf 81))) (.pivot 3 (.pivot 16 (.leaf 23) (.pivot 2 (.pivot 17 (.leaf 64) (.leaf 30)) (.leaf 81))) (.leaf 77))) (.pivot 2 (.pivot 10 (.pivot 16 (.pivot 3 (.leaf 94) (.pivot 17 (.leaf 27) (.leaf 63))) (.leaf 18)) (.pivot 3 (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 30)) (.leaf 18)) (.leaf 77))) (.leaf 62)))) (.leaf 44))))) 18560 1 (by decide +kernel)
theorem forces_002452 : MaskForcesClause (m := 21) fixedMasks 16512 2049 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 9 (.pivot 2 (.pivot 1 (.leaf 4) (.pivot 15 (.leaf 13) (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 64) (.pivot 4 (.pivot 18 (.leaf 65) (.leaf 42)) (.leaf 68)))) (.pivot 4 (.pivot 18 (.leaf 65) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 50)) (.leaf 78))) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 50)) (.leaf 8)))))) (.pivot 16 (.leaf 23) (.pivot 10 (.pivot 15 (.leaf 13) (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 27) (.leaf 29))) (.leaf 51))) (.pivot 4 (.pivot 1 (.pivot 18 (.leaf 45) (.pivot 3 (.pivot 17 (.leaf 55) (.leaf 42)) (.leaf 104))) (.pivot 15 (.leaf 13) (.leaf 51))) (.pivot 3 (.pivot 17 (.pivot 1 (.leaf 55) (.pivot 15 (.leaf 13) (.leaf 51))) (.leaf 103)) (.leaf 8)))))) (.pivot 10 (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 27) (.pivot 4 (.pivot 18 (.leaf 45) (.pivot 2 (.pivot 16 (.leaf 92) (.leaf 102)) (.leaf 58))) (.pivot 2 (.pivot 16 (.leaf 92) (.leaf 99)) (.leaf 11))))) (.pivot 15 (.leaf 13) (.pivot 4 (.pivot 2 (.pivot 3 (.pivot 16 (.leaf 94) (.pivot 18 (.leaf 33) (.leaf 102))) (.pivot 17 (.leaf 27) (.leaf 50))) (.pivot 18 (.pivot 3 (.leaf 33) (.pivot 17 (.leaf 27) (.leaf 50))) (.leaf 52))) (.pivot 2 (.pivot 16 (.pivot 3 (.leaf 94) (.pivot 17 (.leaf 27) (.leaf 50))) (.leaf 22)) (.leaf 11))))) (.pivot 4 (.pivot 18 (.pivot 1 (.leaf 45) (.pivot 2 (.pivot 16 (.leaf 81) (.pivot 15 (.leaf 13) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 24)) (.leaf 96)))) (.pivot 3 (.pivot 15 (.leaf 13) (.pivot 17 (.leaf 63) (.leaf 38))) (.leaf 6)))) (.pivot 16 (.pivot 2 (.pivot 1 (.leaf 92) (.pivot 15 (.leaf 13) (.pivot 3 (.pivot 17 (.leaf 29) (.leaf 42)) (.leaf 78)))) (.pivot 3 (.pivot 15 (.leaf 13) (.pivot 1 (.pivot 17 (.leaf 55) (.leaf 42)) (.leaf 52))) (.leaf 6))) (.leaf 102))) (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 92) (.pivot 15 (.leaf 13) (.pivot 3 (.pivot 17 (.leaf 29) (.leaf 68)) (.leaf 8)))) (.pivot 3 (.pivot 17 (.pivot 1 (.leaf 55) (.pivot 15 (.leaf 13) (.leaf 22))) (.leaf 24)) (.leaf 8))) (.leaf 11))))) (.pivot 4 (.pivot 18 (.pivot 2 (.pivot 9 (.leaf 65) (.pivot 16 (.leaf 81) (.pivot 10 (.pivot 3 (.leaf 33) (.pivot 15 (.pivot 1 (.leaf 44) (.pivot 17 (.leaf 27) (.leaf 83))) (.leaf 18))) (.pivot 15 (.pivot 1 (.leaf 44) (.pivot 3 (.pivot 17 (.leaf 63) (.leaf 24)) (.leaf 60))) (.leaf 18))))) (.pivot 3 (.pivot 10 (.leaf 33) (.pivot 17 (.leaf 63) (.pivot 15 (.pivot 1 (.leaf 44) (.pivot 9 (.pivot 16 (.leaf 23) (.leaf 84)) (.leaf 4))) (.leaf 30)))) (.pivot 1 (.pivot 15 (.leaf 44) (.pivot 9 (.pivot 16 (.leaf 23) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 29)) (.leaf 98))) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 28)) (.leaf 6)))) (.pivot 9 (.pivot 16 (.leaf 23) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 29)) (.leaf 60))) (.leaf 4))))) (.pivot 9 (.pivot 10 (.pivot 16 (.leaf 23) (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 15 (.pivot 1 (.leaf 67) (.pivot 17 (.leaf 27) (.leaf 72))) (.leaf 34))) (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 59) (.pivot 17 (.leaf 27) (.leaf 29))) (.leaf 34)) (.leaf 100)))) (.pivot 15 (.pivot 1 (.pivot 2 (.leaf 67) (.pivot 16 (.leaf 23) (.pivot 3 (.pivot 17 (.leaf 50) (.leaf 42)) (.leaf 104)))) (.pivot 3 (.pivot 16 (.leaf 23) (.pivot 2 (.pivot 17 (.leaf 64) (.leaf 42)) (.leaf 100))) (.leaf 60))) (.leaf 34))) (.pivot 10 (.pivot 15 (.pivot 1 (.pivot 3 (.leaf 59) (.pivot 16 (.pivot 2 (.leaf 51) (.pivot 17 (.leaf 27) (.leaf 58))) (.leaf 102))) (.pivot 2 (.pivot 16 (.pivot 3 (.leaf 94) (.pivot 17 (.leaf 27) (.leaf 72))) (.leaf 102)) (.leaf 4))) (.leaf 34)) (.pivot 15 (.pivot 1 (.pivot 16 (.pivot 2 (.leaf 51) (.pivot 3 (.pivot 17 (.leaf 50) (.leaf 42)) (.leaf 6))) (.leaf 102)) (.pivot 2 (.pivot 17 (.pivot 3 (.pivot 16 (.leaf 29) (.leaf 102)) (.leaf 60)) (.leaf 42)) (.leaf 4))) (.leaf 34))))) (.pivot 1 (.pivot 15 (.pivot 2 (.pivot 9 (.leaf 67) (.pivot 3 (.pivot 10 (.leaf 59) (.pivot 16 (.leaf 51) (.pivot 17 (.leaf 50) (.leaf 24)))) (.pivot 10 (.pivot 16 (.leaf 51) (.pivot 17 (.leaf 27) (.leaf 99))) (.leaf 8)))) (.pivot 9 (.pivot 10 (.pivot 3 (.leaf 59) (.pivot 16 (.leaf 23) (.pivot 17 (.leaf 27) (.leaf 29)))) (.pivot 3 (.pivot 16 (.leaf 23) (.pivot 17 (.leaf 50) (.leaf 103))) (.leaf 8))) (.leaf 11))) (.pivot 16 (.pivot 10 (.pivot 9 (.leaf 23) (.pivot 2 (.pivot 3 (.leaf 94) (.pivot 17 (.leaf 27) (.leaf 69))) (.leaf 11))) (.pivot 3 (.pivot 17 (.pivot 2 (.leaf 29) (.pivot 9 (.leaf 23) (.leaf 11))) (.leaf 30)) (.leaf 8))) (.pivot 2 (.pivot 9 (.pivot 3 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 64) (.leaf 30))) (.pivot 10 (.pivot 17 (.leaf 27) (.leaf 69)) (.leaf 8))) (.leaf 18)) (.leaf 106)))) (.leaf 10)))) 16512 2049 (by decide +kernel)

#print axioms forces_001503
#print axioms forces_000835
#print axioms forces_000001
#print axioms forces_002179
#print axioms forces_002452

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002178 : MaskForcesClause (m := 21) fixedMasks 16512 1 := by
  exact mask_tree_join 11 forces_002179 forces_002452
theorem forces_002852 : MaskForcesClause (m := 21) fixedMasks 144 16385 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 1 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 9 (.leaf 11) (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 15 (.pivot 16 (.leaf 51) (.pivot 17 (.leaf 50) (.leaf 24))) (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 30)) (.leaf 18)))) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 68) (.pivot 16 (.leaf 103) (.leaf 18))) (.leaf 40)) (.pivot 15 (.pivot 16 (.leaf 51) (.leaf 95)) (.leaf 61)))))) (.pivot 18 (.pivot 3 (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 17 (.leaf 63) (.pivot 10 (.leaf 60) (.pivot 16 (.leaf 81) (.leaf 24))))) (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 63) (.leaf 30))) (.leaf 18))))) (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.leaf 81) (.pivot 10 (.pivot 17 (.leaf 74) (.leaf 40)) (.leaf 95)))) (.pivot 10 (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 17 (.leaf 39) (.leaf 40)) (.leaf 18))) (.leaf 61))))) (.pivot 3 (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.pivot 10 (.leaf 60) (.pivot 17 (.leaf 29) (.leaf 42))) (.leaf 102))) (.pivot 15 (.pivot 16 (.leaf 51) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 50) (.leaf 42))) (.leaf 102))) (.leaf 34))) (.pivot 10 (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.pivot 17 (.leaf 84) (.leaf 40)) (.leaf 102))) (.pivot 15 (.pivot 16 (.leaf 51) (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 40)) (.leaf 102))) (.leaf 34))) (.leaf 76))))) (.pivot 3 (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 10 (.leaf 8) (.pivot 8 (.pivot 15 (.pivot 16 (.leaf 106) (.pivot 17 (.leaf 69) (.leaf 24))) (.leaf 19)) (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 56)) (.leaf 97))))) (.pivot 18 (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 15 (.pivot 8 (.leaf 62) (.pivot 17 (.leaf 63) (.leaf 56))) (.leaf 19))) (.pivot 8 (.pivot 15 (.pivot 10 (.leaf 77) (.pivot 17 (.leaf 63) (.leaf 24))) (.leaf 19)) (.leaf 97)))) (.pivot 8 (.pivot 15 (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 28) (.leaf 42))) (.pivot 16 (.pivot 10 (.leaf 98) (.pivot 17 (.leaf 29) (.leaf 42))) (.leaf 102))) (.leaf 19)) (.leaf 41)))) (.pivot 8 (.pivot 15 (.pivot 11 (.pivot 16 (.leaf 106) (.pivot 9 (.leaf 11) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 40)) (.leaf 95)))) (.pivot 9 (.pivot 18 (.leaf 62) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 40)) (.leaf 76))) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 40)) (.pivot 16 (.pivot 18 (.leaf 81) (.leaf 76)) (.leaf 95))))) (.leaf 19)) (.pivot 10 (.pivot 17 (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 16 (.leaf 103) (.leaf 97))) (.pivot 18 (.pivot 9 (.leaf 39) (.pivot 16 (.leaf 81) (.leaf 97))) (.leaf 41))) (.leaf 40)) (.leaf 60))))) (.pivot 1 (.pivot 3 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 15 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 50) (.pivot 9 (.pivot 16 (.leaf 22) (.leaf 35)) (.leaf 47)))) (.pivot 9 (.pivot 16 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 99) (.leaf 30))) (.leaf 35)) (.leaf 66)))) (.pivot 18 (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 10 (.leaf 60) (.pivot 16 (.pivot 9 (.leaf 87) (.pivot 17 (.leaf 63) (.leaf 47))) (.leaf 35))) (.pivot 9 (.pivot 16 (.pivot 10 (.leaf 88) (.pivot 17 (.leaf 63) (.leaf 30))) (.leaf 35)) (.leaf 66)))) (.pivot 9 (.pivot 8 (.pivot 10 (.leaf 60) (.pivot 16 (.pivot 17 (.leaf 83) (.leaf 42)) (.leaf 35))) (.pivot 15 (.pivot 16 (.pivot 10 (.leaf 96) (.pivot 17 (.leaf 50) (.leaf 42))) (.leaf 35)) (.leaf 34))) (.leaf 53)))) (.pivot 9 (.pivot 16 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 15 (.leaf 22) (.pivot 10 (.pivot 17 (.leaf 24) (.leaf 40)) (.leaf 61)))) (.pivot 8 (.pivot 18 (.leaf 87) (.pivot 10 (.pivot 17 (.leaf 24) (.leaf 40)) (.leaf 76))) (.pivot 10 (.pivot 17 (.leaf 24) (.leaf 40)) (.pivot 15 (.pivot 18 (.leaf 44) (.leaf 76)) (.leaf 61))))) (.leaf 35)) (.pivot 10 (.pivot 17 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 15 (.leaf 68) (.leaf 66))) (.pivot 18 (.pivot 8 (.leaf 74) (.pivot 15 (.leaf 44) (.leaf 66))) (.leaf 53))) (.leaf 40)) (.leaf 6)))) (.pivot 8 (.pivot 15 (.pivot 3 (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 69) (.pivot 9 (.pivot 16 (.leaf 18) (.leaf 35)) (.leaf 47)))) (.pivot 9 (.pivot 16 (.leaf 18) (.leaf 35)) (.pivot 18 (.pivot 10 (.leaf 77) (.pivot 17 (.leaf 63) (.leaf 47))) (.leaf 53)))) (.pivot 16 (.pivot 9 (.leaf 18) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 40)) (.leaf 6))) (.leaf 35))) (.leaf 19)) (.pivot 9 (.pivot 16 (.pivot 3 (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 99) (.leaf 56))) (.pivot 18 (.pivot 10 (.leaf 88) (.pivot 17 (.leaf 63) (.leaf 56))) (.leaf 41))) (.pivot 10 (.pivot 17 (.leaf 24) (.leaf 40)) (.leaf 60))) (.leaf 35)) (.leaf 4))))) 144 16385 (by decide +kernel)
theorem forces_003245 : MaskForcesClause (m := 21) fixedMasks 128 16401 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 18 (.pivot 15 (.pivot 8 (.leaf 34) (.pivot 1 (.pivot 2 (.pivot 9 (.leaf 52) (.pivot 3 (.pivot 10 (.leaf 78) (.pivot 16 (.leaf 51) (.pivot 17 (.leaf 50) (.leaf 24)))) (.pivot 16 (.leaf 51) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 40)) (.leaf 95))))) (.pivot 3 (.pivot 10 (.leaf 78) (.pivot 16 (.pivot 9 (.leaf 102) (.pivot 17 (.leaf 50) (.leaf 47))) (.leaf 35))) (.pivot 16 (.pivot 9 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 40)) (.leaf 6))) (.leaf 35)))) (.pivot 9 (.pivot 10 (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 42) (.leaf 40))) (.leaf 35))) (.pivot 3 (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 17 (.leaf 58) (.leaf 56)) (.leaf 35))) (.leaf 60))) (.pivot 10 (.pivot 2 (.pivot 16 (.pivot 3 (.leaf 104) (.pivot 17 (.leaf 42) (.leaf 40))) (.leaf 97)) (.leaf 4)) (.pivot 2 (.pivot 3 (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 56)) (.leaf 97)) (.leaf 60)) (.leaf 4)))))) (.pivot 1 (.pivot 8 (.pivot 2 (.pivot 3 (.pivot 9 (.leaf 4) (.pivot 10 (.leaf 60) (.pivot 16 (.leaf 100) (.pivot 17 (.leaf 72) (.leaf 24))))) (.pivot 9 (.leaf 4) (.pivot 16 (.leaf 100) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 40)) (.leaf 95))))) (.pivot 3 (.pivot 10 (.leaf 60) (.pivot 16 (.pivot 9 (.leaf 102) (.pivot 17 (.leaf 72) (.leaf 47))) (.leaf 35))) (.pivot 16 (.pivot 9 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 42) (.leaf 40)) (.leaf 6))) (.leaf 35)))) (.pivot 9 (.pivot 10 (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 42) (.leaf 40))) (.leaf 35))) (.pivot 3 (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 17 (.leaf 58) (.leaf 30)) (.leaf 35))) (.leaf 61))) (.pivot 2 (.pivot 10 (.pivot 16 (.pivot 3 (.leaf 104) (.pivot 17 (.leaf 42) (.leaf 40))) (.leaf 18)) (.pivot 3 (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 30)) (.leaf 18)) (.leaf 61))) (.leaf 66)))) (.leaf 19))) (.leaf 43)) (.pivot 18 (.pivot 8 (.pivot 9 (.pivot 10 (.pivot 2 (.pivot 1 (.leaf 4) (.pivot 15 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 30) (.leaf 40))) (.leaf 19))) (.pivot 16 (.pivot 15 (.leaf 18) (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 24) (.leaf 40))) (.leaf 19))) (.leaf 35))) (.pivot 17 (.pivot 3 (.pivot 2 (.pivot 1 (.leaf 4) (.pivot 15 (.leaf 28) (.leaf 19))) (.pivot 16 (.pivot 1 (.leaf 83) (.pivot 15 (.leaf 18) (.leaf 19))) (.leaf 35))) (.leaf 8)) (.leaf 71))) (.pivot 10 (.pivot 16 (.pivot 2 (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 84) (.leaf 40))) (.pivot 15 (.pivot 3 (.leaf 98) (.pivot 17 (.leaf 30) (.leaf 40))) (.leaf 19))) (.leaf 11)) (.leaf 20)) (.pivot 16 (.pivot 2 (.pivot 3 (.pivot 17 (.leaf 29) (.leaf 71)) (.leaf 8)) (.leaf 11)) (.leaf 20)))) (.pivot 15 (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 16 (.leaf 51) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 50) (.leaf 71))) (.leaf 20))) (.pivot 10 (.pivot 16 (.leaf 51) (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 40)) (.leaf 20))) (.leaf 8))) (.pivot 9 (.pivot 17 (.pivot 3 (.leaf 50) (.pivot 10 (.pivot 16 (.leaf 24) (.leaf 35)) (.leaf 8))) (.pivot 3 (.pivot 10 (.pivot 16 (.leaf 96) (.leaf 35)) (.leaf 71)) (.leaf 40))) (.leaf 11))) (.leaf 10)) (.leaf 14))) (.leaf 43))) 128 16401 (by decide +kernel)
theorem forces_002851 : MaskForcesClause (m := 21) fixedMasks 128 16385 := by
  exact mask_tree_join 4 forces_002852 forces_003245
theorem forces_002177 : MaskForcesClause (m := 21) fixedMasks 128 1 := by
  exact mask_tree_join 14 forces_002178 forces_002851

#print axioms forces_002178
#print axioms forces_002852
#print axioms forces_003245
#print axioms forces_002851
#print axioms forces_002177

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003520 : MaskForcesClause (m := 21) fixedMasks 16400 129 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 1 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 9 (.leaf 11) (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 15 (.pivot 16 (.leaf 51) (.pivot 17 (.leaf 50) (.leaf 24))) (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 30)) (.leaf 18)))) (.pivot 10 (.pivot 15 (.pivot 16 (.leaf 51) (.pivot 17 (.leaf 68) (.leaf 82))) (.pivot 16 (.pivot 17 (.leaf 103) (.leaf 54)) (.leaf 18))) (.leaf 7))))) (.pivot 18 (.pivot 3 (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 17 (.leaf 63) (.pivot 12 (.pivot 10 (.leaf 60) (.pivot 16 (.leaf 81) (.leaf 24))) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 60) (.pivot 16 (.leaf 81) (.leaf 24))) (.pivot 13 (.pivot 10 (.leaf 60) (.pivot 16 (.leaf 81) (.leaf 24))) (.leaf 16))) (.leaf 90))))) (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 63) (.leaf 30))) (.leaf 18))))) (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 10 (.pivot 16 (.leaf 81) (.pivot 17 (.leaf 74) (.leaf 82))) (.leaf 7))) (.pivot 10 (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 17 (.leaf 39) (.leaf 54)) (.leaf 18))) (.leaf 7))))) (.pivot 3 (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.pivot 10 (.leaf 60) (.pivot 17 (.leaf 29) (.leaf 42))) (.leaf 102))) (.pivot 15 (.pivot 16 (.leaf 51) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 50) (.leaf 42))) (.leaf 102))) (.leaf 34))) (.pivot 17 (.pivot 10 (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.leaf 84) (.leaf 102))) (.pivot 15 (.pivot 9 (.leaf 38) (.pivot 16 (.leaf 51) (.leaf 102))) (.leaf 34))) (.leaf 7)) (.leaf 73))))) (.pivot 3 (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 10 (.leaf 8) (.pivot 8 (.pivot 15 (.pivot 16 (.leaf 106) (.pivot 17 (.leaf 69) (.leaf 24))) (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 57)) (.leaf 93))) (.leaf 3)))) (.pivot 18 (.pivot 8 (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 15 (.leaf 62) (.pivot 17 (.leaf 63) (.leaf 57)))) (.pivot 15 (.pivot 10 (.leaf 77) (.pivot 17 (.leaf 63) (.leaf 24))) (.leaf 93)))) (.leaf 3)) (.pivot 15 (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 28) (.leaf 42))) (.pivot 16 (.pivot 10 (.leaf 98) (.pivot 17 (.leaf 29) (.leaf 42))) (.leaf 102))) (.leaf 3)) (.leaf 48)))) (.pivot 8 (.pivot 15 (.pivot 11 (.pivot 16 (.leaf 106) (.pivot 9 (.leaf 11) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 82)) (.leaf 7)))) (.pivot 10 (.pivot 9 (.pivot 17 (.leaf 30) (.pivot 18 (.leaf 62) (.leaf 73))) (.pivot 17 (.leaf 30) (.pivot 16 (.pivot 18 (.leaf 81) (.leaf 73)) (.leaf 82)))) (.leaf 7))) (.pivot 10 (.pivot 17 (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 16 (.leaf 103) (.leaf 93))) (.pivot 18 (.pivot 9 (.leaf 39) (.pivot 16 (.leaf 81) (.leaf 93))) (.leaf 48))) (.leaf 50)) (.leaf 7))) (.leaf 3)))) (.pivot 9 (.pivot 16 (.pivot 11 (.pivot 1 (.pivot 8 (.leaf 10) (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 15 (.leaf 22) (.pivot 17 (.leaf 99) (.leaf 30)))) (.pivot 10 (.pivot 15 (.leaf 22) (.pivot 17 (.leaf 24) (.leaf 54))) (.leaf 7)))) (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 8 (.pivot 15 (.leaf 18) (.pivot 17 (.leaf 99) (.leaf 57))) (.leaf 3))) (.pivot 8 (.pivot 10 (.pivot 15 (.leaf 18) (.pivot 17 (.leaf 24) (.leaf 50))) (.leaf 7)) (.leaf 3)))) (.pivot 8 (.pivot 10 (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 24) (.pivot 18 (.leaf 87) (.leaf 73)))) (.pivot 15 (.leaf 18) (.pivot 17 (.leaf 24) (.pivot 3 (.pivot 18 (.leaf 88) (.leaf 48)) (.leaf 50))))) (.pivot 3 (.pivot 1 (.pivot 17 (.leaf 83) (.pivot 18 (.leaf 87) (.leaf 42))) (.pivot 15 (.leaf 18) (.pivot 17 (.pivot 18 (.leaf 63) (.leaf 48)) (.leaf 57)))) (.leaf 7))) (.pivot 1 (.pivot 3 (.pivot 10 (.pivot 15 (.leaf 96) (.pivot 18 (.leaf 88) (.leaf 34))) (.pivot 15 (.pivot 17 (.leaf 50) (.pivot 18 (.leaf 44) (.leaf 42))) (.pivot 17 (.pivot 18 (.leaf 63) (.leaf 34)) (.leaf 30)))) (.pivot 10 (.pivot 17 (.leaf 24) (.pivot 15 (.pivot 18 (.leaf 44) (.leaf 73)) (.leaf 54))) (.leaf 7))) (.leaf 3)))) (.pivot 8 (.pivot 11 (.pivot 1 (.leaf 10) (.pivot 15 (.pivot 3 (.pivot 10 (.leaf 8) (.pivot 17 (.leaf 69) (.leaf 85))) (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 29)) (.leaf 7))) (.leaf 51))) (.pivot 18 (.pivot 3 (.pivot 1 (.pivot 10 (.leaf 60) (.pivot 17 (.leaf 63) (.leaf 85))) (.pivot 15 (.pivot 10 (.leaf 77) (.pivot 17 (.leaf 63) (.leaf 85))) (.leaf 51))) (.pivot 10 (.pivot 17 (.pivot 1 (.leaf 74) (.pivot 15 (.leaf 30) (.leaf 51))) (.leaf 29)) (.leaf 7))) (.leaf 105))) (.pivot 15 (.pivot 1 (.pivot 3 (.pivot 17 (.leaf 50) (.pivot 10 (.pivot 11 (.leaf 8) (.pivot 18 (.leaf 44) (.leaf 105))) (.leaf 85))) (.pivot 10 (.pivot 11 (.pivot 17 (.leaf 68) (.leaf 29)) (.pivot 18 (.leaf 44) (.leaf 105))) (.leaf 7))) (.leaf 3)) (.leaf 89)))) (.leaf 5))) 16400 129 (by decide +kernel)
theorem forces_003923 : MaskForcesClause (m := 21) fixedMasks 16384 145 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 18 (.pivot 8 (.pivot 9 (.pivot 10 (.pivot 15 (.leaf 34) (.pivot 1 (.pivot 2 (.leaf 4) (.pivot 17 (.leaf 42) (.pivot 12 (.pivot 3 (.leaf 60) (.pivot 16 (.leaf 102) (.leaf 29))) (.pivot 3 (.leaf 60) (.pivot 16 (.leaf 102) (.leaf 29)))))) (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 42) (.leaf 50))) (.leaf 51))))) (.pivot 15 (.leaf 34) (.pivot 1 (.pivot 2 (.leaf 4) (.pivot 3 (.pivot 16 (.leaf 102) (.pivot 17 (.leaf 72) (.leaf 85))) (.leaf 7))) (.pivot 3 (.pivot 16 (.leaf 102) (.pivot 2 (.pivot 17 (.leaf 58) (.leaf 57)) (.leaf 51))) (.leaf 7))))) (.pivot 10 (.pivot 2 (.pivot 15 (.leaf 34) (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 16 (.leaf 100) (.pivot 17 (.leaf 42) (.leaf 82)))) (.pivot 16 (.pivot 3 (.leaf 104) (.pivot 17 (.leaf 42) (.leaf 50))) (.leaf 93)))) (.leaf 5)) (.pivot 2 (.pivot 3 (.pivot 1 (.pivot 16 (.leaf 100) (.pivot 17 (.leaf 72) (.leaf 24))) (.pivot 15 (.leaf 34) (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 57)) (.leaf 93)))) (.leaf 7)) (.leaf 5)))) (.pivot 1 (.pivot 9 (.pivot 10 (.pivot 2 (.pivot 3 (.leaf 6) (.pivot 15 (.leaf 52) (.pivot 17 (.leaf 42) (.leaf 54)))) (.pivot 16 (.leaf 102) (.pivot 15 (.pivot 3 (.leaf 78) (.pivot 17 (.leaf 42) (.leaf 29))) (.leaf 89)))) (.pivot 3 (.pivot 2 (.pivot 15 (.leaf 52) (.pivot 17 (.leaf 58) (.leaf 30))) (.pivot 16 (.leaf 102) (.pivot 15 (.pivot 17 (.leaf 50) (.leaf 85)) (.leaf 89)))) (.leaf 7))) (.pivot 2 (.pivot 3 (.pivot 10 (.pivot 15 (.leaf 78) (.pivot 16 (.leaf 104) (.leaf 18))) (.pivot 15 (.pivot 16 (.leaf 51) (.pivot 17 (.leaf 50) (.leaf 24))) (.pivot 16 (.pivot 17 (.leaf 29) (.leaf 30)) (.leaf 18)))) (.pivot 10 (.pivot 17 (.leaf 42) (.pivot 15 (.pivot 16 (.leaf 51) (.leaf 82)) (.leaf 54))) (.leaf 7))) (.leaf 5))) (.leaf 3))) (.pivot 8 (.pivot 9 (.pivot 10 (.pivot 2 (.pivot 1 (.leaf 4) (.pivot 15 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 30) (.leaf 63))) (.leaf 44))) (.pivot 16 (.pivot 15 (.leaf 18) (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 24) (.leaf 63))) (.leaf 44))) (.leaf 81))) (.pivot 17 (.pivot 3 (.pivot 2 (.pivot 1 (.leaf 4) (.pivot 15 (.leaf 28) (.leaf 44))) (.pivot 16 (.pivot 1 (.leaf 83) (.pivot 15 (.leaf 18) (.leaf 44))) (.leaf 81))) (.leaf 7)) (.leaf 75))) (.pivot 10 (.pivot 16 (.pivot 2 (.pivot 1 (.pivot 3 (.leaf 60) (.pivot 17 (.leaf 84) (.leaf 63))) (.pivot 15 (.pivot 3 (.leaf 98) (.pivot 17 (.leaf 30) (.leaf 63))) (.leaf 44))) (.leaf 5)) (.leaf 91)) (.pivot 16 (.pivot 2 (.pivot 3 (.pivot 17 (.leaf 29) (.leaf 75)) (.leaf 7)) (.leaf 5)) (.leaf 91)))) (.pivot 15 (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 16 (.leaf 51) (.pivot 9 (.pivot 10 (.leaf 6) (.pivot 17 (.leaf 50) (.leaf 75))) (.leaf 91))) (.pivot 10 (.pivot 16 (.leaf 51) (.pivot 9 (.pivot 17 (.leaf 38) (.leaf 63)) (.leaf 91))) (.leaf 7))) (.pivot 9 (.pivot 17 (.pivot 3 (.leaf 50) (.pivot 10 (.pivot 16 (.leaf 24) (.leaf 81)) (.leaf 7))) (.pivot 3 (.pivot 10 (.pivot 16 (.leaf 96) (.leaf 81)) (.leaf 75)) (.leaf 63))) (.leaf 5))) (.leaf 3)) (.leaf 49)))) (.leaf 9)) 16384 145 (by decide +kernel)
theorem forces_003519 : MaskForcesClause (m := 21) fixedMasks 16384 129 := by
  exact mask_tree_join 4 forces_003520 forces_003923
theorem forces_004188 : MaskForcesClause (m := 21) fixedMasks 0 16513 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 9 (.leaf 11) (.pivot 15 (.pivot 10 (.leaf 8) (.pivot 16 (.leaf 51) (.leaf 23))) (.leaf 13)))) (.pivot 18 (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 9 (.leaf 4) (.pivot 16 (.leaf 81) (.leaf 23))) (.leaf 13))) (.leaf 46))) (.pivot 10 (.pivot 17 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 9 (.leaf 11) (.pivot 15 (.leaf 68) (.leaf 13)))) (.pivot 18 (.pivot 8 (.leaf 74) (.pivot 15 (.leaf 44) (.leaf 13))) (.leaf 46))) (.leaf 40)) (.leaf 7))) (.pivot 3 (.pivot 8 (.pivot 15 (.pivot 11 (.pivot 16 (.leaf 106) (.pivot 9 (.leaf 11) (.leaf 23))) (.pivot 18 (.pivot 9 (.leaf 62) (.pivot 16 (.leaf 81) (.leaf 23))) (.leaf 46))) (.leaf 19)) (.leaf 3)) (.pivot 8 (.pivot 15 (.pivot 10 (.pivot 17 (.leaf 30) (.leaf 40)) (.leaf 7)) (.leaf 19)) (.leaf 3)))) (.pivot 9 (.pivot 16 (.pivot 1 (.pivot 3 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 10 (.leaf 8) (.pivot 15 (.leaf 22) (.leaf 13)))) (.pivot 18 (.pivot 8 (.leaf 87) (.pivot 15 (.leaf 44) (.leaf 13))) (.leaf 46))) (.pivot 10 (.pivot 17 (.leaf 24) (.leaf 40)) (.leaf 7))) (.pivot 8 (.pivot 15 (.leaf 18) (.leaf 19)) (.leaf 3))) (.leaf 35)) (.leaf 5))) (.pivot 11 (.pivot 18 (.pivot 8 (.pivot 9 (.pivot 10 (.pivot 15 (.leaf 34) (.pivot 1 (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 102) (.leaf 35))) (.leaf 19))) (.pivot 3 (.pivot 17 (.pivot 2 (.leaf 58) (.pivot 16 (.leaf 102) (.leaf 35))) (.leaf 27)) (.leaf 7))) (.pivot 10 (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 100) (.pivot 15 (.leaf 34) (.leaf 19))) (.leaf 23)) (.leaf 5)) (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 100) (.pivot 15 (.leaf 34) (.leaf 19))) (.leaf 23)) (.leaf 5)))) (.pivot 1 (.pivot 15 (.pivot 2 (.pivot 9 (.leaf 52) (.pivot 16 (.leaf 51) (.leaf 23))) (.pivot 9 (.pivot 16 (.leaf 102) (.leaf 35)) (.leaf 5))) (.leaf 13)) (.leaf 3))) (.leaf 43)) (.leaf 9))) 0 16513 (by decide +kernel)
theorem forces_003518 : MaskForcesClause (m := 21) fixedMasks 0 129 := by
  exact mask_tree_join 14 forces_003519 forces_004188

#print axioms forces_003520
#print axioms forces_003923
#print axioms forces_003519
#print axioms forces_004188
#print axioms forces_003518

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002176 : MaskForcesClause (m := 21) fixedMasks 0 1 := by
  exact mask_tree_join 7 forces_002177 forces_003518
theorem forces_000000 : MaskForcesClause (m := 21) fixedMasks 0 0 := by
  exact mask_tree_join 0 forces_000001 forces_002176

#print axioms forces_002176
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 264, 272, 288, 320, 513, 514, 516, 520, 528, 672, 704, 1025, 1026, 1028, 1032, 1040, 1184, 1216]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[160, 576, 640, 1088, 1152], [257], [258], [260], [264], [272], [513], [514], [516], [520]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12384, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨532576, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨1572960, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨387, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨774, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨645, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1548, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1161, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3096, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨2193, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨2322, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2580, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨6192, ⟨[(4,8), (5,8), (4,9), (5,9)], [272]⟩⟩,
  .edge ⟨49536, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨51473, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨534576, ⟨[(5,7), (6,7), (4,8), (5,8), (4,9), (6,9)], [272]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12481, ⟨[(5,7), (6,7), (0,8), (6,8), (0,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨8385, ⟨[(0,8), (6,8), (0,9), (6,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨99072, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨49155, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨84497, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨51346, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨100882, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨82560, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198144, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨84116, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨14416, ⟨[(5,7), (6,7), (4,8), (6,8), (4,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨148608, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨164620, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨196620, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨165120, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨13384, ⟨[(5,7), (6,7), (3,8), (6,8), (3,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5160, ⟨[(3,8), (5,8), (3,9), (5,9)], [264]⟩⟩,
  .edge ⟨279704, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [264]⟩⟩,
  .edge ⟨297216, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨81925, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨12868, ⟨[(5,7), (6,7), (2,8), (6,8), (2,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨4644, ⟨[(2,8), (5,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨165382, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨394772, ⟨[(2,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [260]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147465, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨280835, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨396288, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨278545, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨294930, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨278930, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨280704, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨148997, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297091, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨295313, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨163850, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨98310, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨297478, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨281093, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨164233, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨147850, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148739, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨164995, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨395788, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨50314, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1290, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨50441, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨295700, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨393240, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148108, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨279188, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨49925, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨49798, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨166930, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨166168, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨149656, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨150545, ⟨[(0,8), (4,8), (3,9), (4,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395530, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨395401, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨394514, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨394385, ⟨[(0,8), (4,8), (0,9), (3,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨281609, ⟨[(0,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨296216, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩,
  .edge ⟨297994, ⟨[(1,8), (3,8), (3,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨102692, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110916, ⟨[(5,7), (6,7), (2,8), (6,8), (1,9), (5,9), (1,10), (2,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨327700, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨197257, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨197386, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨197894, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨197765, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨12610, ⟨[(5,7), (6,7), (1,8), (6,8), (1,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨328466, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329240, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [264]⟩⟩,
  .edge ⟨98693, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨4257, ⟨[(0,8), (5,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨328337, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨82310, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨98947, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨83084, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨83465, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99850, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨82691, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨99596, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨199192, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨329990, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨4386, ⟨[(1,8), (5,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨330240, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨199700, ⟨[(2,8), (4,8), (3,9), (4,9), (2,10), (3,10)], [260]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330764, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨329861, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨100628, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AiABANDPACmdAA_JAAGXAAASAAIlAABWAAYRAALDAAAGAANfAAAaAATFAAQTAAAKAAShAABGAADMAAXTAAWhAAAuAABmAABoAAsTAAjVAAcFAAAKAAehAAAuAAiDAAhfAAAmAABEAADIAAlFAAAKAAnhAAAuAArDAAqfAAAmAABEAADIAA2VAAvHAAAOAAxjAAA2AA1FAA0hAABGAADMAAB0AA-fAA5DAAAmAA9FAA8hAABGAADMAAAIAABEABfFABCTAAAKABEhAABGABKDABHRAAAGABJfAAAmAAAkABQHABNVAAAOABPjAABQAAAwABYXABTlAABcABXRABWfAAAaAABYAACuABeRABdVABcfAAAaAAAsAAAQAAAUAB7DABqHABjRAAAGABlfAAAmABnVAAAOABpjAABQAAA8ABsRAAAGABufAAAmAB2XABxlAABcAB1TAB0hAAAuAACiAAB8AB6hAB5TAAAuAAAWAADUACPHAB-VAAAOACAjAABQACIXACDlAABcACHRACGfAAAaAABYAACUACORACNTACMfAAAaAACIAAAWAAAUACbXACSlAABcACafACVRAAAaACZTACYhAAAuAACiAAAIAABYAClRACkTACffAAAaACjVACihAAAuAABmAAAQAAAWAAAUAGwJACpXAAASAEXlADURACtfAABiACvDAAAGADBFACyTAAAKAC6jAC1HAAB-AC3VAACWAC5hAACiAADAADAHAC9VAAAOAC_hAACiAAAwAABkADLHADEVAAAOADKhADHTAAC2ADJjAAB-AABMAABmADThADOTAAC2ADSVADRjAACWAABkAAAMAABmADwTADfVADYhAAC2ADaFAAAKADcHAAAOADejAACWAAA6ADhhAAC2ADjFAAAKADrDADmfAABYADqHADpjAAB-AAA8AADEADvHADujAAB-AACoAAB4AECVADzjAACWAD1HAAAOAD9FAD4hAACiAD8DAD7fAABYAAAkAACmAEBDAEAfAABYAAA4AAAIAEOFAEFhAACiAENfAEIDAABYAEMHAELjAAB-AAAwAAB4AAAkAEWDAERfAABYAEVHAEUjAAB-AAA8AAAMAAAIAFZRAEaDAAAGAE4TAEdFAAAKAEnHAEgVAAAOAEmjAEjfAABsAElhAACkAABmAABUAEzVAEufAErhAAAkAEtjAAA8AAA6AEyhAExjAAAwAABkAABmAE3fAE2hAAAkAADQAACcAFIVAE7HAAAOAFDFAFChAE_fAACyAFBjAACqAABkAADMAFHfAFGjAAA8AAB0AABoAFSFAFRhAFMfAACyAFQHAFPjAAA6AABUAACcAADMAFYHAFXfAFWjAABsAABUAABoAAAMAF_TAFsVAFdFAAAKAFfHAAAOAFnDAFmfAFjhAAC6AFljAAByAAA6AABEAFrhAFqjAAAwAACQAADIAFuFAAAKAF-fAF3DAFyhAAC6AF2HAF1jAABkAABUAADQAF9HAF8hAF7jAACkAABUAADIAAB4AABEAGVVAGUfAGLDAGEHAAAOAGKhAGHFAABmAGJjAAByAAB0AADMAGTFAGOHAAAOAGShAGRjAACqAACQAADMAAAIAABEAGvfAGgDAGfhAGaFAABmAGeHAGdjAABkAABUAAAMAADMAGuFAGtjAGoZAGnHAGmhAAA6AADMAAB4AGsHAGrhAAA6AADMAAB4AABUAAAIAABEAJaFAGzTAAAKAH1hAHMRAG3fAACyAG5DAAAGAHDHAG8VAAAOAHAXAG_lAADSAABYAHCjAAA6AACIAHLjAHGVAACqAHKXAHJlAADSAABYAAAQAABkAHmXAHPlAADSAHZHAHSVAAAOAHUjAAA6AHYDAHXfAABmAAA8AACUAHhDAHcfAABmAHgVAHfjAACqAAB-AACaAHlVAHkjAACqAAB-AAB4AH0DAHpfAABmAHvHAHsVAAAOAHujAAA6AAA8AHzVAHyjAACqAACKAAAQAAAUAI1XAIURAH5DAAAGAIDHAH8VAAAOAICjAH_fAABsAIBlAACSAABYAAAwAIPVAIKfAIHjAAA8AIJlAABEAAB-AIOjAINlAABUAABYAABkAITfAISlAABEAACwAADAAIkVAIXHAAAOAIfDAIefAIbjAAByAIdlAABgAAB-AAAkAIjjAIilAABUAACuAACmAIuDAItfAIsjAIpHAABkAIrlAABgAACwAAAwAAAkAI0HAIzjAIylAACSAACuAAAwAAB4AJJDAJAHAI5RAAAGAI7VAAAOAI_fAI-jAABkAAAwAAAkAJIVAJDRAAAGAJHfAJGjAAByAADGAAAkAAAQAJZRAJSHAJNVAAAOAJRfAJQjAABsAAAwAAAsAJYVAJXfAJWjAAA8AADGAAAsAAAQAAAUALADAKJHAJeRAAAGAJwfAJhVAAAOAJjjAABkAJrXAJmlAABgAJqTAJphAAC6AACiAABOAJvTAJuhAAC6AADOAAAWAKAXAJzVAAAOAJ7TAJ6jAJ3hAACkAJ5lAACSAACiAAA8AJ_jAJ-lAACSAAB8AAA8AKIhAKHTAKEVAAAOAKGjAACkAAA8AAAWAADUAKvXAKclAKNfAABgAKPRAAAGAKXTAKShAADMAKWVAKVjAABUAAA6AADEAKbVAKajAABUAAA4AAAMAKeRAAAGAKuhAKnTAKifAAC6AKmVAKljAAAwAAB-AACaAKtVAKsfAKrjAAByAAB-AAB8AAAMAACiAK_TAK-VAKzRAAAGAK5fAK2hAAC6AK4jAAByAAA6AK9hAK8jAAAwAACKAADUAAAQAAAWAMkXALplALUHALFjAACSALHVAAAOALPRALKfAABEALOTALNhAADMAABmAABMALTTALShAADMAACoAAAIALgRALXfAABEALfhALaTAADMALeVALdjAABUAABkAAAMAABmALoTALjhAADMALnVALmjAABUAAA6AAB4AAAIAL_HAL-fAL1RALuVAAAOAL0hALxTAAAkALzjAABsAABOAACiAL9TAL4VAAAOAL8hAL7jAACkAACUAACiAAAIAABYAMjfAMKRAMJhAMETAAAkAMIVAMHjAAA8AAB-AAAMAACiAMiTAMhjAMcZAMPLAAC0AMXNAMSbAAAgAMWVAMVhAAAwAACiAAB4AMbVAMahAAAwAACiAAB4AMgVAMfhAAAwAACiAAB4AAB-AAAIAABYANCRANBTAM0HAMpVAAAOAMvfAMshAAAkAMujAABsAADOAMzhAMyjAACkAACIAABmANAVAM7fAM4hAAAkAM6jAAA8AAA6AM_hAM-jAAAwAABkAABmAAAQAAAWAAAUAXfdARWJAO1XANIlAABWANyRANLfAAAcANNDAAAUANfFANQTAAAWANYjANTHAABQANVVAACOANXhAABGAADAANeHANbVAAAQANdhAABGAAAwAABkANpHANiVAAAQANohANlTAAAoANnjAABQAABMAABmANxhANsTAAAoANwVANvjAACOAABkAAAMAABmAOOTAN9VAN2hAAAoAN4FAAAWAN6HAAAQAN8jAACOAAA6AN_hAAAoAOBFAAAWAOJDAOEfAAAmAOIHAOHjAABQAAA8AADEAONHAOMjAABQAACoAAB4AOgVAORjAACOAOTHAAAQAObFAOWhAABGAOaDAOZfAAAmAAAkAACmAOfDAOefAAAmAAA4AAAIAOsFAOjhAABGAOrfAOmDAAAmAOqHAOpjAABQAAAwAAB4AAAkAO0DAOvfAAAmAOzHAOyjAABQAAA8AAAMAAAIAO3lAABWAQHfAO6DAAAmAPgRAPNTAO-FAACEAPGVAPBHAAB6APDhAAAkAPFjAAA8AAA6APIhAAAkAPMHAPLjAABQAABUAADQAPXVAPQHAAB6APWhAPTFAABGAPVjAAA8AAB0AADMAPfhAPaFAABGAPeHAPdjAABQAABUAAAMAADMAP0FAPrHAPkhAABGAPqTAPnVAAAMAPpjAABQAABUAADMAPzVAPuhAABGAPyTAPxjAABeAACQAADMAAB4AP-HAP9TAP8hAP5VAAC-AP7jAABQAABUAADIAAAIAQGTAQFVAQEhAQDjAAAwAACQAADIAAB4AAAIARVRAQwDAQdTAQUVAQNFAAAIAQPHAAB4AQRhAADCAQTjAABwAAA6AQWFAAAIAQYhAADCAQcHAQbjAABQAABUAADQAQnVAQgHAAB4AQmhAQjFAABGAQljAABwAAB0AADMAQvhAQqFAABGAQuHAQtjAABQAABUAAAMAADMAREFAQ7HAQ0hAABGAQ6TAQ3VAAAMAQ5jAABQAABUAADMARDVAQ-hAABGARCTARBjAABeAABkAADMAACcARUTARNHARMhARJVAAC-ARLjAABQAABUAABmARTVARShARRjAAAwAABkAABmAACcAABoAABEAUAFASRDARwRARbTAAAIARdhAABGARjHARgVAAB4ARijAABQAAAwARrXARmlAABSARqVARpjAABwAAB-AACwARvVARujAABwAADGAAAQARyfAAAmAR8HAR1hAABGAR7TAR4VAAAMAR6jAABQAAA8AAAkASIXASFTASAlAABqASEVASDjAABeAAB-AACaASHhAABGAAAkASQVASPjASMTAABeASOhAABGAAAkAACKAAAQATBHASkTASVVAAAMASXjAABQASfXASalAABqASeRASdfAACEAABYAACUASjRASifAACEAACIAAAUASmhAABGAS4XASxRASuVASrfAAB6AStlAACYAABYASwjAABQAAAwAS3lAS0VAACYAS2jAABQAAAwAACuATARAS_fAS8VAAB6AS-jAABQAAAwAAAsAAAUATrXATWlATFTAABqATPRATIfAABEATKhAABGATOVATNjAABUAABkAADAATVVATShAABGATUjAABUAACmAAB4ATqfAThRATaTAACEATchAABGATgVATfjAAA8AAB-AACwATpVATkhAABGAToTATnjAABeAAB-AACuAAB4AABYAT_RAT2fATvTAACEATxhAABGAT1VAT0jAAA8AADGAAAQAT-VAT9jAT6TAABeAT8hAABGAAAsAABkAAAQAAAUAVqDAUxHAUURAUFVAAB4AUHjAABQAUPXAUKlAABSAUOTAUNhAADCAACiAABOAUTTAUShAADCAADOAAAWAUWfAAAmAUoXAUhTAUeVAUbhAAC-AUdlAACYAACiAUgjAABQAAA8AUnlAUkVAACYAUmjAABQAAA8AAB8AUwhAUvTAUsVAAC-AUujAABQAAA8AAAWAADUAVZXAVElAU1RAABSAU3fAAAmAU_TAU6hAADMAU-VAU9jAABUAAA6AADEAVDVAVCjAABUAAA4AAAMAVYhAVPTAVIRAADCAVKfAAAmAVOVAVNjAAAwAAB-AACaAVXVAVSfAAAmAVWRAVVjAABwAAB-AAB8AAAMAACiAVpTAVoVAVhRAVehAADCAVgjAABwAAA6AVjfAAAmAVnhAVmjAAAwAACKAADUAAAQAAAWAXAXAWVlAWAHAVvVAACYAV5RAVyfAABEAV4hAV1TAADMAV3jAABQAABMAABmAV_TAV8hAADMAV-jAABQAACoAAAIAWMRAWDfAABEAWLhAWGTAADMAWKVAWJjAABUAABkAAAMAABmAWUTAWPhAADMAWTVAWSjAABUAAA6AAB4AAAIAWrHAWqfAWhRAWaVAAB6AWghAWdTAAAkAWfjAABQAABOAACiAWpTAWohAWlVAAC-AWnjAABQAACUAACiAAAIAABYAW_fAW2RAW1hAWwTAAAkAW0VAWzjAAA8AAB-AAAMAACiAW-TAW9jAW8VAW7hAAAwAACiAAB4AAB-AAAIAABYAXeRAXdTAXQHAXJVAXGfAAB6AXIhAAC-AABmAXLjAABQAXPfAXOhAAAkAADOAACIAXcVAXXfAXUhAAAkAXWjAAA8AAA6AXbhAXajAAAwAABkAABmAAAQAAAWAAAUAdvXAbCRAYrJAXkDAAAUAYIfAX1hAXoFAADUAXqTAAAkAXwHAXtVAAAQAXvjAACKAAA2AX0VAXzjAAA8AACAAAAMAX_VAX4HAAAQAX6jAAA8AX-FAX9TAAAWAAAuAAA6AYHTAYCFAAAWAYGHAYFjAACKAAA2AAC8AAAuAYaFAYLTAAAWAYTVAYOHAAAQAYShAYRjAADOAABkAAAuAYZHAYYhAYXjAAA6AAA2AAAuAAB2AYqTAYjHAYeVAAAQAYihAYhjAADGAAA2AABmAYpVAYohAYnjAAAwAABkAABmAAB2AACGAaDlAZYTAZDVAYwfAABEAY6DAYzFAAAIAY1jAABUAY3HAAB4AY5hAADMAAA6AY8hAADMAZCFAY_HAAAMAZBjAABUAABkAABmAZFfAABEAZPDAZIFAAAIAZKhAADMAZOHAZNjAACQAAA2AAC8AZXHAZShAADMAZWFAZVjAAB0AAA2AABmAAB2AZuVAZbfAABEAZlDAZeHAAB4AZkhAZhFAADIAZjjAABUAACAAAAuAZtFAZshAZpHAADQAZrjAABUAABkAAAuAACGAaChAZ5FAZyDAADIAZ0fAABEAZ4HAZ3jAAA6AAA2AAB2AaBHAZ8fAABEAaADAZ_jAACQAAA2AACGAAAMAAAuAarFAaeHAaPDAaITAAAIAaOhAaLVAAB4AaNjAAA6AAA2AAAuAadfAaWTAaTVAAAMAaVjAAA4AAA2AachAaZVAADEAabjAAA6AAA2AAAuAABYAaqVAapjAaifAAA8AaoDAalTAAAIAanhAACoAAAuAABYAAB-AABCAbBTAbAhAa3VAawfAAAkAa2DAazHAAB4Aa1jAAAwAAB-AABYAa_HAa6fAAAkAa-DAa9jAACmAAA2AABYAABCAACiAACCAcyTAcDVAbaJAbHFAAAWAbRhAbKHAAAQAbMjAAAwAbQDAbPfAAAsAAAaAABuAbZDAbYfAbVHAAAQAbXjAACIAAA6AAAaAAC4AbwlAbdhAADMAbnFAbgHAAAMAbmfAbjDAABoAbljAABUAABuAAAaAbvDAbufAbrHAACcAbtjAABUAAA6AAAaAAC4AcCDAb5FAb0HAAAMAb4fAb3jAABMAAB-AAAaAcBhAcAfAb9HAADAAb_jAAAwAAB-AAAaAACiAABaAchDAcgfAcPJAcIFAAAWAcKhAAAsAcOHAcNjAABkAAA2AAC8AcXFAcSlAABoAcWHAcVjAABkAAA2AABCAcbHAcajAABkAAA2AcfhAcelAADMAABCAAC8AAAaAcxHAcwjAcpJAcmFAAAWAcohAADGAAC4AcvlAcsFAAB0AcuhAADMAAC4AABaAAA2AAB4AdUFAdThAdKVAc_JAc4HAAAQAc6jAADOAc-DAc9fAABmAAAaAABuAdDDAdCfAABmAAAaAdJlAdGHAADQAdIjAABUAABuAABaAdSfAdNDAABmAdRHAdQjAAA6AAA2AAB4AAAaAAAuAduDAdtfAdkHAddJAdaVAAAQAdcjAABkAAA2AdjlAdgVAACcAdijAABkAAA2AACCAdsVAdrjAdoJAACIAdqlAABUAACCAACAAAAMAAAaAAAIAgRJAgQlAfBfAd0DAABYAeaRAeHTAd4FAAB8AeAVAd7HAACaAd9hAAAkAd_jAAA8AAA6AeChAAAkAeGHAeFjAAB-AAA2AAC8AeRVAeKHAACaAeQhAeNFAACiAePjAAA8AACAAAAuAeZhAeUFAACiAeYHAeXjAAB-AAA2AAAMAAAuAeuFAelHAeehAACiAekTAehVAAAMAejjAAB-AAA2AAAuAetVAeohAACiAesTAerjAABOAABuAAAuAAB4Ae4HAe3TAe2hAezVAACwAe1jAAB-AAA2AAC4AAAIAfATAe_VAe-hAe9jAAAwAABuAAC4AAB4AAAIAgPRAfqDAfXTAfOVAfHFAAAIAfJHAAB4AfLhAACuAfNjAACUAAA6AfQFAAAIAfShAACuAfWHAfVjAAB-AAA2AAC8AfhVAfaHAAB4AfghAfdFAACiAffjAACUAACAAAAuAfphAfkFAACiAfoHAfnjAAB-AAA2AAAMAAAuAf-FAf1HAfuhAACiAf0TAfxVAAAMAfzjAAB-AAA2AAAuAf9VAf4hAACiAf8TAf7jAABOAABkAAAuAAB2AgOTAgHHAgGhAgDVAACwAgFjAAB-AAA2AABmAgNVAgMhAgLjAAAwAABkAABmAAB2AACGAAAaAABcAh_lAhWFAg7DAgqHAgfRAgYTAAAIAgehAgbVAAB4AgdjAAA6AAA2AAAuAgpfAgihAABmAgoTAglVAAAMAgnjAABkAAA2AAAuAAAaAg6jAg5VAgyRAgvTAAAIAgxhAACoAAAuAg4fAg1TAABMAg3hAABmAAAuAAAaAAAQAACMAhNHAhMfAhLRAhETAhBVAAAMAhDjAAA4AAA2AhKhAhHVAADEAhJjAAA6AAA2AAAuAAAUAAAqAhVfAhURAhTVAhSjAAA8AACMAAAQAAAUAAAqAh-hAh9TAhsRAhjVAhcfAAAkAhiDAhfHAAB4AhhjAAAwAACMAAAqAhrHAhmfAAAkAhqDAhpjAACmAAA2AAAqAAAQAh8DAh1jAhwVAAAwAh0HAhzfAABkAAAaAAAQAh7HAh6VAh5fAADAAAAaAAA2AACMAAAUAAAWAAAyAABcA2-PAsjdAmUXAjzJAiGlAABcAiwFAiJhAAAyAiLTAAAWAidRAiODAAAUAiWjAiRHAACMAiTVAAA2AiVfAAAaAADAAicVAiZHAAAQAibfAAAaAABkAAAwAinVAigHAAAQAimfAijDAAAqAiljAAA2AACmAAAkAivfAiqDAAAqAiuHAitjAACMAAAwAAB4AAAkAjMDAi7HAi0fAAAqAi2RAAAUAi4VAAAQAi6jAACMAAA8Ai9fAAAqAi_RAAAUAjHTAjChAAAuAjGVAjFjAAA2AAA6AADEAjLVAjKjAAA2AAA4AAAMAjeHAjPjAACMAjRVAAAQAjZRAjUfAAAaAjYTAjXhAAAuAABmAABMAjdTAjchAAAuAACoAAAIAjqRAjhfAAAaAjphAjkTAAAuAjoVAjnjAAA2AABkAAAMAABmAjyTAjthAAAuAjxVAjwjAAA2AAA6AAB4AAAIAj1lAABcAlFfAj4RAAAaAkeDAkLFAj8TAACGAkEHAj_VAAB2AkBhAABmAkDjAABkAAAwAkGhAABmAkKVAkJjAAA2AAB-AACwAkVHAkOVAAB2AkUhAkRTAAAuAkTjAABkAABOAACiAkdhAkYTAAAuAkcVAkbjAAA2AAB-AAAMAACiAkyTAkpVAkihAAAuAkoFAklHAAAMAknjAAA2AAB-AACiAkxHAkshAAAuAkwFAkvjAACAAACUAACiAAB4Ak8VAk7FAk6hAk3HAAC8Ak5jAAA2AAB-AACuAAAIAlEFAlDHAlChAlBjAAA6AACUAACuAAB4AAAIAmTDAluRAlbFAlSHAlLTAAAIAlNVAAB4AlPhAAC4AlRjAABuAAAwAlUTAAAIAlWhAAC4AlaVAlZjAAA2AAB-AACwAllHAleVAAB4AlkhAlhTAAAuAljjAABuAABOAACiAlthAloTAAAuAlsVAlrjAAA2AAB-AAAMAACiAmCTAl5VAlyhAAAuAl4FAl1HAAAMAl3jAAA2AAB-AACiAmBHAl8hAAAuAmAFAl_jAACAAAA8AACiAACaAmSFAmLVAmKhAmHHAAC8AmJjAAA2AAB-AAAkAmRHAmQhAmPjAAA6AAA8AAAkAACaAAB8AABYApCRAnTTAmyFAmZDAAAIAmbfAAAaAmlHAmeVAAAMAmgjAACAAmkJAmjlAACCAABUAACIAmtJAmolAACCAmsVAmrjAAA2AABkAACcAmxVAmwjAAA2AABkAAAQAm0hAAAuAm-VAm3fAAAaAm9DAm6HAAB4Am8jAAA2AAA6AABmAnKJAnHDAnClAABaAnGHAnFjAABuAABUAADQAnJfAAAaAABmAnSHAnRjAnODAABuAnQfAAAaAABmAADOAAAQAoDVAnmDAnXHAAB4AnZjAAA2AnhJAnclAABaAngFAnfhAAC4AADMAAB0AnlFAnkhAAC4AADGAAAWAnofAAAaAn6JAnzFAnwHAnthAAC8AnvlAABCAADMAnyjAAA2AABkAn5lAn2HAABCAn4jAAA2AABkAABoAoCFAoBhAn-HAAC8AoAjAAA2AABkAAAsAAAWAotJAoYlAoHDAABaAoRFAoKhAACiAoMfAAAaAoQHAoPjAAB-AAAwAADAAoXHAoUfAAAaAoWjAAB-AABMAAAMAoshAojFAocDAAC4AoefAAAaAoiHAohjAAA6AABUAACcAorHAomfAAAaAoqDAopjAABuAABUAABoAAAMAADMApBFAo4hAoxDAAC4AozfAAAaAo3HAo2jAAA6AACIAAAQApAHAo_jAo8DAABuAo-fAAAaAAAsAAAwAAAQAAAWAraJAqDlApcFApHTAACCApJhAACiApTVApMHAABCApSfApPDAABYApRjAAA2AACmAAAkApbfApWDAABYApaHApZjAAB-AAAwAAB4AAAkApqHApfVAABCAphjAAB-AppfApkDAABYApoTApnhAAAuAACoAAAIAAA8Ap6DAptfAABYAp1TApwhAAAuAp0VApzjAAA2AAA6AADEAp5VAp4jAAA2AAA4AAAMAqCTAp9hAAAuAqBVAqAjAAA2AAA6AAB4AAAIAqvTAqaVAqHhAAAuAqRFAqKHAAAMAqQfAqNDAACGAqPjAAA2AACQAABEAqZDAqYfAqVHAAB2AqXjAAA2AAA6AABEAADIAqufAqlDAqeFAACGAqghAAAuAqkHAqjjAABkAABUAADQAqtHAqohAAAuAqsFAqrjAACAAABUAADIAAB4AABEArFVArEfAq7DAq0HAAB2Aq6hAq3FAABmAq5jAAA2AAB0AADMArDFArChAq_HAAC8ArBjAAA2AACQAADMAAAIAABEArZfArQDArPhArKFAABmArOHArNjAABkAABUAAAMAADMArYFArXjArWHArVhAAA6AADMAAB4AABUAAAIAABEAsiDAr_fAruFArfTAACGArnHAriVAAB2ArkhAABmArmjAABkAAAwArtVArqhAABmArsjAAA2AADGAAAQAr-TAr3VAryHAAB2Ar0hAAAuAr2jAAA2AAA6Ar9HAr6hAAAuAr8jAABkAADOAAAQAAAWAsThAsKVAsDTAAAuAsJFAsGHAAC8AsIjAAA2AACKAAAWAsSHAsRjAsOFAAA6AsQTAAAuAAAWAAA8AAAQAshFAsgTAsbHAsYVAAAMAsajAACAAAA8AsfVAsejAAA2AACKAAAQAAAkAADUAAAUAytJAwEFAubDAtGXAspRAAAUAsrTAAAWAs5HAsuVAAAQAs0fAsxhAABmAszjAABkAAAwAs4hAs3jAAA6AAA8AAAkAtBVAtAjAs9fAACIAs_hAADOAAAkAABQAtFfAtEhAABmAAC-AAB6AtylAtdHAtKfAABYAtURAtNTAAAIAtPjAAB-AtRVAAB4AtThAACiAAAwAtWhAACiAtcTAtZVAAAMAtbjAAB-AAA8AAAkAtffAABYAtpRAtiTAAAIAtkhAACiAtoVAtnjAACUAABQAAC-AtxVAtshAACiAtwTAtvjAABOAABQAAAkAAB6AuIHAt9RAt2TAAAIAt8hAt5VAAB4At7jAAA6AABUAADMAuHfAuAhAABmAuGTAuDVAAAMAuFjAABkAABUAADMAABEAuaVAuRRAuMTAAAIAuQhAuPjAACoAABQAADMAuZfAuUhAABmAuYTAuXjAABMAABQAADMAABEAACYAvVHAuuXAufTAAAWAuhVAAAQAupRAuofAulhAADUAunjAACKAAAwAAAmAuthAusjAAA6AABwAADCAvElAuxhAACiAu7TAu0VAAAMAu6fAu3RAAB8Au5jAAB-AABwAAAmAvDRAvCfAu_VAACaAvBjAAB-AAAwAAAmAADCAvURAvTfAvMTAvJVAAAMAvLjAAA4AABUAvShAvPVAADEAvRjAAA6AABUAADMAAAmAABSAvzRAvyfAvhXAvahAADUAvcTAAAWAvgVAvfjAAA8AABQAAC-AvpTAvklAAB8AvoVAvnjAAA8AABQAACYAvtVAvsjAAA8AABQAvxhAvwlAACiAACYAAC-AAAmAwDVAwCjAv7XAv4TAAAWAv6hAADOAADCAwBlAv-TAABOAwAhAACiAADCAABSAABQAAB4Ax0DAxFHAwcXAwJRAAAUAwTfAwMVAAAQAwOjAABkAwSTAwRhAAAsAABGAABeAwbTAwahAwXVAAAQAwZjAADGAAA8AABGAACEAwylAwffAABYAwpRAwiVAAB4AwohAwlTAACuAwnjAAB-AABeAABGAwxTAwwhAwtVAACwAwvjAAB-AAA8AABGAACEAxETAw7RAw2VAAB4Aw6hAw5jAACmAABUAABGAxDfAxChAw_VAADAAxBjAABkAABUAABGAABEAABqAxjTAxihAxRXAxKRAAAUAxMfAAAsAxQVAxPjAAAwAABQAAB6AxZRAxUlAACuAxYVAxXjAAAwAABQAACYAxdVAxcjAAAwAABQAxhfAxglAABYAACYAAB6AABGAxzVAxyjAxrXAxoRAAAUAxqfAACIAACEAxxlAxuRAACUAxwfAABYAACEAABqAABQAAAMAyWRAyVfAyMHAyBXAx6VAAAQAx8jAACKAyATAx_hAAAkAABGAABeAyFTAyEhAAAkAABGAyLlAyIVAACaAyKjAAB-AABeAABqAyUhAyPTAAAkAyTVAySjAAA8AABQAAAMAABGAAAmAysTAyrhAymHAyfXAycVAAAQAyejAADGAABwAyllAyiVAACwAykjAAB-AABwAABSAyqVAypjAAAwAABQAAB4AABGAAAIA1PXA1OlAz_fAyyRAABEAzYDAzFFAy2TAABoAy-HAy5VAACcAy7hAABmAy9jAABkAAAwAzAhAABmAzEVAzDjAABUAABQAAC-AzPHAzIVAACcAzOhAzLTAADMAzNjAABkAABeAABGAzXhAzSTAADMAzWVAzVjAABUAABQAAAMAABGAzsTAzjVAzchAADMAziFAzfHAAAMAzhjAABUAABQAABGAzrHAzmhAADMAzqFAzpjAAB0AABwAABGAAB4Az2VAz1FAz0hAzxHAADQAzzjAABUAABQAADCAAAIAz-FAz9HAz8hAz7jAAA6AABwAADCAAB4AAAIA1NDA0oRA0VFA0MHA0FTAAAIA0HVAAB4A0JhAADIA0LjAACQAAAwA0OTAAAIA0QhAADIA0UVA0TjAABUAABQAAC-A0fHA0YVAAB4A0ehA0bTAADMA0djAACQAABeAABGA0nhA0iTAADMA0mVA0ljAABUAABQAAAMAABGA08TA0zVA0shAADMA0yFA0vHAAAMA0xjAABUAABQAABGA07HA02hAADMA06FA05jAAB0AAA8AABGAAB6A1MFA1FVA1EhA1BHAADQA1DjAABUAABQAAAkA1LHA1KhA1JjAAA6AAA8AAAkAAB6AACEAAAmAABWA29lA2URA15TA1oVA1dFA1WDAAAIA1cfA1ZHAAAMA1bjAAA8AABQAAAmA1nhA1gfAAAkA1mDA1jHAAB4A1ljAAAwAABQAAAmAABGA14jA13HA1wFA1tDAAAIA1vfAAA4AAAmA12hA1zDAACmA11fAAAkAAAmAABGAAAQAACOA2LVA2KhA2JFA2CDA1_HAAB4A2BjAACoAABQA2IfA2FHAADEA2HjAAA8AABQAAAmAAAWAAAoA2ThA2SFA2RHA2QjAAA6AACOAAAQAAAWAAAoA28fA27DA2qFA2hHA2ahAABmA2gTA2dVAAAMA2fjAABkAACOAAAoA2pVA2khAABmA2oTA2njAABMAABQAAAoAAAQA26TA2zjA2uHAABkA2yVA2xhAAAwAABGAAAQA25HA24VA23hAADAAABGAACOAABQAAAWAAAUAAAcAABWBBcdA9TJA6qFA5FDA3iXA3FRAAAUA3HTAAAWA3VHA3KVAAAQA3QfA3NhAABmA3PjAABkAAAwA3UhA3TjAAA6AAA8AAAkA3hVA3cfA3ZhAABmA3bjAACIAACkA3ghA3fjAADOAABsAAAkAAAOA4elA4JHA3mfAABYA4ARA3pTAAAIA3rjAAB-A3xZA3uVAAB4A3whAACiAAAwA3_LA34NA31VAAB4A33hAACiAAAwA3-bA37VAAB4A39hAACiAAAwAAAgAAC0A4ChAACiA4ITA4FVAAAMA4HjAAB-AAA8AAAkA4LfAABYA4VRA4OTAAAIA4UVA4RhAACiA4TjAACUAACkAAAOA4dVA4YhAACiA4cTA4bjAABOAABsAAAkAAAOA40HA4pRA4iTAAAIA4ohA4lVAAB4A4njAAA6AABUAADMA4zfA4shAABmA4yTA4vVAAAMA4xjAABkAABUAADMAABEA5EjA5DVA48RA45TAAAIA47hAACoAADMA5CfA4_TAABMA5BhAABmAADMAABEAAAOAACSA59HA5YXA5JTAAAWA5LVAAAQA5XRA5SfA5PhAADUA5RjAACKAAAwA5WhA5VjAAA6AAByAAC6AAAGA5slA5rRA5chAACiA5kTA5fVAAAMA5hfAAB8A5jjAAB-AAByA5qfA5nVAACaA5pjAAB-AAAwAAC6AAAGA58fA57RA50TA5xVAAAMA5zjAAA4AABUA56hA53VAADEA55jAAA6AABUAADMAAAGAABgA6pRA6YfA6JXA6ChAADUA6ETAAAWA6IVA6HjAAA8AACkAAAOA6XVA6QTA6NjAAA8A6PlAAB8AACSA6SjAAA8A6WhA6VlAACiAACSAACkAAAOA6oVA6njA6gXA6dTAAAWA6fhAADOAAC6A6mlA6jTAABOA6lhAACiAAC6AABgAABkAAAOAAAGA9STA8RhA7SXA6_DA6wRAAAUA64HA6zVAAAQA61fAAAsA63jAADGAAA8A6-VA67fAAAsA69jAAAwAABsAAAOA7JHA7CVAAAQA7IRA7FfAAAkA7HjAADGAAByAAAGA7RRA7QVA7NfAAAkA7PjAAAwAABkAAAOAAAGA70RA7lVA7cDA7XHAAB4A7ZjAAAwA7blAACuAACSA7efAAAkA7gjAAAwA7kHA7jlAACwAABgAABkA7zHA7sDA7pjAACmA7rlAACuAABUA7ufAAAkA7yjA7xlAAB-AABgAAByAAAOA8QDA8HHA78VA75fAADAA77lAACwAABEA8CfA7_jAABkA8BlAABYAABUA8GjA8FlAAB-AABEAAA8A8PVA8KjAAAwA8OfA8NlAABYAACSAABsAAAOAAAGA87RA8iXA8VDAAAUA8hfA8cHA8ZVAAAQA8bjAACKAACqA8gVA8fjAAA8AAA6AAAOAABmA86lA8xHA8qDA8nVAAB4A8pjAAB-AACqA8wfA8tVAACaA8vjAAB-AACqAABmA85VA84jA81DAACUA83fAAA8AABmAAA6AAAOAADSA9RfA9QDA9HHA9AjAABkA9GVA9DXAAAQA9FlAABYAADSAACqA9PVA9MXA9LjAACIAAA6A9OlAABYAADSAAAOAAAGAACyAAAKBBbXA_ulA-tRA-ITA9zVA9afAABEA9qDA9dFAAAIA9fjAABUA9lZA9iHAAB4A9khAADMAAA6A9nHAAB4A9phAADMAAA6A9shAADMA9yFA9vHAAAMA9xjAABUAABkAABmA91fAABEA9_DA94FAAAIA9-HA97hAADMA99jAACQAACqAAAOA-HHA-ChAADMA-GFA-FjAAB0AAByAABmAAAOA-cVA-bFA-MfAABEA-UDA-PHAAB4A-RhAADIA-TjAABUAACkA-ahA-XHAADQA-ZjAABUAABkAAC6AAAKA-sFA-rHA-kDA-hhAADIA-jjAACQAAAwA-mfAABEA-qhA-pjAAA6AAByAAC6AAAOAAAKA_tDA_QTA_BVA-4FA-zHAAAMA-1fAABoA-3jAABUAABsA-6hAADMA_AfA-9HAACcA-_jAABUAAA6AACyA_PHA_IFA_FfAABoA_HjAAB0AAA8A_KhAADMA_OfA_NjAABkAACqAACyAAAOA_sFA_jHA_YVA_VfAACcA_XhAADQAAAkA_efA_bhAABmA_djAABkAAAwA_ihA_hjAAA6AAA8AAAkA_rVA_mjAABUA_qfA_phAABmAACkAABsAAAOAAAKAAAGBAyRBAXTBAGVA_7FA_0DAAAIA_6fA_3HAAAMA_5jAAA8AAB-AABYBAFhA_-fAAAkBAEDBABHAAB4BADjAAAwAAB-AABYAACiBAWjBAVHBAOFBALDAAAIBANfAAA4AABYBAUhBARDAACmBATfAAAkAABYAACiAAAOAACWBApVBAohBAnFBAgDBAdHAAB4BAfjAACoAAB-BAmfBAjHAADEBAljAAA8AAB-AABYAAAKAAC2BAxhBAwFBAvHBAujAAA6AACWAAAOAAAKAAC2BBafBBZDBBIFBA_HBA4hAABmBA-TBA7VAAAMBA9jAABkAACWAAC2BBHVBBChAABmBBGTBBFjAABMAAB-AAC2AAAOBBYTBBRjBBMHAABkBBQVBBPhAAAwAACiAAAOBBXHBBWVBBVhAADAAACiAACWAAB-AAAKAAAGAABiAAASBDEJBClFBCKDBB3HBBsXBBjRAAAUBBlTAAAWBBrfBBoVAAAQBBqhAABmAAAuAAAaBB2lBBvfAABYBB1RBByTAAAIBB0hAACiAAAuAAAaAABcBCJVBCIjBCBXBB8RAAAUBB-TAAAWBCAfAACIAAAaBCHlBCERAACUBCGfAABYAAAaAABcAABQAAAOBCcHBCbRBCafBCTXBCQhAADUBCSTAAAWAAAuBCZlBCWTAAB8BCYhAACiAAAuAABcAAAmAAAGBCkRBCjfBCiVBChjAAA8AABQAAAOAAAmAAAGBDDTBDChBC9DBC4HBCxXBCsRAAAUBCuVAAAQBCwfAAAsAAAaBC3lBC0RAACuBC2fAABYAAAaAABcBC8VBC7jAAAwAABQAAAOBDBRBDAfAAAkAAAmAAAGAABGAAAKBD-XBD9lBDuRBDbTBDSVBDLfAABEBDRDBDOFAAAIBDQhAADMAABGAAAmBDaHBDZjBDWFAAB0BDYhAADMAABGAAA2AAAOBDlVBDkFBDjhBDgDAADIBDifAABEAAAmAAAuAAAKBDtFBDshBDpDAADIBDrfAABEAAAmAAAuAAAKBD8DBD7fBD2FBDzTAABoBD1hAABmAAAuBD6TBD5hAADMAABGAAAKAAAaAAAGAABWAAAS"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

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

#print axioms checked_012
#print axioms checked_013

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00000
