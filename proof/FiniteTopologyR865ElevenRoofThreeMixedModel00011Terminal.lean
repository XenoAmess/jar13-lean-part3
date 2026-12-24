module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[6192, 387, 774, 645, 1548, 1161, 1290, 7208, 526384, 527400, 3096, 24768, 25673, 4257, 41280, 2580, 25157, 74304, 81925, 49536, 84116, 98310, 196620, 148608, 199700, 396288, 50441, 608420, 280704, 163850, 139852, 526884, 82691, 395788, 266288, 278545, 2322, 266772, 786480, 6434, 542979, 280835, 340052, 463892, 267288, 147465, 148739, 74828, 330764, 330240, 463384, 198144, 199192, 166168, 49155, 170280, 297216, 430360, 88609, 592384, 164620, 99072, 543237, 6692, 281093, 4386, 197386, 266514, 84497, 139594, 395530, 100628, 165120, 83465, 74054, 329990, 148997, 543753, 281609, 154657, 658432, 150545, 55585, 559360, 99850, 365074, 41542, 165382, 51473, 5160, 99596, 197894, 364820, 802849, 398336, 49925, 283657, 283141, 332288, 297478, 42058, 297994, 147850, 413848, 393240, 315538, 50314, 278930, 279704, 294930, 164995, 164233, 148108, 49798, 394385, 394514, 657545, 2193, 153768, 542848, 149656, 657674, 395401, 297091, 171042, 166930, 559235, 560138, 51346, 55458, 295313, 82310, 83084, 266385, 348308, 82560, 98947, 98693, 299264, 100882, 197257, 329861, 296216, 73925, 197765]


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 20) fixedMasks 264208 0 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 3 (.leaf 10) (.pivot 17 (.leaf 25) (.pivot 8 (.pivot 15 (.leaf 56) (.pivot 1 (.leaf 36) (.leaf 29))) (.pivot 9 (.pivot 16 (.leaf 49) (.pivot 2 (.leaf 15) (.leaf 22))) (.pivot 7 (.pivot 14 (.leaf 28) (.pivot 0 (.leaf 117) (.leaf 45))) (.pivot 1 (.pivot 15 (.leaf 109) (.pivot 0 (.pivot 14 (.leaf 35) (.leaf 19)) (.leaf 111))) (.pivot 14 (.pivot 0 (.leaf 35) (.leaf 1)) (.leaf 102)))))))) (.pivot 8 (.pivot 15 (.leaf 56) (.pivot 1 (.leaf 36) (.pivot 9 (.pivot 16 (.leaf 49) (.pivot 2 (.leaf 15) (.leaf 21))) (.pivot 7 (.pivot 14 (.leaf 28) (.pivot 0 (.leaf 117) (.leaf 54))) (.pivot 3 (.pivot 17 (.leaf 104) (.pivot 0 (.pivot 14 (.leaf 35) (.leaf 23)) (.leaf 110))) (.pivot 14 (.pivot 0 (.leaf 35) (.leaf 5)) (.leaf 106))))))) (.pivot 9 (.pivot 7 (.pivot 14 (.leaf 28) (.pivot 0 (.leaf 117) (.pivot 16 (.leaf 49) (.pivot 2 (.leaf 15) (.leaf 18))))) (.pivot 16 (.leaf 49) (.pivot 2 (.leaf 15) (.pivot 0 (.pivot 14 (.leaf 35) (.pivot 1 (.pivot 15 (.leaf 109) (.leaf 19)) (.leaf 131))) (.pivot 3 (.pivot 1 (.pivot 15 (.leaf 109) (.leaf 137)) (.leaf 1)) (.leaf 5)))))) (.pivot 7 (.pivot 14 (.leaf 28) (.pivot 0 (.leaf 117) (.pivot 3 (.pivot 17 (.leaf 104) (.pivot 1 (.pivot 15 (.leaf 109) (.leaf 72)) (.leaf 46))) (.pivot 1 (.pivot 15 (.leaf 109) (.leaf 26)) (.leaf 6))))) (.pivot 0 (.pivot 14 (.leaf 35) (.pivot 15 (.pivot 1 (.leaf 109) (.pivot 3 (.pivot 17 (.leaf 104) (.leaf 23)) (.leaf 6))) (.leaf 19))) (.pivot 3 (.pivot 1 (.pivot 15 (.leaf 109) (.pivot 17 (.leaf 104) (.leaf 72))) (.leaf 1)) (.leaf 5))))))) 264208 0 (by decide +kernel)
theorem forces_000138 : MaskForcesClause (m := 20) fixedMasks 2064 262144 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 3 (.leaf 10) (.pivot 17 (.pivot 14 (.pivot 0 (.leaf 81) (.pivot 7 (.leaf 23) (.pivot 8 (.pivot 15 (.leaf 72) (.pivot 9 (.pivot 2 (.leaf 15) (.pivot 16 (.leaf 51) (.pivot 1 (.leaf 36) (.leaf 21)))) (.pivot 1 (.leaf 36) (.pivot 16 (.pivot 2 (.leaf 24) (.leaf 3)) (.leaf 136))))) (.pivot 9 (.pivot 16 (.leaf 51) (.pivot 2 (.leaf 15) (.pivot 15 (.pivot 1 (.leaf 125) (.leaf 1)) (.leaf 137)))) (.pivot 1 (.pivot 15 (.leaf 125) (.pivot 16 (.pivot 2 (.leaf 24) (.leaf 3)) (.leaf 61))) (.leaf 1)))))) (.pivot 15 (.pivot 1 (.leaf 125) (.pivot 8 (.leaf 72) (.pivot 9 (.pivot 2 (.leaf 15) (.pivot 16 (.leaf 51) (.pivot 0 (.pivot 7 (.leaf 117) (.leaf 131)) (.leaf 18)))) (.pivot 16 (.pivot 2 (.leaf 24) (.leaf 2)) (.pivot 0 (.pivot 7 (.leaf 117) (.leaf 135)) (.leaf 32)))))) (.pivot 9 (.pivot 2 (.leaf 15) (.pivot 16 (.leaf 51) (.pivot 0 (.pivot 8 (.pivot 1 (.leaf 36) (.leaf 21)) (.pivot 7 (.leaf 117) (.leaf 19))) (.leaf 18)))) (.pivot 8 (.pivot 1 (.leaf 36) (.pivot 0 (.pivot 7 (.leaf 117) (.pivot 16 (.pivot 2 (.leaf 24) (.leaf 113)) (.leaf 135))) (.leaf 54))) (.pivot 16 (.pivot 2 (.leaf 24) (.pivot 0 (.pivot 7 (.leaf 117) (.leaf 19)) (.leaf 95))) (.leaf 61)))))) (.pivot 9 (.pivot 2 (.leaf 15) (.pivot 16 (.pivot 14 (.pivot 15 (.pivot 8 (.leaf 61) (.pivot 7 (.leaf 135) (.pivot 0 (.leaf 68) (.pivot 1 (.leaf 139) (.leaf 1))))) (.pivot 7 (.leaf 135) (.pivot 8 (.pivot 1 (.leaf 36) (.leaf 29)) (.pivot 0 (.leaf 68) (.leaf 111))))) (.pivot 15 (.pivot 8 (.leaf 61) (.pivot 1 (.leaf 139) (.pivot 0 (.pivot 7 (.leaf 117) (.leaf 102)) (.leaf 45)))) (.pivot 0 (.pivot 8 (.pivot 1 (.leaf 36) (.leaf 29)) (.pivot 7 (.leaf 117) (.leaf 19))) (.leaf 45)))) (.leaf 22))) (.pivot 8 (.pivot 1 (.leaf 36) (.pivot 15 (.pivot 14 (.pivot 7 (.leaf 19) (.pivot 0 (.leaf 88) (.pivot 16 (.pivot 2 (.leaf 71) (.leaf 3)) (.leaf 140)))) (.pivot 0 (.pivot 7 (.leaf 117) (.pivot 16 (.pivot 2 (.leaf 71) (.leaf 112)) (.leaf 135))) (.leaf 45))) (.leaf 29))) (.pivot 7 (.pivot 15 (.pivot 1 (.pivot 14 (.leaf 128) (.pivot 0 (.leaf 117) (.leaf 45))) (.pivot 16 (.pivot 0 (.leaf 117) (.pivot 14 (.pivot 2 (.leaf 20) (.leaf 2)) (.leaf 45))) (.leaf 66))) (.pivot 16 (.pivot 2 (.pivot 14 (.leaf 20) (.pivot 0 (.leaf 117) (.leaf 45))) (.leaf 60)) (.leaf 61))) (.pivot 16 (.pivot 15 (.pivot 1 (.pivot 2 (.leaf 21) (.pivot 0 (.pivot 14 (.leaf 54) (.leaf 112)) (.leaf 3))) (.pivot 0 (.pivot 2 (.pivot 14 (.leaf 18) (.leaf 102)) (.leaf 2)) (.leaf 1))) (.pivot 14 (.pivot 2 (.pivot 0 (.leaf 18) (.leaf 111)) (.leaf 60)) (.leaf 19))) (.pivot 2 (.pivot 1 (.pivot 15 (.pivot 0 (.pivot 14 (.leaf 54) (.leaf 135)) (.leaf 140)) (.leaf 61)) (.leaf 66)) (.leaf 22)))))))) (.pivot 8 (.pivot 9 (.pivot 1 (.leaf 36) (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 2 (.leaf 15) (.pivot 14 (.pivot 7 (.leaf 19) (.pivot 0 (.leaf 88) (.pivot 3 (.pivot 17 (.leaf 53) (.leaf 144)) (.leaf 5)))) (.pivot 0 (.pivot 7 (.leaf 117) (.pivot 3 (.pivot 17 (.leaf 53) (.leaf 23)) (.leaf 132))) (.leaf 18))))) (.pivot 2 (.leaf 15) (.pivot 16 (.pivot 14 (.pivot 7 (.leaf 135) (.pivot 0 (.leaf 68) (.pivot 3 (.pivot 17 (.leaf 52) (.leaf 110)) (.leaf 5)))) (.pivot 0 (.pivot 7 (.leaf 117) (.pivot 3 (.pivot 17 (.leaf 52) (.leaf 23)) (.leaf 106))) (.leaf 54))) (.leaf 21))))) (.pivot 7 (.pivot 14 (.pivot 15 (.leaf 19) (.pivot 1 (.leaf 36) (.pivot 16 (.pivot 2 (.leaf 20) (.pivot 3 (.pivot 17 (.leaf 120) (.leaf 87)) (.leaf 4))) (.pivot 3 (.pivot 17 (.leaf 120) (.leaf 51)) (.leaf 84))))) (.pivot 0 (.leaf 117) (.pivot 3 (.pivot 17 (.pivot 1 (.leaf 36) (.pivot 15 (.leaf 53) (.leaf 54))) (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 36) (.pivot 15 (.leaf 71) (.leaf 54))) (.leaf 51)) (.leaf 76))) (.pivot 12 (.pivot 1 (.leaf 36) (.pivot 15 (.pivot 2 (.pivot 16 (.leaf 71) (.leaf 73)) (.leaf 4)) (.leaf 54))) (.leaf 96))))) (.pivot 0 (.pivot 14 (.pivot 15 (.leaf 88) (.pivot 1 (.leaf 36) (.pivot 16 (.pivot 2 (.leaf 18) (.pivot 3 (.pivot 17 (.leaf 45) (.leaf 87)) (.leaf 4))) (.pivot 3 (.pivot 17 (.leaf 45) (.leaf 51)) (.leaf 84))))) (.pivot 16 (.pivot 1 (.leaf 36) (.pivot 15 (.pivot 17 (.pivot 3 (.leaf 53) (.pivot 2 (.leaf 71) (.leaf 4))) (.leaf 23)) (.pivot 3 (.pivot 17 (.pivot 2 (.leaf 22) (.leaf 113)) (.leaf 23)) (.leaf 106)))) (.leaf 135))) (.pivot 3 (.pivot 17 (.pivot 1 (.leaf 36) (.pivot 15 (.leaf 53) (.pivot 16 (.pivot 2 (.leaf 22) (.leaf 3)) (.leaf 136)))) (.pivot 16 (.pivot 2 (.pivot 1 (.leaf 36) (.pivot 15 (.leaf 71) (.leaf 110))) (.leaf 3)) (.leaf 51))) (.leaf 5))))) (.pivot 9 (.pivot 7 (.pivot 14 (.pivot 16 (.leaf 135) (.pivot 2 (.leaf 15) (.pivot 15 (.pivot 1 (.leaf 128) (.pivot 3 (.pivot 17 (.leaf 120) (.leaf 91)) (.leaf 6))) (.pivot 3 (.pivot 17 (.leaf 120) (.leaf 72)) (.leaf 90))))) (.pivot 0 (.leaf 117) (.pivot 3 (.pivot 2 (.leaf 15) (.pivot 16 (.pivot 17 (.leaf 52) (.pivot 15 (.pivot 1 (.leaf 139) (.leaf 46)) (.leaf 72))) (.leaf 18))) (.pivot 15 (.pivot 12 (.pivot 2 (.leaf 15) (.pivot 16 (.pivot 1 (.leaf 139) (.leaf 6)) (.leaf 18))) (.leaf 96)) (.leaf 26))))) (.pivot 0 (.pivot 14 (.pivot 16 (.leaf 68) (.pivot 2 (.leaf 15) (.pivot 15 (.pivot 1 (.leaf 54) (.pivot 3 (.pivot 17 (.leaf 45) (.leaf 91)) (.leaf 6))) (.pivot 3 (.pivot 17 (.leaf 45) (.leaf 72)) (.leaf 90))))) (.pivot 15 (.pivot 2 (.leaf 15) (.pivot 16 (.pivot 17 (.pivot 1 (.leaf 139) (.pivot 3 (.leaf 52) (.leaf 6))) (.leaf 23)) (.pivot 1 (.pivot 3 (.pivot 17 (.leaf 29) (.leaf 23)) (.leaf 132)) (.leaf 131)))) (.leaf 19))) (.pivot 3 (.pivot 17 (.pivot 16 (.leaf 52) (.pivot 2 (.leaf 15) (.pivot 15 (.pivot 1 (.leaf 29) (.leaf 1)) (.leaf 137)))) (.pivot 15 (.pivot 2 (.leaf 15) (.pivot 16 (.pivot 1 (.leaf 139) (.leaf 1)) (.leaf 144))) (.leaf 72))) (.leaf 5)))) (.pivot 7 (.pivot 15 (.pivot 1 (.pivot 14 (.leaf 128) (.pivot 0 (.leaf 117) (.pivot 3 (.pivot 17 (.leaf 29) (.pivot 2 (.pivot 16 (.leaf 21) (.leaf 51)) (.leaf 76))) (.pivot 2 (.pivot 16 (.leaf 21) (.leaf 73)) (.leaf 4))))) (.pivot 3 (.pivot 14 (.pivot 17 (.leaf 120) (.pivot 16 (.pivot 2 (.leaf 20) (.leaf 2)) (.leaf 51))) (.pivot 0 (.leaf 117) (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 22) (.leaf 46)) (.leaf 32)) (.leaf 2)))) (.leaf 6))) (.pivot 16 (.pivot 14 (.pivot 2 (.leaf 20) (.pivot 17 (.pivot 3 (.leaf 120) (.leaf 4)) (.leaf 72))) (.pivot 0 (.leaf 117) (.pivot 3 (.pivot 2 (.pivot 17 (.leaf 22) (.leaf 72)) (.leaf 95)) (.leaf 26)))) (.leaf 61))) (.pivot 16 (.pivot 0 (.pivot 15 (.pivot 1 (.pivot 14 (.leaf 54) (.pivot 17 (.pivot 3 (.leaf 29) (.pivot 2 (.leaf 21) (.leaf 4))) (.leaf 23))) (.pivot 3 (.pivot 2 (.pivot 17 (.leaf 22) (.pivot 14 (.leaf 18) (.leaf 23))) (.leaf 2)) (.leaf 6))) (.pivot 17 (.pivot 14 (.pivot 3 (.leaf 45) (.pivot 2 (.leaf 18) (.leaf 4))) (.leaf 19)) (.leaf 72))) (.pivot 3 (.pivot 2 (.pivot 17 (.leaf 22) (.pivot 15 (.pivot 1 (.leaf 21) (.leaf 1)) (.leaf 72))) (.leaf 3)) (.leaf 5))) (.pivot 15 (.pivot 14 (.pivot 17 (.pivot 0 (.pivot 1 (.leaf 54) (.pivot 3 (.leaf 45) (.leaf 6))) (.pivot 1 (.pivot 3 (.leaf 29) (.leaf 5)) (.leaf 1))) (.leaf 51)) (.leaf 135)) (.leaf 61))))))) 2064 262144 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 20) fixedMasks 2064 0 := by
  exact mask_tree_join 18 forces_000003 forces_000138
theorem forces_000752 : MaskForcesClause (m := 20) fixedMasks 264192 16 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 17 (.leaf 25) (.pivot 3 (.pivot 14 (.pivot 0 (.leaf 78) (.pivot 7 (.leaf 28) (.pivot 8 (.pivot 15 (.leaf 56) (.pivot 9 (.pivot 16 (.leaf 49) (.pivot 5 (.pivot 12 (.leaf 7) (.pivot 2 (.leaf 4) (.pivot 1 (.leaf 6) (.leaf 21)))) (.pivot 2 (.leaf 4) (.pivot 1 (.leaf 6) (.leaf 21))))) (.pivot 1 (.leaf 6) (.pivot 2 (.pivot 16 (.leaf 48) (.leaf 136)) (.leaf 3))))) (.pivot 9 (.pivot 16 (.leaf 49) (.pivot 2 (.leaf 4) (.pivot 1 (.pivot 15 (.leaf 101) (.leaf 137)) (.leaf 1)))) (.pivot 1 (.pivot 15 (.leaf 101) (.pivot 16 (.pivot 2 (.leaf 48) (.leaf 3)) (.leaf 61))) (.leaf 1)))))) (.pivot 15 (.pivot 1 (.leaf 101) (.pivot 8 (.leaf 56) (.pivot 9 (.pivot 16 (.leaf 49) (.pivot 2 (.leaf 4) (.pivot 7 (.pivot 0 (.leaf 5) (.leaf 18)) (.leaf 131)))) (.pivot 2 (.pivot 16 (.leaf 48) (.pivot 7 (.pivot 0 (.leaf 5) (.leaf 32)) (.leaf 135))) (.leaf 2))))) (.pivot 16 (.pivot 9 (.leaf 49) (.pivot 2 (.leaf 48) (.pivot 1 (.pivot 8 (.leaf 6) (.pivot 0 (.pivot 7 (.leaf 5) (.leaf 19)) (.leaf 95))) (.pivot 0 (.pivot 7 (.leaf 5) (.leaf 113)) (.leaf 54))))) (.pivot 9 (.pivot 2 (.leaf 4) (.pivot 1 (.pivot 8 (.leaf 6) (.pivot 7 (.pivot 0 (.leaf 5) (.leaf 18)) (.leaf 19))) (.leaf 21))) (.pivot 8 (.pivot 1 (.leaf 6) (.pivot 7 (.pivot 0 (.leaf 5) (.leaf 54)) (.leaf 135))) (.leaf 61)))))) (.pivot 9 (.pivot 16 (.leaf 49) (.pivot 2 (.pivot 14 (.pivot 0 (.leaf 64) (.pivot 7 (.leaf 28) (.pivot 8 (.pivot 15 (.leaf 56) (.pivot 1 (.leaf 2) (.leaf 29))) (.pivot 1 (.pivot 15 (.leaf 99) (.leaf 111)) (.leaf 1))))) (.pivot 15 (.pivot 8 (.leaf 56) (.pivot 1 (.leaf 99) (.pivot 7 (.pivot 0 (.leaf 3) (.leaf 45)) (.leaf 102)))) (.pivot 1 (.pivot 8 (.leaf 2) (.pivot 7 (.pivot 0 (.leaf 3) (.leaf 45)) (.leaf 19))) (.leaf 29)))) (.leaf 22))) (.pivot 8 (.pivot 15 (.leaf 56) (.pivot 1 (.pivot 14 (.pivot 7 (.leaf 28) (.pivot 0 (.leaf 41) (.pivot 2 (.pivot 16 (.leaf 75) (.leaf 140)) (.leaf 3)))) (.pivot 0 (.pivot 7 (.leaf 1) (.pivot 2 (.pivot 16 (.leaf 75) (.leaf 135)) (.leaf 112))) (.leaf 45))) (.leaf 29))) (.pivot 7 (.pivot 14 (.leaf 28) (.pivot 1 (.pivot 0 (.pivot 15 (.leaf 123) (.pivot 2 (.pivot 16 (.leaf 141) (.leaf 61)) (.leaf 60))) (.leaf 45)) (.pivot 2 (.pivot 0 (.pivot 16 (.leaf 141) (.leaf 66)) (.leaf 45)) (.leaf 2)))) (.pivot 1 (.pivot 0 (.pivot 14 (.pivot 15 (.leaf 54) (.pivot 2 (.pivot 16 (.leaf 18) (.leaf 61)) (.leaf 60))) (.pivot 2 (.pivot 15 (.pivot 16 (.leaf 21) (.leaf 135)) (.leaf 19)) (.leaf 112))) (.pivot 2 (.pivot 15 (.pivot 16 (.leaf 21) (.leaf 140)) (.leaf 111)) (.leaf 3))) (.pivot 2 (.pivot 0 (.pivot 14 (.pivot 16 (.leaf 18) (.leaf 66)) (.leaf 102)) (.leaf 1)) (.leaf 2)))))))) (.pivot 8 (.pivot 15 (.leaf 56) (.pivot 1 (.pivot 9 (.pivot 16 (.leaf 49) (.pivot 2 (.leaf 2) (.pivot 14 (.pivot 7 (.leaf 28) (.pivot 0 (.leaf 41) (.pivot 3 (.pivot 17 (.leaf 70) (.leaf 144)) (.leaf 5)))) (.pivot 3 (.pivot 17 (.leaf 70) (.pivot 7 (.pivot 0 (.leaf 1) (.leaf 18)) (.leaf 23))) (.pivot 0 (.pivot 7 (.leaf 1) (.leaf 132)) (.leaf 18)))))) (.pivot 7 (.pivot 14 (.leaf 28) (.pivot 0 (.leaf 1) (.pivot 3 (.pivot 17 (.leaf 70) (.pivot 2 (.pivot 16 (.leaf 75) (.leaf 51)) (.leaf 76))) (.pivot 2 (.pivot 16 (.leaf 75) (.leaf 73)) (.leaf 4))))) (.pivot 0 (.pivot 14 (.leaf 41) (.pivot 16 (.pivot 17 (.pivot 3 (.leaf 70) (.pivot 2 (.leaf 75) (.leaf 4))) (.leaf 23)) (.leaf 135))) (.pivot 3 (.pivot 17 (.leaf 70) (.pivot 16 (.pivot 2 (.leaf 75) (.leaf 3)) (.leaf 51))) (.leaf 5))))) (.pivot 9 (.pivot 16 (.leaf 49) (.pivot 2 (.pivot 14 (.pivot 0 (.leaf 64) (.pivot 7 (.leaf 28) (.pivot 3 (.pivot 17 (.leaf 33) (.leaf 110)) (.leaf 5)))) (.pivot 3 (.pivot 17 (.leaf 33) (.pivot 7 (.pivot 0 (.leaf 3) (.leaf 54)) (.leaf 23))) (.pivot 0 (.pivot 7 (.leaf 3) (.leaf 106)) (.leaf 54)))) (.leaf 21))) (.pivot 7 (.pivot 14 (.leaf 28) (.pivot 3 (.pivot 0 (.pivot 17 (.leaf 122) (.pivot 2 (.pivot 16 (.leaf 141) (.leaf 51)) (.leaf 87))) (.leaf 54)) (.pivot 2 (.pivot 0 (.pivot 16 (.leaf 141) (.leaf 84)) (.leaf 54)) (.leaf 4)))) (.pivot 3 (.pivot 0 (.pivot 14 (.pivot 17 (.leaf 45) (.pivot 2 (.pivot 16 (.leaf 18) (.leaf 51)) (.leaf 87))) (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 22) (.leaf 23)) (.leaf 135)) (.leaf 113))) (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 22) (.leaf 110)) (.leaf 136)) (.leaf 3))) (.pivot 14 (.pivot 16 (.pivot 0 (.pivot 2 (.leaf 18) (.leaf 4)) (.leaf 5)) (.leaf 84)) (.leaf 106))))))) (.pivot 9 (.pivot 7 (.pivot 16 (.leaf 49) (.pivot 2 (.pivot 14 (.leaf 28) (.pivot 0 (.leaf 3) (.pivot 3 (.pivot 17 (.leaf 33) (.pivot 1 (.pivot 15 (.leaf 99) (.leaf 72)) (.leaf 46))) (.pivot 1 (.pivot 15 (.leaf 99) (.leaf 26)) (.leaf 6))))) (.pivot 14 (.leaf 28) (.pivot 3 (.pivot 0 (.pivot 17 (.leaf 122) (.pivot 1 (.pivot 15 (.leaf 123) (.leaf 72)) (.leaf 91))) (.leaf 18)) (.pivot 1 (.pivot 0 (.pivot 15 (.leaf 123) (.leaf 90)) (.leaf 18)) (.leaf 6)))))) (.pivot 16 (.leaf 49) (.pivot 2 (.pivot 0 (.pivot 14 (.leaf 64) (.pivot 15 (.pivot 1 (.leaf 99) (.pivot 3 (.pivot 17 (.leaf 33) (.leaf 23)) (.leaf 6))) (.leaf 19))) (.pivot 3 (.pivot 17 (.leaf 33) (.pivot 1 (.pivot 15 (.leaf 99) (.leaf 72)) (.leaf 1))) (.leaf 5))) (.pivot 0 (.pivot 1 (.pivot 14 (.pivot 15 (.leaf 54) (.pivot 3 (.pivot 17 (.leaf 45) (.leaf 72)) (.leaf 90))) (.pivot 3 (.pivot 15 (.pivot 17 (.leaf 29) (.leaf 23)) (.leaf 19)) (.leaf 132))) (.pivot 3 (.pivot 14 (.pivot 17 (.leaf 45) (.leaf 91)) (.leaf 131)) (.leaf 6))) (.pivot 3 (.pivot 1 (.pivot 15 (.pivot 17 (.leaf 29) (.leaf 144)) (.leaf 137)) (.leaf 1)) (.leaf 5)))))) (.pivot 7 (.pivot 14 (.leaf 28) (.pivot 0 (.pivot 1 (.pivot 15 (.leaf 123) (.pivot 16 (.pivot 2 (.leaf 141) (.pivot 3 (.pivot 17 (.leaf 122) (.leaf 72)) (.leaf 4))) (.leaf 61))) (.pivot 3 (.pivot 17 (.leaf 122) (.pivot 16 (.pivot 2 (.leaf 141) (.leaf 2)) (.leaf 51))) (.leaf 6))) (.pivot 3 (.pivot 1 (.pivot 15 (.pivot 17 (.leaf 29) (.pivot 2 (.pivot 16 (.leaf 21) (.leaf 51)) (.leaf 76))) (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 22) (.leaf 72)) (.leaf 61)) (.leaf 95))) (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 22) (.leaf 46)) (.leaf 32)) (.leaf 2))) (.pivot 1 (.pivot 2 (.pivot 15 (.pivot 16 (.leaf 21) (.leaf 73)) (.leaf 26)) (.leaf 4)) (.leaf 6))))) (.pivot 0 (.pivot 14 (.pivot 1 (.pivot 15 (.leaf 54) (.pivot 16 (.pivot 2 (.leaf 18) (.pivot 3 (.pivot 17 (.leaf 45) (.leaf 72)) (.leaf 4))) (.leaf 61))) (.pivot 3 (.pivot 2 (.pivot 16 (.leaf 18) (.pivot 17 (.leaf 45) (.leaf 51))) (.leaf 2)) (.leaf 6))) (.pivot 15 (.pivot 16 (.pivot 3 (.pivot 17 (.pivot 1 (.leaf 29) (.pivot 2 (.leaf 22) (.leaf 2))) (.leaf 23)) (.pivot 1 (.pivot 2 (.leaf 21) (.leaf 4)) (.leaf 6))) (.leaf 135)) (.leaf 19))) (.pivot 3 (.pivot 1 (.pivot 16 (.pivot 2 (.pivot 15 (.leaf 21) (.pivot 17 (.leaf 22) (.leaf 72))) (.leaf 3)) (.pivot 15 (.pivot 17 (.leaf 29) (.leaf 51)) (.leaf 61))) (.leaf 1)) (.leaf 5))))))) 264192 16 (by decide +kernel)
theorem forces_001352 : MaskForcesClause (m := 20) fixedMasks 6144 262160 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 10 (.pivot 5 (.leaf 7) (.pivot 14 (.pivot 0 (.pivot 7 (.leaf 5) (.pivot 19 (.leaf 77) (.leaf 38))) (.pivot 7 (.pivot 15 (.pivot 1 (.leaf 106) (.pivot 19 (.leaf 119) (.leaf 38))) (.pivot 17 (.leaf 23) (.pivot 19 (.leaf 119) (.leaf 38)))) (.pivot 15 (.pivot 1 (.pivot 8 (.leaf 6) (.pivot 19 (.leaf 127) (.leaf 38))) (.pivot 8 (.pivot 19 (.leaf 83) (.leaf 38)) (.leaf 1))) (.pivot 8 (.pivot 1 (.leaf 6) (.leaf 109)) (.leaf 130))))) (.pivot 0 (.pivot 7 (.leaf 5) (.pivot 1 (.pivot 8 (.leaf 6) (.pivot 15 (.pivot 19 (.leaf 127) (.leaf 38)) (.leaf 19))) (.pivot 8 (.pivot 15 (.pivot 19 (.leaf 83) (.leaf 38)) (.leaf 109)) (.leaf 107)))) (.leaf 35)))) (.pivot 17 (.pivot 1 (.pivot 8 (.pivot 15 (.leaf 29) (.pivot 5 (.leaf 39) (.pivot 19 (.leaf 121) (.leaf 38)))) (.pivot 14 (.pivot 7 (.pivot 0 (.leaf 45) (.pivot 15 (.leaf 29) (.pivot 9 (.pivot 2 (.leaf 112) (.pivot 19 (.leaf 119) (.pivot 5 (.leaf 118) (.leaf 38)))) (.pivot 16 (.pivot 5 (.leaf 118) (.pivot 19 (.leaf 119) (.leaf 38))) (.leaf 61))))) (.pivot 0 (.leaf 45) (.pivot 15 (.leaf 29) (.leaf 130)))) (.pivot 0 (.pivot 7 (.pivot 15 (.leaf 29) (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 19 (.leaf 116) (.pivot 5 (.leaf 13) (.leaf 38)))) (.pivot 16 (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 116) (.leaf 38))) (.leaf 61)))) (.pivot 15 (.leaf 29) (.leaf 19))) (.leaf 35)))) (.pivot 14 (.pivot 7 (.pivot 0 (.leaf 45) (.pivot 15 (.pivot 8 (.leaf 19) (.pivot 9 (.pivot 2 (.leaf 112) (.pivot 16 (.leaf 135) (.pivot 5 (.leaf 118) (.pivot 19 (.leaf 119) (.leaf 38))))) (.pivot 2 (.pivot 5 (.leaf 118) (.pivot 19 (.leaf 119) (.leaf 38))) (.leaf 2)))) (.leaf 109))) (.pivot 0 (.leaf 45) (.pivot 15 (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 60) (.pivot 16 (.leaf 61) (.pivot 5 (.leaf 55) (.pivot 19 (.leaf 83) (.leaf 38))))) (.pivot 2 (.pivot 5 (.leaf 55) (.pivot 19 (.leaf 83) (.leaf 38))) (.leaf 3))) (.leaf 1)) (.leaf 109)))) (.pivot 0 (.pivot 7 (.pivot 15 (.pivot 8 (.leaf 111) (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 140) (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 116) (.leaf 38))))) (.pivot 2 (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 116) (.leaf 38))) (.leaf 2)))) (.leaf 109)) (.pivot 8 (.pivot 15 (.pivot 9 (.pivot 2 (.leaf 60) (.pivot 19 (.leaf 83) (.pivot 5 (.leaf 55) (.leaf 38)))) (.pivot 16 (.pivot 5 (.leaf 55) (.pivot 19 (.leaf 83) (.leaf 38))) (.leaf 135))) (.leaf 109)) (.leaf 107))) (.leaf 35)))) (.pivot 8 (.pivot 0 (.pivot 1 (.pivot 5 (.leaf 39) (.pivot 7 (.leaf 1) (.pivot 14 (.pivot 19 (.leaf 40) (.leaf 38)) (.leaf 23)))) (.pivot 15 (.pivot 14 (.pivot 9 (.pivot 2 (.leaf 95) (.pivot 7 (.leaf 19) (.pivot 16 (.leaf 61) (.pivot 5 (.leaf 82) (.pivot 19 (.leaf 83) (.leaf 38)))))) (.pivot 7 (.leaf 19) (.pivot 16 (.pivot 5 (.leaf 82) (.pivot 19 (.leaf 83) (.leaf 38))) (.leaf 51)))) (.pivot 7 (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 19 (.leaf 83) (.pivot 5 (.leaf 13) (.leaf 38)))) (.pivot 16 (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 83) (.leaf 38))) (.leaf 51))) (.leaf 23))) (.leaf 109))) (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 19) (.pivot 1 (.pivot 5 (.leaf 39) (.pivot 19 (.leaf 119) (.leaf 38))) (.leaf 109))) (.leaf 114)) (.leaf 35))) (.pivot 1 (.pivot 15 (.pivot 0 (.pivot 7 (.pivot 14 (.leaf 54) (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 19 (.leaf 126) (.pivot 5 (.leaf 13) (.leaf 38)))) (.pivot 16 (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 126) (.leaf 38))) (.leaf 51)))) (.pivot 14 (.leaf 54) (.leaf 23))) (.pivot 14 (.pivot 7 (.pivot 9 (.pivot 2 (.leaf 113) (.pivot 19 (.leaf 119) (.pivot 5 (.leaf 129) (.leaf 38)))) (.pivot 16 (.pivot 5 (.leaf 129) (.pivot 19 (.leaf 119) (.leaf 38))) (.leaf 51))) (.leaf 114)) (.leaf 35))) (.leaf 72)) (.leaf 115))))) (.pivot 17 (.pivot 10 (.pivot 14 (.pivot 7 (.leaf 23) (.pivot 0 (.pivot 1 (.pivot 8 (.leaf 46) (.pivot 9 (.pivot 2 (.leaf 76) (.pivot 5 (.leaf 79) (.pivot 19 (.leaf 80) (.leaf 38)))) (.pivot 15 (.leaf 54) (.pivot 16 (.pivot 5 (.leaf 79) (.pivot 19 (.leaf 80) (.leaf 38))) (.leaf 61))))) (.pivot 9 (.pivot 2 (.leaf 76) (.pivot 16 (.leaf 51) (.pivot 15 (.pivot 8 (.leaf 72) (.pivot 5 (.leaf 79) (.pivot 19 (.leaf 80) (.leaf 38)))) (.leaf 21)))) (.pivot 15 (.pivot 8 (.leaf 72) (.pivot 2 (.pivot 5 (.leaf 79) (.pivot 19 (.leaf 80) (.leaf 38))) (.leaf 2))) (.leaf 109)))) (.pivot 8 (.pivot 15 (.leaf 72) (.pivot 1 (.pivot 5 (.leaf 39) (.pivot 19 (.leaf 80) (.leaf 38))) (.leaf 109))) (.pivot 15 (.pivot 1 (.pivot 9 (.pivot 2 (.leaf 87) (.pivot 16 (.leaf 51) (.pivot 5 (.leaf 124) (.pivot 19 (.leaf 80) (.leaf 38))))) (.pivot 2 (.pivot 5 (.leaf 124) (.pivot 19 (.leaf 80) (.leaf 38))) (.leaf 3))) (.leaf 1)) (.leaf 130))))) (.pivot 15 (.pivot 8 (.leaf 72) (.pivot 0 (.pivot 7 (.pivot 1 (.leaf 110) (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 51) (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 80) (.leaf 38))))) (.pivot 2 (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 80) (.leaf 38))) (.leaf 2)))) (.pivot 1 (.pivot 9 (.pivot 2 (.leaf 87) (.pivot 19 (.leaf 80) (.pivot 5 (.leaf 124) (.leaf 38)))) (.pivot 16 (.pivot 5 (.leaf 124) (.pivot 19 (.leaf 80) (.leaf 38))) (.leaf 135))) (.leaf 107))) (.leaf 35))) (.pivot 0 (.pivot 1 (.pivot 8 (.pivot 5 (.leaf 39) (.pivot 19 (.leaf 80) (.leaf 38))) (.pivot 7 (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 19 (.leaf 80) (.pivot 5 (.leaf 13) (.leaf 38)))) (.pivot 16 (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 80) (.leaf 38))) (.leaf 61))) (.leaf 19))) (.leaf 109)) (.leaf 35)))) (.pivot 14 (.pivot 8 (.pivot 1 (.pivot 0 (.pivot 7 (.leaf 1) (.pivot 5 (.leaf 39) (.pivot 19 (.leaf 40) (.leaf 38)))) (.pivot 7 (.pivot 5 (.leaf 39) (.pivot 19 (.leaf 119) (.leaf 38))) (.leaf 5))) (.pivot 15 (.pivot 7 (.leaf 19) (.pivot 0 (.pivot 9 (.pivot 2 (.leaf 95) (.pivot 16 (.leaf 61) (.pivot 5 (.leaf 82) (.pivot 19 (.leaf 83) (.leaf 38))))) (.pivot 2 (.pivot 5 (.leaf 82) (.pivot 19 (.leaf 83) (.leaf 38))) (.leaf 4))) (.leaf 5))) (.leaf 109))) (.pivot 15 (.pivot 1 (.pivot 7 (.pivot 9 (.pivot 0 (.leaf 54) (.pivot 2 (.leaf 113) (.pivot 16 (.leaf 135) (.pivot 5 (.leaf 129) (.pivot 19 (.leaf 119) (.leaf 38)))))) (.pivot 0 (.leaf 54) (.pivot 2 (.pivot 5 (.leaf 129) (.pivot 19 (.leaf 119) (.leaf 38))) (.leaf 4)))) (.pivot 0 (.leaf 54) (.leaf 5))) (.leaf 6)) (.leaf 142))) (.pivot 0 (.pivot 7 (.pivot 1 (.pivot 8 (.leaf 1) (.pivot 15 (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 136) (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 126) (.leaf 38))))) (.pivot 2 (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 126) (.leaf 38))) (.leaf 4))) (.leaf 142))) (.pivot 15 (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 61) (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 83) (.leaf 38))))) (.pivot 2 (.pivot 5 (.leaf 13) (.pivot 19 (.leaf 83) (.leaf 38))) (.leaf 4))) (.leaf 6)) (.leaf 109))) (.leaf 108)) (.leaf 35)))) (.leaf 104))) 6144 262160 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000138
#print axioms forces_000002
#print axioms forces_000752
#print axioms forces_001352

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001941 : MaskForcesClause (m := 20) fixedMasks 2048 266256 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 8 (.pivot 15 (.pivot 3 (.pivot 0 (.pivot 1 (.leaf 6) (.pivot 14 (.leaf 26) (.pivot 9 (.pivot 16 (.leaf 61) (.pivot 2 (.leaf 4) (.pivot 7 (.leaf 5) (.leaf 134)))) (.pivot 16 (.pivot 2 (.leaf 90) (.leaf 37)) (.leaf 98))))) (.pivot 9 (.pivot 16 (.leaf 61) (.pivot 2 (.leaf 4) (.pivot 14 (.pivot 7 (.leaf 19) (.leaf 133)) (.leaf 18)))) (.pivot 2 (.pivot 16 (.leaf 90) (.leaf 98)) (.leaf 37)))) (.pivot 17 (.leaf 72) (.leaf 104))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 17 (.pivot 0 (.pivot 14 (.leaf 46) (.pivot 9 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 51) (.pivot 7 (.leaf 1) (.leaf 134)))) (.pivot 16 (.pivot 2 (.leaf 91) (.leaf 37)) (.leaf 98)))) (.pivot 9 (.pivot 16 (.leaf 51) (.pivot 14 (.pivot 7 (.leaf 23) (.leaf 133)) (.leaf 35))) (.pivot 14 (.pivot 7 (.leaf 23) (.leaf 133)) (.leaf 35)))) (.leaf 104))) (.leaf 109))) (.pivot 15 (.pivot 1 (.pivot 3 (.pivot 0 (.pivot 7 (.leaf 5) (.pivot 9 (.pivot 2 (.leaf 4) (.pivot 14 (.leaf 54) (.pivot 16 (.leaf 84) (.leaf 134)))) (.pivot 14 (.leaf 54) (.pivot 16 (.pivot 2 (.leaf 21) (.leaf 37)) (.leaf 98))))) (.pivot 9 (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 84) (.pivot 14 (.pivot 7 (.leaf 106) (.leaf 133)) (.leaf 18)))) (.pivot 14 (.pivot 7 (.leaf 106) (.leaf 133)) (.leaf 35)))) (.pivot 17 (.pivot 0 (.pivot 9 (.pivot 2 (.leaf 87) (.pivot 7 (.leaf 110) (.pivot 16 (.leaf 51) (.pivot 14 (.leaf 54) (.leaf 134))))) (.pivot 7 (.leaf 110) (.pivot 16 (.pivot 2 (.leaf 21) (.leaf 37)) (.leaf 98)))) (.pivot 9 (.pivot 7 (.pivot 14 (.leaf 23) (.leaf 35)) (.leaf 133)) (.pivot 14 (.pivot 7 (.leaf 23) (.leaf 133)) (.leaf 35)))) (.leaf 104))) (.leaf 67)) (.leaf 138))) (.pivot 3 (.pivot 17 (.pivot 8 (.pivot 0 (.pivot 1 (.pivot 7 (.leaf 1) (.pivot 9 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 66) (.pivot 14 (.leaf 45) (.leaf 134)))) (.pivot 14 (.leaf 45) (.pivot 16 (.pivot 2 (.leaf 22) (.leaf 37)) (.leaf 98))))) (.pivot 15 (.pivot 9 (.pivot 2 (.leaf 60) (.pivot 7 (.leaf 111) (.pivot 16 (.leaf 61) (.pivot 14 (.leaf 45) (.leaf 134))))) (.pivot 7 (.leaf 111) (.pivot 16 (.pivot 2 (.leaf 22) (.leaf 37)) (.leaf 98)))) (.leaf 109))) (.pivot 9 (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 66) (.pivot 14 (.pivot 7 (.leaf 102) (.leaf 133)) (.leaf 18)))) (.pivot 15 (.pivot 7 (.pivot 14 (.leaf 19) (.leaf 35)) (.leaf 133)) (.leaf 109))) (.pivot 14 (.pivot 7 (.pivot 1 (.leaf 102) (.pivot 15 (.leaf 19) (.leaf 109))) (.leaf 133)) (.leaf 35)))) (.pivot 1 (.pivot 15 (.leaf 29) (.leaf 138)) (.leaf 67))) (.leaf 94)) (.leaf 44))) 2048 266256 (by decide +kernel)
theorem forces_001351 : MaskForcesClause (m := 20) fixedMasks 2048 262160 := by
  exact mask_tree_join 12 forces_001352 forces_001941
theorem forces_000751 : MaskForcesClause (m := 20) fixedMasks 2048 16 := by
  exact mask_tree_join 18 forces_000752 forces_001351
theorem forces_000001 : MaskForcesClause (m := 20) fixedMasks 2048 0 := by
  exact mask_tree_join 4 forces_000002 forces_000751
theorem forces_002163 : MaskForcesClause (m := 20) fixedMasks 266256 2048 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 3 (.leaf 44) (.pivot 17 (.leaf 94) (.pivot 8 (.pivot 1 (.leaf 67) (.pivot 15 (.leaf 138) (.leaf 29))) (.pivot 0 (.pivot 9 (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 133) (.pivot 1 (.pivot 15 (.leaf 109) (.leaf 19)) (.leaf 102)))) (.pivot 1 (.pivot 15 (.leaf 109) (.pivot 7 (.leaf 133) (.pivot 14 (.leaf 35) (.leaf 19)))) (.pivot 2 (.pivot 16 (.pivot 14 (.leaf 18) (.pivot 7 (.leaf 133) (.leaf 102))) (.leaf 66)) (.leaf 2)))) (.pivot 1 (.pivot 15 (.leaf 109) (.pivot 9 (.pivot 7 (.pivot 16 (.leaf 98) (.pivot 2 (.leaf 37) (.leaf 22))) (.leaf 111)) (.pivot 2 (.pivot 7 (.pivot 16 (.pivot 14 (.leaf 134) (.leaf 45)) (.leaf 61)) (.leaf 111)) (.leaf 60)))) (.pivot 7 (.pivot 9 (.pivot 14 (.pivot 16 (.leaf 98) (.pivot 2 (.leaf 37) (.leaf 22))) (.leaf 45)) (.pivot 2 (.pivot 16 (.pivot 14 (.leaf 134) (.leaf 45)) (.leaf 66)) (.leaf 2))) (.leaf 1))))))) (.pivot 8 (.pivot 15 (.leaf 138) (.pivot 1 (.leaf 67) (.pivot 3 (.pivot 17 (.leaf 104) (.pivot 0 (.pivot 9 (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 133) (.leaf 23))) (.pivot 7 (.leaf 133) (.pivot 14 (.leaf 35) (.leaf 23)))) (.pivot 9 (.pivot 7 (.pivot 16 (.leaf 98) (.pivot 2 (.leaf 37) (.leaf 21))) (.leaf 110)) (.pivot 2 (.pivot 7 (.pivot 16 (.pivot 14 (.leaf 134) (.leaf 54)) (.leaf 51)) (.leaf 110)) (.leaf 87))))) (.pivot 0 (.pivot 9 (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 133) (.leaf 106))) (.pivot 2 (.pivot 16 (.pivot 14 (.leaf 18) (.pivot 7 (.leaf 133) (.leaf 106))) (.leaf 84)) (.leaf 4))) (.pivot 7 (.pivot 9 (.pivot 14 (.pivot 16 (.leaf 98) (.pivot 2 (.leaf 37) (.leaf 21))) (.leaf 54)) (.pivot 2 (.pivot 14 (.pivot 16 (.leaf 134) (.leaf 84)) (.leaf 54)) (.leaf 4))) (.leaf 5)))))) (.pivot 15 (.pivot 1 (.leaf 109) (.pivot 3 (.pivot 17 (.leaf 104) (.pivot 0 (.pivot 9 (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 133) (.leaf 23))) (.pivot 16 (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 133) (.leaf 23))) (.leaf 51))) (.pivot 14 (.pivot 9 (.pivot 16 (.leaf 98) (.pivot 2 (.leaf 37) (.leaf 91))) (.pivot 2 (.pivot 16 (.pivot 7 (.leaf 134) (.leaf 1)) (.leaf 51)) (.leaf 2))) (.leaf 46)))) (.leaf 6))) (.pivot 3 (.pivot 17 (.leaf 104) (.leaf 72)) (.pivot 0 (.pivot 9 (.pivot 2 (.leaf 37) (.pivot 16 (.leaf 98) (.leaf 90))) (.pivot 16 (.pivot 2 (.pivot 14 (.leaf 18) (.pivot 7 (.leaf 133) (.leaf 19))) (.leaf 4)) (.leaf 61))) (.pivot 1 (.pivot 14 (.pivot 9 (.pivot 16 (.leaf 98) (.pivot 2 (.leaf 37) (.leaf 90))) (.pivot 16 (.pivot 2 (.pivot 7 (.leaf 134) (.leaf 5)) (.leaf 4)) (.leaf 61))) (.leaf 26)) (.leaf 6))))))) 266256 2048 (by decide +kernel)

#print axioms forces_001941
#print axioms forces_001351
#print axioms forces_000751
#print axioms forces_000001
#print axioms forces_002163

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002382 : MaskForcesClause (m := 20) fixedMasks 262160 6144 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 17 (.leaf 104) (.pivot 10 (.pivot 14 (.pivot 0 (.leaf 35) (.pivot 7 (.leaf 108) (.pivot 1 (.pivot 15 (.leaf 109) (.pivot 8 (.leaf 6) (.pivot 9 (.pivot 2 (.leaf 4) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 13))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 13)) (.leaf 61)) (.leaf 3))))) (.pivot 8 (.pivot 15 (.leaf 142) (.pivot 9 (.pivot 2 (.leaf 4) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 126)) (.leaf 13))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 126)) (.leaf 13)) (.leaf 136)) (.leaf 3)))) (.leaf 1))))) (.pivot 8 (.pivot 15 (.leaf 142) (.pivot 1 (.leaf 6) (.pivot 7 (.pivot 0 (.leaf 5) (.leaf 54)) (.pivot 9 (.pivot 0 (.pivot 2 (.leaf 4) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 129))) (.leaf 54)) (.pivot 0 (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 129)) (.leaf 135)) (.leaf 113)) (.leaf 54)))))) (.pivot 1 (.pivot 15 (.leaf 109) (.pivot 7 (.pivot 0 (.leaf 5) (.pivot 9 (.pivot 2 (.leaf 4) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 82))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 82)) (.leaf 61)) (.leaf 95)))) (.leaf 19))) (.pivot 0 (.pivot 7 (.leaf 5) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 39))) (.pivot 7 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 40)) (.leaf 39)) (.leaf 1)))))) (.pivot 14 (.pivot 15 (.pivot 0 (.leaf 35) (.pivot 1 (.leaf 109) (.pivot 8 (.pivot 7 (.leaf 19) (.pivot 9 (.pivot 16 (.leaf 61) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 13))) (.pivot 2 (.pivot 19 (.pivot 5 (.leaf 38) (.leaf 13)) (.leaf 80)) (.leaf 3)))) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 39))))) (.pivot 8 (.pivot 0 (.leaf 35) (.pivot 7 (.pivot 1 (.leaf 107) (.pivot 9 (.pivot 16 (.leaf 135) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 124))) (.pivot 2 (.pivot 19 (.pivot 5 (.leaf 38) (.leaf 124)) (.leaf 80)) (.leaf 87)))) (.pivot 1 (.pivot 9 (.pivot 2 (.leaf 2) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 13))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 13)) (.leaf 51)) (.leaf 3))) (.leaf 110)))) (.leaf 72))) (.pivot 7 (.pivot 0 (.pivot 8 (.pivot 15 (.leaf 130) (.pivot 1 (.leaf 1) (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 124))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 124)) (.leaf 51)) (.leaf 87))))) (.pivot 15 (.pivot 1 (.leaf 109) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 39))) (.leaf 72))) (.pivot 1 (.pivot 9 (.pivot 15 (.leaf 109) (.pivot 8 (.pivot 2 (.leaf 2) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 79))) (.leaf 72))) (.pivot 2 (.pivot 16 (.pivot 15 (.leaf 21) (.pivot 8 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 79)) (.leaf 72))) (.leaf 51)) (.leaf 76))) (.pivot 8 (.pivot 9 (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 79))) (.leaf 54)) (.pivot 2 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 80)) (.leaf 79)) (.leaf 76))) (.leaf 46)))) (.leaf 23))))) (.pivot 10 (.pivot 17 (.pivot 8 (.pivot 1 (.leaf 115) (.pivot 15 (.leaf 72) (.pivot 0 (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 114) (.pivot 9 (.pivot 16 (.leaf 51) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 129))) (.pivot 2 (.pivot 19 (.pivot 5 (.leaf 38) (.leaf 129)) (.leaf 119)) (.leaf 113))))) (.pivot 7 (.pivot 14 (.leaf 23) (.leaf 54)) (.pivot 14 (.pivot 9 (.pivot 16 (.leaf 51) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 126)) (.leaf 13))) (.pivot 2 (.pivot 19 (.pivot 5 (.leaf 38) (.leaf 13)) (.leaf 126)) (.leaf 3))) (.leaf 54)))))) (.pivot 0 (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 114) (.pivot 15 (.pivot 1 (.leaf 109) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 39))) (.leaf 19)))) (.pivot 1 (.pivot 15 (.leaf 109) (.pivot 14 (.pivot 7 (.leaf 23) (.pivot 9 (.pivot 16 (.leaf 51) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 13))) (.pivot 2 (.pivot 19 (.pivot 5 (.leaf 38) (.leaf 13)) (.leaf 83)) (.leaf 3)))) (.pivot 9 (.pivot 7 (.pivot 16 (.leaf 51) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 82))) (.leaf 19)) (.pivot 2 (.pivot 7 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 82)) (.leaf 61)) (.leaf 19)) (.leaf 95))))) (.pivot 5 (.pivot 7 (.pivot 14 (.leaf 23) (.pivot 19 (.leaf 38) (.leaf 40))) (.leaf 1)) (.leaf 39))))) (.pivot 1 (.pivot 14 (.pivot 0 (.leaf 35) (.pivot 7 (.pivot 8 (.leaf 107) (.pivot 15 (.leaf 109) (.pivot 9 (.pivot 16 (.leaf 135) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 55))) (.pivot 2 (.pivot 19 (.pivot 5 (.leaf 38) (.leaf 55)) (.leaf 83)) (.leaf 60))))) (.pivot 15 (.leaf 109) (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 2) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 116)) (.leaf 13))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 116)) (.leaf 13)) (.leaf 140)) (.leaf 3))) (.leaf 111))))) (.pivot 7 (.pivot 0 (.pivot 15 (.leaf 109) (.pivot 8 (.leaf 1) (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 55))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 83)) (.leaf 55)) (.leaf 61)) (.leaf 60))))) (.leaf 45)) (.pivot 0 (.pivot 15 (.leaf 109) (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 2) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 118))) (.pivot 2 (.pivot 16 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 118)) (.leaf 135)) (.leaf 112))) (.leaf 19))) (.leaf 45)))) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 35) (.pivot 7 (.pivot 15 (.leaf 19) (.leaf 29)) (.pivot 15 (.pivot 9 (.pivot 16 (.leaf 61) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 116)) (.leaf 13))) (.pivot 2 (.pivot 19 (.pivot 5 (.leaf 38) (.leaf 13)) (.leaf 116)) (.leaf 3))) (.leaf 29)))) (.pivot 7 (.pivot 0 (.pivot 15 (.leaf 130) (.leaf 29)) (.leaf 45)) (.pivot 0 (.pivot 15 (.pivot 9 (.pivot 16 (.leaf 61) (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 118))) (.pivot 2 (.pivot 19 (.pivot 5 (.leaf 38) (.leaf 118)) (.leaf 119)) (.leaf 112))) (.leaf 29)) (.leaf 45)))) (.pivot 15 (.pivot 5 (.pivot 19 (.leaf 38) (.leaf 121)) (.leaf 39)) (.leaf 29))))) (.pivot 5 (.pivot 14 (.pivot 0 (.leaf 35) (.pivot 7 (.pivot 1 (.pivot 8 (.leaf 107) (.pivot 15 (.leaf 109) (.pivot 19 (.leaf 38) (.leaf 83)))) (.pivot 8 (.pivot 15 (.leaf 19) (.pivot 19 (.leaf 38) (.leaf 127))) (.leaf 6))) (.leaf 5))) (.pivot 0 (.pivot 7 (.pivot 15 (.pivot 8 (.leaf 130) (.pivot 1 (.leaf 109) (.leaf 6))) (.pivot 1 (.pivot 8 (.leaf 1) (.pivot 19 (.leaf 38) (.leaf 83))) (.pivot 8 (.pivot 19 (.leaf 38) (.leaf 127)) (.leaf 6)))) (.pivot 15 (.pivot 17 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 23)) (.pivot 1 (.pivot 19 (.leaf 38) (.leaf 119)) (.leaf 106)))) (.pivot 7 (.pivot 19 (.leaf 38) (.leaf 77)) (.leaf 5)))) (.leaf 7)))) 262160 6144 (by decide +kernel)
theorem forces_002162 : MaskForcesClause (m := 20) fixedMasks 262160 2048 := by
  exact mask_tree_join 12 forces_002163 forces_002382
theorem forces_002971 : MaskForcesClause (m := 20) fixedMasks 16 264192 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 8 (.pivot 9 (.pivot 7 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 1 (.leaf 1) (.pivot 16 (.pivot 15 (.leaf 61) (.pivot 17 (.leaf 51) (.leaf 29))) (.pivot 2 (.leaf 3) (.pivot 15 (.pivot 17 (.leaf 72) (.leaf 22)) (.leaf 21)))))) (.pivot 14 (.pivot 15 (.leaf 19) (.pivot 16 (.leaf 135) (.pivot 3 (.pivot 1 (.leaf 6) (.pivot 2 (.leaf 4) (.leaf 21))) (.pivot 17 (.leaf 23) (.pivot 1 (.pivot 2 (.leaf 2) (.leaf 22)) (.leaf 29)))))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 2 (.leaf 2) (.pivot 16 (.pivot 17 (.leaf 51) (.leaf 45)) (.leaf 18)))) (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 17 (.leaf 72) (.leaf 45))) (.leaf 18))) (.leaf 54))))) (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 1 (.leaf 6) (.pivot 2 (.leaf 4) (.pivot 15 (.leaf 26) (.pivot 16 (.leaf 73) (.leaf 21))))) (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 32) (.pivot 17 (.leaf 46) (.leaf 22)))) (.pivot 15 (.pivot 2 (.leaf 95) (.pivot 16 (.leaf 61) (.pivot 17 (.leaf 72) (.leaf 22)))) (.pivot 17 (.pivot 2 (.leaf 76) (.pivot 16 (.leaf 51) (.leaf 21))) (.leaf 29))))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 17 (.pivot 16 (.leaf 51) (.pivot 2 (.leaf 2) (.leaf 141))) (.leaf 122))) (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 17 (.leaf 72) (.leaf 122))) (.leaf 141))) (.leaf 123)))) (.leaf 28))) (.pivot 7 (.pivot 16 (.pivot 2 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 1 (.leaf 1) (.pivot 15 (.leaf 137) (.pivot 17 (.leaf 144) (.leaf 29))))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 14 (.leaf 131) (.pivot 17 (.leaf 91) (.leaf 45)))) (.pivot 14 (.pivot 3 (.leaf 132) (.pivot 15 (.leaf 19) (.pivot 17 (.leaf 23) (.leaf 29)))) (.pivot 15 (.pivot 3 (.leaf 90) (.pivot 17 (.leaf 72) (.leaf 45))) (.leaf 54))))) (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 17 (.pivot 1 (.leaf 1) (.pivot 15 (.leaf 72) (.leaf 99))) (.leaf 33))) (.pivot 14 (.pivot 15 (.leaf 19) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 23) (.leaf 33))) (.leaf 99))) (.leaf 64)))) (.leaf 49)) (.pivot 16 (.pivot 2 (.pivot 14 (.pivot 3 (.pivot 1 (.leaf 6) (.pivot 0 (.leaf 18) (.pivot 15 (.leaf 90) (.leaf 123)))) (.pivot 0 (.leaf 18) (.pivot 17 (.pivot 1 (.leaf 91) (.pivot 15 (.leaf 72) (.leaf 123))) (.leaf 122)))) (.leaf 28)) (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 1 (.leaf 6) (.pivot 15 (.leaf 26) (.leaf 99))) (.pivot 17 (.pivot 1 (.leaf 46) (.pivot 15 (.leaf 72) (.leaf 99))) (.leaf 33))) (.leaf 3)) (.leaf 28))) (.leaf 49)))) (.pivot 15 (.pivot 1 (.pivot 9 (.pivot 7 (.pivot 3 (.pivot 14 (.leaf 106) (.pivot 16 (.leaf 84) (.pivot 0 (.leaf 5) (.pivot 2 (.leaf 4) (.leaf 18))))) (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 136) (.pivot 17 (.leaf 110) (.leaf 22)))) (.pivot 14 (.pivot 2 (.leaf 113) (.pivot 16 (.leaf 135) (.pivot 17 (.leaf 23) (.leaf 22)))) (.pivot 17 (.pivot 2 (.leaf 87) (.pivot 16 (.leaf 51) (.leaf 18))) (.leaf 45))))) (.pivot 14 (.pivot 3 (.pivot 2 (.leaf 4) (.pivot 0 (.leaf 54) (.pivot 16 (.leaf 84) (.leaf 141)))) (.pivot 0 (.leaf 54) (.pivot 17 (.pivot 2 (.leaf 87) (.pivot 16 (.leaf 51) (.leaf 141))) (.leaf 122)))) (.leaf 28))) (.pivot 16 (.pivot 2 (.leaf 21) (.pivot 14 (.pivot 3 (.pivot 0 (.leaf 54) (.pivot 7 (.leaf 106) (.leaf 3))) (.pivot 17 (.pivot 7 (.leaf 23) (.pivot 0 (.leaf 54) (.leaf 3))) (.leaf 33))) (.pivot 0 (.pivot 7 (.pivot 3 (.leaf 5) (.pivot 17 (.leaf 110) (.leaf 33))) (.leaf 28)) (.leaf 64)))) (.leaf 49))) (.pivot 9 (.pivot 7 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 17 (.pivot 16 (.leaf 51) (.pivot 2 (.leaf 3) (.leaf 75))) (.leaf 70))) (.pivot 14 (.pivot 16 (.leaf 135) (.pivot 17 (.leaf 23) (.pivot 3 (.pivot 2 (.leaf 4) (.leaf 75)) (.leaf 70)))) (.leaf 41))) (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 73) (.leaf 75))) (.pivot 17 (.pivot 2 (.leaf 76) (.pivot 16 (.leaf 51) (.leaf 75))) (.leaf 70))) (.leaf 1)) (.leaf 28))) (.pivot 16 (.pivot 2 (.pivot 14 (.pivot 3 (.pivot 0 (.leaf 18) (.pivot 7 (.leaf 132) (.leaf 1))) (.pivot 17 (.pivot 7 (.leaf 23) (.pivot 0 (.leaf 18) (.leaf 1))) (.leaf 70))) (.pivot 7 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 17 (.leaf 144) (.leaf 70))) (.leaf 41)) (.leaf 28))) (.leaf 2)) (.leaf 49)))) (.leaf 56))) (.pivot 17 (.pivot 3 (.pivot 9 (.pivot 8 (.pivot 7 (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 0 (.leaf 1) (.pivot 14 (.leaf 102) (.pivot 16 (.leaf 66) (.leaf 18))))) (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 15 (.leaf 111) (.pivot 16 (.leaf 140) (.leaf 21)))) (.pivot 14 (.pivot 2 (.leaf 112) (.pivot 15 (.leaf 19) (.pivot 16 (.leaf 135) (.leaf 21)))) (.pivot 15 (.pivot 2 (.leaf 60) (.pivot 16 (.leaf 61) (.leaf 18))) (.leaf 54))))) (.pivot 14 (.pivot 1 (.pivot 2 (.leaf 2) (.pivot 0 (.leaf 45) (.pivot 16 (.leaf 66) (.leaf 141)))) (.pivot 0 (.leaf 45) (.pivot 15 (.pivot 2 (.leaf 60) (.pivot 16 (.leaf 61) (.leaf 141))) (.leaf 123)))) (.leaf 28))) (.pivot 15 (.pivot 1 (.leaf 29) (.pivot 14 (.pivot 0 (.leaf 45) (.pivot 7 (.pivot 2 (.leaf 112) (.pivot 16 (.leaf 135) (.leaf 75))) (.leaf 1))) (.pivot 7 (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 140) (.leaf 75))) (.leaf 41)) (.leaf 28)))) (.leaf 56))) (.pivot 16 (.pivot 2 (.leaf 22) (.pivot 14 (.pivot 15 (.pivot 1 (.leaf 29) (.pivot 8 (.pivot 7 (.leaf 19) (.pivot 0 (.leaf 45) (.leaf 3))) (.leaf 2))) (.pivot 8 (.pivot 1 (.pivot 7 (.leaf 102) (.pivot 0 (.leaf 45) (.leaf 3))) (.leaf 99)) (.leaf 56))) (.pivot 0 (.pivot 7 (.pivot 8 (.pivot 1 (.leaf 1) (.pivot 15 (.leaf 111) (.leaf 99))) (.pivot 15 (.pivot 1 (.leaf 29) (.leaf 2)) (.leaf 56))) (.leaf 28)) (.leaf 64)))) (.leaf 49))) (.pivot 14 (.pivot 15 (.pivot 16 (.pivot 9 (.pivot 8 (.leaf 61) (.pivot 1 (.pivot 7 (.leaf 135) (.pivot 0 (.leaf 54) (.leaf 5))) (.leaf 6))) (.pivot 2 (.pivot 1 (.leaf 21) (.pivot 8 (.pivot 7 (.leaf 19) (.pivot 0 (.leaf 18) (.leaf 5))) (.leaf 6))) (.leaf 4))) (.pivot 9 (.pivot 2 (.pivot 1 (.pivot 0 (.leaf 54) (.pivot 7 (.leaf 113) (.leaf 5))) (.pivot 8 (.pivot 0 (.leaf 95) (.pivot 7 (.leaf 19) (.leaf 5))) (.leaf 6))) (.leaf 48)) (.leaf 49))) (.pivot 1 (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 2) (.pivot 16 (.pivot 7 (.leaf 135) (.pivot 0 (.leaf 32) (.leaf 5))) (.leaf 48))) (.pivot 16 (.pivot 2 (.pivot 7 (.leaf 131) (.pivot 0 (.leaf 18) (.leaf 5))) (.leaf 4)) (.leaf 49))) (.leaf 56)) (.leaf 101))) (.pivot 0 (.pivot 7 (.pivot 8 (.pivot 9 (.pivot 1 (.leaf 1) (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 2 (.leaf 3) (.leaf 48))) (.leaf 101))) (.pivot 16 (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 15 (.leaf 137) (.leaf 101))) (.leaf 4)) (.leaf 49))) (.pivot 15 (.pivot 9 (.pivot 1 (.pivot 2 (.leaf 3) (.pivot 16 (.leaf 136) (.leaf 48))) (.leaf 6)) (.pivot 16 (.pivot 5 (.pivot 2 (.pivot 1 (.leaf 21) (.leaf 6)) (.leaf 4)) (.pivot 12 (.pivot 2 (.pivot 1 (.leaf 21) (.leaf 6)) (.leaf 4)) (.leaf 7))) (.leaf 49))) (.leaf 56))) (.leaf 28)) (.leaf 78)))) (.leaf 25))) 16 264192 (by decide +kernel)
theorem forces_002161 : MaskForcesClause (m := 20) fixedMasks 16 2048 := by
  exact mask_tree_join 18 forces_002162 forces_002971
theorem forces_003571 : MaskForcesClause (m := 20) fixedMasks 262144 2064 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 8 (.pivot 9 (.pivot 7 (.pivot 16 (.pivot 15 (.leaf 61) (.pivot 14 (.leaf 135) (.pivot 17 (.leaf 51) (.pivot 0 (.pivot 1 (.leaf 1) (.pivot 3 (.leaf 5) (.leaf 29))) (.pivot 1 (.pivot 3 (.leaf 6) (.leaf 45)) (.leaf 54)))))) (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 2 (.leaf 3) (.pivot 17 (.pivot 15 (.leaf 72) (.pivot 1 (.leaf 1) (.leaf 21))) (.leaf 22)))) (.pivot 15 (.pivot 17 (.leaf 72) (.pivot 14 (.leaf 19) (.pivot 3 (.pivot 2 (.leaf 4) (.leaf 18)) (.leaf 45)))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 2 (.leaf 2) (.pivot 17 (.pivot 14 (.leaf 23) (.leaf 18)) (.leaf 22)))) (.pivot 14 (.pivot 17 (.leaf 23) (.pivot 3 (.pivot 2 (.leaf 4) (.leaf 21)) (.leaf 29))) (.leaf 54)))))) (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 14 (.pivot 0 (.pivot 3 (.leaf 26) (.pivot 2 (.leaf 95) (.pivot 17 (.leaf 72) (.leaf 22)))) (.leaf 117)) (.pivot 2 (.pivot 17 (.leaf 72) (.pivot 3 (.leaf 4) (.leaf 120))) (.leaf 20)))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 14 (.pivot 0 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 32) (.pivot 17 (.leaf 46) (.leaf 22)))) (.leaf 117)) (.pivot 17 (.pivot 16 (.leaf 51) (.pivot 2 (.leaf 2) (.leaf 20))) (.leaf 120)))) (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 73) (.leaf 21))) (.pivot 17 (.pivot 2 (.leaf 76) (.pivot 16 (.leaf 51) (.leaf 21))) (.leaf 29))) (.leaf 117)) (.leaf 128))))) (.pivot 7 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 17 (.pivot 15 (.leaf 72) (.pivot 2 (.pivot 16 (.leaf 144) (.pivot 1 (.leaf 1) (.leaf 139))) (.leaf 15))) (.pivot 16 (.pivot 2 (.pivot 15 (.leaf 137) (.pivot 1 (.leaf 1) (.leaf 29))) (.leaf 15)) (.leaf 52)))) (.pivot 14 (.pivot 15 (.leaf 19) (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 131) (.pivot 3 (.leaf 132) (.pivot 17 (.leaf 23) (.leaf 29)))) (.pivot 17 (.leaf 23) (.pivot 1 (.pivot 3 (.leaf 6) (.leaf 52)) (.leaf 139)))) (.leaf 15))) (.pivot 16 (.pivot 2 (.pivot 15 (.pivot 3 (.leaf 90) (.pivot 17 (.leaf 72) (.leaf 45))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 91) (.leaf 45))) (.leaf 54))) (.leaf 15)) (.leaf 68)))) (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 15 (.leaf 26) (.pivot 12 (.leaf 96) (.pivot 2 (.pivot 16 (.leaf 18) (.pivot 1 (.leaf 6) (.leaf 139))) (.leaf 15)))) (.pivot 2 (.pivot 16 (.leaf 18) (.pivot 17 (.pivot 15 (.leaf 72) (.pivot 1 (.leaf 46) (.leaf 139))) (.leaf 52))) (.leaf 15))) (.leaf 117)) (.pivot 16 (.pivot 2 (.pivot 15 (.pivot 3 (.leaf 90) (.pivot 17 (.leaf 72) (.leaf 120))) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 91) (.leaf 120))) (.leaf 128))) (.leaf 15)) (.leaf 135))))) (.pivot 9 (.pivot 7 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 17 (.pivot 16 (.leaf 51) (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 15 (.leaf 110) (.leaf 71)) (.leaf 36)))) (.pivot 1 (.pivot 15 (.pivot 16 (.leaf 136) (.pivot 2 (.leaf 3) (.leaf 22))) (.leaf 53)) (.leaf 36)))) (.pivot 14 (.pivot 16 (.leaf 135) (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 106) (.pivot 17 (.leaf 23) (.pivot 2 (.leaf 113) (.leaf 22)))) (.pivot 17 (.leaf 23) (.pivot 3 (.pivot 2 (.leaf 4) (.leaf 71)) (.leaf 53)))) (.leaf 36))) (.pivot 15 (.pivot 1 (.pivot 16 (.pivot 3 (.leaf 84) (.pivot 17 (.leaf 51) (.leaf 45))) (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 17 (.leaf 87) (.leaf 45))) (.leaf 18))) (.leaf 36)) (.leaf 88)))) (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 12 (.leaf 96) (.pivot 1 (.pivot 15 (.leaf 54) (.pivot 2 (.leaf 4) (.pivot 16 (.leaf 73) (.leaf 71)))) (.leaf 36))) (.pivot 17 (.pivot 2 (.leaf 76) (.pivot 16 (.leaf 51) (.pivot 1 (.pivot 15 (.leaf 54) (.leaf 71)) (.leaf 36)))) (.pivot 1 (.pivot 15 (.leaf 54) (.leaf 53)) (.leaf 36)))) (.leaf 117)) (.pivot 15 (.pivot 1 (.pivot 16 (.pivot 3 (.leaf 84) (.pivot 17 (.leaf 51) (.leaf 120))) (.pivot 2 (.pivot 3 (.leaf 4) (.pivot 17 (.leaf 87) (.leaf 120))) (.leaf 20))) (.leaf 36)) (.leaf 19)))) (.pivot 1 (.pivot 15 (.pivot 2 (.pivot 16 (.leaf 21) (.pivot 14 (.pivot 0 (.leaf 54) (.pivot 7 (.pivot 3 (.leaf 106) (.pivot 17 (.leaf 23) (.leaf 52))) (.leaf 117))) (.pivot 7 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 17 (.leaf 110) (.leaf 52))) (.leaf 68)) (.leaf 135)))) (.leaf 15)) (.pivot 16 (.pivot 2 (.pivot 14 (.pivot 0 (.leaf 18) (.pivot 7 (.pivot 3 (.leaf 132) (.pivot 17 (.leaf 23) (.leaf 53))) (.leaf 117))) (.pivot 7 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 17 (.leaf 144) (.leaf 53))) (.leaf 88)) (.leaf 19))) (.leaf 15)) (.leaf 61))) (.leaf 36)))) (.pivot 3 (.pivot 17 (.pivot 9 (.pivot 8 (.pivot 7 (.pivot 16 (.pivot 2 (.leaf 22) (.pivot 1 (.leaf 66) (.pivot 15 (.leaf 61) (.pivot 0 (.leaf 140) (.pivot 14 (.leaf 135) (.leaf 54)))))) (.pivot 15 (.pivot 14 (.leaf 19) (.pivot 2 (.leaf 60) (.pivot 0 (.leaf 111) (.leaf 18)))) (.pivot 1 (.pivot 0 (.leaf 1) (.pivot 2 (.leaf 2) (.pivot 14 (.leaf 102) (.leaf 18)))) (.pivot 2 (.pivot 0 (.leaf 3) (.pivot 14 (.leaf 112) (.leaf 54))) (.leaf 21))))) (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 2 (.leaf 60) (.pivot 14 (.pivot 0 (.leaf 45) (.leaf 117)) (.leaf 20)))) (.pivot 1 (.pivot 16 (.leaf 66) (.pivot 0 (.pivot 14 (.leaf 45) (.pivot 2 (.leaf 2) (.leaf 20))) (.leaf 117))) (.pivot 14 (.pivot 0 (.leaf 45) (.leaf 117)) (.leaf 128))))) (.pivot 1 (.pivot 15 (.leaf 29) (.pivot 14 (.pivot 0 (.leaf 45) (.pivot 7 (.pivot 16 (.leaf 135) (.pivot 2 (.leaf 112) (.leaf 71))) (.leaf 117))) (.pivot 7 (.pivot 0 (.pivot 16 (.leaf 140) (.pivot 2 (.leaf 3) (.leaf 71))) (.leaf 88)) (.leaf 19)))) (.leaf 36))) (.pivot 2 (.pivot 16 (.leaf 22) (.pivot 14 (.pivot 15 (.pivot 0 (.leaf 45) (.pivot 8 (.pivot 7 (.leaf 19) (.leaf 117)) (.pivot 1 (.leaf 29) (.leaf 36)))) (.pivot 8 (.pivot 1 (.pivot 0 (.leaf 45) (.pivot 7 (.leaf 102) (.leaf 117))) (.leaf 139)) (.leaf 61))) (.pivot 15 (.pivot 7 (.pivot 8 (.pivot 0 (.leaf 111) (.leaf 68)) (.pivot 1 (.leaf 29) (.leaf 36))) (.leaf 135)) (.pivot 8 (.pivot 7 (.pivot 0 (.pivot 1 (.leaf 1) (.leaf 139)) (.leaf 68)) (.leaf 135)) (.leaf 61))))) (.leaf 15))) (.pivot 14 (.pivot 15 (.pivot 9 (.pivot 8 (.pivot 16 (.leaf 61) (.pivot 2 (.pivot 0 (.leaf 95) (.pivot 7 (.leaf 19) (.leaf 117))) (.leaf 24))) (.pivot 1 (.pivot 0 (.leaf 54) (.pivot 7 (.pivot 16 (.leaf 135) (.pivot 2 (.leaf 113) (.leaf 24))) (.leaf 117))) (.leaf 36))) (.pivot 2 (.pivot 16 (.pivot 0 (.leaf 18) (.pivot 8 (.pivot 7 (.leaf 19) (.leaf 117)) (.pivot 1 (.leaf 21) (.leaf 36)))) (.leaf 51)) (.leaf 15))) (.pivot 1 (.pivot 8 (.pivot 9 (.pivot 16 (.pivot 0 (.leaf 32) (.pivot 7 (.leaf 135) (.leaf 117))) (.pivot 2 (.leaf 2) (.leaf 24))) (.pivot 2 (.pivot 16 (.pivot 0 (.leaf 18) (.pivot 7 (.leaf 131) (.leaf 117))) (.leaf 51)) (.leaf 15))) (.leaf 72)) (.leaf 125))) (.pivot 0 (.pivot 7 (.pivot 8 (.pivot 9 (.pivot 1 (.leaf 1) (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 2 (.leaf 3) (.leaf 24))) (.leaf 125))) (.pivot 16 (.pivot 2 (.pivot 15 (.leaf 137) (.pivot 1 (.leaf 1) (.leaf 125))) (.leaf 15)) (.leaf 51))) (.pivot 15 (.pivot 9 (.pivot 1 (.pivot 16 (.leaf 136) (.pivot 2 (.leaf 3) (.leaf 24))) (.leaf 36)) (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 21) (.leaf 36)) (.leaf 51)) (.leaf 15))) (.leaf 72))) (.leaf 23)) (.leaf 81)))) (.leaf 10))) 262144 2064 (by decide +kernel)

#print axioms forces_002382
#print axioms forces_002162
#print axioms forces_002971
#print axioms forces_002161
#print axioms forces_003571

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_004184 : MaskForcesClause (m := 20) fixedMasks 0 264208 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 8 (.pivot 9 (.pivot 7 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 1 (.leaf 1) (.pivot 15 (.pivot 17 (.leaf 72) (.leaf 104)) (.leaf 109)))) (.pivot 14 (.pivot 15 (.leaf 19) (.pivot 1 (.pivot 3 (.leaf 6) (.pivot 17 (.leaf 23) (.leaf 104))) (.leaf 109))) (.leaf 35))) (.pivot 14 (.pivot 0 (.pivot 3 (.pivot 1 (.leaf 6) (.pivot 15 (.leaf 26) (.leaf 109))) (.pivot 17 (.pivot 1 (.leaf 46) (.pivot 15 (.leaf 72) (.leaf 109))) (.leaf 104))) (.leaf 117)) (.leaf 28))) (.pivot 7 (.pivot 16 (.pivot 2 (.pivot 0 (.pivot 3 (.leaf 5) (.pivot 1 (.leaf 1) (.pivot 15 (.leaf 137) (.leaf 109)))) (.pivot 14 (.pivot 1 (.leaf 131) (.pivot 15 (.leaf 19) (.leaf 109))) (.leaf 35))) (.leaf 15)) (.leaf 49)) (.pivot 14 (.pivot 0 (.pivot 16 (.pivot 2 (.leaf 18) (.leaf 15)) (.leaf 49)) (.leaf 117)) (.leaf 28)))) (.pivot 15 (.pivot 1 (.pivot 9 (.pivot 7 (.pivot 3 (.pivot 14 (.leaf 106) (.pivot 0 (.leaf 5) (.leaf 35))) (.pivot 17 (.pivot 0 (.leaf 110) (.pivot 14 (.leaf 23) (.leaf 35))) (.leaf 104))) (.pivot 14 (.pivot 0 (.leaf 54) (.leaf 117)) (.leaf 28))) (.pivot 16 (.pivot 2 (.leaf 21) (.leaf 15)) (.leaf 49))) (.leaf 36)) (.leaf 56))) (.pivot 3 (.pivot 17 (.pivot 8 (.pivot 9 (.pivot 7 (.pivot 1 (.pivot 14 (.leaf 102) (.pivot 0 (.leaf 1) (.leaf 35))) (.pivot 15 (.pivot 0 (.leaf 111) (.pivot 14 (.leaf 19) (.leaf 35))) (.leaf 109))) (.pivot 14 (.pivot 0 (.leaf 45) (.leaf 117)) (.leaf 28))) (.pivot 16 (.pivot 2 (.leaf 22) (.leaf 15)) (.leaf 49))) (.pivot 15 (.pivot 1 (.leaf 29) (.leaf 36)) (.leaf 56))) (.leaf 25)) (.leaf 10))) 0 264208 (by decide +kernel)
theorem forces_003570 : MaskForcesClause (m := 20) fixedMasks 0 2064 := by
  exact mask_tree_join 18 forces_003571 forces_004184
theorem forces_002160 : MaskForcesClause (m := 20) fixedMasks 0 2048 := by
  exact mask_tree_join 4 forces_002161 forces_003570
theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 11 forces_000001 forces_002160

#print axioms forces_004184
#print axioms forces_003570
#print axioms forces_002160
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1536, 1792, 1792, 1792, 1792, 1920, 1920, 1536, 0, 0, 0]

def facets : List Nat := [258, 260, 264, 272, 288, 320, 513, 514, 516, 520, 528, 672, 704, 1025, 1026, 1028, 1032, 1040, 1184, 1216]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[160, 576, 640, 1088, 1152], [258], [260], [264], [272], [513], [514], [528], [520], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6192, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨387, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨774, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨645, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1548, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨1161, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨1290, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨7208, ⟨[(5,7), (6,7), (4,8), (6,8), (4,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨526384, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨527400, ⟨[(5,7), (6,7), (4,8), (6,8), (4,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨3096, ⟨[(4,8), (5,8), (4,9), (5,9)], [272]⟩⟩,
  .edge ⟨24768, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨25673, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨4257, ⟨[(1,8), (6,8), (1,9), (6,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨41280, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨2580, ⟨[(3,8), (5,8), (3,9), (5,9)], [264]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25157, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨74304, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨81925, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨49536, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨84116, ⟨[(3,8), (5,8), (1,9), (5,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨98310, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨196620, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨148608, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199700, ⟨[(3,8), (5,8), (4,9), (5,9), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨396288, ⟨[(4,9), (5,9), (4,10), (5,10)], [528]⟩⟩,
  .edge ⟨50441, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨608420, ⟨[(5,7), (6,7), (3,8), (6,8), (1,9), (5,9), (1,10), (3,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨280704, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨163850, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨139852, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [264]⟩⟩,
  .edge ⟨526884, ⟨[(5,7), (6,7), (3,8), (6,8), (3,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82691, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨395788, ⟨[(3,8), (4,8), (3,9), (5,9), (4,10), (5,10)], [264]⟩⟩,
  .edge ⟨266288, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨278545, ⟨[(1,8), (5,8), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨2322, ⟨[(2,8), (5,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨266772, ⟨[(5,7), (6,7), (3,8), (5,8), (3,9), (6,9)], [264]⟩⟩,
  .edge ⟨786480, ⟨[(5,7), (6,7), (5,8), (6,8)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨6434, ⟨[(5,7), (6,7), (2,8), (6,8), (2,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨542979, ⟨[(5,7), (6,7), (1,8), (2,8), (2,9), (5,9), (1,10), (6,10)], [258]⟩⟩,
  .edge ⟨280835, ⟨[(1,8), (2,8), (2,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨340052, ⟨[(5,7), (6,7), (3,8), (5,8), (0,9), (6,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨463892, ⟨[(5,7), (6,7), (3,8), (5,8), (4,9), (6,9), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨267288, ⟨[(5,7), (6,7), (4,8), (5,8), (4,9), (6,9)], [272]⟩⟩,
  .edge ⟨147465, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨148739, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨74828, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330764, ⟨[(3,8), (4,8), (4,9), (5,9), (3,10), (5,10)], [264]⟩⟩,
  .edge ⟨330240, ⟨[(3,9), (5,9), (3,10), (5,10)], [520]⟩⟩,
  .edge ⟨463384, ⟨[(5,7), (6,7), (4,8), (5,8), (3,9), (6,9), (3,10), (4,10)], [272]⟩⟩,
  .edge ⟨198144, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨199192, ⟨[(4,8), (5,8), (3,9), (5,9), (3,10), (4,10)], [272]⟩⟩,
  .edge ⟨166168, ⟨[(4,8), (5,8), (2,9), (5,9), (2,10), (4,10)], [272]⟩⟩,
  .edge ⟨49155, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨170280, ⟨[(5,7), (6,7), (4,8), (6,8), (2,9), (5,9), (2,10), (4,10)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297216, ⟨[(2,9), (5,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨430360, ⟨[(5,7), (6,7), (4,8), (5,8), (2,9), (6,9), (2,10), (4,10)], [272]⟩⟩,
  .edge ⟨88609, ⟨[(5,7), (6,7), (1,8), (6,8), (3,9), (5,9), (1,10), (3,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨592384, ⟨[(5,7), (6,7), (3,9), (5,9), (3,10), (6,10)], [520]⟩⟩,
  .edge ⟨164620, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [264]⟩⟩,
  .edge ⟨99072, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨543237, ⟨[(5,7), (6,7), (1,8), (3,8), (3,9), (5,9), (1,10), (6,10)], [258]⟩⟩,
  .edge ⟨6692, ⟨[(5,7), (6,7), (3,8), (6,8), (3,9), (5,9)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨281093, ⟨[(1,8), (3,8), (3,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨4386, ⟨[(2,8), (6,8), (2,9), (6,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨197386, ⟨[(2,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨266514, ⟨[(5,7), (6,7), (2,8), (5,8), (2,9), (6,9)], [260]⟩⟩,
  .edge ⟨84497, ⟨[(1,8), (5,8), (3,9), (5,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨139594, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨395530, ⟨[(2,8), (4,8), (2,9), (5,9), (4,10), (5,10)], [260]⟩⟩,
  .edge ⟨100628, ⟨[(3,8), (5,8), (2,9), (5,9), (2,10), (3,10)], [264]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165120, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨83465, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨74054, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨329990, ⟨[(2,8), (3,8), (2,9), (5,9), (3,10), (5,10)], [260]⟩⟩,
  .edge ⟨148997, ⟨[(1,8), (3,8), (3,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨543753, ⟨[(5,7), (6,7), (1,8), (4,8), (4,9), (5,9), (1,10), (6,10)], [258]⟩⟩,
  .edge ⟨281609, ⟨[(1,8), (4,8), (4,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨154657, ⟨[(5,7), (6,7), (1,8), (6,8), (4,9), (5,9), (1,10), (4,10)], [160, 576, 640, 1088, 1152]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨658432, ⟨[(5,7), (6,7), (4,9), (5,9), (4,10), (6,10)], [528]⟩⟩,
  .edge ⟨150545, ⟨[(1,8), (5,8), (4,9), (5,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨55585, ⟨[(5,7), (6,7), (1,8), (6,8), (2,9), (5,9), (1,10), (2,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨559360, ⟨[(5,7), (6,7), (2,9), (5,9), (2,10), (6,10)], [516]⟩⟩,
  .edge ⟨99850, ⟨[(2,8), (4,8), (3,9), (4,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨365074, ⟨[(5,7), (6,7), (2,8), (5,8), (3,9), (6,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨41542, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨165382, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51473, ⟨[(1,8), (5,8), (2,9), (5,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨5160, ⟨[(4,8), (6,8), (4,9), (6,9)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨99596, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨197894, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨364820, ⟨[(5,7), (6,7), (3,8), (5,8), (2,9), (6,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨802849, ⟨[(5,7), (6,7), (1,8), (6,8), (1,10), (5,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨398336, ⟨[(5,7), (6,7), (4,9), (6,9), (4,10), (5,10)], [528]⟩⟩,
  .edge ⟨49925, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨283657, ⟨[(5,7), (6,7), (1,8), (4,8), (4,9), (6,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨283141, ⟨[(5,7), (6,7), (1,8), (3,8), (3,9), (6,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨332288, ⟨[(5,7), (6,7), (3,9), (6,9), (3,10), (5,10)], [520]⟩⟩,
  .edge ⟨297478, ⟨[(2,8), (3,8), (3,9), (5,9), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨42058, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨297994, ⟨[(2,8), (4,8), (4,9), (5,9), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨147850, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨413848, ⟨[(5,7), (6,7), (4,8), (5,8), (1,9), (6,9), (1,10), (4,10)], [272]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393240, ⟨[(4,8), (5,8), (4,10), (5,10)], [272]⟩⟩,
  .edge ⟨315538, ⟨[(5,7), (6,7), (2,8), (5,8), (1,9), (6,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨50314, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨278930, ⟨[(2,8), (5,8), (1,9), (2,9), (1,10), (5,10)], [260]⟩⟩,
  .edge ⟨279704, ⟨[(4,8), (5,8), (1,9), (4,9), (1,10), (5,10)], [272]⟩⟩,
  .edge ⟨294930, ⟨[(2,8), (5,8), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨164995, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨164233, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148108, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩,
  .edge ⟨49798, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨394385, ⟨[(1,8), (5,8), (1,9), (4,9), (4,10), (5,10)], [258]⟩⟩,
  .edge ⟨394514, ⟨[(2,8), (5,8), (2,9), (4,9), (4,10), (5,10)], [260]⟩⟩,
  .edge ⟨657545, ⟨[(5,7), (6,7), (1,8), (4,8), (1,9), (5,9), (4,10), (6,10)], [258]⟩⟩,
  .edge ⟨2193, ⟨[(1,8), (5,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨153768, ⟨[(5,7), (6,7), (4,8), (6,8), (1,9), (5,9), (1,10), (4,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨542848, ⟨[(5,7), (6,7), (1,9), (5,9), (1,10), (6,10)], [514]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149656, ⟨[(4,8), (5,8), (1,9), (5,9), (1,10), (4,10)], [272]⟩⟩,
  .edge ⟨657674, ⟨[(5,7), (6,7), (2,8), (4,8), (2,9), (5,9), (4,10), (6,10)], [260]⟩⟩,
  .edge ⟨395401, ⟨[(1,8), (4,8), (1,9), (5,9), (4,10), (5,10)], [258]⟩⟩,
  .edge ⟨297091, ⟨[(1,8), (2,8), (1,9), (5,9), (2,10), (5,10)], [258]⟩⟩,
  .edge ⟨171042, ⟨[(5,7), (6,7), (2,8), (6,8), (4,9), (5,9), (2,10), (4,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨166930, ⟨[(2,8), (5,8), (4,9), (5,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨559235, ⟨[(5,7), (6,7), (1,8), (2,8), (1,9), (5,9), (2,10), (6,10)], [258]⟩⟩,
  .edge ⟨560138, ⟨[(5,7), (6,7), (2,8), (4,8), (4,9), (5,9), (2,10), (6,10)], [260]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51346, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨55458, ⟨[(5,7), (6,7), (2,8), (6,8), (1,9), (5,9), (1,10), (2,10)], [160, 576, 640, 1088, 1152]⟩⟩,
  .edge ⟨295313, ⟨[(1,8), (5,8), (1,9), (2,9), (2,10), (5,10)], [258]⟩⟩,
  .edge ⟨82310, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨83084, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨266385, ⟨[(5,7), (6,7), (1,8), (5,8), (1,9), (6,9)], [258]⟩⟩,
  .edge ⟨348308, ⟨[(5,7), (6,7), (3,8), (5,8), (1,9), (6,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨82560, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98947, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨98693, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨299264, ⟨[(5,7), (6,7), (2,9), (6,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨100882, ⟨[(2,8), (5,8), (3,9), (5,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨197257, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨329861, ⟨[(1,8), (3,8), (1,9), (5,9), (3,10), (5,10)], [258]⟩⟩,
  .edge ⟨296216, ⟨[(4,8), (5,8), (2,9), (4,9), (2,10), (5,10)], [272]⟩⟩,
  .edge ⟨73925, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197765, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AhwXALvJACKlAAnVAAGHAAAUAAIjAAAyAAORAALfAABwAANDAABIAAA6AAUTAARhAABiAATFAAAeAAAsAAaPAAXdAAA4AAZBAADqAABaAAiDAAdfAADaAAhBAAgdAABGAAAmAADeAAmdAAlBAABGAAACAADMABFRAAqfAABwAAsDAABIAAyTAAvhAABiAAxFAAAeAAAqAA4PAA1dAAA4AA3BAADqAABsABAHAA7jAADQAA_BAA-dAABGAAAuAADcABEdABDBAABGAAAKAADUABjTABQPABJdAAA4ABLBAADqABNhAABiABPFAAAeAAAkABShAABiABUFAAAeABcBABXdAABGABbDABafAADaAAAmAAEGABiHABhDABgfAADaAAESAAACAAAKAB1PABmdAAA4ABoBAADqABwHABrjAADQABvDABufAADaAACQAABcAB0DABzfAADaAAA0AAAMACBBAB4dAABGACAfAB7DAADaAB_HAB-jAADQAAAuAAAMAAAmACJHACIDACFfAADaACHjAADQAACQAAACAAAKAF0VACNHAAAUADzjAC4dACRBAACiACTPAAAuAClRACWfAACQACeTACZFAAAeACbhAABmACdDAABIAAAqACgDAABIACkhACjFAAAwAAAGAAEQACvTACohAABmACqFAAAeACufACtDAAD6AAACAAESAC3DACyfAAD6AC2hAC1FAAAwAAAGAAB6AAACADQfAC7DAAD6AC9RAACQADHTADAFAAAeADChAABmADGBADFPAADqAAEGAAAkADLhADKFAAAwAAAEADPBADOPAADqAAEOAABAADeTADTFAAAeADVhAABmADdBADaRADZDAABIAAAqADcPAADqAAAmAAAkADqRADhDAABIADpBADkPAADqADohADnFAAAwAADiAAEOAABsADyhADtFAAAwADxBADwPAADqAAAmAAC-AAB6AEfTAD2FAAAeAEehAELdAECfAD7RAAB6AD9PAAEOAD_BAACIAEBDAAEWAAACAEEPAAEOAEIRAEHDAABIAAA6AEKBAACIAADeAEVfAEORAAB6AEQDAAEWAEUBAETPAADqAADMAABaAEdBAEaRAEZDAABIAAA6AEcPAADqAAAmAABaAAAsAE3RAEiDAABIAE2fAEtdAEmPAAAmAEoBAACwAEshAErFAACOAAAGAAEYAE1BAEwPAADqAE0hAEzFAACOAADgAAEOAABaAAA6AFRPAFIfAE_DAE8dAAEAAE-BAADqAABaAFHhAFCBAADqAFGdAFFFAAAoAAAEAABaAACEAFQhAFPFAFMdAAAoAFOBAADqAABaAAB4AAB6AFphAFifAFbDAFWFAAAqAFaBAFZdAABsAADgAAAGAFhBAFgFAFfdAAAkAADMAAAEAAACAFodAFnFAFmBAAAkAADeAAB4AAAmAFzFAFyDAFxfAFwBAFvdAABsAAEOAAEYAAB6AACEAAAsAISRAGnTAF4DAABIAGQfAF7hAAB6AF9FAAAeAGHdAGAPAAAmAGCBAACwAGGHAGFjAABqAAEgAAAKAGPBAGKPAADqAGOHAGNjAABqAAAuAAEIAAAkAGSFAAAeAGmhAGddAGWPAAEOAGYBAACIAGcHAGbjAABoAADcAAAKAGlBAGgPAADqAGkHAGjjAABoAAAuAADUAABsAAAqAHXPAG6dAGrfAAAmAGtDAABIAG1hAGwFAAAoAG0HAGzjAADwAACuAAAIAG5HAG4jAADwAABmAACoAG8BAADqAHMHAHDjAHADAABIAHCfAABqAABsAHLFAHKhAHHDAABIAHJfAACOAABsAABmAACYAHWZAHPDAABIAHVfAHUFAHThAACOAACSAAAIAABsAADAAH9BAHqdAHbfAACwAHdDAABIAHlhAHgFAAAkAHkHAHjjAABaAACuAAAIAHpHAHojAABaAABmAACoAH8hAHtDAABIAH1fAH0jAHxHAABqAHzFAACOAAAIAAAuAH7HAH6jAH5FAAAsAADiAAAuAADUAAEOAIRHAIIjAIBDAABIAIDfAABqAIHhAIGFAAAsAAAGAAEQAIQhAIPFAIMDAABIAIOfAACOAADcAAAGAABmAAAKAJ6TAI_PAImdAIXhAAEOAIZFAAAeAIhfAIcDAAEAAIgHAIfjAADwAAC2AAAMAIlHAIkjAADwAACQAAC0AIoBAADqAI0HAIrFAAAeAIzhAIujAABoAIyfAIxDAAEWAABcAACQAAAkAI-fAI9ZAI4FAAAeAI8hAI7DAAEWAAAMAAAkAADAAAA0AJlBAJSdAJDhAACIAJFFAAAeAJNfAJIDAABsAJMHAJLjAABaAAC2AAAMAJRHAJQjAABaAACQAAC0AJkfAJVFAAAeAJdhAJcjAJZDAAEWAJbHAABoAAAMAAAuAJjDAJiHAJhjAAA6AAAuAAEIAAEGAAAmAJ5HAJwjAJphAABoAJrFAAAeAJvfAJuDAAA6AAACAAESAJ4fAJzFAAAeAJ3hAJ2DAAEWAAACAAEgAACQAAAKAK0PAKhfAKODAJ_dAAEAAKBBAADqAKJHAKEjAAA6AKIFAKHhAAAqAABmAACYAKNFAKMhAAAqAACSAAAIAKgHAKXdAKSjAADwAKWhAKVFAAAoAAAEAABmAKZBAADqAKfFAKehAKdjAAAsAABcAABAAAAEAAAMAKzhAKqdAKlFAAAoAKpjAKoHAADwAAAIAACQAKsBAADqAKyHAKxFAKwjAAAsAACQAAC-AAA0AAB6ALehALTBALKfALBDAK6dAABsALAjAK9HAAA6AK_FAAAqAAAIAAAuALJHALIFALFjAAAsALHdAAAkAAAuAAAEAAAMALSjALRdALOHAABaALQFAAAkAAAIAAAmAACQALdHALcFALXjAAAsALbfALaDAAAqAAACAACQAAAGAAAKALufALtdALsjALnBALkDAABsALmHAABaAAAMALrDALqHAAA6AAAKAAACAABmAAEOAAB6AVHlAPaVALzjAAAyANlHAMmdAL3BAACcAL5PAAA4AMTRAL8fAABwAMMTAL_hAABiAMHLAMCZAAAOAMEFAAAIAMGDAAAMAAAqAMJFAAAIAMLDAAAMAAAqAMODAAAMAMSFAMRhAABgAAEQAAAGAMdTAMWhAABiAMYFAAAIAMcDAMbfAADKAAESAAACAMlDAMgfAADKAMkhAMjFAABgAAAGAAB6AAACAM-fAMpDAADKAMrRAABwAM1TAMuhAABiAMwFAAAIAM0PAMzBAAAKAAAkAAEGAM9FAM4hAABgAM8PAM7BAAAKAABAAAEOAAAEANQhANBTAABiANDFAABgANLDANGRAAAMANKBANJPAAAKAAAmAAC-ANPBANOPAAAKAADiAABsANcTANTFAAAIANbDANWRAAAMANaPANZBAAAKAAAkAAAmAAAqANkRANfDAAAMANjPANiBAAAKAABsAAEOAAB6AONTANohAABiAOMFAN5dANsBAACAANuPAAA4AN0RANxfAABwANzDAAAEAAA6AN4DAN3fAADGAADeAAACAODfAN8RAABwAN-DAADGAOCPAOBBAAAGAABaAADMAOLDAOGRAAAEAOKPAOJBAAAGAABaAAAmAAA6AAAsAOlRAOQfAABwAOkDAObdAOUPAAA4AOWBAABSAOaFAOZhAACWAAEYAAAGAOjBAOePAAACAOiFAOhhAACWAAEOAADgAABaAAA6AO5PAOodAAA4AOyDAOxBAOsfAAD2AOwFAOvhAAEaAAB6AAB4AABaAO4FAO3BAO2hAAEaAACEAABaAAAEAPRDAPKBAPDdAO-fAABsAPCFAPBhAAAkAAB6AAB4APJFAPIfAPHhAAAqAAEOAAAmAADgAPQFAPPfAPOhAAAqAAEYAADeAAAGAPZFAPYBAPXdAPWhAAAkAACEAADMAAACAAAEARyRAPdfAABwAQhDAP6TAPhhAABiAPjFAAAEAPtdAPmPAAA4APoBAABSAPsHAPrjAACMAAEgAAAKAP1HAPwjAACMAP0PAPzBAAACAAAkAAAuAP5BAP4PAAACAAEIAAAkAQMPAP9dAAA4AP_BAAACAQHHAQCjAACMAQGFAQFhAACWAABmAACYAQLFAQKhAACWAACSAAAIAQYBAQPdAABSAQXhAQWjAQTHAACMAQVFAACWAAAIAAAuAAEOAQgHAQbjAACMAQfhAQeFAACWAAAGAABmAAAKAQ9TAQkhAABiAQ8FAQvdAQoBAACAAQqPAAA4AQuHAQtjAABCAADcAAAKAQ3HAQyjAABCAQ2PAQ1BAAAGAABsAAAuAQ7BAQ6PAAAGAADUAABsAAAqARRPARAdAAA4ARKHARJBAREjAAD0ARIFARHhAAEaAABmAACuAABsARQFARPBAROhAAEaAACoAABsAAAIARpHARiBARbdARWjAABaARaFARZhAAAkAABmAACuARhFARghARfjAAAsAAAuAAEOAADiARoFARnhARmjAAAsAADcAAEQAAAGARxdARwhARvBARuFAAAkAAAIAAAKAACoAADUATUTASbPAR2hAABiASIFAR5dAAA4AR7BAAAGASDHAR-jAABCASCDASBfAADGAACQAABcASHDASGfAADGAAA0AAAMASKdAAA4ASUHASTBASOjAAD0ASSDASRfAAD2AACQAAC2AAAkASaDASZBASYfAAD2AAC0AAAkAAAMASdhAABiASzFASqBAShdAACAASpfASkDAADGASoHASnjAABCAAAuAAAMAAAmASyHAStjAABCASxDASwfAADGAACQAAACAAAKATLBATEDAS9dAS4fAABsAS8HAS7jAABaAACQAAC0ATDHATCfATBjAAA6AAAuAAAmAAEIATKHATJdATIjAABaAAC2AAEGAAAMATTHATSDATRfATQjAAA6AAEgAAESAAACAAAKAUOPATXdAAA4ATtBATkDATbfAAD2ATjhATeFAAEaATiHAThjAAD0AACQAAAIAAB6ATsHATnjAAD0ATrhATqFAAEaAAAEAABmAAAMAUFHAT-DAT3fATyjAAA6AT2FAT1hAAAqAABmAACYAT9FAT8hAT7jAAAsAACQAAB6AAC-AUEFAUDhAUCjAAAsAABcAABAAAAEAUNDAUMFAULfAUKhAAAqAACSAAA0AAAIAAAMAU2BAUldAUcDAUTfAABsAUbhAUWFAAAkAUaHAUZjAABaAACQAAAIAAB6AUkHAUjFAUghAAAkAUijAABaAABmAAAEAAAMAU1fAU0hAUvHAUujAUrDAAA6AUtFAAAsAAAEAAAuAUzDAUyFAAAqAAAIAAAMAAEOAAAmAVGHAVFDAVAhAU_FAU8fAAAqAU-jAAAsAACQAAAGAVEfAVDjAAA6AABmAAB6AAACAAAKAeVZAaIHAWDVAVMLAAAOAVwdAVTBAVQPAAAKAVSnAACaAABMAVfPAVafAVXDAADUAVZnAADuAABMAVcjAAAuAVenAADuAABMAVrfAVmDAVjRAAAMAVlnAAD-AABMAVqRAVpnAACmAABMAAACAVvRAVuDAAAMAADaAAEEAWCBAVzPAAAKAV7DAV2RAAAMAV6fAV5nAAD-AABMAAAmAWBRAWAfAV_nAACmAABMAADaAADWAABGAYZjAW-DAWNRAWIfAAA6AWKLAABOAWMnAADyAABMAWndAWiPAWRBAABaAWTfAAA6AWbTAWWFAADgAWYnAADuAWaLAADsAABMAWhhAWeLAADsAWgnAADuAABMAAB6AWkBAABaAWmfAAA6AAEEAW9BAW6PAWrfAAA6AWzTAWuFAAAGAWwnAADoAWyLAAAaAABMAW5hAW2LAAAaAW4nAADoAABMAAB6AW8fAAA6AAAmAABGAXudAXXPAXCBAABaAXWfAXFRAAAmAXPTAXIFAADgAXKhAAEOAXMLAADsAXOnAADuAABMAXVFAXSLAADsAXUnAADuAABMAAAEAADaAXZBAABaAXtfAXsRAXlTAXeFAAB4AXghAAB6AXiLAABuAXknAACmAABMAXrFAXoLAABuAXqnAACmAABMAAAGAAACAADaAYYBAYFPAYEfAXzRAADeAX9TAX2FAAAGAX4hAAEYAX6LAAAaAX8nAADoAABMAYDFAYALAAAaAYCnAADoAABMAAAEAADaAYXRAYWfAYPTAYKFAAB4AYMnAACmAYOLAABuAABMAYVhAYSLAABuAYUnAACmAABMAAEOAADaAADWAABGAZbRAZOBAYlDAYeLAABOAYgPAAACAYkdAYjnAABQAABMAAAuAZNfAY8dAYzTAYqFAAC-AYsPAAAmAYuhAAB6AYwLAACkAYynAACmAABMAY1PAAAmAY7hAY4LAACkAY6nAACmAABMAABmAZMPAZFTAZAFAAAGAZCnAACmAZELAAAaAABMAZLhAZILAAAaAZKnAACmAABMAABmAAAuAADaAZadAZZPAZSfAAAmAZYDAZVLAABOAZXnAADuAABMAADaAADkAABGAaHDAaGfAZzBAZwPAZhdAABsAZpTAZkFAAAGAZmnAAD8AZoLAAAaAABMAZvhAZsLAAAaAZunAAD8AABMAABmAZydAABsAAAuAaFdAaEPAZ9TAZ4FAADiAZ6nAADuAZ8LAAECAABMAaDhAaALAAECAaCnAADuAABMAABmAADkAABGAACQAADmAeUjAcfVAbadAaNPAAAuAa7BAaiDAaRRAABcAaZTAaUFAACYAaWLAACeAaYnAACgAABMAabfAABsAahhAaeLAACeAagnAACgAABMAAB6AawTAalFAACYAanhAABmAavfAaqRAACQAasLAACeAaunAACgAABMAAAqAa6fAazRAACQAa5FAa2LAACeAa4nAACgAABMAAAEAADaAbFRAa-fAACQAbEDAbBLAABOAbDnAACgAABMAADaAbZfAbYDAbRTAbKFAACuAbMhAABmAbOLAAD4AbQnAACgAABMAbXFAbULAAD4AbWnAACgAABMAAAGAAACAAEEAcEfAbdRAACQAcDBAbyPAbhDAADcAbrTAbkFAAAGAbmhAABmAboLAAAaAbqnAACgAABMAbxFAbuLAAAaAbwnAACgAABMAAAEAcCDAb7TAb2FAACuAb4nAACgAb6LAAD4AABMAcBhAb-LAAD4AcAnAACgAABMAAEOAADWAABGAceBAcdDAcMRAcJLAABOAcLnAACgAABMAccPAcVTAcQFAAAGAcSnAACgAcULAAAaAABMAcbhAcYLAAAaAcanAACgAABMAAB6AAAmAADaAABGAdldAdIRAcxDAcqBAclPAAACAcnLAABOAcpnAABQAABMAcwPActLAABOAcvnAADuAABMAAAKAdHfAc0PAAAmAdGBAc_TAc4FAAC-Ac6hAAB6Ac8LAACkAc-nAACmAABMAdFFAdCLAACkAdEnAACmAABMAAAIAAAKAADaAdkfAdjDAdgPAdXTAdOBAABsAdQFAADiAdShAAEOAdULAAECAdWnAADuAABMAdZBAABsAdfFAdcLAAECAdenAADuAABMAAAIAdiBAABsAAAKAAAMAAEcAeTBAeSPAd9DAdqRAAACAd8fAd1TAduFAAAGAdwhAAEQAdyLAAAaAd0nAAD8AABMAd7FAd4LAAAaAd6nAAD8AABMAAAIAAEcAeRfAeQRAeJTAeCFAAAGAeEhAAB6AeGLAAAaAeInAACmAABMAePFAeMLAAAaAeOnAACmAABMAAAIAAAMAADaAADYAABGAADQAglVAfgRAe9fAe6HAerBAecDAAAMAeedAAA0AemTAehhAAB6AejFAAAIAelPAAAKAAEMAeqhAepFAAC0AABKAADEAe1TAeuhAAB6AewFAAAIAe0dAezPAAAmAAEKAAAkAe5FAe4hAAC0AADEAABKAe8jAACQAADQAffDAfAHAAAMAfejAfRBAfEdAABcAfMTAfHFAAAEAfJhAABmAfLPAAACAAEMAfQhAfPFAAC2AABKAADEAfZTAfUhAABmAfYdAfXPAAAuAAEKAABGAfddAfcPAAAuAAEKAABGAADQAADaAgkfAgjDAgEHAf1BAfmPAAAKAfuTAfpFAAAIAfrdAABsAfthAACoAAEMAfwdAABsAf0hAfzFAAAqAABKAADEAf_TAf4FAAAIAf6hAACoAf-dAf9PAADUAAEKAAAkAgDdAgCPAADUAAEKAABGAgijAgXBAgQTAgJFAACuAgLPAADcAgNhAABmAgPdAABsAAEMAgSPAADcAgWhAgVFAAAqAABKAADEAgdTAgcPAgbdAAAuAABGAAEKAghdAggPAAAuAAEKAABGAADQAACGAAEUAhvHAhujAhpRAhOBAg7DAgsPAAACAg0TAgvFAAAEAgxhAACEAgzdAABaAAEMAg2dAABaAg6hAg5FAAAsAABKAADEAhNfAhGTAg_FAAB4AhBPAADeAhDhAAB6AhFdAABaAAEMAhIPAADeAhMhAhLFAAAsAABKAADEAADaAhgTAhZDAhSFAAAEAhUhAACEAhYdAhXPAADMAAEKAAAkAhffAhePAhddAAAmAABGAAEKAADaAhodAhnPAhkDAADMAhmfAAAmAADaAAEKAABGAhtDAhsfAAA6AAEUAACGAAC8AABYA3yJAublAlOZAi_VAh2HAABYAh4jAAC8Ah-RAh7DAACGAh9fAAEUAAA6AiaBAiJTAiCdAABGAiEPAAEKAiIDAiHfAADaAAAmAADMAiRDAiMfAADaAiOPAAEKAiQdAABGAAAmAiZFAiYhAiVdAAAkAiXPAAEKAADMAACEAAAEAiuDAidfAADaAilTAikPAihhAADEAijFAABKAAAsAADeAitFAisPAirhAiqdAAEMAABaAAB6AADeAAB4Ai-PAi3TAi2dAizhAADEAi1FAABKAAAsAABaAi9FAi8hAi7dAAEMAABaAACEAAAEAAACAkFRAjCfAAEUAjEDAACGAjkHAjHjAADQAjTBAjOTAjLdAABGAjNPAAEKAAAuAjQPAAEKAjSdAABGAAAuAjbTAjaPAjXhAADEAjZFAABKAAAqAADcAjjFAjiPAjhhAjgdAAEMAABsAABmAADcAACuAj0BAjrTAjodAABGAjqPAAEKAADUAjzFAjyhAjvdAAAkAjxPAAEKAADUAACoAAAIAkEPAj9TAj8dAj5hAADEAj7FAABKAAAqAABsAkDFAkCdAkBhAAEMAACoAABsAAAIAAAKAkpfAkIDAADaAkoHAkLjAADQAkZBAkSTAkPdAABGAkRPAAEKAAAuAkYhAkVdAABGAkXPAAEKAAAuAABmAkndAkgTAkdhAADEAkfFAABKAAC2AkmFAklhAkkPAAEMAAACAABmAAAEAABcAAAMAktHAksjAADQAACQAk9BAk0TAkxFAABKAkzhAADEAAC0Ak8hAk7FAk4dAAAkAk6PAAEKAAAmAAAIAAB6AlNDAlMdAlFTAlChAADEAlEFAABKAAC0AlLhAlKFAlJPAAEMAAAKAAAIAAB6AAA0AAAMApcHAlRjAADQAnHVAmCdAlVBAABGAlXPAADYAltDAlafAADaAlcRAAAMAlkTAlfFAAAIAljLAlinAABMAACmAAAaAlsFAlrhAlqLAlpnAABMAACmAAAaAAB6AAAGAmBRAlwfAAEcAl4TAlzFAAAIAl3LAl2nAABMAAD8AAAaAmAFAl_hAl-LAl9nAABMAAD8AAAaAAEQAAAGAAACAmgRAmFfAAEcAmHDAAAMAmLPAmKBAAAKAABsAmVTAmUBAmPFAAAIAmTLAmSnAABMAADuAAECAABsAmfBAmeFAmdhAmcLAmbnAABMAADuAAECAAEOAADiAABsAm4DAmjfAADaAm3PAmmBAAAKAmuTAmpFAAAIAmtLAmsnAABMAACmAACkAm2FAm1hAm0LAmznAABMAACmAACkAAB6AAC-AAAmAnABAm7PAAAKAm_LAm-nAABMAADuAABOAnGPAnFLAnEnAABMAABQAABOAAACAoNdAnkfAnLBAABGAnNDAADaAnfRAnQPAAAmAnYTAnThAAB6AnXLAnWnAABMAACgAAAaAneFAndnAncLAABMAAAaAACgAAAGAnjLAninAABMAACgAABOAoMRAnnBAABGAn5PAnqDAADWAnyTAnthAAEOAnxLAnwnAABMAACgAAD4An4FAn3nAn2LAABMAAD4AACgAACuAoLDAoCTAn9FAAAEAoBLAoAnAABMAACgAAAaAoKFAoJhAoILAoHnAABMAACgAAAaAABmAAAGAADcAACQApbPAouBAolRAoSfAAEEAoUDAAACAocTAoXFAAAGAobLAoanAABMAACgAAD4AokFAojhAoiLAohnAABMAACgAAD4AABmAACuAotfAooDAADaAosLAornAABMAACgAABOAACQApIDAo7TAoyfAADaAo6RAo1FAAAEAo5LAo4nAABMAACgAACeAACQApHFApGhAo_fAAAqApFRApELApDnAABMAACgAACeAACQAABmAACYApaRApTTApSfApNhAAB6ApRLApQnAABMAACgAACeAABsApZFApYLApXnAABMAACgAACeAACYAABcAAAuAtiVArNjAqMRAphDAADmApjfAACQAp3BApmdAABGApoPAADkApwTAprhAABmApvLApunAABMAADuAAECAp2FAp1nAp0LAABMAAECAADuAADiAp7PAp6dAAAuAABsAqLdAqETAp_hAABmAqDLAqCnAABMAAD8AAAaAqKFAqJnAqILAABMAAAaAAD8AAAGAABsAqaBAqPdAABGAqRPAADkAqZfAqUDAADaAqYLAqXnAABMAADuAABOAAAmArEDAqdfAADaAqvdAqgPAAAuAqoTAqjhAABmAqnLAqmnAABMAACmAAAaAquFAqtnAqsLAABMAAAaAACmAAAGAq5TAq4PAqzhAABmAq3LAq2nAABMAACmAACkAAAmArDFArCPArBhArALAq_nAABMAACmAACkAAB6AAAmAAC-ArMLArLPArIdAAAuArKnAABMAABQAAACAABOAspDAr6dArRBAABGArlPArURAADWArWfAADaAreTArZhAAEOArdLArcnAABMAACmAABuArkFArjnAriLAABMAABuAACmAAB4ArnfAADaAr5RArwTArrFAAAEArvLArunAABMAADoAAAaAr4FAr3hAr2LAr1nAABMAADoAAAaAAEYAAAGAADeAsSPAsRBAr-fAADaAsARAAACAsITAsDFAAAGAsHLAsGnAABMAACmAABuAsQFAsPhAsOLAsNnAABMAACmAABuAAB6AAB4AABaAsoBAsVfAADaAsnRAseTAsZFAAAEAsdLAscnAABMAADuAADsAsmFAslhAskLAsjnAABMAADuAADsAAEOAADgAAAmAABaAtbRAtCdAstBAABGAsxPAswfAAAmAAA6AtBfAs6TAs1hAAB6As5LAs4nAABMAADoAAAaAtAFAs_nAs-LAABMAAAaAADoAAAGAAA6AtIPAtHBAtGfAAEEAAA6AABaAtaBAtZfAtSTAtNhAAB6AtRLAtQnAABMAADuAADsAtYFAtXnAtWLAABMAADsAADuAADgAAA6AABaAthfAtgLAtfnAABMAADyAABOAAA6AuaLAt3dAtmBAABGAt2PAtvDAtqRAADWAtsfAADaAtunAABMAACmAt1RAtyfAAAmAt0nAABMAAD-AAAMAAAKAuVBAuKPAt_fAt8RAAEEAt-DAADaAAAMAuFDAuCRAAACAuEnAABMAACmAuJRAuInAABMAAD-AAAMAuQfAuPjAuOnAABMAADuAAAuAuUDAuTnAABMAADuAADUAuZPAuYnAABMAACaAAAKAAAOA0JVAxyRAwRTAvYPAuxBAuiHAAAKAukDAAACAuqhAunfAAB6AupjAABmAAA6AusFAAAGAuwfAuvjAACQAAAsAAAqAvDdAu0fAAAmAu2hAAEOAu8HAu5DAAAMAu7FAAAIAAAqAu-jAAAuAvCDAvBFAAAEAAAsAAA6AvNDAvGHAAAMAvIFAAAEAvMhAvLjAABmAABaAAAkAvXfAvQhAAB6AvWFAvTHAAAIAvVjAACQAABaAAAkAABsAwQdAv7BAvkHAvdDAAAMAvfFAAAIAvhfAAA0AvjhAACSAAAqAvsDAvnFAAAEAvphAABAAvrjAABcAAAsAv0fAvvFAAC-AvxhAAB6AvzjAACQAAAsAv6jAv3FAACYAv5hAABmAAAqAAA6AwFDAv-HAAAMAwEjAwBhAABmAwDFAAAEAAEaAAD0AwPfAwIhAAB6AwOFAwLHAAAIAwNjAACQAAD0AAEaAAD2AAA4AxLPAxKhAw1FAweBAwXHAAAKAwZDAAACAwbfAAESAwdjAAEgAAA6AwmDAwhHAAAMAwjdAAEGAwljAAC2AABaAwudAwpHAAEIAwrfAAAmAwtjAAAuAAA6Aw0fAwxHAAC0AwzjAACQAABaAABsAw_BAw4HAAAKAw-jAw7DAAACAw9fAACQAADGAABCAxJdAxCfAAAmAxIDAxFHAAAMAxHjAAAuAABCAADGAACAAABiAxxhAxgFAxfdAxWHAxRDAAAMAxTBAAAkAxVfAAC0AAD2AxYBAAAkAxejAxbDAAC2AxdfAACQAAD2AAD0AAA4AxwdAxvBAxoHAxlDAAAMAxnfAAA0AADGAxujAxrDAABcAxtfAACQAADGAABCAAAGAAA4AABiA0IfAzFDAyqTAyXPAyAHAx5dAADUAx7hAACoAx9BAAAKAx_FAAAIAAAkAyIBAyDFAAAGAyFhAAEQAyHjAADcAAAsAyQdAyLFAADiAyNhAAEOAyPjAAAuAAAsAyWjAyTFAACuAyVhAABmAAAkAABaAypdAygHAybFAAAIAydBAABsAyfhAACoAAEaAyiBAABsAyojAylFAACuAynhAABmAAEaAAD0AAA4AzEhAytFAAAqAy7dAy0HAyxBAABsAyzPAADUAAAGAy6jAy3PAAAuAy5BAABsAAAGAABCAzDBAzCPAy_HAAAKAzBjAADcAABCAAA4AACAAABiAztTAzcPAzRBAzKHAAAKAzQjAzNhAABmAzPFAAAGAACWAACMAzbdAzUhAAEOAzWjAAAuAzaHAzZFAAAIAACWAACMAABSAzsdAzrBAzkHAzhFAAAIAzjhAACSAACWAzqjAznFAACYAzphAABmAACWAACMAAACAAA4A0HhA0GFAz9dAz2HAzzBAAAkAz1PAAEIAAACAz8jAz5PAAAuAz7BAAAkAAACAACMA0FPA0EBA0BHAAAKA0DjAAEgAACMAABSAAA4AAAEAABiAABwA3xjA2AHA1ZTA1CRA0vPA0YDA0RFAAAEA0TBAAACA0VdAADMA0XhAACEAAAkA0gBA0bFAAAGA0dfAADeA0fhAAEYAAAqA0odA0jFAADgA0lfAAAmA0nhAAEOAAAqA0ufA0rFAAB4A0thAAB6AAAkAABsA1BdA04DA0zFAAAEA01BAABaA03hAACEAAEaA06BAABaA1AfA09FAAB4A0_hAAB6AAEaAAD2AAA4A1YfA1FDAAA6A1PdA1IBAABaA1OPA1LFAADgA1NhAAEOAACWAAACA1XPA1WBA1TFAAAGA1VhAAEYAACWAABSAAA4AABwA1_hA1cFAAAsA1wdA1nfA1gDAAA6A1mRA1jPAAAmA1lBAABaAAAGAAAEA1vRA1uDA1rPAADMA1tBAABaAAAGAADGAABwA1-BA19PA14RA11DAAACA13fAADeAADGA18fA17DAAA6AAAEAABwAAA4AACAAABiA3AdA2pfA2YhA2NTA2GRAAB6A2MDA2JPAAEOA2LBAABsAAAKAAAMA2XFA2QDAAAqA2WRA2TPAAAmA2VBAAAkAAAKAAAMAAAIA2oTA2nFA2gDA2dBAABsA2fPAADiAAAKA2mRA2jBAAC-A2lPAAAmAAAKAAAMAABgAABiA2_DA2-RA21TA2uFAAAEA20hA2xPAAEOA2zBAABAAAAKAABgA29hA28FA25PAAEGA27BAAAkAAAKAAAIAABiAABwAADKA3wBA3vPA3WRA3NTA3GDAAACA3MfA3JhAAB6A3LFAAAGAABgAADKA3VhA3UFA3RDAAACA3TfAAESAADKAAAIAABiA3ufA3fTA3eDA3bFAAAGA3dhAAEQAABgAAAMA3thA3mLA3lFA3kDAAAqAAAMAAAIA3sZA3rFA3qDAAAqAAAMAAAIAAAOAABiAABwAAA4AACcAAAyBBYlA9vVA7SRA5rTA4yPA4JhA36fAAB6A38dAAEOA3-jAABmA4EBA4BDAAACA4DHAAAKAAA6A4IDA4HHAAAMAABaAABsA4VBA4MHAAAKA4OFAAAGA4UjA4RfAACQA4TDAAACAAAqAAAsA4ffA4YjAACQA4adAAAmA4eHA4dFAAAIAAAkAABaA4pDA4iHAAAMA4kFAAAEA4ojA4ndAAAuAAAkAAAsA4xdA4sjAAAuA4wHA4vFAAAIAAAqAAA6AABsA5GfA41hAAB6A4_dA4-BA45HAAA0A47FAAC-A49jAACQAAAsAADqA5FFA5CjAACQA5EHAAAIAADwAAAoA5aDA5JHAAAMA5TdA5SBA5NFAAAEA5PhAABAA5RjAABcAAAsAADqA5ZjA5WhAABmA5YFAAAEAAAoAADwA5qdA5pBA5iHA5fFAAAIA5hhAACSAAAqA5ojA5lFAACYA5nhAABmAAAqAAA6AADqAAEAA6nPA6CBA5vHAAAKA55jA5yfAACQA54FA51hAAEgA53DAAACAAEWAAAeA6BhA6AFA59fAAESA5_DAAACAAA6AAAeAABoA6WdA6FfAAAmA6VFA6OhA6JDAAEGA6LHAAEIA6NjAAAuAAA6A6QjAAAuA6UDA6THAAAMAABoAAEWAAAeA6mhA6lFA6efA6bHAAC0A6djAACQAABaA6kDA6hHAAAMA6jjAAC2AABaAABsAAAeAACIA7BdA7ABA61HA6sfAAA0A6uZAADAA60FA6xhAAAkA6zDAAAMAAEWAAAeA6_FA64hAAAkA6-jA67fAACQA69DAABcAAEWAABoAAAeAADqA7RhA7QFA7JfA7GHAAC0A7IjAACQAADwA7PDA7MHAAAMA7OjAAC2AADwAAEAAAAeAAEOA8-TA8PPA7qBA7XHAAAKA7hjA7ahAABmA7cFAAAGA7gDA7ffAADcAACOAABIA7pDA7ofA7lhAAEQA7nFAAAGAAAsAABqAABIA7-dA7thAAEOA79DA72fA7xHAADUA7zjAAAuA71FAADiAAAsA74jAAAuA78HA77FAAAIAACOAABqAABIA8OfA8NDA8GhA8DHAACoA8FjAABmAABaA8MFA8JHAAAIA8LjAACuAABaAAAkAABIAACwA8tdA8sBA8dHA8UZAADAA8cDA8XfAABsA8ZFAAAIA8bhAACSAACOAABIA8njA8gFAACYA8ihAABmA8mDA8lfAABsAACOAABIA8rDA8qfAABsAABqAABIAADqA89fA88DA81hA8yHAACoA80jAABmAADwA87FA84HAAAIA86jAACuAADwAAAoAABIAAAmA9uDA9XfA9WFA9DhAAAqA9NdA9GBAABsA9MPA9JHAADUA9LjAAAuAABoAADqA9VPA9UBA9RHAAAKA9TjAADcAABoAACIAAEOAAAeA9thA9sFA9jdA9cBAAAkA9iPA9fHAAEIA9hjAAAuAABqAADqA9rPA9qBA9nHAAAKA9pjAAEgAABqAACwAAAmAAAeAAB6AABIBBXHA_yjA_HTA-wRA-XPA-AhA93FAAAsA95DAACEA97fAAB6A99BAAEYA9_dAAEOAABsA-IfA-DdAAAmA-FFAAB4A-HBAADeAAAkA-QDA-LBAAACA-NFAAAEA-PdAADMAAAkA-WFA-TBAAAGA-VdAADgAABsAAAqA-hfA-ahAAB6A-cFAAB4A-gdA-fBAABaAADqAAAoA-rDA-khAACEA-qBA-ndAABaA-pFAAAEAAAoAADqA-vdA-uBAABaAADqAAEAA_GDA-zfAAA6A-9dA-2BAABaA-8PA-5hAAEOA-7FAADgAACOAADqA_FPA_EBA_BhAAEYA_DFAAAGAACOAACwAAAmAABIA_xFA_KhAAAsA_edA_VfA_OBAABaA_SRA_RPAAAmAADqA_UDAAA6AABIA_dRA_cDA_ZBAABaA_bPAADMAADqAAEWAAB6A_ofA_nPA_kRA_jBAADeAACIA_mDAAA6AABIAAEOA_wRA_vPA_uBA_tDAAACAAEWAACIAAEOAAB6AAAeBAudBAXfBAKTA__RA_4hAAB6A_-FA_7BAAC-A_9PAAAmAADqAAAwBAJDBACBAABsBAIPBAFhAAEOBAHFAADiAAAwAADqAABIBAWFBAVhBAOBAAAkBASRBARPAAAmAADqBAUDAAAqAABIAABmAAAeBAtDBAsRBAjTBAghBAdBAABABAfPAAEOAADqBAiFAAAEAAAwBArFBAqhBAnBAAAkBApPAAEGAADqAABmAAAeAACQAAD6BBWBBBVPBBERBA7TBA0DAAACBA6fBA3hAAB6BA5FAAAGAAAwAAD6BBDhBBCFBA_fAAESBBBDAAACAAD6AAAeAABmBBUfBBNTBBMDBBJhAAEQBBLFAAAGAAAwAABIBBTFBBShBBRDAAAqAABIAABmAAAeAACQAAAuAACiAAAUBC8VBCfRBCCTBBxPBBmBBBfHAAAKBBhDAAACBBlfBBkjAACQAADQAADaBBwdBBpfAAAmBBvDBBsHAAAMBBujAAAuAADQAADaAABGBCBdBCABBB5HBB2DAAAMBB4fAAA0AADaBB_jBB8DAABcBB-fAACQAADaAADQAADqAAA4BCWPBCVhBCUFBCNBBCIHAAAKBCKDAAACBCMfAAESAADaBCTdBCQDAAEGBCSfAAAmAADaAABGAAAeAABiBCedBCdBBCchBCbFAAAkAAAeAABiAADqAAA4BC7fBC6DBC1TBCwPBCpHBCmdAADUBCoBAAAKAABGBCvjBCsBAADcBCudAAAuAABGAADQBC0dBCzBAABsAADqAAA4BC5hBC4FAAAqAAAeAABiAABIAABwBDeHBDdjBDYRBDTTBDOPBDHDBDEdAADMBDGBAAACAABGBDNfBDKBAADeBDMdAAAmAABGAADaBDSdBDRBAABaAADqAAA4BDXhBDWFAAAsAAAeAABiBDcfBDbDAAA6AABIAABwAAAyAAAU"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00011
