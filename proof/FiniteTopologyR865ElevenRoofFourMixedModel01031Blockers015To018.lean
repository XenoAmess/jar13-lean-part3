module

public import FiniteTopologyR865ElevenRoofFourMixedModel01031MaskWindow006
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007443 : MaskForcesClause (m := 20) fixedMasks 1024 14336 := by
  exact mask_tree_join 7 forces_007444 forces_008009
theorem forces_006537 : MaskForcesClause (m := 20) fixedMasks 1024 10240 := by
  exact mask_tree_join 12 forces_006538 forces_007443
theorem forces_005317 : MaskForcesClause (m := 20) fixedMasks 1024 8192 := by
  exact mask_tree_join 11 forces_005318 forces_006537
theorem forces_008311 : MaskForcesClause (m := 20) fixedMasks 32801 9216 := by
  exact ColourTree.checkMasks_sound (.pivot 16 (.pivot 6 (.leaf 94) (.pivot 1 (.leaf 25) (.pivot 7 (.pivot 2 (.leaf 5) (.pivot 12 (.pivot 11 (.leaf 71) (.pivot 4 (.pivot 18 (.leaf 50) (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 9 (.pivot 17 (.leaf 21) (.leaf 140)) (.pivot 17 (.leaf 21) (.leaf 140)))) (.pivot 8 (.pivot 9 (.pivot 17 (.leaf 22) (.leaf 92)) (.pivot 17 (.leaf 22) (.leaf 92))) (.leaf 67)))) (.leaf 46))) (.pivot 4 (.pivot 18 (.leaf 50) (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 21) (.leaf 173))) (.pivot 17 (.pivot 8 (.leaf 22) (.leaf 67)) (.leaf 28)))) (.leaf 15)))) (.pivot 12 (.pivot 2 (.pivot 11 (.leaf 167) (.pivot 4 (.pivot 18 (.leaf 50) (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 21) (.leaf 140))) (.pivot 8 (.pivot 17 (.leaf 22) (.leaf 92)) (.leaf 67)))) (.leaf 46))) (.leaf 1)) (.pivot 4 (.pivot 18 (.leaf 50) (.pivot 8 (.pivot 9 (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 22) (.leaf 174))) (.pivot 14 (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 22) (.leaf 174))) (.leaf 47))) (.pivot 17 (.pivot 3 (.leaf 21) (.leaf 67)) (.leaf 66)))) (.leaf 170)))))) (.pivot 18 (.pivot 4 (.leaf 50) (.pivot 7 (.pivot 2 (.leaf 5) (.pivot 12 (.pivot 11 (.pivot 1 (.leaf 81) (.pivot 14 (.leaf 215) (.pivot 3 (.pivot 6 (.leaf 12) (.pivot 8 (.leaf 3) (.pivot 9 (.pivot 17 (.leaf 21) (.leaf 20)) (.leaf 7)))) (.pivot 6 (.leaf 12) (.pivot 8 (.pivot 9 (.pivot 17 (.leaf 22) (.leaf 49)) (.leaf 7)) (.leaf 67)))))) (.pivot 19 (.pivot 9 (.leaf 168) (.pivot 14 (.leaf 215) (.pivot 3 (.pivot 6 (.pivot 1 (.leaf 0) (.leaf 46)) (.leaf 19)) (.pivot 1 (.pivot 6 (.leaf 0) (.leaf 19)) (.leaf 46))))) (.leaf 160))) (.leaf 15))) (.pivot 12 (.pivot 11 (.pivot 6 (.pivot 2 (.leaf 188) (.pivot 3 (.pivot 1 (.leaf 0) (.pivot 8 (.leaf 3) (.pivot 9 (.pivot 14 (.leaf 19) (.pivot 17 (.leaf 21) (.leaf 52))) (.pivot 14 (.leaf 179) (.leaf 11))))) (.pivot 8 (.pivot 1 (.leaf 0) (.pivot 9 (.pivot 14 (.leaf 19) (.pivot 17 (.leaf 22) (.leaf 49))) (.pivot 14 (.leaf 179) (.leaf 11)))) (.leaf 2)))) (.pivot 2 (.pivot 8 (.pivot 3 (.leaf 3) (.pivot 1 (.leaf 41) (.pivot 17 (.leaf 22) (.leaf 49)))) (.pivot 1 (.leaf 41) (.pivot 3 (.pivot 17 (.leaf 21) (.leaf 20)) (.leaf 67)))) (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 21) (.leaf 20))) (.pivot 8 (.pivot 17 (.leaf 22) (.leaf 117)) (.leaf 2))))) (.pivot 6 (.pivot 1 (.leaf 0) (.leaf 46)) (.pivot 2 (.pivot 3 (.pivot 19 (.pivot 9 (.leaf 168) (.pivot 14 (.leaf 207) (.leaf 19))) (.leaf 160)) (.pivot 8 (.pivot 17 (.leaf 22) (.leaf 158)) (.leaf 183))) (.leaf 180)))) (.pivot 6 (.pivot 1 (.leaf 0) (.pivot 11 (.pivot 9 (.pivot 19 (.leaf 168) (.pivot 2 (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 14 (.leaf 19) (.pivot 17 (.leaf 21) (.leaf 113)))) (.pivot 8 (.pivot 14 (.leaf 19) (.pivot 17 (.leaf 22) (.leaf 49))) (.leaf 58))) (.leaf 15))) (.pivot 14 (.leaf 179) (.leaf 47))) (.leaf 46))) (.pivot 11 (.pivot 3 (.pivot 9 (.pivot 19 (.leaf 168) (.leaf 136)) (.pivot 14 (.pivot 19 (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 21) (.leaf 20))) (.leaf 136)) (.leaf 47))) (.pivot 2 (.pivot 8 (.pivot 9 (.pivot 19 (.leaf 168) (.leaf 136)) (.pivot 14 (.pivot 17 (.leaf 22) (.leaf 118)) (.leaf 47))) (.leaf 58)) (.leaf 15))) (.leaf 12)))))) (.pivot 11 (.pivot 12 (.pivot 1 (.pivot 7 (.leaf 81) (.pivot 6 (.leaf 0) (.pivot 2 (.leaf 41) (.pivot 3 (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 21) (.leaf 20))) (.pivot 4 (.pivot 8 (.pivot 17 (.leaf 22) (.leaf 117)) (.leaf 2)) (.leaf 89)))))) (.pivot 6 (.pivot 2 (.leaf 188) (.pivot 7 (.leaf 12) (.pivot 17 (.pivot 3 (.leaf 21) (.pivot 8 (.leaf 22) (.leaf 2))) (.pivot 3 (.pivot 8 (.leaf 3) (.leaf 52)) (.leaf 49))))) (.pivot 8 (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 22) (.leaf 49))) (.pivot 3 (.pivot 17 (.leaf 21) (.leaf 20)) (.leaf 67))))) (.pivot 7 (.pivot 2 (.leaf 5) (.pivot 1 (.pivot 3 (.pivot 6 (.leaf 0) (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 21) (.leaf 20)))) (.pivot 17 (.pivot 8 (.leaf 22) (.pivot 6 (.leaf 0) (.leaf 146))) (.leaf 28))) (.leaf 172))) (.pivot 6 (.pivot 1 (.leaf 0) (.pivot 2 (.pivot 3 (.pivot 9 (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 21) (.leaf 66))) (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 21) (.leaf 66)))) (.pivot 8 (.pivot 9 (.pivot 17 (.leaf 22) (.leaf 49)) (.pivot 17 (.leaf 22) (.leaf 49))) (.leaf 185))) (.leaf 172))) (.leaf 102)))) (.leaf 37)))) 32801 9216 (by decide +kernel)
theorem forces_008684 : MaskForcesClause (m := 20) fixedMasks 32800 9217 := by
  exact ColourTree.checkMasks_sound (.pivot 16 (.pivot 6 (.leaf 94) (.pivot 7 (.pivot 1 (.pivot 2 (.leaf 63) (.pivot 12 (.pivot 11 (.leaf 71) (.pivot 3 (.pivot 4 (.pivot 18 (.leaf 29) (.pivot 8 (.leaf 69) (.pivot 9 (.pivot 17 (.leaf 49) (.leaf 140)) (.pivot 17 (.leaf 49) (.leaf 140))))) (.leaf 27)) (.pivot 4 (.pivot 9 (.pivot 18 (.leaf 29) (.pivot 17 (.pivot 8 (.leaf 22) (.leaf 192)) (.leaf 40))) (.pivot 14 (.pivot 18 (.leaf 29) (.pivot 17 (.pivot 8 (.leaf 22) (.leaf 192)) (.leaf 40))) (.leaf 19))) (.leaf 27)))) (.leaf 14))) (.pivot 11 (.pivot 12 (.leaf 71) (.pivot 2 (.pivot 4 (.pivot 18 (.leaf 83) (.pivot 3 (.pivot 8 (.leaf 2) (.pivot 17 (.leaf 99) (.leaf 176))) (.pivot 17 (.pivot 8 (.leaf 22) (.leaf 67)) (.leaf 40)))) (.leaf 27)) (.leaf 14))) (.leaf 77))) (.pivot 12 (.pivot 11 (.pivot 2 (.pivot 4 (.pivot 18 (.leaf 178) (.pivot 3 (.pivot 1 (.leaf 41) (.pivot 8 (.leaf 177) (.pivot 17 (.leaf 23) (.leaf 176)))) (.pivot 17 (.pivot 1 (.leaf 41) (.pivot 8 (.leaf 22) (.leaf 67))) (.leaf 40)))) (.leaf 27)) (.pivot 9 (.pivot 18 (.pivot 1 (.pivot 4 (.leaf 29) (.leaf 27)) (.leaf 1)) (.pivot 17 (.pivot 1 (.pivot 3 (.leaf 49) (.pivot 8 (.leaf 22) (.leaf 2))) (.leaf 1)) (.pivot 8 (.pivot 3 (.pivot 1 (.leaf 69) (.leaf 1)) (.leaf 40)) (.leaf 73)))) (.pivot 14 (.pivot 18 (.leaf 169) (.pivot 17 (.pivot 1 (.pivot 3 (.leaf 49) (.pivot 8 (.leaf 22) (.leaf 2))) (.leaf 1)) (.pivot 8 (.pivot 3 (.pivot 1 (.leaf 69) (.leaf 1)) (.leaf 40)) (.leaf 73)))) (.leaf 111)))) (.pivot 1 (.pivot 4 (.pivot 3 (.pivot 18 (.leaf 29) (.pivot 8 (.leaf 69) (.pivot 17 (.leaf 49) (.leaf 140)))) (.pivot 2 (.pivot 18 (.leaf 29) (.pivot 17 (.pivot 8 (.leaf 22) (.leaf 192)) (.leaf 40))) (.leaf 193))) (.leaf 27)) (.leaf 77))) (.pivot 1 (.pivot 2 (.pivot 8 (.pivot 9 (.pivot 3 (.leaf 69) (.pivot 18 (.pivot 19 (.leaf 168) (.pivot 4 (.leaf 29) (.leaf 27))) (.pivot 17 (.leaf 22) (.leaf 40)))) (.pivot 14 (.pivot 3 (.leaf 69) (.pivot 11 (.pivot 18 (.leaf 169) (.pivot 17 (.leaf 22) (.leaf 40))) (.leaf 12))) (.leaf 47))) (.pivot 3 (.pivot 9 (.pivot 18 (.pivot 4 (.leaf 29) (.leaf 27)) (.pivot 17 (.leaf 49) (.leaf 66))) (.pivot 14 (.pivot 17 (.leaf 49) (.pivot 18 (.pivot 11 (.leaf 169) (.leaf 12)) (.leaf 66))) (.leaf 47))) (.leaf 62))) (.leaf 14)) (.leaf 162))))) (.pivot 18 (.pivot 4 (.pivot 19 (.pivot 9 (.leaf 168) (.pivot 7 (.pivot 2 (.leaf 83) (.pivot 12 (.pivot 14 (.leaf 215) (.pivot 3 (.pivot 6 (.pivot 1 (.leaf 199) (.pivot 11 (.leaf 12) (.leaf 77))) (.pivot 8 (.leaf 82) (.pivot 17 (.leaf 43) (.leaf 20)))) (.pivot 6 (.pivot 1 (.leaf 199) (.pivot 11 (.leaf 12) (.leaf 77))) (.pivot 8 (.pivot 17 (.leaf 22) (.leaf 125)) (.leaf 131))))) (.leaf 14))) (.pivot 14 (.pivot 6 (.pivot 1 (.leaf 199) (.pivot 11 (.leaf 179) (.leaf 77))) (.pivot 3 (.pivot 8 (.leaf 82) (.pivot 17 (.leaf 43) (.leaf 20))) (.pivot 8 (.pivot 17 (.leaf 22) (.pivot 2 (.pivot 12 (.leaf 17) (.leaf 137)) (.leaf 117))) (.pivot 11 (.pivot 1 (.leaf 109) (.leaf 67)) (.leaf 192))))) (.pivot 2 (.pivot 12 (.pivot 6 (.pivot 1 (.leaf 199) (.pivot 3 (.pivot 11 (.leaf 187) (.leaf 77)) (.pivot 11 (.leaf 187) (.leaf 77)))) (.pivot 3 (.pivot 1 (.pivot 8 (.leaf 82) (.pivot 11 (.leaf 41) (.leaf 19))) (.leaf 175)) (.pivot 1 (.pivot 11 (.leaf 41) (.leaf 19)) (.leaf 175)))) (.leaf 47)) (.leaf 111))))) (.pivot 1 (.pivot 6 (.leaf 199) (.pivot 3 (.pivot 7 (.pivot 8 (.leaf 82) (.pivot 11 (.pivot 2 (.leaf 83) (.pivot 17 (.leaf 43) (.leaf 20))) (.leaf 160))) (.pivot 11 (.pivot 12 (.pivot 8 (.leaf 82) (.pivot 2 (.leaf 41) (.pivot 17 (.leaf 43) (.leaf 20)))) (.leaf 136)) (.leaf 160))) (.pivot 11 (.pivot 12 (.pivot 2 (.leaf 41) (.pivot 8 (.pivot 17 (.leaf 22) (.leaf 39)) (.leaf 132))) (.pivot 7 (.pivot 2 (.leaf 83) (.leaf 14)) (.leaf 136))) (.leaf 160)))) (.leaf 33))) (.leaf 27)) (.pivot 11 (.pivot 1 (.pivot 12 (.pivot 7 (.pivot 3 (.pivot 2 (.leaf 41) (.pivot 6 (.leaf 12) (.pivot 8 (.leaf 44) (.pivot 17 (.leaf 95) (.leaf 20))))) (.pivot 17 (.pivot 14 (.pivot 9 (.leaf 97) (.pivot 2 (.leaf 41) (.pivot 8 (.leaf 22) (.pivot 4 (.pivot 6 (.leaf 12) (.pivot 19 (.leaf 249) (.leaf 132))) (.leaf 27))))) (.pivot 4 (.pivot 6 (.leaf 12) (.pivot 8 (.leaf 22) (.pivot 9 (.pivot 19 (.leaf 247) (.leaf 132)) (.leaf 131)))) (.leaf 27))) (.leaf 40))) (.pivot 2 (.leaf 41) (.pivot 17 (.pivot 4 (.pivot 6 (.pivot 3 (.leaf 100) (.pivot 8 (.leaf 22) (.leaf 2))) (.leaf 103)) (.leaf 27)) (.pivot 3 (.pivot 8 (.pivot 6 (.leaf 67) (.leaf 103)) (.leaf 73)) (.leaf 40))))) (.pivot 7 (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 1) (.pivot 8 (.leaf 2) (.pivot 17 (.leaf 99) (.leaf 20)))) (.pivot 17 (.pivot 14 (.pivot 9 (.leaf 51) (.pivot 8 (.leaf 22) (.pivot 4 (.pivot 6 (.leaf 1) (.pivot 19 (.leaf 246) (.leaf 132))) (.leaf 27)))) (.pivot 4 (.pivot 8 (.leaf 22) (.pivot 6 (.leaf 1) (.pivot 9 (.pivot 19 (.leaf 247) (.leaf 132)) (.leaf 131)))) (.leaf 27))) (.leaf 40))) (.leaf 14)) (.pivot 2 (.pivot 6 (.pivot 3 (.pivot 8 (.leaf 67) (.pivot 17 (.leaf 100) (.leaf 66))) (.pivot 8 (.pivot 17 (.leaf 22) (.leaf 40)) (.leaf 62))) (.leaf 102)) (.leaf 14)))) (.leaf 34)) (.leaf 37)))) 32800 9217 (by decide +kernel)

#print axioms forces_007443
#print axioms forces_006537
#print axioms forces_005317
#print axioms forces_008311
#print axioms forces_008684

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008310 : MaskForcesClause (m := 20) fixedMasks 32800 9216 := by
  exact mask_tree_join 0 forces_008311 forces_008684
theorem forces_009123 : MaskForcesClause (m := 20) fixedMasks 32 41984 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 18 (.pivot 4 (.pivot 16 (.pivot 6 (.leaf 96) (.pivot 1 (.leaf 29) (.pivot 8 (.pivot 2 (.pivot 7 (.leaf 5) (.pivot 19 (.pivot 3 (.leaf 3) (.pivot 11 (.pivot 12 (.leaf 178) (.pivot 9 (.leaf 150) (.pivot 14 (.leaf 169) (.leaf 47)))) (.pivot 9 (.leaf 150) (.pivot 14 (.pivot 12 (.leaf 17) (.leaf 12)) (.leaf 19))))) (.leaf 134))) (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 36) (.pivot 11 (.pivot 14 (.leaf 169) (.pivot 19 (.pivot 9 (.leaf 150) (.leaf 241)) (.leaf 134))) (.leaf 98))))) (.pivot 11 (.pivot 14 (.leaf 169) (.pivot 19 (.pivot 9 (.leaf 150) (.pivot 3 (.pivot 12 (.pivot 17 (.leaf 43) (.leaf 242)) (.pivot 7 (.pivot 2 (.leaf 5) (.leaf 171)) (.leaf 47))) (.leaf 67))) (.leaf 134))) (.pivot 7 (.pivot 3 (.pivot 19 (.pivot 9 (.leaf 150) (.pivot 14 (.pivot 2 (.leaf 5) (.pivot 12 (.leaf 149) (.leaf 41))) (.leaf 19))) (.leaf 134)) (.leaf 67)) (.pivot 12 (.pivot 3 (.pivot 17 (.leaf 43) (.leaf 151)) (.leaf 67)) (.leaf 12))))))) (.pivot 19 (.pivot 8 (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 36) (.pivot 1 (.pivot 6 (.leaf 0) (.pivot 7 (.pivot 11 (.pivot 12 (.leaf 81) (.pivot 2 (.leaf 5) (.leaf 24))) (.leaf 18)) (.pivot 12 (.pivot 11 (.pivot 2 (.leaf 41) (.leaf 117)) (.leaf 18)) (.leaf 108)))) (.leaf 49)))) (.pivot 6 (.pivot 1 (.leaf 0) (.pivot 12 (.pivot 11 (.pivot 2 (.leaf 188) (.pivot 7 (.leaf 12) (.pivot 17 (.pivot 3 (.leaf 43) (.leaf 2)) (.leaf 52)))) (.leaf 18)) (.pivot 2 (.pivot 7 (.leaf 5) (.pivot 17 (.pivot 3 (.leaf 43) (.leaf 223)) (.leaf 86))) (.leaf 203)))) (.pivot 7 (.pivot 9 (.leaf 150) (.pivot 14 (.pivot 11 (.pivot 12 (.leaf 149) (.pivot 1 (.leaf 109) (.pivot 2 (.leaf 5) (.leaf 203)))) (.leaf 18)) (.leaf 133))) (.pivot 12 (.pivot 17 (.pivot 3 (.leaf 43) (.pivot 2 (.pivot 11 (.pivot 1 (.leaf 41) (.leaf 67)) (.leaf 18)) (.leaf 2))) (.leaf 20)) (.leaf 108))))) (.leaf 134))) (.pivot 11 (.pivot 12 (.pivot 1 (.pivot 7 (.leaf 81) (.pivot 2 (.leaf 41) (.pivot 3 (.pivot 6 (.leaf 0) (.pivot 16 (.pivot 8 (.leaf 3) (.pivot 14 (.leaf 169) (.pivot 17 (.leaf 49) (.leaf 87)))) (.leaf 93))) (.pivot 6 (.leaf 0) (.pivot 16 (.pivot 8 (.pivot 14 (.leaf 169) (.pivot 17 (.leaf 26) (.leaf 80))) (.leaf 2)) (.leaf 93)))))) (.pivot 6 (.pivot 16 (.pivot 17 (.pivot 2 (.leaf 188) (.pivot 7 (.leaf 12) (.pivot 14 (.leaf 169) (.pivot 3 (.leaf 218) (.pivot 8 (.leaf 20) (.leaf 2)))))) (.pivot 14 (.leaf 169) (.pivot 2 (.leaf 188) (.pivot 7 (.leaf 12) (.pivot 8 (.pivot 3 (.leaf 3) (.leaf 80)) (.leaf 87)))))) (.leaf 221)) (.pivot 16 (.pivot 14 (.leaf 169) (.pivot 8 (.pivot 3 (.leaf 3) (.pivot 17 (.pivot 2 (.leaf 240) (.pivot 7 (.leaf 48) (.leaf 1))) (.leaf 80))) (.pivot 3 (.pivot 17 (.pivot 2 (.leaf 23) (.pivot 7 (.leaf 239) (.leaf 1))) (.leaf 243)) (.leaf 67)))) (.leaf 221)))) (.pivot 7 (.pivot 2 (.leaf 5) (.leaf 15)) (.pivot 6 (.pivot 8 (.pivot 1 (.leaf 0) (.pivot 16 (.pivot 14 (.leaf 169) (.pivot 9 (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 20) (.leaf 80))) (.leaf 47))) (.leaf 221))) (.pivot 17 (.pivot 14 (.pivot 16 (.leaf 169) (.pivot 1 (.leaf 0) (.leaf 221))) (.pivot 9 (.pivot 3 (.pivot 1 (.leaf 0) (.pivot 16 (.leaf 218) (.leaf 221))) (.leaf 58)) (.leaf 47))) (.leaf 86))) (.pivot 16 (.pivot 14 (.leaf 169) (.pivot 9 (.pivot 8 (.pivot 1 (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 26) (.leaf 80))) (.leaf 170)) (.pivot 17 (.pivot 1 (.pivot 3 (.leaf 49) (.leaf 58)) (.leaf 170)) (.leaf 86))) (.leaf 47))) (.leaf 108))))) (.pivot 1 (.pivot 6 (.leaf 0) (.pivot 16 (.pivot 8 (.pivot 7 (.pivot 2 (.leaf 5) (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 26) (.leaf 80)))) (.pivot 12 (.pivot 3 (.leaf 3) (.pivot 17 (.leaf 26) (.leaf 80))) (.leaf 12))) (.pivot 3 (.pivot 17 (.leaf 49) (.leaf 151)) (.leaf 183))) (.leaf 18))) (.leaf 46)))) (.leaf 61)) (.pivot 18 (.pivot 16 (.pivot 4 (.pivot 1 (.leaf 29) (.pivot 11 (.pivot 12 (.pivot 14 (.leaf 169) (.pivot 2 (.leaf 178) (.pivot 7 (.pivot 6 (.leaf 12) (.pivot 17 (.pivot 19 (.pivot 3 (.leaf 43) (.pivot 8 (.leaf 48) (.leaf 67))) (.leaf 134)) (.pivot 3 (.pivot 19 (.pivot 8 (.pivot 9 (.leaf 75) (.leaf 175)) (.leaf 142)) (.leaf 134)) (.leaf 21)))) (.pivot 9 (.pivot 19 (.pivot 3 (.pivot 8 (.leaf 75) (.pivot 17 (.leaf 43) (.leaf 74))) (.pivot 8 (.pivot 6 (.pivot 17 (.leaf 20) (.leaf 21)) (.leaf 1)) (.leaf 2))) (.leaf 134)) (.leaf 111))))) (.pivot 7 (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 89) (.pivot 8 (.leaf 2) (.pivot 14 (.leaf 169) (.pivot 17 (.leaf 43) (.leaf 142))))) (.pivot 17 (.pivot 6 (.leaf 89) (.pivot 8 (.leaf 72) (.leaf 67))) (.leaf 21))) (.leaf 14)) (.pivot 14 (.leaf 169) (.pivot 9 (.pivot 19 (.pivot 3 (.pivot 8 (.leaf 75) (.pivot 17 (.leaf 43) (.leaf 86))) (.pivot 8 (.pivot 2 (.pivot 6 (.pivot 17 (.leaf 20) (.leaf 21)) (.leaf 162)) (.leaf 14)) (.leaf 62))) (.leaf 134)) (.leaf 47))))) (.leaf 77))) (.leaf 27)) (.pivot 1 (.pivot 11 (.pivot 12 (.pivot 4 (.pivot 14 (.leaf 109) (.pivot 6 (.pivot 19 (.pivot 7 (.leaf 12) (.pivot 2 (.leaf 41) (.pivot 9 (.leaf 110) (.leaf 111)))) (.leaf 134)) (.pivot 3 (.pivot 2 (.leaf 41) (.pivot 7 (.pivot 19 (.pivot 8 (.leaf 44) (.pivot 9 (.leaf 124) (.leaf 133))) (.leaf 134)) (.leaf 104))) (.pivot 8 (.pivot 17 (.pivot 7 (.leaf 228) (.pivot 2 (.leaf 41) (.leaf 104))) (.leaf 21)) (.leaf 126))))) (.leaf 27)) (.pivot 7 (.pivot 2 (.pivot 4 (.pivot 6 (.leaf 1) (.pivot 3 (.pivot 14 (.leaf 109) (.pivot 19 (.pivot 8 (.leaf 2) (.pivot 9 (.leaf 211) (.leaf 133))) (.leaf 134))) (.pivot 14 (.leaf 109) (.pivot 19 (.pivot 9 (.leaf 211) (.leaf 133)) (.leaf 134))))) (.leaf 27)) (.leaf 14)) (.pivot 6 (.pivot 4 (.pivot 14 (.leaf 109) (.pivot 9 (.pivot 19 (.leaf 110) (.leaf 134)) (.leaf 47))) (.leaf 27)) (.leaf 108)))) (.leaf 18)) (.leaf 25))) (.leaf 61))) 32 41984 (by decide +kernel)
theorem forces_008309 : MaskForcesClause (m := 20) fixedMasks 32 9216 := by
  exact mask_tree_join 15 forces_008310 forces_009123
theorem forces_009616 : MaskForcesClause (m := 20) fixedMasks 32769 9248 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 18 (.leaf 50) (.pivot 16 (.pivot 17 (.pivot 1 (.leaf 25) (.pivot 6 (.pivot 7 (.pivot 2 (.leaf 104) (.pivot 8 (.leaf 20) (.pivot 3 (.leaf 21) (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 12) (.leaf 148)) (.leaf 64)) (.pivot 14 (.pivot 11 (.pivot 12 (.leaf 12) (.leaf 148)) (.leaf 64)) (.leaf 32)))))) (.pivot 12 (.pivot 3 (.leaf 21) (.pivot 8 (.leaf 20) (.pivot 11 (.pivot 2 (.leaf 167) (.leaf 2)) (.leaf 64)))) (.leaf 10))) (.pivot 11 (.pivot 12 (.pivot 2 (.leaf 167) (.pivot 7 (.pivot 3 (.leaf 21) (.pivot 8 (.leaf 48) (.leaf 67))) (.leaf 1))) (.pivot 7 (.pivot 2 (.pivot 3 (.leaf 21) (.pivot 8 (.leaf 74) (.leaf 67))) (.leaf 231)) (.leaf 10))) (.leaf 8)))) (.pivot 8 (.pivot 6 (.pivot 3 (.leaf 126) (.pivot 2 (.pivot 7 (.leaf 104) (.pivot 9 (.pivot 1 (.leaf 25) (.pivot 11 (.pivot 12 (.leaf 167) (.leaf 10)) (.leaf 92))) (.pivot 12 (.pivot 1 (.leaf 25) (.pivot 11 (.leaf 167) (.leaf 92))) (.leaf 10)))) (.pivot 12 (.pivot 7 (.pivot 9 (.pivot 11 (.leaf 12) (.pivot 1 (.leaf 25) (.leaf 92))) (.pivot 14 (.pivot 1 (.leaf 25) (.pivot 11 (.leaf 12) (.leaf 92))) (.leaf 32))) (.leaf 119)) (.leaf 28)))) (.pivot 11 (.pivot 12 (.pivot 1 (.leaf 25) (.pivot 2 (.leaf 167) (.pivot 7 (.pivot 3 (.leaf 237) (.leaf 238)) (.leaf 1)))) (.pivot 1 (.leaf 25) (.pivot 7 (.pivot 2 (.pivot 3 (.leaf 2) (.leaf 238)) (.leaf 231)) (.leaf 10)))) (.leaf 8))) (.leaf 35))) (.pivot 11 (.pivot 12 (.pivot 6 (.pivot 7 (.leaf 12) (.pivot 1 (.pivot 8 (.pivot 3 (.leaf 67) (.pivot 2 (.leaf 41) (.pivot 9 (.pivot 17 (.leaf 142) (.leaf 119)) (.pivot 14 (.pivot 17 (.leaf 142) (.leaf 119)) (.leaf 32))))) (.pivot 17 (.pivot 9 (.pivot 2 (.leaf 41) (.pivot 3 (.leaf 21) (.leaf 2))) (.pivot 14 (.pivot 2 (.leaf 41) (.pivot 3 (.leaf 21) (.leaf 2))) (.leaf 32))) (.leaf 35))) (.pivot 2 (.pivot 8 (.pivot 3 (.leaf 16) (.pivot 9 (.pivot 17 (.leaf 254) (.leaf 49)) (.pivot 14 (.pivot 17 (.leaf 254) (.leaf 49)) (.leaf 32)))) (.pivot 17 (.pivot 3 (.leaf 21) (.leaf 196)) (.leaf 35))) (.leaf 216)))) (.leaf 90)) (.pivot 7 (.pivot 2 (.pivot 6 (.pivot 8 (.pivot 1 (.leaf 1) (.pivot 3 (.leaf 2) (.pivot 9 (.pivot 17 (.leaf 74) (.leaf 49)) (.pivot 14 (.pivot 17 (.leaf 74) (.leaf 49)) (.leaf 32))))) (.pivot 9 (.pivot 1 (.leaf 1) (.pivot 17 (.pivot 3 (.leaf 21) (.leaf 196)) (.leaf 35))) (.pivot 14 (.pivot 19 (.leaf 195) (.leaf 194)) (.leaf 32)))) (.leaf 90)) (.pivot 1 (.pivot 3 (.pivot 6 (.pivot 8 (.leaf 67) (.pivot 17 (.leaf 21) (.leaf 35))) (.leaf 90)) (.pivot 8 (.pivot 17 (.pivot 6 (.leaf 142) (.leaf 90)) (.leaf 28)) (.leaf 148))) (.leaf 172))) (.leaf 10))) (.leaf 37)))) (.pivot 1 (.pivot 2 (.pivot 16 (.leaf 25) (.pivot 11 (.pivot 7 (.pivot 8 (.pivot 6 (.leaf 1) (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 74) (.leaf 116)))) (.pivot 6 (.leaf 1) (.pivot 17 (.pivot 3 (.leaf 21) (.leaf 84)) (.leaf 20)))) (.pivot 12 (.leaf 41) (.leaf 10))) (.pivot 6 (.pivot 8 (.pivot 7 (.leaf 1) (.pivot 3 (.leaf 67) (.pivot 17 (.leaf 142) (.leaf 158)))) (.pivot 17 (.pivot 3 (.leaf 21) (.leaf 84)) (.leaf 57))) (.leaf 8)))) (.pivot 7 (.pivot 3 (.pivot 16 (.leaf 25) (.pivot 11 (.pivot 12 (.pivot 8 (.leaf 44) (.pivot 17 (.leaf 21) (.pivot 6 (.leaf 12) (.leaf 20)))) (.leaf 15)) (.pivot 6 (.pivot 8 (.leaf 67) (.pivot 17 (.leaf 21) (.leaf 57))) (.leaf 8)))) (.pivot 8 (.pivot 16 (.leaf 25) (.pivot 11 (.pivot 12 (.pivot 6 (.leaf 12) (.pivot 17 (.leaf 147) (.leaf 116))) (.leaf 15)) (.pivot 18 (.pivot 17 (.pivot 6 (.leaf 142) (.leaf 8)) (.leaf 158)) (.leaf 37)))) (.leaf 84))) (.leaf 85))) (.pivot 6 (.pivot 11 (.pivot 2 (.pivot 8 (.pivot 7 (.pivot 16 (.leaf 104) (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 74) (.leaf 49)))) (.pivot 12 (.pivot 16 (.leaf 167) (.pivot 3 (.leaf 16) (.pivot 17 (.leaf 254) (.leaf 49)))) (.leaf 10))) (.pivot 3 (.pivot 17 (.leaf 21) (.pivot 7 (.pivot 16 (.leaf 104) (.leaf 219)) (.pivot 12 (.pivot 16 (.leaf 167) (.leaf 219)) (.leaf 10)))) (.leaf 84))) (.pivot 7 (.pivot 12 (.leaf 12) (.leaf 15)) (.leaf 85))) (.leaf 46)) (.leaf 234)))) 32769 9248 (by decide +kernel)
theorem forces_009963 : MaskForcesClause (m := 20) fixedMasks 32768 9249 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 1 (.pivot 2 (.pivot 18 (.pivot 11 (.pivot 12 (.leaf 41) (.pivot 7 (.pivot 14 (.leaf 109) (.pivot 9 (.pivot 6 (.leaf 1) (.pivot 3 (.pivot 8 (.leaf 2) (.pivot 17 (.leaf 43) (.pivot 16 (.leaf 29) (.leaf 20)))) (.pivot 8 (.pivot 17 (.leaf 72) (.pivot 16 (.leaf 29) (.leaf 218))) (.leaf 3)))) (.leaf 32))) (.leaf 10))) (.pivot 6 (.pivot 7 (.leaf 1) (.pivot 3 (.pivot 8 (.leaf 67) (.pivot 17 (.leaf 43) (.pivot 12 (.pivot 16 (.leaf 29) (.leaf 57)) (.leaf 10)))) (.pivot 12 (.pivot 8 (.pivot 16 (.leaf 29) (.pivot 17 (.leaf 236) (.leaf 217))) (.leaf 3)) (.leaf 10)))) (.leaf 8))) (.pivot 11 (.pivot 12 (.leaf 41) (.pivot 7 (.pivot 3 (.pivot 8 (.leaf 2) (.pivot 17 (.pivot 6 (.leaf 1) (.pivot 9 (.pivot 16 (.leaf 49) (.leaf 90)) (.pivot 14 (.pivot 16 (.leaf 49) (.leaf 90)) (.leaf 32)))) (.leaf 35))) (.pivot 17 (.pivot 9 (.pivot 6 (.leaf 1) (.pivot 8 (.pivot 16 (.leaf 52) (.leaf 90)) (.leaf 3))) (.pivot 14 (.pivot 6 (.leaf 1) (.pivot 8 (.pivot 16 (.leaf 52) (.leaf 90)) (.leaf 3))) (.leaf 32))) (.leaf 40))) (.leaf 10))) (.pivot 6 (.pivot 16 (.pivot 17 (.pivot 7 (.leaf 1) (.pivot 3 (.leaf 49) (.pivot 8 (.leaf 20) (.leaf 3)))) (.pivot 3 (.pivot 8 (.leaf 67) (.leaf 35)) (.leaf 40))) (.leaf 37)) (.leaf 8)))) (.pivot 12 (.pivot 7 (.pivot 11 (.pivot 18 (.pivot 14 (.leaf 109) (.pivot 9 (.pivot 8 (.pivot 3 (.leaf 44) (.pivot 17 (.leaf 228) (.pivot 19 (.leaf 124) (.leaf 39)))) (.pivot 19 (.leaf 124) (.pivot 3 (.pivot 17 (.leaf 43) (.leaf 38)) (.leaf 3)))) (.leaf 32))) (.pivot 3 (.pivot 8 (.leaf 44) (.pivot 9 (.pivot 6 (.leaf 12) (.pivot 17 (.pivot 16 (.leaf 49) (.leaf 90)) (.leaf 35))) (.pivot 17 (.pivot 14 (.pivot 6 (.leaf 12) (.pivot 16 (.leaf 49) (.leaf 90))) (.leaf 32)) (.leaf 35)))) (.pivot 17 (.pivot 9 (.pivot 6 (.leaf 12) (.pivot 8 (.pivot 16 (.leaf 48) (.leaf 90)) (.leaf 3))) (.pivot 14 (.pivot 6 (.leaf 12) (.pivot 8 (.pivot 16 (.leaf 48) (.leaf 90)) (.leaf 3))) (.leaf 32))) (.leaf 40)))) (.pivot 6 (.pivot 18 (.pivot 3 (.pivot 8 (.leaf 67) (.pivot 9 (.pivot 16 (.leaf 29) (.pivot 17 (.leaf 43) (.leaf 57))) (.pivot 14 (.leaf 164) (.leaf 32)))) (.pivot 9 (.pivot 16 (.leaf 29) (.pivot 17 (.pivot 8 (.leaf 236) (.leaf 3)) (.leaf 217))) (.pivot 14 (.leaf 164) (.leaf 32)))) (.pivot 16 (.pivot 17 (.pivot 3 (.leaf 49) (.pivot 8 (.leaf 20) (.leaf 3))) (.pivot 3 (.pivot 8 (.leaf 67) (.leaf 35)) (.leaf 40))) (.leaf 37))) (.leaf 8))) (.leaf 5)) (.leaf 14))) (.pivot 11 (.pivot 12 (.pivot 6 (.pivot 16 (.pivot 7 (.leaf 12) (.pivot 2 (.pivot 18 (.leaf 178) (.pivot 17 (.pivot 3 (.leaf 23) (.pivot 8 (.leaf 20) (.leaf 3))) (.pivot 3 (.pivot 8 (.leaf 16) (.leaf 35)) (.leaf 40)))) (.leaf 5))) (.pivot 18 (.pivot 14 (.pivot 3 (.pivot 8 (.leaf 202) (.pivot 17 (.leaf 43) (.leaf 26))) (.pivot 7 (.leaf 12) (.pivot 2 (.leaf 17) (.leaf 5)))) (.pivot 9 (.pivot 19 (.pivot 2 (.leaf 30) (.pivot 7 (.leaf 12) (.leaf 5))) (.leaf 33)) (.leaf 32))) (.leaf 34))) (.leaf 0)) (.pivot 2 (.pivot 7 (.pivot 3 (.pivot 18 (.pivot 6 (.pivot 16 (.leaf 89) (.pivot 8 (.leaf 2) (.pivot 19 (.pivot 9 (.leaf 211) (.pivot 14 (.pivot 17 (.leaf 43) (.leaf 26)) (.leaf 32))) (.leaf 33)))) (.leaf 0)) (.pivot 16 (.pivot 6 (.pivot 8 (.leaf 2) (.pivot 17 (.leaf 117) (.leaf 35))) (.leaf 0)) (.leaf 34))) (.pivot 16 (.pivot 6 (.pivot 18 (.leaf 89) (.pivot 17 (.pivot 8 (.leaf 20) (.leaf 3)) (.leaf 40))) (.leaf 0)) (.pivot 17 (.pivot 8 (.pivot 18 (.leaf 72) (.leaf 34)) (.leaf 3)) (.leaf 49)))) (.leaf 10)) (.leaf 14))) (.leaf 77))) (.leaf 27)) 32768 9249 (by decide +kernel)

#print axioms forces_008310
#print axioms forces_009123
#print axioms forces_008309
#print axioms forces_009616
#print axioms forces_009963

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009615 : MaskForcesClause (m := 20) fixedMasks 32768 9248 := by
  exact mask_tree_join 0 forces_009616 forces_009963
theorem forces_010270 : MaskForcesClause (m := 20) fixedMasks 0 42016 := by
  exact ColourTree.checkMasks_sound (.pivot 18 (.pivot 16 (.pivot 4 (.pivot 19 (.pivot 1 (.leaf 29) (.pivot 11 (.pivot 6 (.pivot 14 (.leaf 169) (.pivot 9 (.pivot 2 (.pivot 7 (.leaf 89) (.pivot 12 (.leaf 30) (.leaf 10))) (.pivot 8 (.pivot 3 (.leaf 75) (.pivot 17 (.leaf 20) (.pivot 7 (.pivot 12 (.leaf 12) (.leaf 24)) (.leaf 99)))) (.pivot 3 (.pivot 17 (.leaf 43) (.leaf 22)) (.pivot 7 (.pivot 12 (.leaf 12) (.leaf 148)) (.leaf 2))))) (.leaf 32))) (.pivot 2 (.pivot 14 (.leaf 169) (.pivot 9 (.pivot 3 (.pivot 7 (.leaf 211) (.pivot 12 (.leaf 178) (.leaf 10))) (.pivot 8 (.pivot 7 (.leaf 211) (.pivot 12 (.leaf 178) (.leaf 10))) (.leaf 67))) (.leaf 32))) (.pivot 0 (.pivot 3 (.pivot 14 (.leaf 169) (.pivot 9 (.pivot 7 (.pivot 8 (.leaf 75) (.pivot 17 (.leaf 43) (.leaf 22))) (.leaf 1)) (.leaf 32))) (.pivot 12 (.pivot 14 (.leaf 169) (.pivot 17 (.pivot 7 (.pivot 8 (.leaf 48) (.leaf 67)) (.leaf 1)) (.leaf 100))) (.leaf 231))) (.leaf 0)))) (.pivot 6 (.pivot 7 (.pivot 3 (.pivot 2 (.leaf 89) (.pivot 8 (.leaf 145) (.pivot 17 (.leaf 43) (.leaf 22)))) (.pivot 8 (.pivot 2 (.leaf 89) (.pivot 17 (.leaf 20) (.leaf 98))) (.leaf 64))) (.pivot 3 (.pivot 2 (.pivot 8 (.leaf 145) (.pivot 12 (.pivot 14 (.leaf 17) (.pivot 9 (.pivot 17 (.leaf 43) (.leaf 22)) (.leaf 32))) (.leaf 10))) (.leaf 59)) (.pivot 8 (.pivot 2 (.pivot 12 (.pivot 17 (.leaf 20) (.leaf 98)) (.leaf 10)) (.leaf 59)) (.leaf 64)))) (.leaf 8)))) (.leaf 134)) (.pivot 7 (.pivot 11 (.pivot 14 (.leaf 169) (.pivot 9 (.pivot 17 (.pivot 12 (.pivot 8 (.leaf 48) (.pivot 3 (.pivot 1 (.leaf 49) (.pivot 6 (.leaf 12) (.leaf 234))) (.leaf 84))) (.pivot 2 (.pivot 1 (.pivot 3 (.leaf 49) (.pivot 8 (.leaf 52) (.leaf 84))) (.pivot 6 (.pivot 3 (.leaf 117) (.pivot 8 (.leaf 20) (.leaf 84))) (.leaf 234))) (.leaf 15))) (.pivot 3 (.pivot 8 (.pivot 2 (.leaf 2) (.pivot 12 (.pivot 1 (.leaf 44) (.pivot 6 (.leaf 12) (.leaf 234))) (.leaf 15))) (.leaf 22)) (.leaf 80))) (.leaf 32))) (.pivot 6 (.pivot 1 (.pivot 3 (.pivot 2 (.leaf 1) (.pivot 19 (.pivot 8 (.leaf 67) (.pivot 17 (.leaf 49) (.leaf 22))) (.leaf 134))) (.pivot 8 (.pivot 17 (.leaf 20) (.leaf 80)) (.leaf 84))) (.leaf 46)) (.leaf 8))) (.pivot 12 (.pivot 11 (.pivot 14 (.leaf 169) (.pivot 9 (.pivot 2 (.pivot 17 (.pivot 3 (.leaf 23) (.pivot 8 (.pivot 19 (.pivot 1 (.leaf 41) (.pivot 6 (.leaf 20) (.leaf 234))) (.leaf 134)) (.leaf 84))) (.pivot 3 (.pivot 8 (.pivot 1 (.leaf 41) (.pivot 6 (.leaf 16) (.leaf 234))) (.leaf 22)) (.leaf 80))) (.leaf 85)) (.leaf 32))) (.pivot 6 (.pivot 1 (.pivot 8 (.pivot 9 (.pivot 3 (.leaf 67) (.pivot 17 (.leaf 20) (.leaf 80))) (.pivot 14 (.pivot 19 (.pivot 3 (.leaf 67) (.pivot 17 (.leaf 20) (.leaf 80))) (.leaf 134)) (.leaf 32))) (.pivot 17 (.pivot 3 (.leaf 49) (.leaf 84)) (.leaf 22))) (.leaf 46)) (.leaf 8))) (.leaf 10)))) (.pivot 11 (.pivot 1 (.pivot 12 (.pivot 6 (.pivot 14 (.pivot 4 (.leaf 109) (.pivot 7 (.leaf 12) (.pivot 2 (.leaf 41) (.leaf 85)))) (.pivot 9 (.pivot 19 (.pivot 4 (.leaf 110) (.pivot 2 (.leaf 41) (.pivot 7 (.leaf 12) (.leaf 85)))) (.leaf 134)) (.leaf 32))) (.leaf 94)) (.pivot 7 (.pivot 9 (.pivot 2 (.pivot 6 (.leaf 1) (.leaf 94)) (.pivot 3 (.pivot 4 (.pivot 19 (.pivot 6 (.leaf 110) (.leaf 94)) (.leaf 134)) (.leaf 15)) (.pivot 17 (.pivot 8 (.pivot 4 (.pivot 6 (.leaf 236) (.leaf 94)) (.leaf 15)) (.leaf 148)) (.leaf 24)))) (.pivot 14 (.pivot 19 (.pivot 4 (.leaf 109) (.pivot 3 (.pivot 2 (.pivot 6 (.leaf 1) (.leaf 94)) (.leaf 15)) (.pivot 17 (.pivot 2 (.pivot 6 (.leaf 1) (.leaf 94)) (.leaf 15)) (.leaf 80)))) (.leaf 134)) (.leaf 32))) (.leaf 10))) (.pivot 6 (.pivot 12 (.pivot 19 (.pivot 4 (.pivot 3 (.pivot 9 (.pivot 2 (.leaf 30) (.pivot 7 (.leaf 12) (.leaf 63))) (.pivot 14 (.pivot 8 (.leaf 202) (.pivot 17 (.leaf 43) (.leaf 22))) (.leaf 32))) (.pivot 7 (.leaf 12) (.pivot 2 (.pivot 9 (.leaf 30) (.pivot 14 (.leaf 17) (.leaf 32))) (.leaf 63)))) (.leaf 221)) (.leaf 134)) (.pivot 7 (.pivot 19 (.pivot 2 (.pivot 4 (.pivot 8 (.pivot 3 (.leaf 2) (.pivot 9 (.leaf 211) (.pivot 17 (.leaf 72) (.leaf 49)))) (.pivot 17 (.pivot 3 (.leaf 43) (.leaf 69)) (.leaf 22))) (.leaf 221)) (.leaf 203)) (.leaf 134)) (.leaf 10))) (.leaf 94))) (.leaf 18))) (.leaf 61)) 0 42016 (by decide +kernel)
theorem forces_009614 : MaskForcesClause (m := 20) fixedMasks 0 9248 := by
  exact mask_tree_join 15 forces_009615 forces_010270
theorem forces_008308 : MaskForcesClause (m := 20) fixedMasks 0 9216 := by
  exact mask_tree_join 5 forces_008309 forces_009614
theorem forces_005316 : MaskForcesClause (m := 20) fixedMasks 0 8192 := by
  exact mask_tree_join 10 forces_005317 forces_008308

#print axioms forces_009615
#print axioms forces_010270
#print axioms forces_009614
#print axioms forces_008308
#print axioms forces_005316

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 13 forces_000001 forces_005316

#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 896, 1408, 1728, 1856, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 257, 258, 260, 264, 288, 513, 514, 516, 592, 608, 1025, 1026, 1032, 1104, 1120]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [132], [80, 544, 576, 1056, 1088], [257], [258], [513], [514], [136], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨25368, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨25137, ⟨[(4,6), (5,6), (0,7), (4,7), (0,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨25170, ⟨[(4,6), (5,6), (1,7), (4,7), (1,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨28210, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (5,8), (0,9), (1,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨5280, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨25236, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨6336, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨31316, ⟨[(4,6), (5,6), (2,7), (4,7), (1,8), (5,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨5125, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨12308, ⟨[(2,7), (4,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6476, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨282644, ⟨[(4,6), (5,6), (2,7), (4,7), (2,9), (5,9)], [132]⟩⟩,
  .edge ⟨101376, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨19008, ⟨[(1,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨196928, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨163849, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨164128, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨202764, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168972, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨196899, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨9233, ⟨[(0,7), (4,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨405516, ⟨[(2,7), (3,7), (2,9), (4,9), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨327698, ⟨[(1,7), (4,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨793172, ⟨[(4,6), (5,6), (2,7), (4,7), (1,8), (5,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨170092, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [132]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26144, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨599043, ⟨[(4,6), (5,6), (0,7), (1,7), (0,9), (4,9), (1,10), (5,10)], [129]⟩⟩,
  .edge ⟨336899, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨402720, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨393521, ⟨[(0,7), (4,7), (0,8), (3,8), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨337920, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨664864, ⟨[(4,6), (5,6), (0,8), (3,8), (0,9), (4,9), (3,10), (5,10)], [257]⟩⟩,
  .edge ⟨664585, ⟨[(4,6), (5,6), (0,7), (3,7), (0,9), (4,9), (3,10), (5,10)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨402441, ⟨[(0,7), (3,7), (0,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨6150, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨279569, ⟨[(4,6), (5,6), (0,7), (4,7), (0,9), (5,9)], [129]⟩⟩,
  .edge ⟨393240, ⟨[(3,7), (4,7), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨6538, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨31378, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨10258, ⟨[(1,7), (4,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨29312, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨203136, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨196618, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨294929, ⟨[(0,7), (4,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨19078, ⟨[(1,7), (2,7), (2,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨196998, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨307360, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨12465, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨307205, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17952, ⟨[(0,8), (5,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨199968, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨12696, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [136]⟩⟩,
  .edge ⟨3238, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨307593, ⟨[(0,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨304128, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨5513, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨98470, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3370, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨176529, ⟨[(0,7), (4,7), (2,8), (3,8), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨405888, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨330, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨19210, ⟨[(1,7), (3,7), (3,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98602, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨398737, ⟨[(0,7), (4,7), (2,8), (3,8), (0,9), (2,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨104608, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393620, ⟨[(2,7), (4,7), (2,8), (3,8), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨402821, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨164229, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨787224, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨283032, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (3,8), (2,9), (5,9)], [136]⟩⟩,
  .edge ⟨3075, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨300440, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [136]⟩⟩,
  .edge ⟨300052, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [132]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨173080, ⟨[(3,7), (4,7), (0,9), (4,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨6307, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨295224, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [136]⟩⟩,
  .edge ⟨295092, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨9528, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [136]⟩⟩,
  .edge ⟨9396, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨169344, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨173460, ⟨[(2,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (3,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨305155, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨327892, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨336992, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨27171, ⟨[(4,6), (5,6), (0,7), (1,7), (0,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨403466, ⟨[(1,7), (3,7), (1,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨107732, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨98400, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨170154, ⟨[(1,7), (3,7), (0,8), (2,8), (1,9), (2,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327793, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨21120, ⟨[(2,8), (5,8), (2,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨166922, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨164012, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨163946, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨333009, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (2,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨340160, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨337093, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98501, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨110801, ⟨[(0,7), (4,7), (1,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨305248, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨305450, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨103616, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨280594, ⟨[(4,6), (5,6), (1,7), (4,7), (1,9), (5,9)], [130]⟩⟩,
  .edge ⟨787026, ⟨[(4,6), (5,6), (1,7), (4,7), (1,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨26245, ⟨[(4,6), (5,6), (0,7), (2,7), (2,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664965, ⟨[(4,6), (5,6), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9), (3,10), (5,10)], [129]⟩⟩,
  .edge ⟨668032, ⟨[(4,6), (5,6), (2,8), (3,8), (2,9), (4,9), (3,10), (5,10)], [260]⟩⟩,
  .edge ⟨398644, ⟨[(2,7), (4,7), (0,8), (3,8), (0,9), (2,9), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨332916, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨205944, ⟨[(3,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨196812, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨209112, ⟨[(3,7), (4,7), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨402604, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (4,9), (3,10), (4,10)], [132]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨305318, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨790066, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (5,8), (0,9), (1,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨225868, ⟨[(4,6), (5,6), (2,7), (3,7), (1,8), (5,8), (2,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨667660, ⟨[(4,6), (5,6), (2,7), (3,7), (2,9), (4,9), (3,10), (5,10)], [132]⟩⟩,
  .edge ⟨793234, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨222793, ⟨[(4,6), (5,6), (0,7), (3,7), (1,8), (5,8), (0,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98633, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨29452, ⟨[(4,6), (5,6), (2,7), (3,7), (3,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨602444, ⟨[(4,6), (5,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9), (1,10), (5,10)], [132]⟩⟩,
  .edge ⟨127557, ⟨[(4,6), (5,6), (0,7), (2,7), (1,8), (5,8), (2,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨569349, ⟨[(4,6), (5,6), (0,7), (2,7), (2,9), (4,9), (0,10), (5,10)], [129]⟩⟩,
  .edge ⟨26377, ⟨[(4,6), (5,6), (0,7), (3,7), (3,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨599369, ⟨[(4,6), (5,6), (0,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (5,10)], [129]⟩⟩,
  .edge ⟨124480, ⟨[(4,6), (5,6), (1,8), (5,8), (0,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨566272, ⟨[(4,6), (5,6), (0,9), (4,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨103756, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨602304, ⟨[(4,6), (5,6), (1,8), (2,8), (2,9), (4,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨201929, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨535104, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨574464, ⟨[(0,9), (5,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨403776, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨279732, ⟨[(4,6), (5,6), (2,7), (4,7), (0,8), (2,8), (0,9), (5,9)], [132]⟩⟩,
  .edge ⟨164163, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨535075, ⟨[(4,6), (5,6), (0,7), (1,7), (0,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403747, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨328024, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [136]⟩⟩,
  .edge ⟨340300, ⟨[(2,7), (3,7), (1,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨170371, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨5420, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨282801, ⟨[(4,6), (5,6), (0,7), (4,7), (0,8), (2,8), (2,9), (5,9)], [129]⟩⟩,
  .edge ⟨786993, ⟨[(4,6), (5,6), (0,7), (4,7), (0,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨167232, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨667817, ⟨[(4,6), (5,6), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9), (3,10), (5,10)], [129]⟩⟩,
  .edge ⟨29221, ⟨[(4,6), (5,6), (0,7), (2,7), (0,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨667941, ⟨[(4,6), (5,6), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9), (3,10), (5,10)], [129]⟩⟩,
  .edge ⟨569504, ⟨[(4,6), (5,6), (0,8), (2,8), (2,9), (4,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨405673, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨405797, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨206872, ⟨[(3,7), (4,7), (1,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨125472, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨600064, ⟨[(4,6), (5,6), (1,9), (4,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨176312, ⟨[(3,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨5315, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨108724, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨282834, ⟨[(4,6), (5,6), (1,7), (4,7), (1,8), (2,8), (2,9), (5,9)], [130]⟩⟩,
  .edge ⟨108561, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨307500, ⟨[(2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨104453, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨819744, ⟨[(4,6), (5,6), (0,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨346112, ⟨[(4,6), (5,6), (1,9), (5,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨12498, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨29254, ⟨[(4,6), (5,6), (1,7), (2,7), (1,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨339974, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨405830, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨405706, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨26179, ⟨[(4,6), (5,6), (0,7), (1,7), (1,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨402755, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨104748, ⟨[(2,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨333844, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨313440, ⟨[(4,6), (5,6), (0,8), (1,8), (1,9), (5,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨10452, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨202115, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨174200, ⟨[(3,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨10584, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [136]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨537216, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨340362, ⟨[(1,7), (3,7), (2,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨10353, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨301172, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (2,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨6245, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨340131, ⟨[(0,7), (1,7), (0,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨167116, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨298328, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [136]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3401, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3269, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨534048, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨575685, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (5,9), (0,10), (5,10)], [129]⟩⟩,
  .edge ⟨337194, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨822848, ⟨[(4,6), (5,6), (1,8), (5,8), (0,9), (1,9), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨819845, ⟨[(4,6), (5,6), (0,7), (2,7), (2,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨295026, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨790097, ⟨[(4,6), (5,6), (0,7), (4,7), (1,8), (5,8), (0,9), (1,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨330769, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨280920, ⟨[(4,6), (5,6), (3,7), (4,7), (1,8), (3,8), (1,9), (5,9)], [136]⟩⟩,
  .edge ⟨103430, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨202022, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨305481, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨305349, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨315397, ⟨[(4,6), (5,6), (0,7), (2,7), (2,9), (5,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨307302, ⟨[(1,7), (2,7), (0,8), (1,8), (2,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨607235, ⟨[(0,7), (1,7), (0,9), (5,9), (1,10), (5,10)], [129]⟩⟩,
  .edge ⟨403660, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (4,9), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨787092, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨345254, ⟨[(4,6), (5,6), (1,7), (2,7), (0,8), (2,8), (0,9), (5,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨174417, ⟨[(0,7), (4,7), (1,8), (3,8), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨824960, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (2,9), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨315552, ⟨[(4,6), (5,6), (0,8), (2,8), (2,9), (5,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨337062, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨199689, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨196713, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨206130, ⟨[(1,7), (4,7), (0,8), (3,8), (0,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨403561, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨107538, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨110770, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨103818, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨537125, ⟨[(4,6), (5,6), (0,7), (2,7), (0,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨340069, ⟨[(0,7), (2,7), (0,8), (1,8), (2,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨167302, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨298002, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨399762, ⟨[(1,7), (4,7), (2,8), (3,8), (1,9), (2,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨300242, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (2,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨824902, ⟨[(4,6), (5,6), (1,7), (2,7), (1,8), (5,8), (0,9), (2,9), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨5222, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18053, ⟨[(0,7), (2,7), (2,8), (5,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨200069, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨9330, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨279666, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (1,8), (0,9), (5,9)], [130]⟩⟩,
  .edge ⟨393554, ⟨[(1,7), (4,7), (1,8), (3,8), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨104841, ⟨[(0,7), (3,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨402538, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨202921, ⟨[(0,7), (3,7), (0,8), (2,8), (1,9), (2,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨203045, ⟨[(0,7), (2,7), (0,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨190026, ⟨[(4,6), (5,6), (1,7), (3,7), (1,8), (5,8), (0,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨190208, ⟨[(4,6), (5,6), (3,8), (5,8), (0,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨173394, ⟨[(1,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨127526, ⟨[(4,6), (5,6), (1,7), (2,7), (0,8), (5,8), (2,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨602118, ⟨[(4,6), (5,6), (1,7), (2,7), (2,9), (4,9), (1,10), (5,10)], [130]⟩⟩,
  .edge ⟨575654, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (5,9), (0,10), (5,10)], [130]⟩⟩,
  .edge ⟨557600, ⟨[(0,8), (5,8), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403846, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨577696, ⟨[(0,8), (2,8), (2,9), (5,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨207252, ⟨[(2,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨307395, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨199852, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨569539, ⟨[(4,6), (5,6), (0,7), (1,7), (1,8), (2,8), (2,9), (4,9), (0,10), (5,10)], [129]⟩⟩,
  .edge ⟨170309, ⟨[(0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BTEbAkVVAP8LAFtfAAGlAAB6AB-hAAJXAAAkAA9DAAMNAAC8AAiZAAPPAAAUAARnAAEMAATFAAGWAAVJAAG6AAbRAAYjAAAsAAaHAACKAABWAAhHAAgTAAfjAABiAACQAAGmAAAEAAknAAEMAAmJAAG6AAwHAAvPAAqFAAB-AAuTAAtdAABAAAAiAAA8AAAYAA4TAAzdAABAAA3RAA2jAAAsAABWAAGUAA8FAA7PAAB-AAAYAAA8ABpZABAPAAAUABUTABDdAABAABFnAAEMABTJABOHABJjAACgABLFAAAeABNNAAC8AAACABQFAAAeABSNAAC8AAACAADaABmFABfHABYjAAAwABaRAAEoABcJAAAeABeNAAC8AAHYABhJAAAeABjnAAEMABlNAAC8AADcABoNAAC8AAACABrNAAC8AB3dABuTAABAABwnAAEMAB2JAB1FAB0PAACqAAAYAABSAADcAB9JAB8PAB7FAACqAABSAAAYAADaAD2JAC3PACCZAAAUACcXACFNAAAQACHDAABcACNRACKjAAAsACMHAACoAABiACXTACQdAABAACSnAAEMACWHACVjAACgAAAoAACGACbHACajAACgAAAoAACGAC2dACfTAABAAChFAACqACrjACkHAACgACmRAAAsACqDACpNAAHUAAAgAABSAC1HACuRAACoACwnAAEMAC0DACzNAAHUAAAoAABSAAAuAAFSADLXAC6NAAAQAC8DAABcADCHAC_RAACoADBjAACgAAAoADKFADFnAAEMADJRADIjAAAsAABiAACGAAACAD1dADOTAABAADcjADRHAACgADTRAAAsADbFADWZAAAeADaDADZNAAHUAAAYAABYAAAEADsZADfFAAAeADnDADiNAAHUADmHADlRAACoAAAoAADqADrHADqRAACoAABoAABiAD0RADvHAACoADzDADyNAAHUAAAYAABiAABgAAFSAD4nAAEMAFsDAEjXAD8NAAAQAEUPAEHHAEARAACAAECFAAB2AEEZAAAUAEGjAADEAAAoAEJFAAB2AETRAEMZAAAUAESdAEPTAABAAERjAAAsAABWAAAiAAEiAEcHAEXRAACAAEbFAEajAADEAAAoAACyAEiFAEhRAEgjAAAsAABWAAEiAACyAFPNAE-FAEnBAAAAAEzHAEqZAAHOAEydAEtjAADIAEvPAAACAExRAACGAABgAAFSAE9dAE2TAABAAE4PAAACAE8RAE7jAAAsAABWAACWAAFSAFOdAFBTAABAAFJHAFERAACGAFIPAFHZAAAUAAFkAAGmAFNPAFMZAAAUAAFkAAGmAAFSAFrdAFSTAABAAFmFAFdRAFaHAFXPAAAEAFZZAAEoAAAYAFcjAAAsAABWAFlHAFkjAFhPAADGAFjZAAAwAAAYAAAoAACWAFqPAFpZAAAUAAA8AACyAAFSAAA6AKhBAFwJAAA2AHODAFzXAACaAGjZAF2FAAAcAF4PAAAUAGKHAGBhAF8jAABiAF-RAAAGAGAlAABEAACQAGDNAAAAAGJlAGGjAABQAGIRAAAGAAAoAACyAGUlAGNhAABEAGPNAAAAAGTRAGSjAABGAADqAAAEAGWNAAAAAGihAGhRAGanAABCAGgTAGddAABAAGfjAAA0AABWAAGmAAAEAACyAGlNAAAAAG9hAGolAABEAGydAGrTAABAAGtnAABCAGxFAGwPAAAKAAAYAAA8AG4HAG3PAG2FAAAKAAAiAAAYAG8RAG7jAAA0AABWAAGUAHNPAHAFAAAKAHMlAHHjAHEHAABQAHGRAABGAAAgAHLHAHKRAAAGAAAoAAAuAAFkAAAYAI2FAHRZAAAcAHTPAAAKAH7XAHWNAAAQAHklAHZhAABKAHfjAHcHAABQAHeRAABGAACGAHjHAHiRAAAGAAAoAABiAHwHAHpTAHodAABAAAFIAHvhAHsjAAGyAHuRAAAGAAHYAAA6AH6RAH1TAH0dAABAAAFIAH5hAH4jAAByAABWAAA6AACGAIjlAIQHAH_jAABQAIJTAICdAABAAIINAIFRAAAGAIHhAAC0AABgAAAYAIPNAIMRAAAGAIOhAAC0AABgAAAYAIiRAIbTAIUjAABGAIWdAABAAIaNAIZhAAC0AABiAAAYAIhNAIejAABGAIghAAC0AABiAAAYAABYAI1dAImTAABAAIuRAItnAIqHAAAGAIsjAABMAABWAAD4AI0HAIzjAIynAABOAAD4AAHIAABYAADaAJwlAJJXAI6NAAAQAI8hAABKAJCjAI_HAABQAJBRAABGAACGAJIPAJHHAJGRAAAGAAAoAABiAAACAJvZAJMPAAAUAJgHAJPjAABQAJZTAJSdAABAAJYNAJVRAAAGAJXhAAC0AABoAAACAJfNAJcRAAAGAJehAAC0AABoAAACAJuRAJjjAABGAJtNAJqTAJndAABAAJphAAC0AABiAJshAAC0AABiAAACAAAEAABSAKIXAJzNAAAQAKHPAJ-HAJ3ZAAAUAJ5RAAAGAJ9hAJ8jAAGyAAHYAAA6AKGRAKFjAKCZAAAUAKEhAAByAAA6AABWAACGAAACAKgZAKLPAAAUAKfdAKOTAABAAKeNAKXHAKSRAAAGAKWjAKVhAAG0AAA6AACQAKdRAKcjAKbhAAAoAAA6AABWAAAEAAACAADaAABSAMbJALMDAKlNAAHUAKnXAABcAKtFAKqPAACqAKsZAAAeAAAYAK7RAKwHAACoAK6jAK3PAK0ZAAAUAK2hAAG2AAFOAK5hAAG2AADQAAAqALFPAK-ZAAAUALEhALDHALCjAABiAAH8AAAgAAFOALLhALKHALJjAABiAACUAAAEAADQAL2FALPPAACqALjHALSRAACoALihALbXALWlAABKALYjAAE8ALaNAAAQAAEcALdZAAAeALhNALgjAADoAAEmAAAYAAAyAL1hALsXALnNAAAQALrRALqjAAByAAAqAACGALuZAAAeAL0RALzjALyNAAAoAAAYAAAqAABYAAAyAMahAMHXAL6NAAAQAMARAL9jAAByAL_HAACoAAAqAMGPAMFHAMEjAAE8AAEcAACGAAACAMLPAMKZAAAUAABSAMTRAMSNAMPjAAAoAMRHAACoAAAqAAACAMZNAMYHAMXjAADoAACUAAAEAAACAAAyAP7lAOGhAMfXAABKANRZAMiPAAAUAM0FAMlDAAFYAMtHAMoRAAEoAMqjAAA4AMsNAAC0AAEcAMvNAAC0AMzRAMyjAABGAAAqAACGAM2NAAC0ANERAM9TAM6dAABAAM8nAAGEAAGGANDDANAjAABGANCHAAGIAAAqAAACANQDANPHANMTANJdAABAANLjAABiAACUANOjAABiAACUAAAEAAACANTNAAC0AOFPANoDANXFAAGwANdRANajAABGANcHAAGIAAAqANnHANkTANhdAABAANjjAABiAAH8ANmjAABiAAH8AAAgAN4RANrjAABGANzTANudAABAANyFANxHAAAEAAAqAABSAN3FAN2HAAAEAAAqAABSAOEHAODFAOATAN9dAABAAN_jAADuAAEcAOCjAADuAAEcAABSAACGAAAYAPEjAOJRAABGAOfNAOMXAAAQAOWZAOVDAOQPAAAUAOSFAAHOAOUHAAHcAAAEAAAyAOeDAOdFAOaPAAACAOcHAAHcAAHaAAFOAAAyAPDHAOyFAOjZAAA4AOlPAADuAOtTAOodAABAAOsDAOrXAAC4AAAYAAAyAOxXAOwDAAC4AAAyAAAYAPCPAO7TAO2ZAAAUAO6DAO5XAAC4AAFOAAAyAPBDAO-XAAC4APAZAAAUAAFOAAAyAADQAAD8AP6DAPbNAPIXAAAQAPSZAPLPAAAUAPNFAAHOAPRHAPQRAACGAACUAAAqAPaFAPVPAAACAPZHAPYRAACGAABgAAAqAAFOAPnPAPeZAAAUAPmHAPlRAPiXAACAAPkFAAAEAAFOAAAoAAAqAP5FAP4RAP3HAPyTAPtdAABAAPvXAACAAPxZAAEoAAAYAP0XAACAAP2ZAAEoAAAYAAAqAAAoAADQAAAyAABkAXofASlBAQAlAAB6ARMhAQDDAAAyAQFXAAAkAQpZAQSPAQJNAADYAQLJAAA2AQRdAQOTAABeAQQnAAEMAADcAADaAQUFAAAcAQWJAAA2AQoNAQfHAQedAQbnAAEMAQdTAAEKAAGmAADaAQndAQinAAEMAQmRAQlTAAEKAAGmAAAEAADaAAACAQrJAAA2ARLdARCNAQ3HAQwRAAD8AQyjAAAqAQ2PAQ1FAADQAABSAAHIARBFAQ6PAADQAQ8nAAEMARARAQ_TAAEKAAD4AABYAABSAREnAAEMARKPARJFARITAADeAADcAABSAAAYAADaAROJAAA2ASkDARRXAACaAR7ZARoPARndARWTAABeARYnAAEMARiHARbRAAB8ARdFAAAcARfNAAFEARhjAAAqAAAoARmRARljAACsAABWAACWAAFSARqFAAAcARyHARtjAAAqARxNARwRAACGAACQAACyAR6NAR5RAR4dAR3jAAEcAABWAAFSAAAEAACyASjdASiFASPPASATAADeASCnAAEMASKHASFRAAAEASHNAAACASJjAAAqAAAoASORASNjAACUAABWAACWAShNASajASTHAAAqASVnAAEMASXRAAEcASZTAAFeAACWAScnAAEMASgHASfRAACGAABgAABWAAAYAAFkAAFSAAA6ASnlAAB6AVLJATEXASrDAABcATDNASuhAAAkAS0RASxHAAFuASzjAAEuAABiAS8PAS3ZAAAYAS7HAS6jAACgAAA0AAAGATCFATBHATAjAACgAAA0AAAGAAAKAAAAAT-ZAT7PATcNATJhAADYATbdATMTAABeATURATPjAACsATRDAAFUATTHAAB0AABiATWDAAFUATaHATZjAACgAAA0AAAGAAFSATuRATfjAACsATpdATiTAABeATkHAAB0AToDATnhAAG6AAG0AAAAATthATsDAAG6AAAAAAFSAT6DATxhAAG6AT5dAT0TAABeAT4HAT3jAACgAAAoAAAGAAFSAAAAAT9FAAAeAAAKAUwDAUXNAUChAAG6AUWdAUNRAUGHAACGAUIjAAHmAUMFAULPAAACAAHeAAAuAUVHAUQjAACgAUUFAUTPAAACAABgAAHgAAAGAAFSAUZhAAG6AUljAUkdAUjFAUiPAUfRAACuAUhHAACgAAAGAAAYAAF4AAFSAUvFAUuPAUtdAUsHAUrRAAAEAAAoAAG0AAFSAAAYAAF4AVKPAVJFAU-HAU9NAU2hAAC6AU4RAAAEAU8dAU7jAACgAAA0AAFSAAAAAVINAVBhAAC6AVHRAVGdAVFjAACuAABiAAFSAAAGAAAAAABSAACiAWZhAVOnAAEMAWCRAVrNAVePAVTZAADYAVVjAAAoAVdHAVYFAAAEAVaXAAAkAVcDAACGAABSAABWAVqTAVhdAAEKAVjXAAAkAVpZAVoDAVnFAAGWAAAKAADaAAEqAAEsAWBDAV2ZAVvFAAGWAV1PAVyjAACsAV0HAAG-AABWAAAKAV4XAAAkAWAFAV_PAV8jAABoAV-HAAAEAABWAAAYAAF4AAAAAWYHAWXjAWGDAABiAWWNAWPPAWKZAADYAWMXAAAkAWOFAADqAABSAWRXAAAkAWVZAWUFAAAwAAAKAACiAAAAAABIAAAGAXnNAXmDAXDRAWyXAWlPAWgZAAAYAWiHAACGAWkjAAEuAABWAWnHAACGAWpnAAEMAWxTAWsdAAAmAWwFAWvZAABSAAEqAAAKAAEsAXCdAW1nAAEMAXBTAW4HAACGAW-ZAW7PAABeAW9FAAFWAAAKAXAjAAHkAABWAAEsAAFSAXRFAXQHAXPjAXIXAADEAXOdAXLnAAEMAXNTAAHiAAEsAAFSAABIAAAGAXlPAXUnAAEMAXkHAXdXAXcTAXZdAAAmAXbZAAAYAAAiAAEsAXjZAXiTAXhdAABeAAFSAAEsAAFkAAAGAAAKAAA6AADAAegBAbdhAZclAXtXAABKAXvDAABEAYjZAYAPAXzFAAAcAX1NAADMAX7HAX4RAAB8AX6jAABQAAAsAX_RAX-jAACEAADIAACGAYCFAAAcAYcHAYFjAABQAYRdAYIJAAA2AYQRAYPNAYMTAAEGAYOnAAEIAAHuAAACAAAsAYbTAYaRAYVJAAA2AYZNAYYnAAEIAAHsAAACAAAsAABmAYiNAYhRAYgjAAAoAADGAAAEAAACAY3PAY2FAYtjAYoHAABQAYqRAACSAYsNAADOAACGAYvJAAA2AYxNAADOAY1HAY0RAAAEAAAsAADIAABSAZTHAY6jAABQAZGdAY9JAAA2AZFNAZERAZBTAAEGAZDnAAEIAAHuAAAsAAAYAZSTAZRFAZQRAZLJAAA2AZPNAZOnAAEIAAHyAAAYAAAsAABSAADCAZbFAZaNAZZRAZYjAAAoAAC-AABYAAAYAABSAZeJAAA2AaInAZhDAABCAaHNAZyHAZlXAAFAAZrZAZoPAAEQAZqFAAAcAACmAZxFAZuRAAEIAZwjAABOAAAsAABSAZ-PAZ1XAAFAAZ3ZAAEQAZ9RAZ8FAZ7jAAAoAABWAABSAACkAaGRAaBXAAFAAaFFAaEjAAAoAABWAACmAACkAAGOAbcTAa_PAamdAaNFAADeAaPZAABeAadNAaWHAaTDAAFeAaVXAAAmAABSAaYDAAFeAacRAabXAAAmAABSAACkAalDAaiHAahXAACaAAF2AakXAACaAAF2AAGOAa6NAa1HAauRAarXAAGAAatDAACGAADaAa0jAaxFAADqAazZAAESAAAiAAAsAa5RAa4jAAAoAABWAACkAa-DAa9XAACaAAFmAAGOAbbFAbCZAAAcAbadAbPHAbKNAbHRAAEGAbJjAAD6AAAsAbODAbNXAACaAAAYAAGOAbVNAbURAbTjAAAoAABWAACkAbZDAbYXAACaAAAYAAGOAAGuAACmAAFQAefNAdiPAcPZAbiDAAFEAbkFAAAcAb4RAbnHAAB8AbxTAbqdAABeAbwjAbtlAACEAbvXAAAYAAFSAABiAb1lAb0jAACEAABiAb3JAAA2AAA6AcETAb7dAABeAcDHAb-XAAAYAcClAcBjAABQAAAsAAFSAACKAcOHAcJlAcIjAABQAAAsAcNnAcMJAAA2AAA6AAFQAACKAclXAcSDAACaAcUJAAA2AceHAcXFAAGCAcdlAcajAABQAccRAAGAAAAsAAA6AcklAcjRAcijAAEYAABiAACKAAA6AdPFAc6TAcpdAADeAc5lAcyjActRAACSAcvHAABQAcxDAAACAACKAc0DAAACAc4HAc3RAAAEAAAsAABiAAFSAdKlAdDjAc-RAACSAdAHAABQAdCDAAACAACKAdFDAAACAdJHAdIRAAAEAAAsAABiAdMDAAACAdOJAAA2AAA6AdRJAAA2AdhlAdaHAdVjAABQAdZDAdYRAACGAAAsAABSAdgDAdfRAdejAAFgAAAuAAFiAABSAAFkAd4DAdlXAACaAd3ZAdoFAAAcAdqJAAA2Ad2lAdxHAdujAABQAdwRAACGAAAsAd1RAd0jAAFgAADGAAAEAACmAACOAeeFAd7ZAAAcAedXAeQHAd_JAAA2AeJTAeCdAAAmAeIlAeFjAABQAeHRAAGAAAAsAAA6AePlAeMjAABQAeORAAGAAAAsAAA6AeSJAAA2AeclAebRAeYTAeXjAAEYAABiAeajAAEYAABiAACKAAA6AACOAAB-AAC8Ai6hAgDlAekXAABKAfUZAfBPAeoNAADMAfADAerFAAFYAe1HAeuRAAFyAeyTAexjAABiAAAsAe0jAABiAAAsAe7TAe6RAe5jAACEAAAqAAAGAe_RAe-jAACEAAAqAAAGAAAAAfTFAfEDAAFYAfMHAfHjAAA4AfLRAfKNAAEkAAAAAAAsAfSNAfRRAfQjAAAoAAAqAAAGAAAAAAAKAfwDAfhNAfcRAfZHAACGAfbjAAAoAAAqAfgHAffjAABiAAAsAAAGAfvFAfuPAfpjAfmHAABiAfoRAABoAAAGAftHAfsRAAAEAAAsAAAqAAAYAAF4AgCPAgBNAgAFAf7HAf2JAACyAf4RAAAEAf6jAADqAAAsAf_RAf-jAAAoAAAqAAAGAABSAAAAAACiAi5JAiMPAg_ZAgkNAgJXAAAYAgXHAgMFAAAeAgORAAB0AgUTAgRdAABeAgTjAADsAAAsAgWnAAEQAAFQAghTAgadAABeAgcnAAEQAggRAgfjAAAoAAAqAAAGAgjnAAEQAAFQAg-DAgnXAABcAgrTAgqdAABeAAFmAg9nAguFAAAeAg2HAgxRAAB0Ag1dAg0jAABiAAAsAAAmAg8RAg7dAg6jAADiAAAqAAAmAAAGAAFQAAAAAhTXAhQNAhDFAAFoAhJHAhGRAAFuAhIjAAE8AAAsAhLnAAFAAhPTAhOdAAAmAAGeAAFQAhSDAABcAAAAAhvNAhgFAhbHAhYRAAAEAhajAADqAAAsAhfRAhejAAAoAAAqAAAGAhoRAhnDAhkHAACGAhmjAAAoAAAqAABSAhuHAhtDAhsjAABiAAAsAABSAAAGAiLFAh-HAhzRAAAEAh9DAh4TAh3dAAAWAAFmAh8dAh7jAABiAAAsAAAmAAAAAiKDAiJRAiETAiDdAAAWAAFmAiIdAiHjAABoAAAqAAAmAAAGAAAAAAF4Ai4FAiPZAAAeAihXAiSnAAFAAigTAifdAiaHAiXDAABcAiZNAAAmAAAAAicNAAAmAieDAABcAAAAAAGuAAFQAi3DAi2dAitHAisNAinRAACGAipTAAAOAirjAABiAAAsAAAYAi1NAi0RAixTAAAOAizjAAAoAAAqAAAGAAAYAAGuAACiAAAKAABkAkUNAkTDAjoPAjVZAjAJAAFUAjUlAjHRAjEjAACEAjGHAACGAAAqAjPTAjKdAABeAjOHAjNjAAFcAAAsAAAGAjTHAjSjAAFcAAAsAAAGAABkAjXFAAACAjnXAjaJAABcAjmlAjhHAjeRAACGAjgjAAC4AAAsAjlRAjkjAAEYAAAqAAAGAABkAAFOAkSFAj5ZAjsJAAAeAj4lAjzHAjwjAAA4AjyRAACGAAAsAj3RAj2jAAFaAAAqAAAGAABkAkRXAj8JAABcAkQlAkHHAkARAACGAkETAkDjAAC4AAAsAkGjAAC4AAAsAkPRAkMTAkLjAAEYAAAqAkOjAAEYAAAqAAAGAABkAACOAAAKAAAyAAC8BABXAx4ZApDPAkaNAAAYAmULAlLfAkelAABqAkghAACOAk2DAkjBAACiAklJAABcAknnAAE2AktHAkqRAABYAksjAAC-AAAoAk1RAk0dAkxTAABeAkzjAAAsAABWAABUAAEiAlKJAk5nAAE2Ak7BAABsAlBHAk-RAAB0AlAjAAFCAAAoAlJdAlETAABeAlIRAlHjAAAsAABiAACGAAGiAAA6AlxBAlODAACiAlQJAABsAlijAlZHAlUFAAAKAlWhAAHeAlYlAAE4AAA6AlhRAlcnAADiAlelAACEAlghAABgAAA6AACGAlshAlllAABKAlnnAAFAAlrHAlqRAAAGAAHYAABWAlwHAlvRAAAGAAAoAABiAmDDAl0JAABcAmClAl3hAABKAl9RAl6jAACEAl8HAABYAAAqAmBHAmAjAAC4AAAoAAD8AABkAmThAmGlAABKAmSJAmNRAmKjAABgAmMHAAB0AAAqAmRHAmQjAAE8AAEcAACGAABkAAAyAnkDAmphAmYlAABKAmaJAABcAmcnAAFAAmkTAmfdAABeAmjBAmifAAAyAAEWAABUAmofAmnBAAAyAAEsAAFQAmrJAABcAnLRAm2lAmvjAACEAm1fAmyBAACwAm0HAABYAAG0AAC8AnCTAm5dAABeAnBBAnAfAm9jAAEmAm_HAABYAABWAAC8AABUAnKBAnJfAnGjAAEmAnIHAABYAABWAAC8AADAAnjfAncBAnPlAACwAnXTAnSdAABeAnWHAnVjAAAqAAAoAAEiAnbHAnajAAAqAAAoAAEiAnilAnhHAngjAAC4AAAoAAAGAADAAAC8AochAnnlAABKAoJJAn8RAnrjAABgAn1TAnudAABeAnwnAAFAAn0fAnzBAAFKAAAAAAEWAn5fAn4BAAFKAAAAAn7nAAFAAAFQAoIBAn_fAAFKAoFTAoCdAABeAoEnAAFAAAEWAoHnAAFAAAFQAAAAAobfAoaBAoNnAAFAAoVHAoQRAAHaAoUTAoTdAABeAAHWAADcAoZTAoYdAABeAAHWAADcAAAAAAGOApCfApBBAoslAohFAABuAonRAokHAAB4AomjAACEAABiAorHAoqjAAAqAAAoAACGApAJAozRAowjAACCAoyHAAB0AABiAo7TAo2dAABeAo6HAo5jAAAqAAAoAACGAo_HAo-jAAAqAAAoAACGAAA6AAAAAAC8AsBFAqolApHhAABKApJDAABSAp3BApMfAABuApaLApPNAAF4ApVjApSHAAA4ApURAAE6AACGApZHApYRAAAGAAAoAABiApkHApjNApeJAAAeApgjAAA4ApiRAAAgAAAsAAC8Ap2NAptTApoJAAAeApsRAprjAAEYAABiAACKAp1RAp0dApxJAAAeApzjAAEYAABiAABwAACKAAC8AqVNAqEHAp7JAAAeAqDfAp-LAADUAqAjAAA4AqCRAAAgAAA0AAAyAqUfAqHLAADUAqPdAqKJAAAeAqORAqNjAAEYAABiAAAGAqTRAqSjAAEYAABiAAAGAAAyAqfHAqYjAAA4AqeLAqdfAqcRAAFMAAAoAAAyAAAAAqnLAqmfAqlRAqkjAAAsAABiAACGAAAyAAAAAqqJAAAeArSBAqtDAABSArRhArANAqxfAAFOAqzLAAF4Aq1nAAFAAq_TAq6HAq5dAAAmAAEWAq-RAq9dAAAmAAEWAACkAAFQArCfAAFOArQLArFnAAFAArLHArIRAAAGArKjAAAuAAHYArPRArOjAAHgAABWAACGAAGOAAA6ArUDAABSAsAhArxNAriHArZnAAFAArhfArcLAAC8ArgTArfdAAAmAABUAAEsAABkArwfArlLAAC8ArvRArqTArpdAAAmAABUArudArtjAAAoAABWAABUAAAGAABkAr_LAr-fAr5HAr2jAAAuAr4RAAFiAAHYAr9RAr8jAAAsAABWAACGAABkAAAAAAA6At5lAsEhAABKAtWDAsxNAsYLAsJfAADUAsLBAAAAAsNJAABcAsTHAsQRAACGAsSjAAC4AACUAsXRAsWjAAEYAAAqAAAEAsaJAABcAswBAsdfAACwAsnHAsgRAACGAskTAsjjAAC4AAAsAsmjAAC4AAAsAsvRAssTAsrjAAEYAADGAsujAAEYAADGAAAEAAAKAtDBAs0fAACwAtCLAs3JAABcAs9HAs6RAAAGAs8jAAC4AAAoAtBRAtAjAAEgAADqAAAEAAC8AtNHAtMfAtLLAtIRAADWAtKjAAC4AAAoAAAKAADQAtVfAtULAtTRAtSjAAAsAADqAAAEAAAKAADQAt4NAtpLAtafAADUAtoBAtjHAteJAAF0AtgRAAAGAtijAAG4AABoAtnRAtmjAAEYAABiAAAEAAAyAt3fAt2BAtxHAtuRAAGaAtwjAAAqAABoAt1RAt0jAAEYAABiAAAEAAAKAAB-AAACAvXJAt8DAABcAvWNAunhAuULAuBfAAC8AuDBAAF0AuFnAAFAAuNHAuIRAAFuAuMTAuLdAAAmAAEWAAGMAuTRAuSTAuRdAAAmAAEWAAGMAAAEAumBAuXfAAFKAuZnAAFAAulTAugHAudRAAFuAufdAAAmAAEWAukRAujdAAAmAAEWAAAEAAFQAAAKAvDLAuqBAAF0AvCfAu3HAuuRAAFuAu0TAuxnAAEUAuzdAAAmAAGiAu2jAAFsAABoAvBRAu-TAu7nAAEUAu9dAAAmAAGiAvAjAAAsAABiAAAEAAAyAvVfAvUdAvNRAvIHAAFuAvMBAvLjAAGqAABiAAAKAvTBAvSHAvRjAAAqAABoAAAEAAAKAAGoAAB-AAACAw9LAwSNAvvBAvcDAAAAAvuhAvnHAvgfAAC8AvinAAFAAvkRAAAGAvmjAAG0AACQAvpnAAFAAvtRAvsjAAAoAABWAAAEAAA6AwRfAvyhAAC8AwATAv_DAv6HAv3RAACGAv5dAAAmAABUAv-RAv9dAAAmAABUAAAEAAA6AwQDAwJHAwERAACGAwIdAwHjAADIAACQAABUAwPRAwOdAwNjAAAsAABWAABUAAAEAAA6AABkAw8hAw7DAwiBAwbHAwYRAAAGAwajAABiAACQAwdnAAFAAwhRAwgjAAA0AABWAAAEAw6fAwvHAwmRAACKAwqTAwpdAAE-AABUAwudAwtjAABiAACQAABUAw5RAw0TAwzdAAE-AABUAw4dAw3jAAAsAABWAABUAAAEAABkAAACAACyAx3fAx2BAxbhAxCDAAAyAxaNAxPHAxGRAAD8AxKTAxJdAAAmAAEaAxOdAxNjAAAqAACQAABwAxZRAxUTAxTdAAAmAAEaAxYdAxXjAAAoAABWAABwAAAEAAACAx1NAx0DAxpHAxgRAACGAxkTAxjdAAAmAAEaAxodAxnjAAAqAACQAABwAxzRAxuTAxtdAAAmAAEaAxydAxxjAAEcAABWAABwAAAEAAA6AACyAAAKAACmA2mlAx7hAABKA0DDAyyNAx_JAABcAyTLAyCfAADUAyEBAAAAAySFAyHPAAACAyNHAyKRAACGAyMjAAC4AACsAyRRAyQjAAEYAAAqAAB8AAAcAyxPAyWFAAACAykHAyZRAACGAyjBAycfAACwAygTAyfjAAC4AAAsAyijAAC4AAAsAAAcAywBAynfAACwAyvRAysTAyrjAAEYAAAwAyujAAEYAAAwAAEoAAAcAAAUAzafAy1BAACwAzFLAzEFAy5PAADwAy_HAy8RAADWAy-jAAC4AAAoAzDRAzCjAAAsAAESAAB8AAAcAzZPAzQHAzJJAABcAzPFAzMRAAAEAzOjAAC4AAAoAAAcAzYFAzTJAABcAzXRAzWjAAHwAAG0AAAGAAAcAAAUA0CPA0BLAzuBAzfJAABcAznRAziFAAAKAzkHAAAGAzmjAAEgAAAwAzpFAAAKAztHAzsjAAC4AAAoAAEOAz4HAzxJAABcAz3FAz0RAAAEAz2jAAC4AAAoAAAcA0AFAz7JAABcAz_RAz-jAAHwAAAqAAD8AAAcAAC8AADYA1tNA0qfA0HLAADUA0XBA0WPA0LFAAGcA0RHA0ORAAGaA0QjAAAqAAGYA0VRA0UjAAEYAABiAAEoAAAUA0hRA0gPA0fFA0cHAAAEA0ejAAEYAABiAAAcAAAUA0pPA0oFA0nHA0mjAAGkAAA0AAAGAAAcAAAUA1sFA1NPA08HA0vJAAFoA07BA0yLAAAKA00RAAAEA04TA03jAAGkAAAsA06jAAGkAAAsAAAyA1MBA0_LAAAKA1HTA1CJAAFoA1GRA1FjAAEYAABiAACKA1LRA1KjAAEYAABiAACKAAAyA1jRA1adA1XHA1SJAAFuA1WLA1VBAAAGAAAyAAAUA1ZjAAEYAABiA1iLA1hBA1eHAAAGA1gjAAEYAABiAAAyAAAUA1rLA1qBA1pHA1ojAAG4AACsAAG-AAAyAAAUAAGWA2dfA2KBA17LA12RA1zHAAAGA11jAAAsAABiA16HA15jAAAqAAAoAACGA2JFA2IPA2DjA2AHAAAqA2CRAACUAACGA2HHA2GRAAAEAAAoAABiAAAUAAHOA2cLA2bPA2aFA2VHA2QJAACmA2SRAAAEA2UjAADGAAAoA2ZRA2YjAAAsAABiAACGAAAcAAFEAAAAA2lLA2kBA2jPA2iFAAAKAAGWAADYAAAyAAC8A6UJA4_LA3gBA2rNAAF0A27fA2uhAAFKA2wDAABcA22HA2zRAAAGA21jAAAqAAAoA26RA25jAAAsAABiAACGA29DAABcA3RPA3AFAAAKA3QhA3JHA3EnAAFAA3ITA3HdAAAMAAEWAAHMA3LnAAFAA3PTA3OdAAAMAAEWAAHMAAGWA3fhA3UnAAFAA3eTA3ZHA3YdAAAMAAEWA3dFA3cdAAAMAAEWAAACAAGsAADYA4UfA4BNA3khAAC8A3mDAABcA4AFA3pPAAFoA31HA3sRAAFuA3yTA3vnAAEUA3xdAAAmAAGiA30jAAFsAAFqA3_RA38TA35nAAEUA37dAAAmAAGiA3-jAAAsAABiAAB8AAAcA4DDAABcA4TPA4SFA4HhAAFGA4NHA4KRAAAEA4MjAADGAAAoA4RRA4QjAAAsAABiAACGAAAcAAFEA4-FA4nPA4YDAABcA4mhA4bNAAFoA4hHA4eRAAAEA4gjAAE8AAEcA4lRA4kjAAH0AAAqAACGAAAyA4pDAABcA49hA48NA4tnAAFAA41HA4wRAAFuA40TA4zdAAAmAAEWAAGsA47RA46TA45dAAAmAAEWAAGsAAB8AAFEAAAyAAAcA6TPA5sFA5DNAAFoA5FDAABcA5dhA5QRA5JHAAAEA5NfA5MBAAFKAAAAA5PjAAH0AADIA5cBA5TfAAFKA5VnAAFAA5bTA5aHA5ZdAAAWAAEWAACGAAFQAAAAA5rfA5qBA5lHA5iRAAAEA5kjAAAqAAAoA5pRA5ojAACUAABiAACGAAAAAAC8A5uDAABcA6AfA5_BA5-NA5zhAAFKA55HA52RAAFuA54jAAAqAAGYA59RA58jAAGqAABiAAEoAAHOAAAcA6ShA6RNA6EnAAFAA6QTA6JHA6IdAAAmAAEWA6PBA6ORA6NdAAAmAAEWAAEoAAAcAAFQAAHOAAGWAAAUA-GfA8LLA7ABA6nDA6ahAAAyA6cNAAAAA6iHA6fRAAAGA6hjAAAqAAAoA6mRA6ljAAAsAABWAAEiA6_hA6qNAAC8A66RA6zPA6uFAAAKA6wHAAAGA6yjAAAsAABWA65dA62TAAE-A64nAAFAAADcAAFIA6-HA69jAAAqAAHYAACGAAA6A7chA7bdA7ENAAC8A7UDA7TFA7IPAAB-A7OHA7LRAACKA7NjAABiAACMA7SRA7RjAAAsAABWAAB8AAAcA7aPA7XTAAE-A7ZnAAFAAADcAAFEAABUA70PA7zDA7yFA7pHA7iNAAACA7kRAAAEA7odA7njAADGAAAoAABUA7rNAAACA7xRA7wdA7vjAAAsAABWAABUAAEiAAAcAAA6A8KNA8JdA8ARA75TAAAmA7_DA78HAACGA7-jAAAsAABWAAA6A8IjA8DTAAAmA8HHA8GDAADIAAA6AAB8AACMAABUAADKA9TBA8uFA8tPA8UNA8RhAADQA8TDAAACAAA6A8iDA8XhAAAyA8dHA8aRAAAEA8cjAAAqAAAoA8hRA8gjAACUAABWAAEiA8oHA8lRAAAEA8njAAAqAAHYA8sRA8rjAACUAABWAACGAAAUA9SPA9NNA9AHA83hA80RAAD8A82jAAAqAADkA8_DA86RAACGA8-dA89jAAAqAADkAAAiAAA6A9MRA9FhA9EjAAAoAABWA9LDA9KdA9JjAAEcAABWAAAiAAA6AAEoA9RDA9QhAAAyAADmAAHOAAAUA-FPA-EFA9xNA9YDAAACA9whA9lHA9cRAAAEA9gTA9fdAAAmAABUA9kdA9jjAADqAABIAABUA9vRA9qTA9pdAAAmAABUA9udA9tjAAAoAABWAABUAAAGAAA6A-DDA-ChA97HA92RAAAEA96dA95jAABiAABIAABUA-BRA-AdA9_jAABoAABWAABUAAAGAADAAAAAAAAcAAAUBAAFA_BPA_ABA-LLAAAKA-lNA-eTA-PDAAACA-dhA-SnAAEUA-YHA-VRAAAEA-XdAAAmAAEWA-cRA-bdAAAmAAEWAACkAAA6A-knA-hhAAFAA-jDAAACAAA6AAFQA-_DA-0RA-vTA-qHAAAEA-uhA-tjAABoAABWAAC8A-znA-yhAAFAAAC8AAFQA--hA-3nAAFAA-9TA-8HA-7dAABmAAEWAACkAAFQAAC8AAGOAABkA__LA_-BA_lDA_SHA_HNAAAAA_RhA_KnAAFAA_MRAAAGA_QTA_PdAAC2AAEWAAGsAADYA_kRA_dTA_WNAAAAA_chA_ZnAAEeA_bdAAC2AAEWAADYA_jnA_ghAAFAA_iNAAAAAADYAAGsAACcA_9NA_yHA_xhA_qnAAFAA_sRAAAGA_wTA_vdAAAmAAEWAAGsAAA6A_8RA_7hA_2nAAFAA_6TA_5dAAAmAAEWAAGsAAA6AACcAAHKAABkAAAUAACeBNVZBFsPBDLLBBifBAHlAABqBA3BBAKFAAAKBAMJAABsBAOnAAE2BAoDBAdHBAShAAAyBAUNAAAABAcdBAXRAAAGBAZTAABeBAbjAAAqAAAoAAFSBAfNAAAABAjRBAijAAAsAABWBAndBAmTAABeAACWAAGUBA2dBArTAABeBAxHBAwNBAvhAAC8AAA6AADcBA1NBA0hAAC8AAA6AADcAADaBBPJBBODBA7hAAG8BBNdBA-TAABeBBGHBBBjAAFCBBDNAAFUBBFRAAB0AAAoBBINAAFUBBMRBBLjAAAsAAGyAAGAAAFSAACaBBhdBBSnAAE2BBUTAABeBBgDBBbHBBahBBZNAAC8AAGQAAGSBBfhBBeNAAC8AAGQAAGSAACaAABUBCaBBBlJAABsBB7lBBoFAAAKBB6hBBrNAADMBBzjBBuHAAE4BBwRAACEBByDAAF6AACGBB1DAAF6BB5HBB4RAAAGAAEuAADEAAAkBCZDBB-NAAAABCMRBCFTBCCdAABeBCEnAAFwAAEWBCLnBCIjAADiBCKHAAAGAABWAAGKBCYHBCTTBCQdAABeBCSnAAFwAAEWBCXhBCWjAABiAAEuAAAkAAF-AAHGBDKhBDJDBCiNBCflAADMBChJAAFUAABkBCwlBClFAAFYBCrHBCoRAAFyBCqjAABiAAEuBCvRBCujAACEAAAqAAGABDIJBC3TBC0dAABeBC2nAAFwAAEWBC_HBC6FAAAeBC8RAAB0BC-jAABiAAEuBDHnBDCFAAAeBDGRBDFjAADiAAAqAAGAAAGKAABkAACaAAAkBFrNBEKDBDjhBDQFAAACBDSlAADMBDUJAAFUBDWnAAEQBDefBDZBAAAyBDdTBDcdAABeAABUAAEsBDiTBDhdAABeAAEWAAFQBDlJAAFUBD1lBD0fBDpBAAH2BDvjBDsRAACEBDuHAAFcAAAGBDzHBDyRAACGAAByAAGyAAAkBEJBBEIfBEHdBD6TAABeBECjBD9RAAEcBD_nAAH6BEBHAAAqAACWBEGHBEFRAACGAAByAABWAAFSAAAkAAGSBFIhBENlAADMBEzJBEiHBERRAAB0BEbTBEUdAABeBEWnAAEQBEafBEZBAADSAACaAAEWBEffBEeBAADSAACaBEhnAAEQAAFQBEsTBErBBEmfAADSBEodAABeBEqnAAEQAAEWAACaBEwfBEvBAADSAACaBEynAAEQAAFQBFHfBFGBBE_HBE4FAADQBE8TBE7dAABeAADaBE-nAAEQAADyBFDTBFCdAABeAADaBFFnAAEQAADyAACaAAHGBFqfBFpBBFYlBFNFAABuBFTRBFQHAAB4BFSjAACEAABiBFXHBFWjAAAqAAByAACABFodBFbTAABeBFnJBFiRBFfjAACCBFhHAAB0AABiBFmHBFljAAAqAAByAACAAAA6AAFSAACaAAAkAAAQBKCFBHFlBGWfBFxBAABuBGVDBGENBF1LAAGgBF3hAAFYBF9HBF6jAAA4BF8RAACGAAByBF_JAAAeBGDRBGCjAAFaAAGyAAAGBGGhAAFYBGOHBGNLBGKRAAFMBGMjAAA4AAAoAAAQBGULBGTRBGSjAAAsAAGyAAGAAAAQAACaBHEhBGZDAAFYBGxHBGcjAAA4BGkNBGfRAAEkBGjLBGiBAAHCAACaAAAsBGwLBGvBBGsdBGpJAAAeBGrRAAAGAAEuBGuRAAAGAAEuAACaAAAQBG9LBG8BBG1JAAAeBG3NAAHCBG7RBG6jAAE6AADEAACGAACaBHDNBHCRBHBjAAAoAADEAACAAAAQAAAkBHHJAAAeBJTBBIkfBHxDBHMhAAAyBHcLBHVHBHQjAAAqBHSNAAAABHURAAAGAAAoBHXNAAAABHbRBHajAAAsAABWAAEiBHwNBHpjBHgHAAAqBHodBHjRAAEcBHlTAAFWBHnnAAEEAACWAAFSBHvdBHuHBHtRAACGAAByAABWAAFSAAAQBINLBIAHBH1nAAEEBH_hBH4NAAC8BH6RAAAGBH-TBH9dAAEyAADaAADcAAA6BIMhBIDNAAC8BILRBIGnAAEEBIKTBIJdAAEyAADaAADcAACGAAA6BIjdBIaHBIZNBIYhBITRAAD8BIVTAAECBIXnAAEEAADyAAA6AAAQBIiNBIhhBIgRBIfjAAAoAABWAACAAAA6AAAQAADaBJALBI_DBIoNAAAABI0RBIzhBIsnAAHqBIuHAAAGBIyTBIxdAAEyAAEWAAGKAAAkBI-HBI9hBI4nAAHqBI8TBI7dAAEyAAEWAAGKAAAkAAF-AAHGBJSNBJRDBJQhBJFnAAHqBJPTBJKHBJJdAAFWAAEWBJORBJNdAAFWAAEWAACkAAFQAAAkAAHGAAAQBKBDBKAhBJrHBJgNBJZRAACGBJbjAABiBJfLBJefAAC8AABkAABIBJinAAHqBJqTBJpfBJoLBJndAAHoAABUAAAQAABkAAGQBJ_fBJ2LBJvNAAC8BJ1dBJyTAAHoBJ0nAAHqAAGQAABUBJ-NBJ9RBJ8dBJ7jAAAoAABWAABUAAAGAAAQAABkAAGSAACaBM0LBL9BBLMfBKnDBKINAAAABKKhAAAyBKYlBKTHBKOJAABkBKQRAAAGBKSjAAAqAAAoBKXRBKWjAAAsAADqAAAEBKeHBKbRAAAGBKdjAAAqAAAoBKmJBKlRBKkdBKjjAAAsAADqAAFSAAAEAACyBK5RBKqHAAAGBK4NBKthAAC8BKxlBKwjAAAsAABiBK3JBK2dBK1jAAAsAABiAAFSAAA6AAACBLLNBK8hAAC8BLClBLBHBLAjAAAqAABoAAAEBLKJBLJHBLIdBLHjAAAqAABoAAFSAAAEAAA6AAACBLcDBLPNAAAABLbhBLWRBLTjAAA0BLVHAAAGAAF8BLaHBLZjAABiAAEuAAAEAAAkBL0RBLfHAAAGBLzjBLmlBLlNBLkhAAAoAAAkAAACBLyJBLtdBLsNBLrhAAAoAAAkAAACBLxhBLwNAAAoAAACAAAkAAHGAADEBL8jBL7NBL6hBL5HAAG0AAAEAAAkAAACAAHEBMjfBMiNBMhDBMChAAC8BMQlBMLHBMGJAAGOBMIRAACGBMKjAADIAAHSBMPRBMOjAAAsAAGyAAAEBMgJBMZHBMURAACGBMYdBMXjAADIAAHSAAFSBMfRBMedBMdjAAAsAAGyAAFSAAAEAAGSAACaAAGCBMzNBMyDBMxhBMsRBMpHAACGBMrjAAAoAAAqBMwjBMvHAABiAAAEAACUAAAkAACaAAGCBNUDBNTNBNSBBNFfBM6hAAAyBNAjBM9HAAAqBM_RAAEcAAAEBNEHBNDRAACGAAByAAH4BNRhBNMRBNJHAACGBNLjAAAoAADGBNQHBNPjAABiAAAsAAAEAAAkAAAKAAAQAAB2BRVPBPgFBOhLBOGfBNbBAAAKBOFDBNehAAB-BNwlBNhJAACmBNpHBNkNAAACBNmRAAAEBNojAADGAAAoBNrNAAACBNvRBNujAAAsAAGyAAGABN6HBNzNAAACBN5dBN2RAAAEBN4jAADGAAAoAAFSBOEJBN9NAAACBODRBOCdBOBjAAAsAAGyAAFSAAGAAAGSAACaBOIBAAAKBOgDBOLNAAACBOfhBOSHBOPjAABiBORRAAAEAAEuBOYJBOXRBOWjAABoAAAqAAGABOelBOdRBOcjAABoAAAqAAGAAABkAAAkAACaBPfNBOkDAAACBO-hBOvRBOoHAAAEBOsfBOrBAADQAACaBOujAAAoAADEBO9HBO0fBOzBAADQAACaBO4JBO3jAADqAAAsBO8lBO7jAADqAAAsAAHGAACABPefBPdBBPMlBPHHBPEjAAAqBPGRAAAEAAByBPLRBPKjAACUAABiAACABPUHBPTdBPQRAAAEBPSjAAAqAAByAAFSBPcJBPbRBPadBPZjAACUAABiAAFSAACAAAA6AACaAAAkAAAQBRUBBQpfBQILBQHDBPmNAAAABPohAAAyBP2lBPxHBPsJAABkBPuRAAAGBPwjAAAqAAAoBP1RBP0jAAAsAAAuAAAgBP-HBP9dBP6RAAAGBP8jAAAqAAAoAAFSBQGJBQFRBQEdBQDjAAAsAAAuAAFSAAAgAAFkAABSBQoDBQLhAAAyBQnNBQajBQTlBQQHAAAqBQSRAAEcAAEoBQZdBQWHAAAqBQYRAAEcAAEoAAFSBQglBQfHBQeRAACGAAByAAAuBQmJBQlHBQkRAACGAAByAAAuAAFkAAAQAABSBRDLBRCDBQtNAAAABRBhBQ0HBQxjAABiBQzRAAAGAAEuBQ6JBQ5RBQ4jAAA0AAAwAAAgBRAlBQ_RBQ-jAAA0AAAwAAAgAACeAAAkAABSBRTNBRShBRRDBRMRBRJHAACGBRLjAAAoAAAwBRQHBRPjAABiAAAsAAEoAABSAAAkAAAQAAAcBTDLBSQBBR3fBR2NBRbDAAAABRdhAAC8BRplBRkHBRhRAAAGBRjjAAAqAABgBRoRBRnjAAAsAABiAABYBR1JBRwHBRtRAAAGBRvjAAAqAABgBR0RBRzjAAAsAABiAABYAAA6AAAYBSPNBR6DAAAABSOhBSJRBSCJBR_HAAAGBSBjAAAoAADEBSIlBSFHAAAGBSHjAAAoAADEAAHGBSNHBSMjAAG0AACsAABYAAAkAAAYBSwfBSvNBSuDBSVhAAC8BShlBScHBSZRAACGBSbjAADIAABgBSgRBSfjAAAsAAGyAAB8BStJBSoHBSlRAACGBSnjAADIAABgBSsRBSrjAAAsAAGyAAB8AAGSAACaAAAYBTCFBTBDBTAhBS_NBS6RBS3HAACGBS5jAAAoAAAqBS-HBS9jAABiAACsAAB8AAAYAAAkAACaAAAcAAAUCB0VBmJXBY2ZBU3PBTKLAAAUBT-BBTffBTOFAAAcBTQDAACaBTShAAAkBTUNAAAYBTaRBTXHAAB8BTZjAACsAABiBTeHBTdjAAAqAAAoAACGBThNAAAYBTjDAACaBT9hBTylBTnJAAGSBTtHBTqRAAB8BTsjAAGyAAAsBTxRBTwjAABgAADIAACGBT4HBT1RAAB8BT3jAAGyAAAsBT8RBT7jAABgAADIAACGAAC8BUYfBUBNAAAYBUXDBUEhAAAkBUKRBUHHAABYBUJjAACsAAG0BUSJBUNlAAHGBURHBUQjAADEAAAoAAAGBUWHBUVjAADEAAAoAAAGAAAABUaNAAAYBU2DBU1hBUqlBUfJAAA6BUlHBUiRAABYBUkjAABiAAAsBUpRBUojAABgAAAqAAAGBUwHBUtRAABYBUvjAABiAAAsBU0RBUzjAABgAAAqAAAGAAC8AAAABWtFBU6BAAAcBVmfBVNLBU-NAAAQBVAhAAAkBVCDAABSBVIRBVFHAAEoBVHjAAAsAABiBVMHBVLjAAAwAAAoAACGBVPDAABSBVlNBVShAAAkBVgHBVbJBVWlAACeBVYRAAAgBVajAAAwAAA0BVdRAAAgBVfjAAAwAAA0BVkjBVjRAAEuAAAGAABiAAAABWILBVpDAABSBWHhBVsNAAAQBV6jBV1lBVwJAAFkBVyHAAAuBV0RAAByAACGBV3HAAAuBV5RAAByAACGBWClBV9dAAFSBWBHBWARAAEoAAEcAAAqBWGHBWFRAAEoAAEcAAAqAAAyBWKDAABSBWsNBWrhBWelBWXHBWQJAAFkBWSRAAAgBWUdAAFSBWWjAAAuAAAsBWZdAAFSBWdRBWcjAAAoAAAqAAAGBWkHBWhRAAAgBWjjAAAuAAAsBWqJBWpRBWojAAAoAAAqAAAGAABkAAAyAAAABXtLBWwNAAAQBXsDBXThBW0fAAAkBW2BAACaBXIlBXBHBW6JAAA6BW8RAACABW-dAAFSBXAjAABiAACUBXDdAAFSBXHRBXGjAAByAAAqAAAEBXOHBXLRAACABXNjAABiAACUBXSjBXRRAAByAAAEAAAqBXjRBXWHAACABXgfBXdJBXalAAHGBXcjAAAsAADqBXfjAAAsAADqBXiBAACaAADQBXrHBXofBXnjAADEAAAoBXqBAACaAADQAAAEAAACBYJfBYIBBXxDAACaBYHNBX0hAAAkBYCHBX9JBX4lAABkBX6RAAGABX8jAAAqAABoBX_RAAGABYBjAAAqAABoBYGjBYFRAAEuAAAEAABiAAACAAAKBY1BBYMDAACaBY0hBYjlBYaHBYRJAAGSBYZNBYURAAGABYWdAAFSBYYjAAGyAAAsAAACBYiNBYddAAFSBYhRBYgjAAAoAADGAAAEAAACBYzJBYsHBYrNBYoRAAGABYqjAAGyAAAsAAACBYyNBYxRBYwjAAAoAADGAAAEAAACAACmAAB-AAAKBggPBcLFBZaLBY7DAAB2BY9NAAAQBY_BAAAKBZNfBZChAAAkBZIRBZFHAAAEBZHjAAAsAABiBZMHBZLjAADGAAAoAACGBZZhBZUjBZRHAAH4BZTRAAByAACGBZYHBZXRAAAEAAEcAAAqAAAyBaSBBZtfBZeNAAGCBZgDAACaBZihAAAkBZoRBZljAACUBZnHAAAEAABiBZsHBZrjAAAqAAAoAACGBZvNAAGCBZxDAACaBaRhBaElBZ1JAAGSBZ9HBZ4RAAAEBZ6dAAFSBZ8jAAGyAAAsBaDRBaAdAAFSBaCjAAHSAADIAACGBaKHBaHRAAAEBaJjAAGyAAAsBaQJBaPRBaOjAAHSAADIAACGAAGOAAC8BbEfBa1DBaeRBaXjAAHEBaZNAAACBabhAAAkBadHAAAEAAG0Ba0HBahjAADEBavlBakJAAHGBaqdBanhAAAkBapNAAACAAAoBasNAAACBauhAAAkAAAoBaxNAAACBazhAAAkAAAoAAAGBbDNBa4hAAAkBa-RBa7HAAAEBa9jAAEuAABiBbCjBbBHAAF8AAAGAAA0AAAABbqDBbZRBbINAAACBbYhBbTlBbMJAAA6BbOHAAAEBbQdAAFSBbSjAABoAAAqBbVHAAAEBbXjAABoAAAqAAC8BbpHBbcNAAACBbohBbllBbgJAAA6BbidAAFSBbkjAABiAAAsBbnjAABiAAAsAAC8AAAGBcKNBcJhBb8lBb3HBbwJAACyBbyRAAAEBb0dAAFSBb2jAADqAAAsBb7RBb6jAAAoAAAqAAAGBcCHBb_RAAAEBcBjAADqAAAsBcIJBcHRBcGjAAAoAAAqAAAGAABkAAAyAAAABfJlBfIJBc9BBcQDAACaBcShAAGSBcoHBcVfAABkBcfLBcYNAAAQBcaRAAAGBccdAABUBcejAABWAAAoBcnNBcidAABUBcmTBclnAAGQAAHqAAHoAAC8Bc0NBcznBcsTAAGQBcufAABkBcwLAAAQBcydAABUAAHoAAHqBc8RBc7jBc4LAABIBc6fAABkAAC8AABiAACGBdtfBdSLBdBNAAAQBdDDAAHGBdFhAAAkBdRnBdITAAFQBdOHBdLRAACkBdNdAAEWAAFWBdQdAAEWAAFWAAHqBdUDAAHGBdsNBdhRBdYHAAF-BdahAAAkBdgnBddTAAGKBdfdAAEWAAEyAAHqBdjhAAAkBdrnBdqHBdnTAAGKBdpdAAEWAAEyAAAGAAHqAAAABehDBeGLBdxdAADaBd7HBd0NAAAQBd2hAAA6Bd4RAACABd6jAABWAAAoBd9NAAAQBd_hAAA6BeFRBeETBeDnAADyAAEEAAECAAD8BeUHBeJhAAA6BeTNBeMRAACGBeSnBePTAADcBeRdAADaAAEyAAEEAAC8BegnBeXhAAA6BefNBeeRBebTAADcBeddAADaAAEyAAAGAAC8AAEEBfHhBe4LBelNAAAQBetjBeodAAFSBeqHAABWBesRAAByAACGBe3HBewdAAFSBe2RBe1TBe0nAACWAAEEAAFWAAEcAAAqBfAHBe_NBe8RAAEiBe-jAABWAAAsAAAABfGjBfFNBfERAAAoAAAGAAAAAAAqAAAyAAAeBf5fBfMhAAAkBf4DBfhHBfWLBfRNAAAQBfTRAACABfVjAADEAAAoBfYBAACaBfgJBffNBfcRAACGBfejAADEAAE6AAHCAAAeBf3jBfwNBflLAAAQBfnBAACaBfrdBfqRAAEuAAAGBfvJBfuRAAEuAAAGAAAeBf2RBfzLAAAsBf1BAACaAAHCAAEkAAA4AAFYBgfBBf8DAACaBgONBgNhBgGHBgBLAAAQBgDRAAGABgFjAAGyAAAsBgILAAAQBgMRBgLjAAAoAAA4AAFMAAFYBgeLBgdhBgYHBgXJBgURAAAGBgWjAAGyAAFaAAAeBgcjBgbRAAByAACGAAA4AAFYAAGgAABuBjCLBgjNAAAQBiFDBhIhBgnfAAAkBgpBAACaBg7lBgsdAAFSBg6TBgvJAAA6Bg1RBgyHAACABg0jAAByAAAqBg5jBg4HAABiAAB0AACCAABeBhHFBhCRBg_HAACABhBjAAByAAAqBhGHBhFjAABiAACEAAB4AABuBiElBhfJBhMfAAHGBhOBAACaBhWHBhTTBhSnAADyAAEQBhVdAADaAABeBheFBhbTBhanAADyAAEQBhddAADaAABeAADQBhxHBhoTBhlfBhknAAFQAAEQBhnBAACaAADSBhqBAACaBhwfBhvdBhunAAEWAAEQAABeAADSBiDRBh6TBh3fBh2nAAFQAAEQBh5BAACaAADSBiCdBiBnBh-fAAEWBiABAACaAADSAAEQAABeAAB0AADMBithBisJBidlBiKBAAGSBiMfAAAkBiOdAAFSBicTBiVjBiSHAABWBiURAAByAACGBibRBianBiZHAACWAAAqAAH6AAEcAABeBiffAAAkBirBBimjBijHAAGyBilRAAByAACGBiqRBipHAAAGAAFcAACEAAH2AAFUBjBFBjAlBi_JBi-nBi3fBi0TAAFQBi2dAAEWAABeBi9BBi6TAAEsBi8dAABUAABeAAAyAAEQAAFUAADMAAACBksfBj1BBjGhAAAkBjIDAACaBjwNBjjlBjMJAABkBjeTBjXHBjQnAAGKBjWFBjTRAAGABjVjAAAqAADiAAAeBjdFBjcRBjbjAAEuAABiAAB0AAAeBjidBjhnAAEWAAFwAABeBjvFBjqHBjnRAAGABjpjAAAqAACEBjuRBjtjAAEuAABiAAFyAAFYBj0lBjzJAABkAAFUAADMBkrJBkWlBj5DAAHGBkVNBkIRBj9HAAF-BkDTBkAhAAAkBkCjAAEuAABiBkHdBkGnAAEWAAFwAABeBkQTBkLnAAGKBkPjBkOHAABWAAAGAADiBkUdBkTnAAEWAAFwAABeAAAABkqFBkZhAAAkBkpNBkijBkhDBkeHAADEBkgRAAEuAAAGAAF6BkoHBknRBkmDAACGAAF6AACEAAE4AADMAAAKAABsBmIlBlZBBlCJBkxdAABUBlBnBlATBk1DAACaBk7HBk4hAAGSBk6NAAGQAAC8Bk9hAAGSBk_NAAGQAAC8AABeAAE2BlEDAACaBlYhBlHdAAFSBlXTBlQHBlPNBlMRAAGABlOjAAGyAAAsAAFUBlWjBlVNBlURAAAoAAB0AAFUAAFCAABeAAG8BmHFBmGJBmFnBlsDBlfdAADaBlrTBlmHBljNAADcBllhAAA6AAC8BloNAADcBlqhAAA6AAC8AABeBl4HBl3NBl0RBlxdAAGUBlzTAACWAABeBl2jAABWAAAsAAAABmEhBmDNBl8dAAFSBmCRBmBTBmAjAAAoAAAqAABeAAAGAAAAAAAyAAE2AABsAAAKAABqB0TZBvmlBr5JBoIfBmPFAACeBnPPBmSLAAAUBmUBAABkBmuDBmXNAAHKBmjHBmaRAACcBmchAAA6BminBmfTAAGsBmhdAAEWAAAmAAFABmlhAAA6BmtnBmsRBmpTAAGsBmrdAAEWAAAmAAAGAAFABnCHBmxRAACcBm5TBm0nAAGsBm4hBm3NAADYAAAAAAFABnBNBm8hAADYBnAnBm_dAAEWAAC2AAEeAAAABnONBnFhAADYBnNnBnMRBnJTAAGsBnLdAAEWAAC2AAAGAAFAAAAABnRBAABkBoHLBnuNBnVDAAGOBnhRBnYhAAC8BngnBnbTAAFQBndHAACkBnfdAAEWAABmAAFABnnTBnknAAFQBnmhAAC8AAFABntHBnqhAAC8BnsjAABWAABoAAAEBn2TBnxnAAFQBn1hBn0DAAA6AAACAAFABoGDBn5hAAA6BoFnBoAHBn9RAACkBn_dAAEWAAAmBoERBoDdAAEWAAAmAAAEAAEUAAACAAAKBqELBo9BBoMPAAAUBoOFAAAcBoiNBoRDAAAABoThAADABobHBoWRAAAGBoYdAABUBoajAABWAABoBohRBoedAABUBogjAABIAABiAAAEBo8DBolhAAA6BoxHBooRAAAGBouTBordAABUBotjAABWAAAoBowdAABUAAAmBo7RBo4TBo1dAABUBo3jAABIAADqBo6dAABUAAAmAAAEAAACBpjFBpAPAAAUBpGNBpDDAAHOBpFhAADmAAAyBpUHBpJRAAEoBpRhBpMDAAA6BpOdAAAiBpQjAABWAAEcBpTjAABWAAAoBpehBpXDAAA6BpdRBpadAAAiBpcjAADkAAAqAACGBpiRBphjAADkAAAqAAD8BplPAAAUBp_NBpyDBptHBpqRAACGBpsjAABWAACUBpxRBpwjAAHYAAAqAAAEBp-hBp5HBp2RAAEiBp4jAABWAACUBp9RBp8jAAAoAAAqAAAEAAAyBqDhBqCDAAA6AAACAADQBrQBBq1hBqePBqJNAADKBqLdAABUBqVRBqOjAACMBqUTBqRHAAB8BqTDAAA6AADIAAAmBqdTBqYDAAA6BqcHBqbjAABWAAAsAACGAAAmBqgDAAA6BqiFAAAcBqsHBqrNBqmRAAEiBqodAABUBqqjAABWAAAsAAACBq0NBqzRBqwdAABUBqyjAAAoAADGAAAEAAACBq3dAABUBrPNBrADBq7PAAFEBq_TBq-nAADcAAFAAAE-BrCFAAAcBrOPBrJHBrGRAAB8BrIjAABWAAAsBrNRBrMjAACMAABiAACKAAB-AAC8BrqDBrThAAA6BrpNBraRBrXHAACGBrZjAAHYAAAqBriPBrddAAFIBrhTBrgnAADcAAFAAAE-BroFBrnHBrmjAABWAAAsAAAGAAAKAAC8Br4hBr3NBryHBrvRAAEiBrxjAABWAAAsBr2RBr1jAAAoAAAqAAAGAAAAAAAyBtPLBr8PAAAUBskFBsjDBsSfBsBhAAGWBsDNAAHOBsRnBsGTAAFQBsOHBsJBAAAcBsLRAAEoBsNdAAEWAAAmBsQdAAEWAAAmAAFABsUBAAAcBsWNAAHOBsihBsdHBsaRAAEoBscjAABiAAGqBshRBsgjAAGYAAAqAAFuAAFKAABcBtONBtNDBs2hBspfAAC8BsrBAAAABsxHBsuRAACGBswjAABiAACUBs1RBs0jAAAoAAAqAAAEBtERBs5BAAAABtDfBtCnBs9TAAFQBs_HAACGBtBdAAEWAAAWAAFAAAFKBtMHBtJfBtIjAADIAAH0BtLBAAAAAAFKAAAEAABcAAFoBuvBBt8fBtTFAAAcBtrPBtqDBtXhAAAyBtZNAAFEBtpnBtiHBtdRAAB8BtfTAAGsBthdAAEWAAAmBtoRBtlTAAGsBtndAAEWAAAmAAFuAAFAAABcBt7DBtuhAAAyBt6NBt1HBtyRAACGBt0jAAAqAAH0Bt5RBt4jAAEcAAE8AAAEAAFoAABcBuQNBuPDBuAPAAFEBuCFAAAcBuOhBuJHBuGRAACGBuIjAABiAAAsBuNRBuMjAAAoAADGAAAEAAFGAABcBuuhButDBuUFAAAcBusPBuhHBuYRAAB8BucTBubjAABiAAAsBugnBufdAAGiAAAmAAEUBurRBumTBuljAAFqAAFsBuqnBupdAAGiAAAmAAEUAAFuAAFoAABcAAC8BvlNBvWfBvVDBvCPBu1hAADYBvBnBu4TAAGsBu-HBu7FAAACBu9dAAEWAAAMBvAdAAEWAAAMAAFABvUFBvFhAAGWBvNHBvMnBvJTAAHMBvLdAAEWAAAMAAFABvTnBvQTAAHMBvSdAAEWAAAMAAFAAAAKAABcBvkhBvjDBveHBvbRAACGBvdjAABiAAAsBviRBvhjAAAoAAAqAAAGAABcAAFKAAF0B0ShByLDBwiNBvzfBvsLAAC8BvuBAAAyBvwPAADYBvyFAAGWAAAKBwHBBv2LAAAABv4PAAFEBv6FAAAcBwAHBv9RAACGBv_jAABiAAAsBwGJBwFRBwEjAAAoAADGAAAEAACmBwXLBwKFAAHOBwMPAAAUBwSjBwPHAABiBwRRAAAoAAAEBwWHBwVRAACGAACUAAAqBwdRBwaHAACGBwcjAAAoAAAqBwhHBwgjAABiAAAsAAAGBxmfBwlFAAGWBxFPBwwRBwpLAAAUBwrBAAAyBwtHAAG-BwvjAACsAAG4Bw6dBwzLAAAUBw1BAAAyBw5HBw4jAABiAAEYAAAGBw-HBw9jAABiAAEYBxEJBxBLAAAUBxDBAAAyAAAGAAFuBxXHBxIBAAAyBxWLBxPTBxMRAACKBxOjAABiAAEYBxVJBxSRAACKBxUjAABiAAEYAAFoAAAKBxlJBxaBAAAyBxkLBxjRBxgTBxfjAAAsAAGkBxijAAAsAAGkAAAEAAAKAAFoByKLBx7BBxyRBxrPAAAUBxtFAAAcBxvHAAAGBxxjAAA0AAGkBx0PAAAUBx2FAAAcBx6HBx5jAABiAAEYAAAEBx9PAAAUByJFByEHByBRAAEoByDjAABiAAEYByIRByHjAAGYAAAqAAGaAAGcAADUBzdNBy2fByPPAADYByRLAAC8BylBBycHByVFAAAcBybJByYRAAD8ByajAAAqAAHwAABcBykJByfFAAAcByjRByijAAAoAAC4AAAEAABcBy1JByuRBytFByqHAAEOBysjAAAoAAC4AAAKBy0FByzHByyjAAAwAAEgAAAGAAAKAABcBzcBBzNLBy6PAAAUBzEHBy9FAAAcBzDJBzARAAAGBzCjAAG0AAHwAABcBzMJBzHFAAAcBzLRBzKjAAAoAAC4AAAEAABcBzPFAAAcBzbPBzWHBzTRAAB8BzVjAAESAAAsBzaRBzZjAAAoAAC4AADWAADwAACwB0RJBz-LBzhPAAAUBz9FBzwHBzlBAAAcBzvfBzoRAAEoBzsTBzrjAAAwAAEYBzujAAAwAAEYAACwBz8RBzzBAAAcBz7fBz4TBz3jAAAsAAC4Bz6jAAAsAAC4AACwAACGAAACB0QfB0PBB0CFAAAcB0OPB0JHB0GRAAB8B0IjAAAqAAEYB0NRB0MjAACsAAC4AACGAAACAAAAAADUAABcAABKB9JPB6MFB4VlB24JB1TLB0afAACmB0cBAAAKB04hB0fNAACyB0hDAAA6B0tHB0kRAAAEB0qTB0ndAABwB0pjAABWAAEcB0sdAAEaAAAmB03RB00TB0xdAABwB0zjAACQAAAqB02dAAEaAAAmAACGB1SDB07NAAACB1HHB0-RAAAEB1ETB1BdAABwB1DjAABWAAAoB1GdAAEaAAAmB1RRB1OTB1LdAABwB1NjAACQAAAqB1QdAAEaAAAmAAD8AAAyB1_NB1WhAACyB1YDAAACB1yBB1bfAABkB1nHB1eRAAAEB1kTB1hdAABUB1jjAABWAAAsB1mdAABUAAE-B1xRB1uTB1rdAABUB1tjAACQAABiB1wdAABUAAE-AACKB16HB15nB12RAAAEB14jAABWAAA0AAFAB1-RB19jAACQAABiAAAGB2jBB2CfAABkB2ihB2VTB2GDAAA6B2OHB2JRAAAEB2LdAABUB2NjAABWAAAsB2URB2RdAABUB2TjAACQAADIAACGB2XDAAA6B2dHB2aRAAAEB2cdAABUAAAmB2hRB2gdAABUAAAmAACGAAC8B23DB2mhAAA6B2uHB2tnB2qRAAAEB2sjAABWAAAoAAFAB22fB21nB20RB2zjAACQAAG0AAAGAAFAAAC8AAAAB4UDB27NAAACB3rhB3QLB2_fAAB-B3BdAAGoB3JRB3EBAAAKB3GHAAAEB3IjAABoAAAqB3PHB3MBAAAKB3OjAABiAAGqAAFuB3qBB3TfAAAyB3fHB3WRAAAEB3aTB3ZjAABiAAAsB3enB3ddAAGiAAAmAAEUB3pRB3kTB3jjAABoAAFsB3onB3ndAAGiAAAmAAEUAAFuAAF0B3_LB3uBAAAKB3-fB39nB3yTAAFQB34HB31RAAAEB33dAAEWAAAmB38RB37dAAEWAAAmAAFuAAFAAAFKB4TfB4SBB4RnB4KHB4FRAAAEB4HTAAGMB4JdAAEWAAAmB4QRB4NTAAGMB4PdAAEWAAAmAAFuAAFAAAF0AAC8AABcB6LhB46DB4ZNAAACB4pLB4cfAAB-B4eBAAAKB4kHB4hRAAAEB4jjAABiAAEYB4oRB4njAABoAAAqAAGaB45fB4sBAAAyB4yHB4vRAAAEB4xjAABiAAEYB44JB43RB42jAABoAAG4AAAGAAF0AADUB5gNB5PBB5GHB4_fAADQB5BLAAAKB5DRAAAEB5FjAADqAAAsB5IfAADQB5KLAAAKB5ORB5NjAAAoAAC4AADWB5ffB5SLAAC8B5eJB5ZHB5WRAAAEB5YjAADqAAEgB5dRB5cjAAAoAAC4AAAGAABcAACwB56LB55JB5kBAAAKB54fB5vHB5oRAAAEB5sTB5rjAADGAAEYB5ujAADGAAEYB53RB50TB5zjAAAsAAC4B52jAAAsAAC4AACGAACwAABcB6KfB6JBB6IJB6DHB6ARAAAEB6CjAAAqAAEYB6HRB6GjAACUAAC4AACGAABcAAAAAADUAABKB7mlB7lJB6-BB69DB6ShAAA6B6iNB6VLAAAAB6XfAABkB6dHB6aRAACGB6cjAABWAAAsB6hjB6gRAAHYAAFiAAAuB6yHB6lfAABkB6xLB6oRAAAGB6uTB6rdAABUB6tjAABWAAAoB6wdAABUAAAmAAC8B68nB61fAABkB67LB64TAAEsB66dAABUAAAmAAC8AAFAAABSB7kDB7BhAAA6B7TNB7SfB7FLAAGOB7RnB7MHB7JRAACGB7LjAABWAAHgB7QRB7PjAAHYAAAuAAAGAAFAAAFOB7jfB7iLB7hnB7YTAAFQB7eHB7bRAACkB7ddAAEWAAAmB7gdAAEWAAAmAAFAAAF4AAFOAABSAAAeB9IhB9HDB8aBB79NB70HB7tLAAAAB7vfAAAyB7xRAACGB7zjAABiAAAsB78jB73LAAAAB75fAAAyB77RAAAoAAFMAAA4B8PHB8AfAAAyB8OLB8HdB8ERAAAGB8GjAABiAAEYB8NJB8KRAAAGB8MjAABiAAEYAAAeAADUB8ZJB8SfAAAyB8YLB8XjB8WRAAA0AAAgAAA4AADUAAAeB9GfB85LB8wHB8fNAAC8B8pTB8iRAACKB8kdAABwB8oJB8njAABiAAEYAAAeB8vJB8sRAACKB8ujAABiAAEYAAAeB8yNAAC8B84JB83jB82RAAAsAAAgAAA4AAAeB9FNB9AjB89HAABiB8_RAAAoAAAGB9EHB9DRAACGAAE6AAA4AAF4AABuAABSAABKCBzNB_6LB-rDB90hB9PfAAC8B9RBAAAAB9nlB9UJAAA6B9iRB9bTB9YHAACGB9ajAAAoAAAqB9hdB9eHAACGB9gjAAAoAAAqAABeB9mjB9lHAABiAAB0AACCB9zFB9uRB9rHAACGB9tjAAAoAAAqB9yHB9xjAABiAACEAAB4AABuB-qlB-JJB94fAAGOB96BAAAAB-InB-BHB9-TAADcB-AdAAHWAABeB-HRB-ETAADcB-GdAAHWAABeAAHaAAFAB-XRB-MBAAAAB-WfB-RTB-QnAAFQAAFAB-VdB-UnAAEWAAFAAABeAAFKB-pjB-gTB-dfB-cnAAFQAAFAB-fBAAAAAAFKB-odB-nnB-kfAAEWB-mBAAAAAAFKAAFAAABeAABgAABKB_nhB_mJB_HRB-wfAAC8B-4BB-zlAADAB-1HAAAGB-3jAAAoAAC4B_GlB-_TB-8HAAEiB--jAAAoAAAqB_FdB_CHAAEiB_EjAAAoAAAqAABeAACwB_dlB_STB_LBAADAB_NfAAC8B_RjB_QHAABWAABYAAEmB_cdB_VBAABUB_XfAAC8B_bjB_aHAABWAABYAAEmAABeB_ljB_gfAAC8B_kBB_jHAAG0AABYAACwAACEAABcB_5lB_4JB_3nB_wTB_tfAAFQB_vBAAEsAAAyB_2dB_zBAABUB_1fAAEWAAAyAABeAAFAAABcAABKCBEfCAfBCAODB__hAAAyCANlCACJAABkCAIRCAFHAACGCAHjAAEcAAE8CAMjCALHAAAqAAB0AABgAABKCAeJCARlAABkCAdhCAYRCAVHAAD8CAXjAAAoAAC4CAcjCAbHAAAqAABYAACEAABKAABcCBDDCBCJCAxjCAohCAlHAABiCAnRAAAoAAAGCAwlCAvnCAsHAABWCAuRAAHYAAAGAAFAAABKCA7HCA0RAACGCA6nCA5lCA4hAAA6AABgAACEAADiCBBFCBAhCA_lAAA6AAE4AAHeAAAKAABsAACiCBylCBxhCBcDCBJJAAA6CBbnCBaBCBVHCBOdAAGiCBUTCBRRAACGCBTjAABiAAAsAABeCBZRCBYjAAAoAAFCAAB0AABsAAE2CBwBCBvJCBunCBpHCBiRAAEiCBkdAABUCBoTCBnjAABWAAAsAABeCBtRCBsjAAAoAAC-AABYAAE2AABcAACiAACOAABqAAAYCWOLCOjfCHsBCDThCB6NAAC8CB8DAAAyCCoPCB_FAAAKCCZZCCCXAACOCCYJCCFlAABkCCPHCCIRAAAGCCMTCCLjAAAqAAEYCCOjAAAqAAEYCCXRCCUTCCTjAAAsAAC4CCWjAAAsAAC4AACGAABcCCnJCCclAABkCCiHCCfRAAAGCChjAAAqAAFaCCmjCClRAAAsAACGAAA4AAAeCC8ZCC7FCCsXAAFOCC6JCCvlAABkCC1HCCyRAAAGCC0jAAAqAAEYCC5RCC4jAAAsAAC4AACGAABcAAACCDSJCC_lAABkCDNRCDGTCDDHAAAGCDFjAAAsAAFcCDMdCDJHAAAGCDLjAAAsAAFcAABeCDRjCDQHAAAqAACGAACEAAFUCGLlCDWJAABkCEEPCDZFAAAKCEDZCDyXCDdDAACiCDfdAAGuCDpHCDiNAAAYCDkRAAAGCDoTCDnjAAAqAAAoAAAOCDrNAAAYCDxRCDwTCDvjAAAsAABiAAAOAACGCECnCD1TAAFQCD3dAAGuCD9HCD8NCD7DAAAAAABcAAAmCEBDCEANAAAAAAAmAABcAAFAAAAeCFSZCE_XCEkNCEJFAAF4CEXHCEMDAAAACEORAAAGCEUTCERdAAAmCETjAAAqAABoCEWdAAFmAAAWCEjRCEaDAAAACEgTCEddAAAmCEfjAAAsAABiCEidAAFmAAAWAAAECE0FCEtRCEoHAAAGCEqDAABSCEsjAAAsAABiCEvDAABSCEzHCEyjAAAqAAAoAACGCE6HCE3RAAAGCE5jAAAqAAAoCE-RCE9jAAAsAADqAAAECFDNCFCDAAAAAABcCFRFCFMHCFLnCFITAAFQCFKdAAGeAAAmAAFACFQRCFPjAAAsAAE8AAFuAAFoCFuNCFVDAAAACFtXCFqTCFZnAAFQCFpFCFiHCFdRAAAGCFfdAAAmCFhjAAAqAADiCFoRCFldAAAmCFnjAAAsAABiAAB0AAAeCFsdAAFmAABeAABcCGKXCF9HCF0TCFznAAFQAAEQCF8dCF7nCF4RAAAGCF6jAAAqAAAoAAEQAABeCGJFCGIRCGDTCGCnAAFQAAEQCGHdCGGjAAAsAADsAABeAAB0AAAeAAAYCHrXCG8ZCGhDCGQPAACiCGSNAAAACGUFAABSCGaHCGXRAAAGCGZjAAAqAAAoCGgJCGfRCGejAAAsAADqAAAEAACyCGxNCGkFAAF4CGmPAAAYCGsjCGpHAAAqCGrRAAAsAAAECGwHCGvRAAAGAABoAABiCG3RCG0HAAAGCG2jAAAsAABiCG7HCG6jAAAqAAAoAACGCHQPCG_FAAAKCHPDCHIHCHDNAAAACHFRAAAGCHHjAAAqAAAoCHOjCHLRAAAsCHNNAAAAAAEkAAA4AAFYCHqNCHTDAAAACHpFCHgHCHbTCHYRAAAGCHajAAAqAACECHdRAAAGCHfjAAAqAACECHoRCHlTCHkjAAAsAABiCHnjAAAsAABiAAFyAAFYAADMAABKCKwhCHvNAAC8CItPCIYDCHzFAAB-CIXZCH2XAACOCIEHCIDJCH6lAAA6CH8RAACKCIATCH_jAABiAAEYCICjAABiAAEYAAA2CIWJCINTCIIlAAA6CIMjCILRAAAsAAGAAABQCIVdCIQlAAA6CIUjCITRAAAsAAGAAABQAAAmAAA2AAAcCIsXCIbZAACOCIrFCIqJCIflAACmCIlHCIiRAAAECIkjAADGAAFgCIpjCIoRAAAsAACGAABQAAA2AAAcAACaCKBZCJsXCJDFCJCJCIzlAAFkCI7HCI2DAABSCI4RAAFiCI6jAAAuAAFgCJBjCI-DAABSCJARAAAsAACGAABQAAA2CJZTCJKlCJJDCJIJAAA6AAA2AAACCJSjCJRDCJOHAABiCJQRAAAsAAAEAAACCJYRCJXHCJWDAACKAAACAABQAACSCJrdCJclAAFSCJkjCJjDCJgHAABiCJiRAAAsAAAEAAACCJqRCJpHCJoDAACKAAACAABQAACSAADeCKADCJ_JCJ2HCJxlAAA6CJzRAACKCJ1jAABiAAEYCJ-FCJ5lAAA6CJ9jCJ8RAAAsAAGAAABQAAGCAAA2AACaCKvDCKuFCKbRCKQTCKHHAACKCKNlCKKnAAFQCKMJAAA6AAA2CKPjAAAsAABQCKadCKTHAACKCKZXCKWlAAFSCKYjAAAsAABQAAAYAABeCKtHCKkTCKhlCKgJAAA6AAA2CKjjAABiAACECKsdCKnjAABiCKrlCKqXAAFSAAAYAACEAABeAAB8AAAcAAFECMylCMxJCMInCK1TAAFQCLTPCK4FAACmCLSZCK7dAAGuCLHHCLCNCK_DAAGOCLBXAAAYAACaCLERAACkCLGjAABWAAAoCLNNCLKDAAGOCLMXAAAYAACaCLRRCLQjAAAsAAD6AAEGAAAcCLtdCLaNCLXDAAGOCLZXAAFmAACaCLgHCLdRAACkCLfjAABWAAAoCLoRCLjjAAAsCLnFCLmZAAAiAAESAADqCLsXCLrDAADaAACGAAGACMHFCMGZCL5NCLyDAAGOCL2HCL1XAAF2AACaCL4XAAF2AACaCMBHCMADCL9RAACkCL_XAABSAAAmAAFeCMFDCMEXAABSAAAmAAFeAABeAADeCMwDCMLNAAGOCMhHCMWPCMPRAACkCMVXCMSFAACmCMUjAABWAAAoAAFACMgXCMfZCMaRAACkCMcFAABSCMejAABWAAAoAAEQAAFACMvXCMqZCMlFAABSCMpRCMojAAAsAABOAAEICMuPCMtFAACmAAAcAAEQAAFAAABCAAA2COiXCOhDCNuZCNbPCNAHCM5FAABSCM7NAAAYCM9RAABYCM_jAAC-AAAoCNajCNPdCNETAADCCNGFAABSCNIRAAAsCNOJCNLNAAAYCNNnAAHyAAEIAAA2CNZJCNSNAAAYCNURAAAsCNYTCNXnAAHuAAEIAAEGAAA2AABQCNdFAABSCNnjCNmJCNlNCNiHAADICNkRAAAsAAAEAADOAAA2CNtHCNsRCNrNAACGAADOAACSAABQCOSPCORFCN4HCNzNAAACCN1RAAAECN3jAADGAAAoCOQjCOFdCN8TAABmCN-RAAAsCOEJCOBNAAACCODnAAHsAAEIAAA2COPJCOIRAAAsCOKNAAACCOOTCONnAAHuAAEIAAEGAAA2AABQAAAcCOgFCOfNCOaHCOXRAACGCOZjAADIAACECOeRCOdjAAAsAABQAAB8AADMAAAcAABEAABKCTnBCTmlCRDJCP2hCOpNAADACOrDAAA6CPPRCPCFCOvPAAAKCPBnCOyHAAAGCO6XCO1ZAAFkCO3TAAEsCO5dAAFSAABeCO8TAAEsCPAdCO_ZAAAiAAAYAAAmAAEMCPEHAAAGCPGjAABICPOXCPJdAAFSCPNnCPMTAAEsAAHiAAEMAADECPhXCPSdAAFSCPgnCPVTAAEsCPfHCPaZCPZjAABWAAHkCPePCPdFAAAKAAFWAABeAACGAAEMCPvPCPuHCPtnCPmTAAEsCPsdCPpFAAAKCPrZAAEqAABSAAAmAAEMAACGCP1ZCP0HCPzjAABWAAEuAACGAAAYCRCnCQPRCP6HAAAGCP8jAABICQODCP_NAAAACQHPCQGXCQDZAACiCQFFAAAKAAAwAAAkCQNZCQMXCQLFAABSAADqAAAkAADYAABiCQnNCQSDAAAACQeZCQdXCQWFAAF4CQYPAAAYCQcjCQbHAABWAAAEAABoAAAkCQmFCQhPAAAKCQljCQkHAABWAAG-AACsAAGWCQ1PCQqTAAEsCQ0dCQzXCQuZAAEqCQwDAADaCQyFAAAKAAGWAAAkAAEKCRBZCRAjCQ5HAABWCQ_FCQ-XCQ9DAABSAACGAAAkAAAEAAAoAADYAAEMCTLXCSSZCRhDCRIPAACiCRKFAABSCRWHCRNNAAAACRVhCRQRAAAGCRSdAAFSCRUjAABiAACuAAC6CRYNAAAACRghCRfRCRcdAAFSCRejAAA0AACgAAAEAAC6CR7NCR6hCRvjCRmFAAF4CRoPAAAYCRqdAAFSCRsHAAG0CRuRAAAoAAAECRxdAAFSCRzFAAF4CR1PAAAYCR5RCR4HAAAGAACgAACuAAG6CSRhCR-dAAFSCSIRCSBHAAAGCSHjCSEFAAHgCSGPAABgAAACAACgCSQHCSPjCSMFAAAuCSOPAAHeAAACAAHmAACGAAG6CSWPCSVFAAAKAAAeCS2NCSlRCSaDAAAACSkhCSddAAFSCSjTCSgHAAAGCSijAAAoAACgAABeAAG6CS1jCSsdCSphAAFSCSrDAAAAAAG6CS0TCSzHCSwDAAAACSyhAAG0AAG6AAB0AABeAACsCTKhCS5dAAFSCTJTCTCRCTBDCS-HAAAGCTAjAAA0AACgAAFUCTIjCTHDCTGHAABiAAB0AAFUAACsAABeAADYCTlDCTONAAAACTkhCTfRCTYPCTTFAAAKCTVHAAAGCTXjAAA0AACgCTeZCTbHAAAGCTdjAAA0AACgAAAYCTjHCTijAABiAAEuAAFuAAAkAABcAAB6CWNlCVChCVBJCTsDAAA6CVAXCUXZCTwdAAFSCTyFAAFkCUGPCT1NAAAYCT9jCT8nCT5HAABWCT7RAABgAACGAAEMCUFHCUEnCUDRCUCTAACWAAFeAAEcAAEMAAAqCUWTCUVnCUOHCULRAACWCUNjAABWAACUCUURCUTNCUSjAAAoAAAqAAACAAAEAAEMAADeCUrPCUqFCUjHCUcNAACyCUeRAAAECUgdAAFSCUijAABWAAEcCUpjCUmNAACyCUoRAACQAACGAAAqAAAcCUtdAAFSCU_TCU-nCU1HCUyRAACWCU0jAABWAACsCU9RCU8FCU7NCU6jAAAoAAAqAAFEAAAcAAB8AAEMAABeAACaAAA2CWMDCWLXCVoZCVnJCVIdAADaCVSNCVRnCVMPAAAYCVOFAABSCVQTAADcAADeAAEMCVeHCVVFAABSCVdPCVcnCVZRAABYCVbTAAD4AAEKAAEMAADQCVmRCVljCViPAAHICVkFAABSAADQAAAqAAD8AAA2CWAPCV_FCV-JCVtNAAACCV3HCVwdAADaCV2nCVzRAAAECV1TAAGmAAEKAAEMCV5dAADaCV9nCV8TAAGmAAEKAAEMAAA2AAAcCWKNCWJJCWEdAADaCWITCWHnAADcAAEMAABeAAA2AADYAAAkAAAyAAB6CgefCbrBCZyJCWTlAABkCYJhCXMjCWXDAAAyCW3NCWsPCWbFAADQCWdRAAAoCWfHAAAqCWlTCWkXCWjZAAAYAAEoAACACWrdCWqXCWpZAAAYAAEoAACAAABACW2ZCWvHAAAqCWxRAAAoCW1XCW0FAAFOAAAEAACAAAAUCXLXCXCZCW7FAAFOCXBPCW-HAAAqCXARAABgAACGAAACCXKPCXJFCXGHAAAqCXIRAACUAACGAAHOAAAUAAAQCYIRCXzNCXQHAAD8CXiFCXTPAADQCXbTCXWDAAAyCXaXCXZZAAFOAAAUAAC4CXhZCXeDAAAyCXgXAAFOAAC4AAAUCXyZCXxPCXqTCXnXAAAYCXpDAAAyAAC4CXwdCXtDAAAyCXvXAAAYAAC4AABAAADuAAA4CYHXCX-ZCX3DAAAyCX5FAAFOCX9PCX8HAAHaAAHcAAACCYADAAAyCYGPCYFFCYEHAAAEAAHcAAHOAAAUAAAQAABGCZxXCZAZCY_NCYOPAAAYCYsDCYdRCYSHAACGCYUFAABSCYYTCYXjAAEcAADuCYcdCYbjAAEcAADuAABACYrjCYkTCYhFAABSCYjHAAAqAAAECYqdCYnFAABSCYpHAAAqAAAEAABAAABGCY-FCY5RCYwHAAAgCY0TCYzjAAH8AABiCY4dCY3jAAH8AABiAABACY9jCY8HAAAqAAGIAABGAAGwAAC0CZwPCZfFCZeNCZRRCZGDAAACCZIHAAAECZMTCZLjAACUAABiCZQdCZPjAACUAABiAABACZZTCZUDAAACCZYjCZXHAAAqAAGIAABGCZddCZcnAAGGAAGEAABAAAC0CZvDCZoHCZnNCZkRAACGCZmjAAAqAABGAAC0CZuRCZtjCZsNAAEcAAC0AAA4AAEoAAFYAAAUAABKCbCDCaZFCZ2hAAAyCaKXCaHPCaARCZ7NAAACCZ9HAAAECZ_jAACUAADoCaCNAAACCaGjCaFHAAAqAACoAAAoCaJZAABSAAAUCaYNCaTRCaOPAAACCaQHAACGCaSjAAEcAAE8CaXjCaWHAAAqAACoAAByAAAQCbBPCauHCadhAAAyCanXCamZCahRAABYCajjAAAqCalNAAAYAAAoAAAeCatNCaqRAACGCasjAAAqAAByAAAQCbARCaxhAAAyCa5XCa4ZCa1NAAAYCa3jAAEmAADoAAAeCa_lCa-jCa9NAAEcAAAQAAE8AABKAACoAACqCbqNCbpXCbkFCbXRCbOPCbJhAADQCbLHAAAECbNjAACUAABiCbWZCbRhAAFOCbTHAAAgCbVjAAH8AABiAAAUCbjHCbajAAAqCbePCbdhAADQAAG2CbiZCbhhAAFOAAG2AAAUAACoCboPCbnZAAAYAAAeAACqAABcAAHUCgdJCfADCdZFCcglCcJXCbyZAABSCcIPCb1dAADaCcHTCb4NAAACCcAHCb7RAAAECb9jAABWCb_hAAA6AAAoCcGRCcDjAACQCcFhAAA6AAG0AAAGAABAAAAUCcfNCcMPAAACCcWHCcPRAACGCcRjAABWCcVZCcUhAAA6AAByAAAUCceZCcdRCcahAAA6CccjAAHYAAGyAAAGAAAUAAAQCdIXCcjZAABSCdHPCc0HCcnRAAAECczjCcqNAAACCcuTCcthAABiAAC0CcydCcxhAABiAAC0AABAAABGCdGjCc9TCc4NAAACCc8RCc7hAABoAAC0AAAGCdFdCdANAAACCdERCdDhAABoAAC0AAAGAABAAABQAAAUCdYNCdXhCdSjCdNPAAACCdPHAABiCdRRAAAoAAAGCdWHCdVRAACGAABGAABQAABKAAAQCe_ZCe-PCeXXCdwlCdfdAADaCdvTCdoRCdjHAABYCdljAAHICdnnAAD4AABOCdqnAAD4CduHCdtjAABWAABMAAAGAABACeEHCdzRAABYCd7TCd2NAAAYCd6jCd5hAABiAAC0AABGCeDjCeCdCd_NAAAYCeBhAABiAAC0AABAAABGCeWjCeNTCeINAAAYCeMRCeLhAABgAAC0AAAGCeVdCeQNAAAYCeURCeThAABgAAC0AAAGAABAAABQCe9NCewlCelHCecRAACGCeiTCefhAAA6CehjAABWAAByCekdAAFIAABACetTCeohAAA6CesjCerRAAHYAAAGAAGyCevdAAFIAABACe8hCe3jCe0HAABiCe2RAAAoAAAGCe7HCe6RAACGAABGAABQAABKAAAQAAAKAAAcCgcXCftZCfsNCfVhCfGPAAAYCfUFCfJlAAFkCfPjCfMHAAAuCfORAAAoAAAGCfTHCfSRAAAgAABGAABQAAAKCfrlCfidCfdHCfaRAAGUCfcjAABWAAA0CffPAAAYCfhFAAAiAAAKCfqTCfpnCfmFAAA8CfoPAAAYAAAKAABCAABAAABEAAAACgbFCgaPCgJHCgAlCf_NCf0hAACyCf2RAAAECf-nCf5TAAGmCf9dCf8jAABWAAA0AABAAABCAAAACgIhCgHNCgERAAAECgGjAADqAABGAAAAAABECgThCgSNCgNlAACyCgRjCgQRAAAoAAAGAABQAAAACgZjCgYRCgXlAACQAABEAAAGAABiAAAUAAAcAACaAAA2CmGlCkPhCiYJCiXnCgkDAAA6ChuXChDNCgodAAFSChCTCgvFCgsPAACyCguZAAA8AAAUCg5RCgyHAACWCg0jAAAoCg4PCg3ZAAAYAAAwAADGCg9HCg8jAABWAAAsChBPChAZAAAYAAEoAAAEAABAChVFChGdAAFSChUTChNHChKPAAGmChMZAAFkAAAUChTRChQPAAGmChSZAAFkAAAUAACGAABAChtBChiHChZdAAFSChhTChgPChdRAACWChfjAABWAAAsAAACAABAChsZChldAAFSChrjChqPChpRAABgAACGAAACAADIAAHOAAAACiWNCh_PCh4HChzFAACyCh1RAAEiCh3jAABWAAAsCh-RCh7FAACyCh9jAAAoAADEAACACiNHCiMFCiDRAAEiCiLZCiGdAAAiCiKTCiJjAABWAAAsAABAAAAUAAB2CiVRCiUFCiTZCiSjAAAoAADEAAAUAAB2AACAAAAQAAEMCjYPCjFXCicdAAFSCjETCi3jCioZCihRAABgCinHCikDAABiCimNAAAYAAHUAACoCi2FCivDCisHAABiCiuRAABoAACoCi1NCiyHAADqCi0RAAAoAACoAAHUAAAeCjDHCjCRCi7FAAAECjBZCi-DAABYCjANAAAYAAHUAAAeAAAsAACgAABACjXNCjWDCjRHCjKFAAACCjQnCjNRAACGCjPjAABiAAAsAAEMCjVRCjUjAAAoAACgAACoAABcAAAQCkOZCj1XCjcdAAFSCj0TCjzFCjqjCjhHAAAuCjpRCjonCjlDAABSCjnNAAAoAAHUAAEMAACoCjyHCjxRCjuDAABSCjwNAAAgAAHUAAAsAACgAACqAABACkNNCkMDCkHRCj-TCj7HAACGCj9jAAAoAACgCkGdCkFnCkCHAACGCkEjAAAoAACgAAEMAABACkLjCkKHAABiAACoAAAsAABcAAAQAAAUCmFXClSDCknZCkmNCkbdCkWJAADaCkYPAAAYCkaFAABSAACqCklTCkknCkfJAADcCkhFAABSCkjPAAAYAACqAAEMAABAAAC8ClRPCk-TCktFCksNAAACAAC8Ck1HCk0JCkznCkyNAADcAAC8AAEMAAAeCk9jCk8RCk7JCk6NAAHYAAC8AAAeAAEoAAAwClQdClPnClCJAADaClIHClHFClGNAAACAAC8AAAeClOjClNFClMNAAACAAC8AAAeAACgAAEMAABAAAAUCmENClvZClunCltJClkHCldTClaFAAA8ClcPAAAYAAB-CljdClgRAAGUClijAABWAAAsAABAClmPAAAYClsFClpTAAA8ClrdAAAiAABAAAB-AAG6AAEMCmDPCmCnCmBFCmAJCl7RCl2HAAAECl4TAAGmCl6jAACQAABiCl_jCl-HAABWAACKAAAsAAG6AAGWAAEMAAAUAAC8AAAkAAB6"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 9), (4, 6, 10), (5, 6, 9), (5, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01031
