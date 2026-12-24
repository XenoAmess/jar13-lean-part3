module

public import FiniteTopologyR865ElevenRoofFourMixedModel05021MaskWindow007
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007068 : MaskForcesClause (m := 21) fixedMasks 160 2304 := by
  exact mask_tree_join 4 forces_007069 forces_007434
theorem forces_007816 : MaskForcesClause (m := 21) fixedMasks 96 2432 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 1 (.pivot 0 (.leaf 6) (.pivot 3 (.pivot 13 (.pivot 2 (.pivot 10 (.leaf 50) (.pivot 17 (.pivot 12 (.leaf 4) (.pivot 15 (.leaf 62) (.pivot 9 (.leaf 159) (.pivot 18 (.leaf 24) (.leaf 28))))) (.pivot 9 (.leaf 159) (.pivot 15 (.pivot 16 (.leaf 26) (.leaf 108)) (.leaf 36))))) (.pivot 10 (.pivot 16 (.pivot 12 (.leaf 40) (.pivot 15 (.leaf 26) (.pivot 9 (.leaf 20) (.pivot 17 (.leaf 157) (.leaf 36))))) (.pivot 12 (.leaf 40) (.pivot 9 (.leaf 20) (.pivot 15 (.pivot 17 (.leaf 62) (.leaf 58)) (.pivot 18 (.pivot 17 (.leaf 24) (.leaf 36)) (.leaf 28)))))) (.pivot 16 (.pivot 17 (.leaf 157) (.pivot 15 (.leaf 26) (.pivot 9 (.pivot 12 (.leaf 98) (.leaf 110)) (.leaf 36)))) (.pivot 17 (.pivot 18 (.leaf 24) (.leaf 59)) (.leaf 108))))) (.pivot 12 (.pivot 16 (.pivot 15 (.leaf 26) (.pivot 17 (.leaf 4) (.pivot 9 (.leaf 98) (.leaf 36)))) (.pivot 10 (.leaf 40) (.pivot 2 (.pivot 17 (.leaf 4) (.leaf 108)) (.leaf 22)))) (.leaf 35))) (.pivot 2 (.pivot 10 (.pivot 13 (.leaf 50) (.pivot 16 (.pivot 15 (.leaf 26) (.pivot 9 (.leaf 20) (.pivot 12 (.pivot 17 (.leaf 157) (.leaf 36)) (.leaf 35)))) (.pivot 17 (.pivot 19 (.leaf 168) (.leaf 138)) (.leaf 145)))) (.pivot 16 (.pivot 13 (.pivot 17 (.leaf 157) (.pivot 9 (.leaf 159) (.pivot 15 (.leaf 26) (.leaf 36)))) (.leaf 105)) (.pivot 13 (.pivot 17 (.pivot 19 (.leaf 168) (.leaf 138)) (.leaf 108)) (.leaf 105)))) (.leaf 52)))) (.pivot 2 (.pivot 3 (.pivot 13 (.pivot 0 (.pivot 16 (.pivot 14 (.leaf 1) (.pivot 17 (.leaf 157) (.pivot 19 (.leaf 34) (.leaf 55)))) (.pivot 10 (.leaf 22) (.pivot 17 (.pivot 12 (.leaf 5) (.pivot 18 (.leaf 77) (.leaf 165))) (.leaf 108)))) (.pivot 10 (.pivot 16 (.pivot 15 (.leaf 26) (.pivot 9 (.leaf 20) (.pivot 12 (.leaf 14) (.pivot 19 (.leaf 112) (.pivot 14 (.leaf 1) (.leaf 55)))))) (.pivot 14 (.leaf 1) (.pivot 20 (.leaf 2) (.pivot 12 (.leaf 14) (.leaf 78))))) (.leaf 111))) (.pivot 0 (.pivot 16 (.pivot 17 (.leaf 157) (.pivot 15 (.leaf 26) (.pivot 9 (.pivot 14 (.leaf 123) (.leaf 21)) (.leaf 36)))) (.pivot 10 (.pivot 14 (.leaf 117) (.leaf 21)) (.pivot 19 (.pivot 15 (.leaf 174) (.pivot 9 (.pivot 14 (.leaf 123) (.leaf 21)) (.leaf 29))) (.leaf 112)))) (.pivot 16 (.pivot 15 (.leaf 26) (.pivot 9 (.pivot 10 (.leaf 20) (.leaf 111)) (.pivot 12 (.pivot 19 (.pivot 14 (.leaf 192) (.leaf 21)) (.leaf 82)) (.leaf 35)))) (.pivot 10 (.pivot 19 (.pivot 20 (.leaf 17) (.leaf 72)) (.leaf 79)) (.leaf 111))))) (.pivot 0 (.pivot 13 (.pivot 16 (.pivot 15 (.leaf 26) (.pivot 17 (.leaf 157) (.pivot 18 (.pivot 12 (.pivot 10 (.leaf 22) (.pivot 14 (.leaf 67) (.leaf 8))) (.leaf 4)) (.leaf 16)))) (.pivot 10 (.leaf 22) (.pivot 18 (.pivot 17 (.pivot 15 (.leaf 62) (.pivot 14 (.pivot 12 (.leaf 173) (.leaf 10)) (.leaf 8))) (.leaf 108)) (.leaf 16)))) (.leaf 140)) (.pivot 16 (.pivot 10 (.pivot 13 (.pivot 17 (.leaf 157) (.pivot 18 (.pivot 12 (.leaf 195) (.leaf 4)) (.leaf 16))) (.leaf 140)) (.leaf 111)) (.pivot 10 (.pivot 17 (.pivot 13 (.pivot 12 (.pivot 14 (.leaf 83) (.leaf 8)) (.leaf 10)) (.leaf 140)) (.leaf 144)) (.leaf 111))))) (.pivot 3 (.pivot 0 (.pivot 14 (.pivot 17 (.pivot 12 (.leaf 5) (.leaf 88)) (.pivot 10 (.leaf 117) (.pivot 18 (.pivot 16 (.leaf 151) (.leaf 108)) (.leaf 164)))) (.leaf 84)) (.pivot 16 (.pivot 10 (.pivot 13 (.pivot 17 (.leaf 157) (.pivot 19 (.leaf 112) (.leaf 168))) (.leaf 15)) (.leaf 111)) (.pivot 13 (.pivot 17 (.pivot 10 (.pivot 12 (.pivot 14 (.leaf 83) (.leaf 84)) (.leaf 88)) (.leaf 111)) (.leaf 144)) (.leaf 15)))) (.leaf 52)))) (.pivot 3 (.pivot 13 (.pivot 2 (.pivot 12 (.leaf 14) (.pivot 9 (.pivot 10 (.pivot 0 (.leaf 22) (.pivot 19 (.pivot 15 (.leaf 82) (.pivot 20 (.leaf 2) (.leaf 75))) (.pivot 15 (.pivot 14 (.leaf 1) (.leaf 55)) (.leaf 73)))) (.pivot 16 (.pivot 0 (.pivot 19 (.leaf 34) (.pivot 17 (.leaf 157) (.pivot 15 (.pivot 14 (.leaf 1) (.leaf 55)) (.leaf 57)))) (.pivot 19 (.pivot 17 (.leaf 157) (.pivot 15 (.leaf 82) (.leaf 57))) (.pivot 15 (.pivot 14 (.leaf 1) (.leaf 55)) (.leaf 73)))) (.pivot 15 (.pivot 19 (.leaf 82) (.pivot 18 (.pivot 17 (.pivot 0 (.leaf 77) (.pivot 1 (.leaf 24) (.leaf 111))) (.leaf 108)) (.leaf 165))) (.pivot 18 (.pivot 17 (.pivot 14 (.leaf 1) (.leaf 196)) (.leaf 57)) (.leaf 30))))) (.leaf 31))) (.pivot 1 (.pivot 0 (.leaf 6) (.pivot 9 (.pivot 15 (.pivot 16 (.pivot 10 (.leaf 29) (.pivot 12 (.leaf 189) (.leaf 110))) (.pivot 10 (.pivot 12 (.leaf 40) (.pivot 19 (.leaf 82) (.leaf 34))) (.pivot 18 (.pivot 17 (.leaf 24) (.leaf 108)) (.leaf 59)))) (.pivot 16 (.pivot 17 (.leaf 157) (.pivot 10 (.pivot 12 (.leaf 40) (.leaf 57)) (.leaf 134))) (.leaf 200))) (.pivot 12 (.pivot 10 (.leaf 40) (.leaf 99)) (.leaf 31)))) (.pivot 18 (.pivot 0 (.pivot 17 (.leaf 77) (.pivot 9 (.pivot 15 (.pivot 12 (.leaf 209) (.leaf 88)) (.leaf 87)) (.leaf 42))) (.pivot 12 (.pivot 10 (.pivot 16 (.leaf 195) (.pivot 15 (.pivot 9 (.leaf 209) (.leaf 42)) (.leaf 200))) (.leaf 111)) (.leaf 88))) (.leaf 164)))) (.pivot 9 (.pivot 15 (.pivot 12 (.pivot 0 (.pivot 16 (.leaf 187) (.pivot 1 (.leaf 6) (.pivot 2 (.pivot 10 (.leaf 71) (.pivot 17 (.leaf 5) (.leaf 108))) (.leaf 15)))) (.pivot 1 (.pivot 16 (.leaf 189) (.pivot 2 (.pivot 17 (.leaf 4) (.pivot 10 (.leaf 40) (.leaf 108))) (.pivot 10 (.leaf 40) (.leaf 22)))) (.pivot 2 (.pivot 16 (.pivot 10 (.leaf 29) (.leaf 111)) (.pivot 19 (.pivot 10 (.pivot 14 (.leaf 192) (.leaf 21)) (.leaf 111)) (.leaf 79))) (.leaf 15)))) (.leaf 35)) (.pivot 17 (.pivot 0 (.pivot 12 (.leaf 5) (.leaf 35)) (.pivot 2 (.pivot 19 (.pivot 20 (.leaf 17) (.leaf 72)) (.leaf 73)) (.pivot 1 (.pivot 16 (.leaf 157) (.leaf 200)) (.leaf 15)))) (.leaf 95))) (.leaf 38))) (.pivot 2 (.pivot 1 (.pivot 0 (.leaf 6) (.pivot 13 (.pivot 10 (.leaf 50) (.pivot 9 (.pivot 16 (.pivot 15 (.pivot 19 (.leaf 82) (.pivot 14 (.pivot 17 (.leaf 157) (.leaf 167)) (.leaf 55))) (.pivot 17 (.leaf 157) (.leaf 161))) (.pivot 15 (.pivot 19 (.leaf 82) (.leaf 138)) (.leaf 188))) (.leaf 160))) (.pivot 9 (.pivot 15 (.pivot 10 (.pivot 16 (.leaf 29) (.pivot 17 (.pivot 19 (.leaf 168) (.leaf 138)) (.leaf 145))) (.leaf 105)) (.pivot 16 (.pivot 17 (.leaf 157) (.leaf 95)) (.leaf 188))) (.leaf 38)))) (.pivot 9 (.pivot 13 (.pivot 0 (.pivot 15 (.pivot 16 (.pivot 19 (.leaf 34) (.pivot 14 (.pivot 18 (.leaf 67) (.leaf 16)) (.leaf 8))) (.pivot 18 (.pivot 12 (.leaf 209) (.leaf 10)) (.leaf 16))) (.pivot 17 (.pivot 16 (.leaf 157) (.pivot 10 (.leaf 22) (.leaf 172))) (.leaf 93))) (.pivot 16 (.pivot 10 (.pivot 15 (.leaf 29) (.pivot 17 (.leaf 157) (.leaf 93))) (.leaf 111)) (.pivot 17 (.pivot 15 (.pivot 18 (.pivot 12 (.leaf 209) (.leaf 10)) (.leaf 16)) (.leaf 188)) (.leaf 144)))) (.leaf 140)) (.leaf 43))) (.leaf 52)))) 96 2432 (by decide +kernel)
theorem forces_008379 : MaskForcesClause (m := 21) fixedMasks 32 2496 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 3 (.pivot 13 (.pivot 2 (.leaf 14) (.pivot 1 (.pivot 0 (.pivot 17 (.leaf 4) (.pivot 10 (.leaf 71) (.pivot 15 (.pivot 16 (.pivot 9 (.leaf 187) (.pivot 4 (.leaf 26) (.leaf 49))) (.leaf 108)) (.pivot 4 (.pivot 9 (.pivot 14 (.leaf 123) (.leaf 92)) (.leaf 36)) (.leaf 62))))) (.pivot 16 (.pivot 4 (.pivot 10 (.pivot 9 (.leaf 20) (.pivot 15 (.leaf 26) (.pivot 17 (.leaf 4) (.leaf 36)))) (.leaf 136)) (.pivot 9 (.pivot 15 (.pivot 10 (.leaf 29) (.leaf 136)) (.pivot 17 (.leaf 4) (.leaf 62))) (.leaf 49))) (.pivot 18 (.pivot 17 (.leaf 4) (.leaf 65)) (.leaf 59)))) (.leaf 47))) (.leaf 69)) (.pivot 2 (.pivot 4 (.pivot 1 (.pivot 0 (.pivot 13 (.pivot 16 (.pivot 19 (.leaf 34) (.pivot 15 (.leaf 26) (.pivot 9 (.pivot 10 (.leaf 20) (.pivot 14 (.pivot 17 (.leaf 144) (.pivot 18 (.leaf 67) (.leaf 85))) (.leaf 55))) (.leaf 94)))) (.pivot 10 (.leaf 22) (.pivot 19 (.pivot 17 (.leaf 168) (.leaf 108)) (.leaf 126)))) (.leaf 69)) (.pivot 10 (.pivot 16 (.pivot 13 (.pivot 9 (.leaf 20) (.pivot 19 (.leaf 112) (.pivot 15 (.leaf 26) (.leaf 94)))) (.leaf 69)) (.pivot 17 (.pivot 19 (.leaf 168) (.leaf 138)) (.leaf 139))) (.leaf 106))) (.leaf 19)) (.pivot 15 (.pivot 9 (.pivot 13 (.pivot 1 (.pivot 16 (.pivot 10 (.leaf 29) (.pivot 0 (.pivot 19 (.leaf 34) (.pivot 14 (.pivot 18 (.leaf 67) (.pivot 17 (.leaf 144) (.leaf 85))) (.leaf 55))) (.leaf 106))) (.pivot 0 (.pivot 10 (.leaf 22) (.pivot 19 (.leaf 82) (.leaf 126))) (.pivot 19 (.leaf 82) (.leaf 138)))) (.leaf 19)) (.leaf 69)) (.leaf 49)) (.pivot 13 (.pivot 1 (.pivot 16 (.pivot 18 (.pivot 0 (.pivot 19 (.leaf 34) (.leaf 73)) (.pivot 10 (.leaf 195) (.leaf 106))) (.leaf 30)) (.pivot 10 (.pivot 0 (.leaf 22) (.leaf 188)) (.leaf 130))) (.leaf 19)) (.leaf 69)))) (.leaf 52))) (.leaf 60)) 32 2496 (by decide +kernel)
theorem forces_007815 : MaskForcesClause (m := 21) fixedMasks 32 2432 := by
  exact mask_tree_join 6 forces_007816 forces_008379
theorem forces_007067 : MaskForcesClause (m := 21) fixedMasks 32 2304 := by
  exact mask_tree_join 7 forces_007068 forces_007815

#print axioms forces_007068
#print axioms forces_007816
#print axioms forces_008379
#print axioms forces_007815
#print axioms forces_007067

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008533 : MaskForcesClause (m := 21) fixedMasks 208 2336 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 2 (.leaf 47) (.pivot 3 (.pivot 16 (.pivot 0 (.pivot 17 (.leaf 144) (.pivot 10 (.pivot 15 (.leaf 141) (.pivot 9 (.leaf 97) (.leaf 36))) (.pivot 15 (.leaf 141) (.pivot 9 (.pivot 12 (.leaf 98) (.leaf 56)) (.leaf 36))))) (.pivot 19 (.pivot 15 (.leaf 73) (.pivot 12 (.pivot 17 (.leaf 4) (.pivot 9 (.leaf 98) (.leaf 36))) (.pivot 10 (.pivot 9 (.pivot 13 (.leaf 38) (.leaf 213)) (.pivot 18 (.pivot 13 (.leaf 112) (.leaf 213)) (.leaf 28))) (.leaf 56)))) (.pivot 10 (.pivot 12 (.pivot 15 (.leaf 142) (.pivot 9 (.leaf 98) (.pivot 17 (.leaf 4) (.leaf 36)))) (.pivot 15 (.pivot 13 (.pivot 9 (.leaf 29) (.pivot 20 (.leaf 74) (.leaf 176))) (.leaf 213)) (.pivot 9 (.pivot 13 (.leaf 38) (.leaf 213)) (.pivot 18 (.pivot 13 (.pivot 17 (.leaf 24) (.leaf 36)) (.leaf 82)) (.leaf 28))))) (.pivot 12 (.pivot 17 (.leaf 4) (.leaf 163)) (.leaf 56))))) (.pivot 10 (.pivot 0 (.pivot 12 (.leaf 71) (.pivot 9 (.leaf 97) (.pivot 15 (.pivot 14 (.leaf 117) (.pivot 17 (.leaf 62) (.leaf 146))) (.leaf 107)))) (.pivot 19 (.pivot 15 (.leaf 73) (.pivot 9 (.pivot 12 (.leaf 98) (.pivot 13 (.leaf 38) (.leaf 213))) (.pivot 12 (.pivot 17 (.leaf 4) (.leaf 36)) (.leaf 107)))) (.leaf 34))) (.pivot 18 (.pivot 17 (.leaf 24) (.leaf 108)) (.leaf 147)))) (.pivot 0 (.pivot 16 (.pivot 13 (.pivot 15 (.leaf 141) (.pivot 9 (.leaf 38) (.pivot 17 (.leaf 144) (.leaf 36)))) (.pivot 10 (.pivot 15 (.leaf 141) (.pivot 9 (.leaf 97) (.pivot 12 (.pivot 17 (.leaf 144) (.leaf 36)) (.leaf 14)))) (.leaf 63))) (.pivot 10 (.pivot 19 (.pivot 15 (.leaf 73) (.pivot 9 (.leaf 97) (.pivot 12 (.pivot 17 (.leaf 199) (.leaf 36)) (.leaf 107)))) (.leaf 193)) (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 15 (.leaf 73) (.pivot 9 (.leaf 38) (.leaf 29))) (.leaf 193)) (.leaf 147)) (.leaf 63)))) (.leaf 64)))) (.pivot 0 (.pivot 3 (.pivot 2 (.pivot 16 (.pivot 13 (.pivot 10 (.leaf 22) (.pivot 12 (.leaf 14) (.leaf 56))) (.pivot 15 (.leaf 200) (.pivot 9 (.pivot 10 (.leaf 99) (.pivot 18 (.leaf 151) (.leaf 180))) (.pivot 18 (.leaf 151) (.leaf 28))))) (.pivot 10 (.pivot 13 (.leaf 22) (.pivot 15 (.pivot 12 (.leaf 71) (.pivot 14 (.leaf 117) (.pivot 19 (.leaf 73) (.leaf 211)))) (.pivot 9 (.leaf 99) (.pivot 12 (.leaf 71) (.leaf 107))))) (.pivot 18 (.pivot 15 (.leaf 89) (.pivot 9 (.pivot 13 (.leaf 38) (.pivot 14 (.leaf 54) (.leaf 53))) (.leaf 29))) (.leaf 147)))) (.pivot 16 (.pivot 10 (.pivot 12 (.leaf 71) (.pivot 13 (.pivot 15 (.pivot 19 (.leaf 73) (.pivot 14 (.leaf 104) (.leaf 185))) (.pivot 9 (.leaf 38) (.pivot 18 (.leaf 151) (.leaf 28)))) (.leaf 15))) (.pivot 18 (.leaf 151) (.leaf 180))) (.pivot 10 (.pivot 14 (.leaf 117) (.pivot 19 (.pivot 15 (.leaf 73) (.pivot 9 (.pivot 13 (.leaf 38) (.leaf 15)) (.leaf 194))) (.leaf 211))) (.pivot 18 (.pivot 13 (.pivot 15 (.pivot 17 (.leaf 62) (.leaf 108)) (.pivot 9 (.leaf 38) (.leaf 29))) (.leaf 15)) (.leaf 147))))) (.pivot 2 (.pivot 16 (.pivot 15 (.leaf 200) (.pivot 18 (.pivot 12 (.pivot 13 (.pivot 9 (.leaf 38) (.pivot 14 (.leaf 67) (.leaf 8))) (.pivot 9 (.leaf 208) (.pivot 17 (.leaf 65) (.leaf 36)))) (.leaf 10)) (.leaf 16))) (.pivot 18 (.pivot 17 (.pivot 15 (.leaf 62) (.pivot 9 (.pivot 10 (.leaf 99) (.pivot 12 (.pivot 14 (.pivot 13 (.leaf 7) (.pivot 19 (.leaf 207) (.leaf 112))) (.leaf 8)) (.leaf 10))) (.pivot 12 (.pivot 14 (.pivot 13 (.leaf 7) (.pivot 19 (.leaf 207) (.leaf 82))) (.leaf 8)) (.leaf 10)))) (.leaf 212)) (.leaf 16))) (.pivot 13 (.pivot 19 (.pivot 15 (.leaf 73) (.pivot 12 (.pivot 18 (.pivot 16 (.pivot 14 (.pivot 17 (.leaf 7) (.pivot 9 (.leaf 38) (.leaf 36))) (.leaf 8)) (.pivot 17 (.pivot 14 (.leaf 7) (.leaf 8)) (.leaf 212))) (.leaf 16)) (.leaf 10))) (.pivot 17 (.pivot 14 (.pivot 12 (.leaf 7) (.leaf 10)) (.leaf 8)) (.leaf 168))) (.leaf 15)))) (.pivot 3 (.pivot 2 (.pivot 12 (.pivot 13 (.leaf 14) (.pivot 16 (.pivot 15 (.pivot 18 (.leaf 89) (.leaf 206)) (.pivot 14 (.pivot 9 (.leaf 54) (.pivot 18 (.pivot 19 (.leaf 192) (.leaf 82)) (.leaf 28))) (.leaf 184))) (.pivot 17 (.leaf 44) (.leaf 144)))) (.leaf 183)) (.pivot 12 (.pivot 16 (.pivot 10 (.pivot 19 (.pivot 13 (.leaf 112) (.leaf 15)) (.pivot 18 (.leaf 195) (.leaf 206))) (.leaf 111)) (.pivot 19 (.pivot 13 (.pivot 15 (.leaf 73) (.pivot 18 (.pivot 17 (.pivot 14 (.leaf 7) (.leaf 184)) (.leaf 144)) (.leaf 147))) (.leaf 15)) (.leaf 34))) (.leaf 183))) (.leaf 64)))) 208 2336 (by decide +kernel)
theorem forces_008900 : MaskForcesClause (m := 21) fixedMasks 192 2352 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 16 (.pivot 0 (.pivot 3 (.pivot 2 (.pivot 17 (.leaf 65) (.pivot 10 (.pivot 13 (.leaf 22) (.pivot 15 (.leaf 29) (.pivot 12 (.leaf 71) (.leaf 57)))) (.pivot 15 (.pivot 13 (.pivot 12 (.leaf 14) (.leaf 56)) (.pivot 12 (.leaf 187) (.leaf 56))) (.leaf 133)))) (.pivot 10 (.pivot 12 (.leaf 71) (.pivot 15 (.leaf 29) (.pivot 18 (.leaf 151) (.leaf 30)))) (.pivot 18 (.leaf 151) (.leaf 180)))) (.pivot 2 (.pivot 1 (.leaf 47) (.pivot 17 (.leaf 65) (.pivot 15 (.pivot 18 (.pivot 12 (.leaf 209) (.leaf 4)) (.leaf 16)) (.leaf 93)))) (.pivot 1 (.pivot 10 (.pivot 15 (.leaf 29) (.pivot 19 (.pivot 13 (.leaf 112) (.pivot 12 (.pivot 17 (.leaf 144) (.pivot 18 (.leaf 195) (.leaf 30))) (.leaf 14))) (.leaf 177))) (.pivot 13 (.pivot 15 (.pivot 19 (.leaf 82) (.pivot 17 (.leaf 144) (.leaf 179))) (.pivot 17 (.leaf 144) (.leaf 133))) (.leaf 63))) (.pivot 12 (.pivot 18 (.pivot 13 (.pivot 15 (.leaf 209) (.pivot 19 (.pivot 10 (.leaf 112) (.pivot 17 (.pivot 14 (.leaf 7) (.leaf 8)) (.leaf 93))) (.leaf 177))) (.leaf 15)) (.leaf 16)) (.leaf 10))))) (.pivot 1 (.pivot 10 (.pivot 15 (.leaf 29) (.pivot 2 (.leaf 47) (.pivot 19 (.pivot 3 (.pivot 12 (.pivot 18 (.leaf 195) (.leaf 30)) (.pivot 13 (.leaf 112) (.leaf 213))) (.leaf 64)) (.leaf 174)))) (.pivot 3 (.pivot 2 (.leaf 47) (.pivot 19 (.pivot 12 (.pivot 17 (.leaf 4) (.pivot 15 (.pivot 13 (.leaf 82) (.leaf 22)) (.leaf 133))) (.leaf 56)) (.pivot 12 (.pivot 17 (.leaf 4) (.leaf 163)) (.leaf 56)))) (.leaf 64))) (.pivot 10 (.pivot 12 (.pivot 15 (.leaf 29) (.pivot 3 (.pivot 2 (.pivot 18 (.leaf 195) (.leaf 30)) (.pivot 19 (.pivot 18 (.leaf 195) (.leaf 30)) (.leaf 174))) (.leaf 64))) (.leaf 183)) (.leaf 111)))) (.pivot 0 (.pivot 10 (.pivot 3 (.pivot 12 (.leaf 71) (.pivot 14 (.leaf 117) (.pivot 15 (.pivot 2 (.pivot 19 (.pivot 20 (.leaf 17) (.leaf 210)) (.leaf 211)) (.pivot 19 (.pivot 13 (.leaf 82) (.pivot 1 (.pivot 20 (.leaf 18) (.leaf 210)) (.leaf 0))) (.leaf 211))) (.leaf 26)))) (.pivot 1 (.pivot 2 (.leaf 47) (.pivot 19 (.pivot 15 (.pivot 13 (.leaf 82) (.pivot 12 (.pivot 18 (.leaf 209) (.leaf 147)) (.leaf 14))) (.leaf 26)) (.leaf 193))) (.pivot 17 (.pivot 2 (.pivot 18 (.pivot 15 (.pivot 12 (.leaf 209) (.leaf 10)) (.leaf 26)) (.leaf 16)) (.pivot 19 (.pivot 13 (.pivot 15 (.leaf 82) (.leaf 26)) (.leaf 15)) (.leaf 193))) (.leaf 212)))) (.pivot 18 (.pivot 15 (.pivot 12 (.leaf 209) (.leaf 56)) (.leaf 26)) (.leaf 147))) (.pivot 1 (.pivot 3 (.pivot 2 (.leaf 47) (.pivot 19 (.pivot 18 (.pivot 17 (.leaf 24) (.pivot 15 (.pivot 13 (.leaf 82) (.leaf 33)) (.leaf 26))) (.leaf 147)) (.leaf 34))) (.leaf 64)) (.pivot 3 (.pivot 12 (.pivot 2 (.pivot 18 (.pivot 15 (.leaf 209) (.leaf 26)) (.leaf 147)) (.pivot 19 (.pivot 18 (.pivot 15 (.leaf 209) (.leaf 26)) (.leaf 147)) (.leaf 34))) (.leaf 183)) (.leaf 64))))) (.pivot 12 (.pivot 3 (.pivot 16 (.pivot 0 (.pivot 17 (.leaf 150) (.pivot 10 (.leaf 71) (.leaf 20))) (.pivot 1 (.pivot 2 (.leaf 47) (.pivot 19 (.pivot 10 (.pivot 18 (.leaf 195) (.leaf 32)) (.leaf 20)) (.pivot 17 (.leaf 4) (.leaf 175)))) (.leaf 115))) (.pivot 18 (.pivot 17 (.pivot 14 (.pivot 1 (.leaf 4) (.pivot 2 (.leaf 44) (.pivot 0 (.pivot 10 (.leaf 71) (.leaf 20)) (.leaf 115)))) (.leaf 181)) (.leaf 191)) (.leaf 32))) (.pivot 16 (.pivot 0 (.pivot 2 (.pivot 1 (.leaf 47) (.leaf 43)) (.pivot 13 (.pivot 18 (.pivot 17 (.pivot 14 (.leaf 7) (.leaf 181)) (.pivot 19 (.pivot 10 (.leaf 112) (.leaf 20)) (.leaf 178))) (.leaf 32)) (.leaf 48))) (.leaf 64)) (.pivot 0 (.pivot 18 (.pivot 14 (.pivot 17 (.pivot 2 (.pivot 1 (.leaf 47) (.leaf 43)) (.pivot 13 (.leaf 7) (.leaf 48))) (.leaf 191)) (.leaf 181)) (.leaf 32)) (.leaf 64)))) (.leaf 31))) 192 2352 (by decide +kernel)
theorem forces_008532 : MaskForcesClause (m := 21) fixedMasks 192 2336 := by
  exact mask_tree_join 4 forces_008533 forces_008900
theorem forces_009211 : MaskForcesClause (m := 21) fixedMasks 64 2464 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 13 (.pivot 16 (.pivot 0 (.pivot 3 (.pivot 10 (.leaf 22) (.pivot 19 (.leaf 34) (.pivot 18 (.leaf 151) (.leaf 180)))) (.pivot 10 (.leaf 22) (.pivot 4 (.pivot 1 (.pivot 19 (.leaf 34) (.pivot 17 (.leaf 144) (.leaf 129))) (.pivot 18 (.pivot 14 (.leaf 67) (.leaf 8)) (.leaf 16))) (.pivot 9 (.pivot 19 (.leaf 34) (.pivot 18 (.pivot 14 (.leaf 67) (.leaf 55)) (.leaf 180))) (.leaf 20))))) (.pivot 3 (.pivot 12 (.leaf 14) (.pivot 1 (.pivot 9 (.pivot 19 (.pivot 10 (.leaf 112) (.leaf 56)) (.pivot 10 (.pivot 4 (.leaf 159) (.pivot 15 (.leaf 29) (.leaf 73))) (.leaf 56))) (.pivot 4 (.pivot 19 (.pivot 10 (.leaf 112) (.leaf 56)) (.pivot 10 (.pivot 15 (.pivot 14 (.leaf 1) (.leaf 55)) (.pivot 18 (.pivot 14 (.leaf 1) (.leaf 55)) (.leaf 28))) (.leaf 56))) (.leaf 31))) (.leaf 183))) (.leaf 64))) (.pivot 3 (.pivot 10 (.pivot 14 (.leaf 1) (.pivot 19 (.pivot 9 (.pivot 1 (.pivot 12 (.leaf 14) (.pivot 20 (.leaf 2) (.leaf 210))) (.pivot 0 (.leaf 22) (.leaf 184))) (.pivot 4 (.pivot 12 (.leaf 14) (.pivot 15 (.pivot 17 (.leaf 62) (.leaf 146)) (.leaf 107))) (.leaf 181))) (.leaf 55))) (.pivot 18 (.pivot 19 (.pivot 12 (.leaf 14) (.leaf 56)) (.leaf 119)) (.leaf 147))) (.pivot 0 (.pivot 10 (.leaf 22) (.pivot 18 (.pivot 17 (.pivot 4 (.pivot 19 (.pivot 15 (.leaf 62) (.pivot 9 (.pivot 1 (.leaf 159) (.pivot 12 (.pivot 14 (.leaf 204) (.leaf 8)) (.leaf 10))) (.leaf 29))) (.leaf 119)) (.pivot 9 (.pivot 19 (.pivot 15 (.leaf 82) (.leaf 26)) (.leaf 119)) (.leaf 20))) (.leaf 108)) (.leaf 147))) (.leaf 64)))) (.pivot 10 (.pivot 16 (.pivot 0 (.pivot 3 (.pivot 12 (.leaf 71) (.leaf 35)) (.pivot 1 (.pivot 4 (.pivot 15 (.leaf 141) (.pivot 9 (.leaf 97) (.pivot 12 (.pivot 17 (.leaf 144) (.leaf 36)) (.leaf 35)))) (.pivot 9 (.pivot 15 (.leaf 29) (.pivot 17 (.leaf 144) (.leaf 95))) (.leaf 38))) (.leaf 140))) (.pivot 1 (.pivot 4 (.pivot 3 (.pivot 12 (.pivot 15 (.leaf 142) (.pivot 17 (.leaf 4) (.pivot 9 (.leaf 98) (.leaf 36)))) (.leaf 35)) (.leaf 64)) (.pivot 9 (.pivot 15 (.leaf 29) (.pivot 19 (.pivot 20 (.pivot 3 (.leaf 17) (.leaf 64)) (.leaf 72)) (.leaf 73))) (.leaf 38))) (.leaf 143))) (.pivot 0 (.pivot 4 (.pivot 3 (.pivot 12 (.leaf 71) (.leaf 35)) (.pivot 1 (.pivot 17 (.pivot 19 (.leaf 168) (.leaf 119)) (.leaf 109)) (.leaf 140))) (.pivot 9 (.pivot 15 (.pivot 3 (.pivot 12 (.leaf 71) (.leaf 35)) (.pivot 1 (.pivot 12 (.pivot 17 (.leaf 199) (.leaf 109)) (.leaf 35)) (.leaf 140))) (.leaf 26)) (.leaf 38))) (.pivot 1 (.pivot 3 (.pivot 4 (.pivot 17 (.pivot 19 (.leaf 168) (.leaf 119)) (.leaf 109)) (.pivot 9 (.pivot 19 (.pivot 17 (.leaf 168) (.leaf 109)) (.leaf 119)) (.leaf 38))) (.leaf 64)) (.leaf 143)))) (.leaf 41))) (.pivot 1 (.pivot 3 (.pivot 16 (.pivot 0 (.pivot 10 (.pivot 12 (.leaf 71) (.pivot 4 (.pivot 13 (.pivot 15 (.leaf 141) (.pivot 9 (.leaf 97) (.pivot 18 (.leaf 151) (.leaf 28)))) (.leaf 35)) (.pivot 9 (.pivot 13 (.pivot 15 (.leaf 29) (.pivot 17 (.leaf 144) (.leaf 57))) (.leaf 35)) (.leaf 31)))) (.pivot 17 (.leaf 144) (.pivot 4 (.pivot 13 (.pivot 18 (.leaf 151) (.leaf 180)) (.leaf 41)) (.pivot 9 (.pivot 15 (.pivot 13 (.pivot 19 (.leaf 82) (.leaf 129)) (.leaf 41)) (.leaf 133)) (.leaf 20))))) (.leaf 80)) (.pivot 10 (.pivot 0 (.pivot 4 (.pivot 12 (.leaf 71) (.pivot 14 (.leaf 117) (.pivot 9 (.leaf 97) (.pivot 15 (.pivot 13 (.pivot 19 (.pivot 17 (.leaf 62) (.leaf 146)) (.leaf 55)) (.leaf 21)) (.leaf 107))))) (.pivot 9 (.pivot 15 (.pivot 12 (.leaf 71) (.pivot 13 (.pivot 14 (.leaf 104) (.pivot 19 (.leaf 82) (.leaf 55))) (.leaf 35))) (.leaf 26)) (.pivot 12 (.leaf 71) (.leaf 31)))) (.leaf 80)) (.pivot 13 (.pivot 18 (.pivot 17 (.leaf 24) (.leaf 108)) (.leaf 147)) (.leaf 41)))) (.leaf 52)) (.pivot 0 (.pivot 3 (.pivot 10 (.pivot 16 (.pivot 12 (.leaf 71) (.leaf 88)) (.pivot 14 (.leaf 117) (.leaf 84))) (.leaf 131)) (.leaf 52)) (.leaf 80)))) 64 2464 (by decide +kernel)
theorem forces_008531 : MaskForcesClause (m := 21) fixedMasks 64 2336 := by
  exact mask_tree_join 7 forces_008532 forces_009211

#print axioms forces_008533
#print axioms forces_008900
#print axioms forces_008532
#print axioms forces_009211
#print axioms forces_008531

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009538 : MaskForcesClause (m := 21) fixedMasks 0 2400 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 16 (.pivot 12 (.pivot 0 (.pivot 10 (.leaf 71) (.leaf 23)) (.pivot 1 (.pivot 10 (.pivot 18 (.leaf 195) (.pivot 4 (.pivot 2 (.pivot 13 (.leaf 14) (.pivot 7 (.pivot 17 (.leaf 4) (.leaf 85)) (.leaf 69))) (.pivot 7 (.pivot 19 (.pivot 15 (.leaf 73) (.pivot 17 (.leaf 4) (.leaf 85))) (.pivot 14 (.pivot 17 (.leaf 4) (.leaf 85)) (.leaf 12))) (.leaf 80))) (.pivot 15 (.pivot 9 (.leaf 29) (.leaf 32)) (.leaf 30)))) (.leaf 23)) (.leaf 6))) (.leaf 60)) (.pivot 10 (.pivot 12 (.pivot 0 (.leaf 71) (.pivot 2 (.pivot 13 (.leaf 14) (.pivot 1 (.pivot 17 (.leaf 4) (.leaf 157)) (.leaf 6))) (.pivot 7 (.pivot 18 (.pivot 1 (.pivot 17 (.leaf 4) (.leaf 157)) (.leaf 6)) (.leaf 147)) (.leaf 80)))) (.leaf 60)) (.leaf 23))) (.pivot 0 (.pivot 1 (.pivot 16 (.pivot 2 (.pivot 10 (.pivot 13 (.leaf 22) (.pivot 7 (.pivot 4 (.pivot 17 (.leaf 144) (.pivot 15 (.leaf 200) (.pivot 9 (.leaf 99) (.leaf 36)))) (.pivot 9 (.pivot 15 (.leaf 29) (.pivot 17 (.leaf 144) (.leaf 62))) (.leaf 49))) (.leaf 69))) (.leaf 23)) (.pivot 7 (.pivot 4 (.pivot 10 (.pivot 12 (.pivot 17 (.leaf 144) (.pivot 19 (.pivot 13 (.leaf 112) (.pivot 15 (.leaf 73) (.pivot 18 (.leaf 195) (.leaf 85)))) (.leaf 169))) (.leaf 60)) (.leaf 23)) (.pivot 9 (.pivot 10 (.pivot 15 (.leaf 29) (.pivot 17 (.leaf 144) (.leaf 62))) (.leaf 23)) (.leaf 49))) (.leaf 52))) (.pivot 10 (.pivot 12 (.pivot 18 (.pivot 19 (.pivot 17 (.leaf 199) (.leaf 157)) (.pivot 2 (.pivot 13 (.leaf 22) (.leaf 113)) (.leaf 193))) (.leaf 147)) (.leaf 60)) (.leaf 23))) (.leaf 19)) (.leaf 64))) 0 2400 (by decide +kernel)
theorem forces_008530 : MaskForcesClause (m := 21) fixedMasks 0 2336 := by
  exact mask_tree_join 6 forces_008531 forces_009538
theorem forces_007066 : MaskForcesClause (m := 21) fixedMasks 0 2304 := by
  exact mask_tree_join 5 forces_007067 forces_008530
theorem forces_004836 : MaskForcesClause (m := 21) fixedMasks 0 2048 := by
  exact mask_tree_join 8 forces_004837 forces_007066
theorem forces_000000 : MaskForcesClause (m := 21) fixedMasks 0 0 := by
  exact mask_tree_join 11 forces_000001 forces_004836

#print axioms forces_009538
#print axioms forces_008530
#print axioms forces_007066
#print axioms forces_004836
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1920, 1952, 1984, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 548, 560, 584, 592, 1025, 1026, 1060, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[36, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [72, 520, 1032], [130], [132], [257], [258], [513], [136], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30726, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24588, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 520, 1032]⟩⟩,
  .edge ⟨1056780, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 520, 1032]⟩⟩,
  .edge ⟨6249, ⟨[(2,5), (4,5), (1,7), (4,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135178, ⟨[(2,5), (4,5), (2,7), (4,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135273, ⟨[(2,5), (4,5), (1,7), (4,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨159936, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18442, ⟨[(2,7), (4,7), (2,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨288869, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6154, ⟨[(2,5), (4,5), (2,7), (4,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨288960, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨804965, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264297, ⟨[(2,5), (4,5), (1,7), (4,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12300, ⟨[(3,7), (4,7), (3,9), (4,9)], [72, 520, 1032]⟩⟩,
  .edge ⟨10246, ⟨[(2,7), (3,7), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨264202, ⟨[(2,5), (4,5), (2,7), (4,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572876, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 520, 1032]⟩⟩,
  .edge ⟨1573066, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨330, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1584, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨24960, ⟨[(3,6), (4,6), (3,8), (4,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨9221, ⟨[(1,7), (3,7), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3168, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393226, ⟨[(2,5), (4,5), (2,7), (4,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540874, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨98352, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1122309, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297472, ⟨[(2,5), (4,5), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨99840, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨295184, ⟨[(0,8), (4,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6928, ⟨[(2,5), (4,5), (0,8), (4,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨264976, ⟨[(2,5), (4,5), (0,8), (4,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨206853, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589829, ⟨[(1,7), (3,7), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨14720, ⟨[(2,5), (4,5), (3,8), (4,8), (2,9), (3,9)], [72, 520, 1032]⟩⟩,
  .edge ⟨166400, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨25706, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8848, ⟨[(0,8), (3,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25360, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5226, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9376, ⟨[(1,8), (3,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2710, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨2842, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨135372, ⟨[(2,5), (4,5), (3,7), (4,7), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5292, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨675846, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8988, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2640, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨9318, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135488, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨396, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨25888, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17052, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541056, ⟨[(3,6), (4,6), (3,8), (4,8)], [72, 520, 1032]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5408, ⟨[(1,8), (4,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨168208, ⟨[(2,5), (4,5), (0,8), (4,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201093, ⟨[(2,5), (4,5), (1,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328069, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6464, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297040, ⟨[(2,5), (4,5), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨163920, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨9516, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨196805, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨329925, ⟨[(2,5), (4,5), (1,7), (3,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨352261, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1063104, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10432, ⟨[(2,8), (3,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540841, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨5129, ⟨[(1,7), (4,7), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1057152, ⟨[(3,6), (4,6), (3,8), (4,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨557200, ⟨[(0,8), (3,8), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1089680, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081616, ⟨[(0,8), (4,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨571664, ⟨[(2,5), (4,5), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393321, ⟨[(2,5), (4,5), (1,7), (4,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1120259, ⟨[(2,5), (4,5), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨600067, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1088000, ⟨[(2,5), (4,5), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨565760, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨160864, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨18822, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393536, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297110, ⟨[(2,5), (4,5), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨163990, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6534, ⟨[(2,5), (4,5), (2,7), (3,7), (3,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295068, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨168092, ⟨[(2,5), (4,5), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6348, ⟨[(2,5), (4,5), (3,7), (4,7), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18752, ⟨[(2,8), (4,8), (2,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164122, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨559808, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨174224, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨567376, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1619, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨4698, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1685, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨540998, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨4880, ⟨[(0,8), (4,8), (0,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26729, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100960, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25609, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9609, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3401, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨103200, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199680, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨207008, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5509, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3075, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨599040, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨600160, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨163891, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2611, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨18537, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17417, ⟨[(1,7), (4,7), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5443, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589984, ⟨[(1,8), (3,8), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573033, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨658064, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨458761, ⟨[(2,5), (4,5), (1,7), (4,7), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16953, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1321123, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24745, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨593088, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1838240, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541856, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨658592, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101456, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨3238, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨265388, ⟨[(2,5), (4,5), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨166960, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨167061, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨135459, ⟨[(2,5), (4,5), (1,7), (2,7), (1,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3269, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨264396, ⟨[(2,5), (4,5), (3,7), (4,7), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590217, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196937, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨10634, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98387, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨103514, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10403, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196611, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨207241, ⟨[(1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨200992, ⟨[(2,5), (4,5), (1,8), (4,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327968, ⟨[(1,8), (4,8), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨546979, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6713, ⟨[(2,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨200713, ⟨[(2,5), (4,5), (1,7), (4,7), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327689, ⟨[(1,7), (4,7), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200876, ⟨[(2,5), (4,5), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6812, ⟨[(2,5), (4,5), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196774, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨329894, ⟨[(2,5), (4,5), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨547008, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196704, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨329824, ⟨[(2,5), (4,5), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨8790, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1817, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨167193, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨804870, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨658437, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264582, ⟨[(2,5), (4,5), (2,7), (3,7), (3,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330752, ⟨[(2,5), (4,5), (1,9), (2,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨547845, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨658825, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655366, ⟨[(2,7), (3,7), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655692, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨593228, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1579200, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101658, ⟨[(2,7), (4,7), (0,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨159845, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557109, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨657973, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573157, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨557340, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨658204, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨658732, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨265504, ⟨[(2,5), (4,5), (1,8), (4,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17168, ⟨[(0,8), (4,8), (0,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540965, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72, 520, 1032]⟩⟩,
  .edge ⟨6435, ⟨[(2,5), (4,5), (1,7), (2,7), (1,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18723, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨546822, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨544038, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [72, 520, 1032]⟩⟩,
  .edge ⟨102921, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98585, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨103018, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330288, ⟨[(2,5), (4,5), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨199216, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540684, ⟨[(3,6), (4,6), (3,7), (4,7)], [72, 520, 1032]⟩⟩,
  .edge ⟨590124, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115488, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨332800, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨115984, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨103084, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨677523, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨136195, ⟨[(2,5), (4,5), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98453, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨676003, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨136358, ⟨[(2,5), (4,5), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨393606, ⟨[(2,5), (4,5), (2,7), (3,7), (3,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨160336, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨103235, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264483, ⟨[(2,5), (4,5), (1,7), (2,7), (1,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨676032, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332437, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨299520, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1114400, ⟨[(1,8), (4,8), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606496, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196906, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨14629, ⟨[(2,5), (4,5), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [72, 520, 1032]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BLkXAovRAR4LACJNABKHAAHBAACAAAJDAAAmAAZhAAMVAAAuAAOZAAB4AAQlAAEmAAWnAATFAAGCAAVbAADiAAAsAAYjAAE6AAGOAA1FAAcPAABoAAmJAAfTAABiAAhVAAAuAAlfAAkjAAB8AAEgAAA6AAoVAAAuAAqZAAB4AA0jAAtnAAFSAAzbAAyfAAxlAACqAAGGAACSAADgAAEgAA3VAAAuABJbAA6PAACKABCJAA9TAABiABBfABAjAAB8AAEgAAA6ABIjABHfABGTAABIAADGAAGQAAEgAAAsABihABNVAAAuABPZAAB4ABhBABaFABTPAACgABVlAAEmABXDAAAMABZjAAE6AAAIABgbABdDAAAMABfjAAE6AAAIAAAcAACOABkZAAB4ACGBABnDAAAMABpVAAAuACFlABwJABtfAAA8ABvTAABAAAA6AB-FABzPAACgAB5nAB2dAAAYAB4jAACqAAAIAB9fAB8jAACqAAAIAACSACEbACBPAACKACDjAACqAAAIAAAcAAGGACIVAAAuAACOAHRPADuFACZDACOBAACgACQHAABoACSVAAEGACWhACVdAACoAADqACYZAACwAACOACbHAABoADFhACkVACfbAABSAChlAAEmACjjAADYAAAwACmBAACgAC2JACrTACqZAAA-AACOACtfAAA0AC1ZACwbAABGAC0dACznAABuAACkAADQAACOADEZADDdADCTAC7fAADWAC9bAAAqAC_nAABuADBjAAEkAAB8AADCAADqAACOADHBAACgADZVADYjADTJADMTAAAoADOfAAEKADQbAABSADSnAAECAACkADVbAABSADXlAAFoAAEuAAEgADtZADkJADdTAAA-ADfbAABGADjfADijAAByAAEgAAA6ADmbAABGADsfADrTADqlAAA4AAEuAADCAAEaAACOAFQbADxVAABSAEfhAEEBAD1DAAEeAD3HAACAAD_JAD6TAABMAD8nAADuAD-jAADaAAFQAEBjAADaAEDnAADuAAFQAEUJAEHTAABMAEJfAAA0AERHAEMDAAEYAEOZAABGAEQjAADaAAGOAETZAABGAACOAEcHAEXDAAEYAEZjAADaAEbnAADuAAFQAEeZAABGAACOAE5BAEiDAAEeAEuJAElTAABMAEtfAEonAACSAEqpAACQAEsHAACAAAAiAAA6AEwHAACAAEyZAABGAE4fAE3jAE2TAABIAADEAAAIAAEcAFNHAE8DAAEYAFEJAE_TAABMAFDfAFCjAAC-AAEgAAA6AFMfAFLTAFIZAABGAFKjAABIAAEgAADCAAEaAFPZAABGAACOAGOhAFvHAFUBAACAAFuVAFXlAAEmAFZjAADYAFhJAFcTAAAoAFenAADuAFgfAAA0AACkAFjnAADuAFtfAFmTAAA6AFsDAFpZAAAUAFrdAAAQAAGYAAE-AAB8AAAsAF3VAFylAAEmAF0nAADuAF2ZAABwAAAcAGNdAF6nAABuAGETAF9JAAFqAGDZAGAfAADWAGCjAAEkAAB8AAAcAGIDAGHBAAFwAAAsAGMZAGLpAAGkAAAEAAAcAAACAGyBAGRHAACAAGxZAGUDAAFuAGmTAGXJAAA-AGjnAGaVAABwAGgfAGdlAAA4AGfdAABuAAACAGidAABuAAACAGlVAABwAADgAGunAGpVAABwAGtJAGsfAACSAAA6AAE-AGwVAABwAADgAAAcAHKHAHJVAG-JAG3TAAAoAG9nAG6lAAFoAG8dAABuAACGAABEAHEDAHBlAAAgAHDdAAAQAACGAHInAHHjAAECAAEgAABEAAAsAHQVAHPnAHOlAAFoAAEuAABEAAAsAMJJAIcTAHVZAAA-AH5HAHmhAHZBAACAAHblAABAAHddAAFqAHfjAAF-AHjFAHibAABgAAAOAHlDAABWAABeAHoBAACAAH2FAHrbAABgAHtlAABAAHzjAHwnAAFkAHyVAAAoAADgAH1dAAFqAAAOAH4DAABWAABeAIJhAH8lAABAAH-jAAF-AIAdAAFqAIIDAIHFAIEBAADmAIGVAAAoAACOAABYAAAIAIXBAIMDAADmAIWFAIRnAIQjAAFeAAAIAITVAAAoAIVlAABAAAGGAABeAIbjAIaVAAAoAACOAAEsAJ8hAI_BAIwDAIhHAACAAIjZAAFuAIrFAImnAABEAIolAAEmAIqfAAA0AAGiAItlAAEmAIvfAAA0AAGiAIyHAACAAI-FAI1nAABEAI3lAAEmAI9jAI6fAAA0AI8bAABCAACkAAAwAABeAJHVAJClAAEmAJEfAAA0AJGZAABwAAGiAJnHAJaDAJLjAAGoAJTFAJOnAAGCAJQbAAAeAJSfAAA0AACkAJVlAAAgAJXfAAA0AJZZAAAUAAGiAJmFAJdnAAGCAJffAAA0AJlbAJiZAAAcAJklAAEmAAGiAACkAABeAJ7ZAJ6dAJrfAAA0AJ1FAJunAAGmAJ0bAJxDAAAAAJzpAAGkAAAkAACkAJ3nAAGmAJ5pAAGkAAAiAADqAACOAKyBAKPDAKAVAADeAKCZAAFuAKOfAKFHAACAAKLFAKInAAFcAKKlAAA8AAGGAKNlAAA8AAGGAAA6AKjVAKSHAACAAKiFAKZnAKWZAABwAKYjAAFGAAAIAKbZAABwAKhjAKefAAEKAKgbAAAsAACkAAAIAABeAKxfAKwFAKnnAAFcAKpHAACAAKtZAKsbAAGqAADgAKvlAAA8AAGGAABeAAA6ALqHALfFALGDAK3ZAAAUAK5lAAAgAK7bAAAeALFfAK-nAAFiALEVALBjAAC6ALDdAAAQAAAOAADgAAGiALSVALJbAAB-ALNfALMjAAEKAAEgALRnALQjAAFmAAEgAACkALefALVnAAFiALdbALYZAAAcALcjALblAAA8AAGGAAEgAADgAAA6ALpDALojALjfAAC6ALllAAAgALnZAAAIAAGiAACCAABeAL2FALvVALulAAFoAAEuAL1ZAL0fALzlAAA8AAEuAAA6AACOAMIjAMBVAL6fAAEKAL-bAL9ZAABwAAF2AMAZAABwAAAcAMHbAMGfAMFZAAByAACOAAA6AAAsAACCAPhDAM8BAMNHAACAAMnFAMQZAAFuAMehAMTnAABEAMVbAAAeAMdfAMYlAAEmAMajAAEgAMcdAAFwAAAOAACSAMgVAADeAMknAMjlAAGcAAGGAMmbAAAeAADgAMpZAAFuAM7bAMuhAMtjAAEgAABYAM4fAMxdAAFwAM3TAM0lAAA4AM2nAACkAAGAAABsAM6lAAGcAACyAAAcAOIHANbFANAbAAAeANInANDjAAFQANFdAAAQANHZAAAUAAAOANafANLZAAAUANNlAAAgANThANQjAAGoANSdAAAQAAAOANVdAAAQANZjANYTAABIAABMAAAOAACSAN3hANelAAAgANgjAAGoAN2fANrTANkZAAAUANmdAAAQANqbANpnAACkAAGeAAAOAN1VANuZAAAUANwdAAAQAN0bANznAADgAAGeAAAOAADGAAB8AOHfAN6lAAAgAN8ZAAAUAOCbAOBTAOAjAABIAACCAAGgAOGTAOFdAAAQAACGAABMAAGQAO0FAOhhAOWVAONlAAEmAOPbAAAeAOTfAOSTAAA6AABMAOVjAADYAAB8AOgdAOZnAAGmAOffAOcTAAGEAOebAAAeAABMAACSAADqAOlVAOklAAFoAAEuAOzZAOobAAAeAOufAOtTAOslAAA4AAEuAABMAOynAOxdAAFyAADQAACSAACOAPQhAPBVAO4lAAEmAPAfAO7TAAA6AO_bAO-dAABqAABsAABMAACyAPPbAPIfAPHTAPGZAADWAACOAADGAPOZAPNdAPMnAAGmAACSAADqAACOAAAsAPcbAPbfAPWTAPVlAAA4AAEuAPaVAPZlAAFoAAEuAADGAAGQAPgVAPfZAABwAAAcAAAsAR3FAQQHAPlBAACAAP9hAPyVAPpbAAB-APrlAAEmAPtnAAGCAPxfAPwTAAA6AABMAACSAP0nAAGCAP8fAP7TAP4ZAADWAP6jAABIAAGOAADCAACSAQJbAQAVAAB-AQIfAQHTAQEZAAAcAQGjAABIAAEgAADCAAEaAQPfAQOTAQNjAABIAAEgAABMAAEaAQyhAQXVAQUlAAEmAQWjAADYAAAwAQnBAQanAABEAQmfAQhTAQeZAADWAQgjAABIAAAIAQlZAQkbAAGqAABMAADEAACSAQxZAQwTAQrfAADWAQvdAQujAAEkAAB8AADqAADCAACOARoBARVnAQ6VAQ3ZAABwAQ5jAAFGAAAIAROZARHfARETAQ_lAAA4ARBbAACkARDjAABIAAAwARGbAAGqAABMARJbAAGqARNTARMpAAFgAACUAAA6ARUfARTTARSjAABIAAAIAADEAAEcARnfARiZARZVAABwARfTARclAAA4ARebAAGqAADgARhbAAGqAABMARmjARlTAABIAADEAAAIAACSAR2jARxVARwfARtTAABIARvZAABwAADEAAEaAR1fAR0TAABIAADCAAEaAAEgAABeAdEPAURNAR8ZAAB4ATeHAR_FAABoASxJASUfASDbAACKASFDAAAmASLhASIVAAEEASKBAAF4AAAsASNlAAA8ASRBASQVAADUAAGGASTnAACSAABEASWTAABiASYbAACKASaDAAAmASkhASfBASenAAEUAACkASjVASinAAD8AACkAAAsASwVASnBAADUASvnASqdAABuASulAStjAACqAAEgAACGAABEAAA6ASzDAAAmATFBAS2VAADUAS8hAS5jAAEWAS7nAAEUAAFQAS-bAACKATETATDnATCfAAC8AAA0AADgAAAoATHbAACKATPhATOVATLnAAD8ATNjAADYAAFQAAAsATdnATcfATTTAAC8ATbVATWdAABuATajATZlAACqAACGAAEgAAAoAAA0AABEATgbAACKAUQFATjDAABeAT9BATqhATnlAAB2ATpjAACCAAAIAT0JATtTAABiATxfATwjAAB8AAAIATzVAAEQAAA6AT2VAAEQAT8TAT7fAT6jAABIAAAIAAA0AAAoAUPjAUOVAUHfAUCJAAB8AUETAABIAUGdAAC4AAD2AUJhAADYAUNTAUMJAABiAAA0AAF2AACOAAAIAAAcAYdJAVqHAUVFAABoAVBDAUYTAABWAUabAAEYAUsBAUlhAUejAAEgAUgfAAF4AUilAAAgAUkZAAAUAAGiAUnVAADeAUrfAUqjAAC6AAE6AAA6AU0fAUvjAAC6AUzhAUyVAAFYAAAsAAE6AU6hAU3lAAAgAU5ZAAAUAAGiAVAnAU9dAAAQAU_lAAAgAACGAABEAVpBAVUbAVFTAABMAVLfAVIhAAF4AVKjAAC-AAE6AVNVAADSAVThAVQjAAEiAVSnAAEUAAFQAAA6AVoVAVXTAAFAAVdhAVafAAF4AVcnAAEUAACkAVhfAVgjAAFCAAE6AVnnAVkdAABuAVmjAAFOAAE6AACkAABkAAAMAWmbAVtTAABMAV_fAVwjAAC-AV8BAV3FAV0DAAAeAV2hAAGQAAE6AV5nAACSAV7pAACQAAAiAV-ZAABGAAAKAWBZAABGAWbBAWQDAWFFAAAeAWNhAWInAACeAWKVAADeAWMdAAAqAAGAAWPVAADeAAA6AWahAWVFAWUVAAAsAABQAWZjAWYVAADYAABQAAAIAAF6AWlhAWkDAWfFAAAeAWjVAWijAADYAAAKAACOAAAMAAF2AXiFAW_DAWqlAAFIAW2BAWtZAACwAWvVAADeAW1hAWyfAAGQAW0TAABUAAGiAAGGAW-jAW5TAABUAW7fAACuAW9ZAACwAAGiAACaAXhBAXGTAXDZAAA-AXFVAADGAABQAXQfAXJhAAGQAXPjAXMVAAEMAXOZAAByAABQAAE6AXchAXXVAXUlAAB2AXWjAADYAAAwAXbZAXanAABEAACkAABQAXgVAXfZAADcAAF6AAA6AAAMAYcZAXlTAAA-AYPVAX6hAXvfAXqlAAA8AXsjAAByAXudAAGIAAACAX5nAXylAAFKAX0jAADYAX4BAX3DAADeAAAwAACaAACkAYGBAYBnAX-fAACSAYAdAABuAAACAYFjAYEfAAByAACkAAE6AYOnAYNjAYKfAAByAYMdAABuAAACAAE6AABEAYbBAYWnAYTfAACSAYVdAABuAAACAYafAYZpAACWAAAEAACkAAAsAAAcAbPDAZEFAYhHAABoAY3BAYuhAYlbAAAeAYnjAAEgAYpVAADeAYrZAACwAYtdAACoAACmAYwVAADeAYybAAAeAY2jAY1nAAFQAADgAAE6AY5dAACoAZBjAZAVAY9lAAFIAY_hAADYAAEuAADqAZDZAACwAAAKAZ6HAZdBAZShAZJVAADeAZLjAAEgAZNbAAEYAZPZAAAUAZRdAAAQAACmAZUVAADeAZWbAAEYAZcjAZZlAAAgAZbZAAAIAAGGAAE6AZfbAAEYAZthAZsVAZjlAAAgAZljAADYAZrfAZodAAAQAZqZAAAUAAFaAAB8AAAsAZ5fAZ4jAZxlAAAgAZzZAAAIAZ3VAZ2dAAAQAACGAAAsAAE6AAA0AaobAaRBAaEhAZ_VAADeAaBnAACeAaDpAACQAAAiAaQfAaNTAaIZAABGAaKnAACkAaMdAAAqAAGAAaPVAADeAAAoAAA0AafhAacVAaVnAADgAabfAaYTAAA6AaadAAAqAAD2AAFcAaedAAAqAADqAanjAamfAajTAABIAaldAAAqAAD2AAA0AAE6Aa-BAarVAADeAazhAaydAaxpAawZAACcAAAcAAAEAAACAa9fAa8TAa7ZAa6nAa5dAABuAAACAADgAAAcAAAoAAA0AbIhAbHVAbCjAADYAbGZAbFlAAFKAACaAAAKAAAsAbOdAbNjAbMnAABuAABEAAE6AAACAdDBAb2HAbTFAABoAblVAbchAbXbAADSAbZjAADYAbbnAAEUAAFQAbebAADSAbkjAbjTAbifAABIAAA0AAE-AAE6Ab1bAbshAbpjAAEiAbrnAAEUAAFQAb0fAbzTAbwZAABGAbyjAABIAAE6AAAoAAA0AABkAcIbAb5ZAABGAcBhAcAVAb9FAAAsAb_jAADYAAAIAABQAcHfAcGjAcFTAABIAADEAAAIAAA0AcwFAcZVAcQhAcNjAADYAcPlAAB2AAAwAcYjAcXfAcUTAABIAcWZAADcAADEAAA0AAE6AcnhAcmZAclTAcifAcflAAA4AchjAABIAAAwAckjAAB0AAB8AAAoAABQAcvZAcufActTAcsjAABIAAE6AAAoAAA0AABQAdCVAc5jAc4TAc1fAABIAc3hAADYAAA0AAE-AdBZAdAfAc_TAc-lAAA4AAAwAAE-AAB8AAAIAABkAAAMAjCJAfjNAdITAABiAeCfAdhHAdMDAAAmAdOjAAB8AdaFAdRnAAFiAdVVAdUhAAEEAADuAdZbAdYdAAACAAEAAABSAdgBAddVAADUAdfhAAF4AAE0AACgAdjjAAB8Ad3BAdwDAdnVAADeAdvbAdqnAADAAdsFAAAeAduZAAB4AABaAABSAd0FAdzlAAA8AAAwAd2ZAAB4AAAIAeBFAd6dAAC4AeAVAd9hAAEEAd_lAAA8AAD0AADqAACgAe2HAeFDAAAmAeXVAeIBAADUAeWFAePnAeMhAAFUAeOjAAFSAAEgAeRZAAB4AeVhAeUlAAFKAAGiAADuAACgAe1hAeuFAetbAekBAedjAABCAefdAAACAehZAAAcAejnAABEAAEAAemZAAAcAeodAAACAesjAernAAFSAAEAAAGOAABSAeyjAexBAAEWAACgAe0ZAAB4AAGUAAA6Ae4ZAAB4AfUFAfNBAfEVAe9DAADeAfDjAfAhAADYAfCnAAFGAADuAAAIAfMhAfLbAfIDAAAeAfKjAABCAAAIAABSAAA6AfThAfSVAfRlAAFKAAGiAACOAAF2AfihAfhVAfgbAfZnAADgAfbjAADYAffDAfeBAADeAACgAAAIAAAcAABaAAGKAg7HAgMDAfnTAABWAfvjAfqZAAAIAfslAAAgAfufAAC6AAGiAgLhAf-VAfzBAADeAf9FAf2bAAAeAf4fAAFYAf6lAAAgAf8ZAAAUAAGiAACgAgKbAgBFAAAeAgJBAgElAAAgAgGZAAAUAgIfAAF4AAGiAACgAABSAAE6Ag6FAgXTAgQbAABgAgSZAAA-AgWVAgVBAAFAAAAMAABSAg5BAgohAghVAgcbAAAsAgefAAF4AggnAABEAACkAgnbAgknAABEAgmdAAACAAEAAABSAg0VAgznAgsdAADqAgufAAFiAgwZAACOAgyjAAFGAAE6AADuAg4nAg3fAAFiAAA6AADuAAAMAABeAiTBAh6FAhRDAhEhAhBVAADeAhDbAAAeAABSAhGVAADeAhMTAhJZAAA-AhLbAAAeAABSAhQnAhPbAAAeAABSAADuAhlVAhYhAhVjAADYAhXlAAFKAAAwAhgTAhbZAAA-AhfjAhenAAFGAADuAAAIAhknAhjjAAFGAAE6AADuAh5ZAhoTAAA-AhwnAhvbAhshAABEAhufAACYAAA6AABSAh4bAh3hAh2dAh1pAAA2AAAkAAAyAADuAABSAABQAiOZAh9TAAA-AiNDAiAVAADeAiMbAiHhAiEnAACeAiGpAACcAAAiAiLfAiKnAACYAADuAAA6AABSAABeAiSDAiRVAADeAABaAABeAixZAiWTAAA-AiwFAivDAienAibdAAFyAidbAAAeAAD6AiuhAipVAiilAAFKAikbAAAeAiodAinfAAGIAACkAACMAitdAisbAAAAAABSAACMAADuAAAMAACgAjBjAjAVAi1hAADYAi_FAi-nAi7TAi6lAABAAAEuAi9DAAFQAAAMAADuAACgAACOAAAKAl6HAkLDAjwBAjHVAADeAjdhAjKjAAEgAjcbAjNFAAAeAjPNAAAmAjbfAjaTAjTZAAAUAjVlAAAgAjXnAACeAjZdAAAQAAEAAAAoAAB8AABSAjvnAjkFAjhdAAAQAjjbAAAeAABSAjmNAAAmAjufAjtTAjqlAAAgAjsZAAAUAAGGAAAoAAA0AADuAkKFAjzbAAAeAj9nAj2NAAAmAj4jAAFQAj6dAAAQAj8ZAAAUAAAOAkJfAkIVAkBZAAAUAkHhAkElAAAgAkGTAAA6AABMAADuAABSAACSAACgAlnFAk2BAkjVAkahAkRbAAAsAkTjAADYAkVnAABEAkZfAkYTAAA6AABMAACSAkcbAAAsAkinAkfNAADUAkhjAAFGAAE6AADuAkthAksbAknjAABCAkpnAABEAkrdAAACAAEAAABSAk1bAk0nAkzfAkyTAACkAAAoAAA0AADuAABSAlmNAlLjAk6nAAFSAlGbAk9ZAAAcAlFfAlAdAAACAlEVAlDhAADYAADuAAEAAACSAlKfAlJTAABIAABMAACSAlbnAlWbAlPdAAACAlVhAlSVAADgAlUZAAAcAAGOAAEgAlaVAlZhAAFUAAEgAABSAllfAleZAAB4AlkVAljhAlidAAC4AAGSAADuAAGOAACSAAAMAl5BAl4NAlrVAADUAlzjAluhAAEWAlyfAlxTAABIAAAoAAA0Al3hAl2ZAAB4AAGUAAE0AABeAACgAn4FAm9BAmeVAmJhAmADAADeAmCjAADYAmEbAAAsAmIZAmHlAAFKAAAwAAAIAmLDAADeAmZNAmWjAmVfAmQTAABIAmSZAABmAmUbAAAsAABMAAA0AmYZAAB4AAAIAmdjAmcnAAFGAADuAAE6Am8bAm1hAmiDAAAeAmoNAmljAABCAmnZAAB4AAAIAmqnAABEAmsjAABCAm0ZAmzfAmyTAmxlAAA4AAAwAAAoAAB8AAAIAm7fAm6TAm5nAACkAADuAAAoAAA0AABSAnZjAnOVAnBhAADYAnNnAnEDAAFQAnMNAnLfAnITAABIAnKdAAC4AAD2AAA0AAAMAADuAnYdAnRNAAC4AnXDAnUnAAFQAnWbAAAeAABSAAAMAADqAnrNAncdAAC4AnqVAnjhAnibAnhnAADgAACMAAD6AnpnAnoDAnnbAAAeAAD6AAEgAACMAADqAn3DAn2hAnvbAAAeAn1dAn0VAnzlAAFKAACaAABSAAD6AAE6AAAMAouBAoTZAn8NAAB4AoSDAn_VAADeAoLfAoKTAoJbAoEnAACkAoIhAoHpAACcAAAiAADuAABSAAAoAoRhAoQbAoPnAACeAACSAABSAAA0AABeAoljAokVAoXhAADYAojfAoaTAABIAoibAodDAADeAohNAogdAAC4AABsAABeAAAcAAA0AABaAotDAosbAorfAoqVAADeAABaAAC0AAAcAAAIAACgA-nLAz0PAr1NAo0VAAAuAp6BApVHAo4FAACgAo6DAAAMApAhAo9jAAE6Ao_nAADuAAFQApCdAADoApMJApFTAABiApLfApInAACSApKjAAB8AAFQAAA6ApUfApTTApQZAAAGApSlAAAaAAGGAAFqAAGIApXFAACgApZbAACKAprJApihApdfAAA0ApfnAADuAphTAABiAACkApqnAplfAACSAppZApodAAE4AAACAAAcAADgAp5TApyfApvnAAC8ApxhAADOAADgAp4nAp3ZAp2dAAE4AAACAAAcAAFiAABgAq8hAqdJAp-bAACKAqMHAqLFAqCDAABeAqETAABiAqGfAAA0AqIZAAC2AqKlAAESAAGiAAAsAqcFAqPfAAA0AqRDAABeAqTjAAE6AqbZAqadAqXnAADuAqZTAABiAACkAADQAAAIAAAsAqvHAqsFAqhZAAC2AqjDAABeAqlbAACKAqrTAqofAADOAqqjAAE6AAByAADKAqubAACKAAAsAqxbAACKAq7FAq6TAq1fAADOAq3DAABeAq5jAAE6AAC6AAFAAAAsAraHArXFArADAABeArCZAAC2ArMJArJfArGbAACKArIlAAB6AAGGArLTAABiAAA6ArUfArTTArQbAACKArSjAABIAAEgAADKArWlAAESAAA8ArZbAACKAAAsArcbAACKAr0FArrJArkfArhjAAB8ArjlAAB6AAD0ArqZArpnArodAAE4AADQAADgAACOArzfAryTArxZArwnAAC8AADgAACOAAFAAAF4AAAsAvvJAs-FAsZDAr6BAACgAsIHAsFjAr-ZAAAIAsAlAAAgAsCTAABUAsEfAACuAAGiAsHlAAAgAACqAsSjAsLVAAEGAsNhAAE0AsPfAACuAsRTAABUAAA6AsYhAsVVAAEGAsXlAAE2AACqAAEWAs9HAscBAACgAssVAspjAsgTAAAoAsifAAEKAskhAADYAsmnAAECAsobAABSAACkAsrlAAEIAACqAs8ZAsvTAAEyAsxbAAAcAs3fAs0hAAA0As2nAACSAADgAs7hAs6nAADuAACkAAA6AADsAAAmAusjAtfhAtCVAADYAtYHAtPBAtGDAAEgAtITAAF-AtKnAADuAtMbAADaAtOfAAA0AACkAtRTAAF-AtVDAtUbAADaAAAsAtXbAADaAAAsAtabAADaAteBAtdDAAEgAAAmAAAsAuPHAuABAtpDAtkVAADeAtmTAADmAtofAADkAAA6AtzVAtsnAAECAtuTAAAoAtwbAABSAtyfAAEKAACkAt5TAt2nAADyAt4bAABMAADgAt_fAt8nAACSAt-bAAC-AADgAAA6AuEVAuDnAAECAABEAuObAuHfAAC-AuLDAuKTAABMAAA6AuNTAABMAAA6AAAsAubbAuSfAAC-AuUVAABSAuYBAuXDAAEeAAAmAuaTAABMAAA6AujVAuenAAECAuiBAuhDAADeAAAmAABEAurBAuqnAunTAADyAupfAACSAAA6AADgAAAsAveHAvPBAu2DAuxVAADeAuzTAADmAu1lAAAgAACqAvOnAvBVAu6dAACMAu8hAADuAu-TAAAoAvAZAACOAABmAvJTAvEfAACSAvGdAACMAvIZAAEqAABmAvLhAADuAvNfAACSAAA6AAFQAvTDAvSlAAAgAACqAvdhAvYVAvXnAADuAAFQAvcZAvbnAADuAAFQAABmAAEgAvunAvhhAADuAvtBAvsDAvlbAAEeAvrZAvoTAADmAvqdAAEoAAACAAAcAAAmAAEWAAFSAxzDAxKjAwJFAv0VAAEGAwAHAv3hAAE0Av5dAAAQAv7ZAAAIAv_TAv-lAAAgAAGGAADKAwCBAACgAwEhAAE0AwIfAwHTAABIAAFAAAF4AwnHAwUBAwNVAADeAwPhAAEgAwRZAAAIAwTlAAAgAAGGAwWlAAAgAwYZAAAIAwghAwbVAADYAwfTAwefAABIAAA8AADKAwmVAwlTAwkfAABIAAA8AADKAAGGAwzbAwqVAABSAwsBAAEeAwwfAwvTAABIAAFAAwyhAADaAAF4Aw7VAw2nAAECAw6TAw5fAABIAAFiAABgAxJBAxITAw_fAABIAxHnAxChAADuAxGdAxFZAAEoAAAcAAACAAFiAABgAAAsAxOHAxNZAAAUAABmAxaBAxRFAACgAxTbAAEeAxZZAxYnAxXdAAEoAAACAAFSAAAcAxyhAxhVAxeFAAEGAxgnAADuAAFSAxpFAxoZAxndAxmlAAE2AACqAADqAABmAxxbAxwfAxvTAxunAACkAAFSAAFAAAB8AAAsAAEWAzLjAyaVAx3hAADYAyZHAyIFAx7BAACgAyHfAx-TAABIAyAbAABSAyGdAyDnAAEAAyFZAABaAADKAABOAAEaAySBAyLdAADqAyRTAyOfAABIAyQnAAECAADIAAFqAyYfAyVTAABIAyXbAABSAAE-AAEaAAAmAy8BAy7HAyohAyfFAACgAylTAyifAABIAyklAAD0AAA8AynbAADaAAE-Ay0TAyrfAABIAyzdAyuFAACgAywnAACMAyybAAD6AADgAAGIAy6dAy3FAACgAy5bAAD6AAE-AAFqAAAmAzKTAy_fAABIAzJhAzIHAzFFAzEZAAEwAADsAzHbAADaAAAsAAAmAAEaAADCAzzHAzaBAzPFAACgAzZnAzSdAACMAzYTAzXfAzWlAAA4AACqAAB8AAFqAAFQAzyZAzlFAzkfAzhTAzglAAA4AACqAzjVAABaAADCAAB8AzxhAzqVAzplAAFKAACqAzwTAzvfAzulAAA4AACqAAB8AADCAAEgAABmAAAmA60HA3fNA0mBAz5DAAAMAz7dAADoA0NJA0GhAz_lAAAaA0BjAAE6A0FnA0EbAADiAAAqAABuA0IVAAAuA0KZAAAGA0MlAAAaAAGGA0lbA0YhA0RlAAAaA0TjAAE6A0XFA0WnAABEAABuAAGWA0aZAAAGA0ifA0hTA0elAAAaA0gnAACkAABuAADKA0klAAAaAAA8AAAqA2CJA1ThA0qVAAAuA0sTAABiA1EbA05FA0wDAAAeA0ynAADiA00fAAA0A02ZAAAcA04dAAACAABuA0_DA08lAAAgA0-ZAAAUAADcA1BjAAE6A1DnAADiAAFQA1GfAAA0A1MDA1JlAAAgA1LZAAAUAAGiA1SFA1RnA1QdAAGAAAAqAACkAAAsA1xFA1aDA1XbAAAeA1ZdAAAQAAAqA1mbA1hfA1eTAABiA1gjAAB8AAEgA1jVAAAuA1lTAABiAAA6A1oVAAAuA1wnA1rTAABiA1vfA1ujAAB8AAEgAAA6AADgA1zVAAAuA2BbA2AZA13DAAAUA19fA16TAABiA18jAAB8AAEgA1_TAABiAAA6AADcAAAsA2-bA2fFA2GDAAAeA2QhA2JnAADiA2PfA2MTAADOA2OdAAACAABuAACSA2afA2XTA2UZAAAcA2WjAABIAAEgA2ZdAAACAAFqA2cdAAACA2eVAAAuAAGIA2thA2iVAAAuA2sTA2lfAADOA2pDA2olAAAgAAA8A2rjAAE6AACuAADGA29fA24ZA2xDAAAUA21TA20lAAA4AAB2A23VAAAuAADGA28TA27jAABIAAB0AADKAAGQA3eTA3PfA3ChAADOA3MFA3JDA3GZAAAUA3IdAAAQAAAqA3LjAABIAAEgA3OlAAA4AAB2A3ThA3SlAAE8AAA8A3dFA3cnA3ZDA3YdAAAQAAAqA3bpAAAiAACQAACSAAGQAABMA4FDA4CjA3rBA3khAAEgA3mVAADeA3oZAAAIA3qlAAAgAAGGA3xFA3ubAAAeA3wdAAAQAAAqA3zlAAAgA4BhA36JA33VAADYA35ZAAAIAADcA3-TA39fAABIAAA8A4AZAAAIAADKAAB2A4EZAAAUAABmA6zFA5UbA47BA4YhA4LVAAAsA4NjAABCA4TJA4QnAABEA4SZAAAcAABmA4XfA4WZAAAcAABmAAB8A4aVAAAsA4sfA4jTA4eZAAAcA4gnAACkA4idAAACAABuA4lZAAAcA4ndAAACA4rJA4qnAAFcAABuAADKA44JA4vZAAAcA4xdAAACA43jA42TA41nAAFeAABuAAA6AABmA46dAAACAAGIA49ZAAAcA5TjA5KTA5BfAABIA5FJA5EVAAAoAADsA5JnA5IpAAAEAACWAACSA5SJA5RVA5OhAADYA5QfAAEKAAGaAADsAADKAABmA6kJA6DjA5qhA5ZTAAF-A5hBA5cnAABEA5eVAADYA5gfAAA0AACkA5jVAADYA5pdA5mnAAGAA5ofAAA0AACkAAAqA54VA5tTAAAoA5znA5wBAAFGA5ydAAGAAAAqA53dA52fAAEKAACkAAAqA6CnA5_TA58BAAFeA5-pAAAiAACQA6BdAAGAAAAqAADgA6jZA6UBA6HTAAEqA6LnA6KdAAGAAAAqA6NVAACOA6ThA6SdA6RfAAA0AACkAAAqAADgA6ihA6hlA6YTAAF8A6aVAAFKA6gdA6dnAAGAA6ffAAA0AACkAAAqAACqAAEgAABmA6ufA6tTA6ojAABIA6sZA6rlAAA4AACqAABmAABMA6ydA6xnAAGAAACSAAAqAABeA-mFA81BA7mDA65bAAAeA7TJA68NAAAMA7EjA6_nAAFQA7BVAADeA7DhAAEgAADgA7SdA7JnA7IZAAFyAABmA7LTAADmA7NVAADeA7RhA7QfAAA0AACkAADgAAAqA7ffA7eTA7XjAABIA7ZNAAAMA7dZA7clAAA4AACqAABmAABMA7lnA7ijAAFQA7kNAAAMAAB8AACSA80NA75JA7uhA7rjAAE6A7tlAAE8AAAwA7wVAAAuA72fA7zlAAB6A71jAAB8AAAwA74TAABiAAA6A8ZbA8AhA79jAABCA7_lAAE8AAAwA8SfA8HTA8ElAAA4A8GjAABIAAAwA8JVAAAsA8RdA8QZA8NlAAASA8PjAAFaAAAwAADKAAFqA8UVAAAsA8YdA8XlAAASAAA8AAGIA8jfA8iTA8dhAADOA8flAAA4A8hjAABIAAAwAABMA8zTA8yjA8nhAAE6A8xpA8qVAAAuA8wdA8vnA8ulAAAYAAA8AACSAAAqAACQAAC6AABMAAAmA9vhA9KVA85NAAAuA87jAADYA8_JA8-lAAFKAACqA9JfA9CTAAA6A9IZA9HbA9GDAAAeAAAmAABMAABmAAB8A9iJA9dNA9cbA9PTAABiA9RfAAA0A9TDAAAeA9bZA9adA9XjAAE6A9ZlAAE8AAAwAADqAACOAADSA9hDA9gbAAAeAADSAAAmA9ubA9lDAAAeA9tNA9qfA9pTAADOAAFAA9sjAAE6AAC6AAAmAADSA-bjA-EVA95JA90NAAAuA94DA93nAAFQAAEUAAAmA-DfA98TAABIA-CbA9_DAAAeA-BNAAAuAAAmAABMAAF4A-abA-PfA-ITAABIA-KDAAAeA-OJA-NNAAB8AAAmAAFAA-ZJA-SDAAAeA-YZA-XNA-WTAABiAAA6AAAmAACOAAF4AADSA-lNA-eVAAAuA-kZA-jbA-iDAAAeAAEgAADSAACOAAEWAABoBFxhBDEBA_nVA_OFA-tbAAAsA-1PA-wNAAEQA-yjAADYA-0lAAFKAACqA-3jAADYA-_ZA-6HAACOA-8lAAFKA--DAADeAAAwA_JJA_INA_DDAADeA_HHA_GdAADqAAAqAAAIAABmA_NfA_MTAAA6AABMAAByA_cHA_RDAADeA_TlAAEuA_VjAADYA_bNA_aPA_ZnAAD8AAFQAAGWAACqA_eDAADeA_gjAADYA_mNA_lPA_knAAD8AAFQAABoAAAmBBXbBAKFA_rDAAAeA_vHA_uZAAAcAABwBAJNA_yPAACKA_8JA_1jAABCA_3nAABEA_7dA_6lAACGAAAwAABuBAGfBAFTBAAjAABCBAEZBADlAAA4AAAwAAAIAAAoBAIjAABCAAC6AAAmBBEHBAPDBAOZAAAUAABwBAtjBAgTBATfAABIBAZPBAWJAABMBAYlAAD0AAA8BAblAAD0BAfJBAeNAABiAABeAAA8BAsJBAnPBAkNAACKBAmZAAEsAABwBAplAAD0BArZAAEsAABwAAAoBA_PBAwNAACKBA4JBA3ZBA0TAABMBA2lAAEuAACqAABmBA-ZBA9fBA8TAAF2AAAoAAB8AABmBBDZBBClAAEuAAGWAABwBBWPBBHNAACKBBVDBBOJBBLjAAEgBBNnAACeAAFSBBQjAAEgBBUZBBTnAACeAAFSAABmAAAmAABoBCHHBCGPBCFZBBcDAAAUBBuFBBfNAAC2BBnJBBifAAGQBBkTAAEyBBmnAABEAACkBBtTBBqfAAF2BBsjAAEsAAB8AAAoBB6TBBxfAAF2BB5NBB0jAAEsBB2JAABiBB4lAAEuAAA8AABkBCEJBCDNBB-jAAEsBCCnBCBdAAE4AABqAAFQAABkAAAoAABwAABSBDDFBDCPBCpNBCWJBCNfAAGQBCPDAABeBCVZBCSnAABEBCUTAABiAACkAABwBCoTBCjfBCajAABIBCiZBCdlAAA4BCfnAABEBChDAABeAAAwAABwBCljAACCBCnDAABeAAC6AAAoBDBDBC2JBCtjAAEgBC1ZBCwfAAGQBCynAABEBC0TAABUAACkAABmBC4jAAEgBDAZBC_TBC-fBC9lAAA4AACqAAB8AAAoAABmAAAmAABSAAB-BFwHBEFDBDmFBDJZAAAUBDLbAAAeBDjPBDYJBDPlAAAgBDRNAABeBDXjBDUTAABUBDWfAACuAAGiAABmBDiTBDblAAAgBDhfBDeNAABeBDgjAABIAABmAAA8AADKBDldAAAQAAAqBEAVBDplAAAgBD_PBD8NBDtnAAD8BD1JBDwfAAEEBDyTAABiBD0ZAAAUAAGiBD7fBD4TAAA6BD6dAAAQAAFqAAA8BD-jAADYAACqAACgBEEPBEDZAAAUAABwAACgBFZVBFYNBEvPBEYJBELfAAEEBENnAAD8BEVFBEQZAAC2BESbAACKBEUTAABiAACkBEXjAADYAAFQBEoZBEbnAAD8BEdFAAC2BEnfBEgTAAA6BEmdBEjbAACKBEljAADYAAFQAAFqAAFcBEsfBErTAAA6AADKBEujAADYAAByBFDJBEyfAAEEBFCFBE7bBE2nAADgBE4ZAAAcBE6dAAACAABuBFBdBE-nAAGABFATAABiAACkAAAqAACgBFNfBFGTAAA6BFMbBFLFBFKZAAAcAADKAACgAABMBFXFBFSbBFRnAADgAACSBFWpBFVnAAAiAACSAACQAACgAAAMBFjFBFiZBFdbAAAcBFhPBFgNAAC2AAAMAABSAABwBFvPBFuNBFpJBFobAACKAAAsBFtZBFsbAACKAAAsAABwAAAMAACgAACABJbHBHqZBF1DAAAUBGdFBGWPBF5NAAC2BGJJBF8TAAEyBF-bAAAcBGEnBGBfAACSBGDdAAGAAAGEBGIfBGHjAAC0AAE6AACkBGVfBGOTBGNlAAA4AAEmBGUdBGTBBGSVAACOAAAoAAAMAAFqAAA0BGYbAAAcBGcdBGbnAAGAAADuAAAqBHRPBG4NBGxnBGofBGjTAAC8BGlJAACSBGndAAE4AAFqBGwJBGrbAACKBGtdAAE4BGvTAABiAAGEAAA0BGzbAACKBG3BBG2VAACOAADgAABEBHQBBHHfBG-TBG9jAABIAAE6BHAVAACOBHGJBHFbBHEjAAC-AAE6AABkAAAoBHPJBHKVAACOBHObBHNTAABMAAA6AABkAAA0AAAMBHpBBHUVAACOBHobBHffBHenBHZTAACkBHdNBHcJAADAAAAoAABeAADuBHnJBHmnBHlNBHkTAABiAAA6AABeAADuAAA0AABSAACgBJajBIpfBIMPBIJJBH6FBHxDAACuBHzbAAC-BH5VBH2NAAB8BH4BAAEMAAAMAABwBH8bAAC-BH-nAACSBIIVBIHBBICDAADeBIENAAB8BIGdAADqAADIAABEAABwBILTAABIAADKBIoVBInnBIcFBIZbBISDAAAeBIUBAAAsBIWTAABIBIYpAAAEAAGkBIbdAAGAAAAqBIeTAABIBImBBIlJBIiDAADeBIkNAAB8AABeAADKAACgAADuAABwBJZJBJYTBJDPBI2FBIvDAABUBI1VBIyBAADGBI0NAABiAAAMAABwBJCVBI_BBI6DAADeBI8dAADqBI-nAADyAAGmBJBnAADyAABEAABwBJXVBJMFBJLnBJIDAAFQBJKpAAAiAAGkAADuBJWBBJPDAADeBJRdAADqBJVnBJUNAABiAABeAABuAACgAABwAADWAAA0AAEkBLjBBKqFBJ7DBJgVAADeBJibAAAeBJ6PBJtJBJqfBJnjAACuBJpNAABeAAE6BJsTAABUAAA6BJ5fBJ4TBJ3ZBJ2nBJzNAABeBJ1jAABIAAE6AADgAABwAAAoAAA0AABSBKpjBKUVBKJfBKGPBKBJAAEMBKDTAABIBKFNAAEQAAAmBKInAAFGAADuBKTJBKQPBKNTAADGBKPNAAEQAAAmBKSnAAFGAADuAAA0BKcfBKXTAABIBKbJBKaNAAB8AAAmAAAoBKoJBKnTBKiPBKhNAABiAAAmBKmnBKlNAABiAAAmAADuAAA6AAA0AAGoBLiPBLhnBLKJBK3NBKwbAACKBK2ZBKzfAACSBK1dAAE4AAACAAAcBLJjBLEbBK7fAACSBK9TAABMBLDZBLCDBLBVAADeAAA6AAAmAADWBLIVBLHDAADeAAAmAAB-AAE6BLgfBLVTBLSZBLPNAAC8BLRlAAA4AAEmBLUbAACkAAAcBLfbBLeZBLZNAACKBLdDBLcVAADeAAAoAAAmAADKAABgAAA0AAGCAABoAACABuaRBYjLBRahBNxHBLqBAACABMkFBLtPAABoBLvnAAGCBMHJBLyfAAA0BL-TBL1bAABgBL3ZAADKBL9NBL6DAAAmBL8VAAAoAADeAACKBMCZBMBbAAAcAACkBMGNBMFlAAEmAAA4AAC8BMbNBMKjAAE6BMQbBMNVAAB-BMPDAAAmAADeBMafBMZTBMUZAADWBMWDAAAmBMYVAAA6AADeAABMAACSBMjbBMeZAAAcBMifBMhdAAACAAE4AACSAACKBNUDBMnjAAGoBM9VBM2fBMrJAAA0BMtTAAA6BMzPBMwnAADuBMyNAAAmAABiBM1NAAAmAABiBM8TBM5JAAAoBM7NAAAmAAB8AABIBNJfBNAJAAA0BNEPBNDnAADuAAFGBNITBNHNAAAmAAEQAADGBNNPBNMnAADuAAFGBNTJBNSTBNRNAAAmAAEQAABIAAEMBNwVBNvbBNYPAABSBNmJBNbfAAA0BNdTAAAoBNfZAABwBNhnAADgBNlNBNkjAAE6AABIAABeBNqfBNpTAAA6AABUBNujBNtNAAE6AABeAACuAAAeAADeBPjZBN0jAAEkBOmfBN3JAAA0BN5TAADWBOPPBN8VAABwBOIFBN_BAACgBOHDBOGdBODnAABuBOFNAABeAABiAADqAADeBOKnAADuBOODBONpAAGkAAAiAAFQBOdFBOSVAABwBOWBBOVnAABEAADyBOcDBObdBOanAAGmAADyAADqAADeBOlDBOgVAABwBOkBBOjNAAAMAABiAADGAABUBPEPBOpVAABwBOrnAADuBO3FBO2TBOvBAACgBOxJAADKBO1DBO0NAABeAAB8AADeAABIBO7bBO6dAAAqAAGABPDDBPCBBPBTBPApAAGkAAAEAABIAAAsAAAeBPIJBPHTAADKAABIBPYFBPXbBPWnBPNVAABwBPPBAABEBPVDBPUNBPTdAADIAADqAAB8AADeAACSAAC-BPiDBPhbBPcVAABwBPgNBPfBAAAMAAEMAAB8AAC-AACuBRZDBQyFBP_PBPoBAACgBP-VBPrbAABSBP1fBPuJAAA0BPwnAADuBPyNAABeBP0TAAA6AABiBP3nAADuBP9TBP6NAABeBP8JAAAoAADAAACkAACOBQZNBQCBAAAMBQMfBQFJAAA0BQLVBQIbAABkBQKTAAA6AABMAACOBQWTBQVVBQQJAAAoBQSbAABkBQUjAAE6AAC-AACOBQYjAAE6AABIBQhnBQgbBQdBAABEBQfVAADgAACOAACKBQrfBQkJAAA0BQqbBQpdBQoTAAGEAABiAAE4AACKBQxTBQwJBQvdAAFqAAE4AACSAAC8BQ6PBQ5bBQ2dAAAqBQ4nAADuAAGAAAAcBRYNBRJJBQ-fAAA0BRGTBRBdAAFqBRDBAAAMBRFVAAAoAACOBRIlAAEmAAA4BRXTBRWbBRRnBROfAACkBRQjAAE6AAC0BRVfBRUdAAGEAAGAAACSAAAcAAEyAAC2AAAUBUIBBRdHAACABTJDBR2VBRtFBRiPAACgBRkNAAAMBRqJBRnZAABwBRpbAAAsAACKBRsbAAAsAACKBRvZAABwBR1bBRyPAABSBR0NAAAMAAC2AAAcBR4NAAAMBSiPBSPJBSGfBR9FAACgBSDbBSApAACQBSCnAACSAAAiBSFnAACSAADgBSOTBSJbAABMBSLFAACgBSNZAADKAAAcAAA6BShfBSSFAACgBSabBSVdAAAqBSZnBSYTAACkAABiAAGABSgnBSfZBSedAABuAAACAAAcAADgAAEEBS6JBSrZBSofBSnjAAByAADYBSqTAADKAAA6BS5nBS4FBSvfAAFcBS3TBSydAAFqBS2bBS1jAAFQAADYAACKAAA6AAC2AAD8BTIfBTHnBTAFBS_jAAFQAADYBTGZBTFbBTETAACkAABiAACKAAC2AAD8AAEEBTpFBTQVBTNPAACgBTPZAABwAAAUBTolBTTPAACgBTXNBTWjAACqAADYBTnnBTgJBTbfAAA8BTfTBTedAAFqAAAQAAA6BTmfBTlTBTkZAAGiAAAUAABiAAEEAAD8AAAgBUHZBUGbBTvPBTudAAAqAAAQBT7JBTyTAADKBT6lBT1fAAA8BT5NBT4jAABmAABIAABeAAAgBUFlBUENBT_jAABmBUDTBUCfAAGiAACuAABUAABeAAAgAAAeAAAUBXmVBV3bBVIHBUNFAAB-BUPPAABSBUpNBUSDAAAmBUeJBUdjBUWZAABmBUYTAAAoBUafAAB8BUclAACqAAA4AAEgBUojBUhZAABmBUnfBUmnBUlTAACkAABUAABEAAGQAAEgBU9JBUsTAAAoBUyfBUxjBUwDAAC6AABeAACCBU8jBU1ZAABwBU7lBU6nBU5DAAAwAABeAABEAAA4AABIBVHfBVGDBVBZAABwBVFnBVETAACkAABiAABEAABeAAGQBVKPAABSBVMZAABwBV2DBVlFBVaTBVRJAAAoBVTNAABkBVZjBVWnAAFQBVYdAABqAAE4AAEsBVkfBVdNAABkBVjjBViJBVhlAAA8AAEuAABiAAEsAAF2BV1NBVuJBVpTAAAoBVtfBVsjAAB8AAEsAAF2BV0fBVzTBVynAACkAABEAAEyAAGQAAC2AAAUBXFFBWMHBV7PAABoBWLNBV-DAAAmBWGJBWFjBWCZAABmBWEnAAFSAACeAAEgBWKjBWJnAAFSAACeAAEgAACKBXCDBWljBWUPBWRZAABwBWTlAAGWAAEuBWkNBWdJBWYZAABmBWafAAB8BWcTAAAoAAF2BWfZAABmBWjTBWilAACqAAEuAABMAACKBWzTBWoJAAAoBWuPBWtlBWsZAABwAAEsAAD0BWyNBWxZAABwAAEsAACKBXBfBW8PBW7lBW4JAAA8BW6NAABeAABiAAD0BXAJBW_lAAA8AAD0AABMAABIBXEZAABwAAAUBXlDBXiHBXJNAAAmBXhPBXYJBXPfBXOjAAC6AABCBXRTAAAoBXXjBXUZAAAIBXWlAAAwAAA4AABCBXgjBXfnBXcdAABuBXelAAAwAACGAABEAABCAACKBXkZAABwAAAcAAAeBYAFBXzHBXyDBXxjBXsNAAAmBXuPAABoBXwnAAFQAAD8AADYAADeBX_DBX-lBX9jBX4NAACqBX6PAAGWBX8nAAFQAAD8AADYAAEuAADeBYibBYbPBYajBYTZBYKJBYHfAAByBYJTAABMAAA6BYMNAABmBYSDBYPHAAAIBYRdAAAqAADqAADeBYZHBYYlBYXDAAAwAADeAAFKAACOAADYBYhNBYgjBYflAACqAAFKAADYAAEQAAAsBjXPBcYHBYnFAABoBaZBBZghBY1jBYsNAAEWBY0VBYvZAACOBYxbAADSBYzDAAEgAAAeAAAuBZNVBY4bAADSBZEfBY7JAAF4BZDDBY-ZAACOBZANAAAmBZCTAAA6AABiAAAeBZMTBZLDBZIJAAFABZKNAAAmAAB8AAAeAABIBZZJBZQfAAF4BZYTBZTbAABMBZXDBZWNAAAmAAAuAAAeAABIBZfNBZcDAAAmBZenAAEUAAFQAAAuBaGVBZvJBZkbAADSBZuDBZnNAAAmBZrfBZqjAAC6AAE6BZtTAAFAAADOAAAeBZ1NBZyDAAAmBZ0bAADSAAAeBZ3bAADSBaFTBaEfBaDDBZ8ZAACOBZ-dAADqBaCjBaBlAAAwAAE8AAE6AAAeAAA0AABiBaYNBaXjBaUJBaLfAAB8BaTTBaOZAABmBaQbAABMBaSDAAAmAAAeAAA6BaWlAACqAAFKAADYAAAuBbpDBacNAAAmBbYJBa5bBawfBahTAABMBajjAAC6BavhBampAACQBauVBapdAAAqBarnAACSBatlAAA8AAAYAAAuAAE6BayTAABMBa4hBa3lBa2jAAAwAABIAAA4AADOBbThBbCfBbBVBa-dAAGIBbAlAAA8AAASAAAsBbOTBbNVBbGdAAFqBbIZAADKBbMlBbLjAAAwAAFaAAASAAAsBbSlBbRjAAAwAABIAAA4BbXjBbWlAAAwAAE8AABCBbkhBbjVBbefBbdTAAA6AABiBbilBbhjAAAwAAB8AAB6AAAuBbojBbnlAAAwAAE8AAE6BcXbBb-JBbzfBbunAACSBbyjBbxNAAB8AAAMAAFQBb1TAABMBb9jBb8NBb5ZAABmBb7lAACqAAA4AAAMAABIBcWNBcPjBcCdAAAqBcMnBcLTBcKVBcHhAADgBcJfAACkAAA0AADeAADmBcOZAABmAAFyBcVnBcUVBcThAADgAAEgAADeAAFQAAAMAAAeBfuNBfJDBccFAABeBd8bBctJBckfBchdAAAqBcjnAACSAAGABcmTAABMBcsjBcpZAABmBcrlAACqAAA4AABIBdPjBcwZAABmBdABBczhAAEgBc1lAACqBc_TBc-VBc5dAAAqBc9nBc8fAACkAAA0AAGAAAFKAAF8BdOTBdLnBdKVBdFhAADgBdHdAAAqBdJfAACkAAA0AACOBdNdAAAqAAGAAAEqBdphBdcVBdTnAADgBdXTBdWdAAAqAAGABdbBBdapAACQAAAiAAFeBdoTBdjnBdgdAAAqBdifAACkAAEKBdnBBdmdAAAqAAGAAAFGAAAoBd7TBd0BBdzVBdudAAAqBdynBdxfAACkAAA0AAGAAADYBd6nBd5VBd4fAACkAAA0AADYAABEAAF-BeWBBeVZBeAjAABmBeKTBeDJAADKBeFVAADsBeJhBeIfAAGaAAEKAADYBeUfBeRJBeOnAACSBeQpAACWAAAEBeTVAADsAAAoAABIAAAcBe6hBe5VBeofBedJBecdAAGIAAACBenZBemdBehjAABmBejTAAA6BelnAABuAAFeAAACAAAcBeyTBexZBewdBetJAADKBevnAABuAAFcAAACAAAcBe4ZBe3nBe2dAABuAAACAACkAAAcAAAsBfIVBfHjBfCJBe_fAAB8BfBZAABmAAAcBfGnBfFZAABmAAAcAABEAABCAAAsBfNjBfMZAABmAAAUBflBBfgFBfflBfShAAB2BfaJBfXTBfWZAADKAAAIBfZfAAA8AABIBfeVBfdZAADcAAAIAADYAAAgBfkbBfjdAAAqAAAQAAAeBfthBfsVBfrZBfqlAAGGAAAgAAAIAADeAAEgBioBBhNJBgSbBfzTAABMBgDfBgAhBf3FAAGQBf5nAACSBf9DBf8pAACQAAAiBf_dAAAqAAAQBgClAAA8AAE8BgRhBgIFBgHlAAB2AAA4BgMDBgLjAAEgAABIBgQZBgPdAAAqAAAQAAAUAADOBgyFBglhBgWfAAGQBgcZBgZTAADKBgbjAAB0AABIBgkDBghTBggVAADGAAAuBgjlAAB2AAA4AAAUBgxVBgoTAADGBgwfBgtDBgsjAACuAAE6BgvlAAA8AAAgAADOAAAuBhMDBhDhBg6fBg5dBg4VAAGIAAAuAAACBg-TBg9dAAFqAAACBhCZBhBjAAEgAABIAAAcBhLnBhGfAACSBhKTBhJdAABuAAACAADOAADiAAAeBh9hBhgFBhfVBhSbAAAsBhUZAADcBheDBhZfBhYTAAA6AABiBhdTBhcjAAEgAAB8AABiAAAUAAAuBh4DBhtbBhsVBhlnAADgBhrTBhofAAA6BhqjAAEgAAB8AABiAAAuBhzfBhyVBhxTAAA6AABiAAAuBh3TBh2jAAEgAAB8AABiBh8bBh7dAAAqAAAQAAAeBinVBimTBiPbBiOfBiJDBiEFAAAsBiGnAACkBiIdAAAqAAGABiNlBiMZAAGiAAAUAAAgAAA0BibFBiWDBiVjBiUnAAFQAADiAAE6BialBiZZAADcAAAUAAAgBilDBiknBijfBiiZBihdAABuAAACAAAcAAA0AADiAAAeAABiAAAuBjWDBjVdBjEJBitbAAAqBi7hBi6ZBizfBiylAAA8AAAaBi1TAADKBi5lBi4nAABuAACkAAAaAAAGBjDlBjCjBi_FAAGWBjBnAABuAABEAAE6AAAaBjMhBjLVBjKZBjJlAAGGAAAaAAAGAAAuBjUlBjTjBjQnAABuBjSbAAAqAADiAAE6AAAaAADoAAAMBrXNBneJBlbDBkEjBjdHAAAmBj3BBjgZAABmBjuFBjjhAAEgBjrVBjmTAADCBjofAAB8BjqlAACqAAA4BjtlAACqAAFKBjwfAAB8Bj0TBjzVAADCAABaBj2lAACqAAA4BkDFBj6nAAFQBkCdBj9TAAFqBj_fAAB8BkBlAACqAAA4AACMAACgBk2VBkVBBkITAADCBkUfBkLhAAEaBkNHAAAmBkRFBkQbAAAsAADaBkTZAADsAAEwAABIBkXHAAAmBkrhBkgTBkbdAAFqBkfFBkebAAE-AAD6AACgBkqfBkjdAAGIBkpFBkonBknbAADgAAD6AACMAACgAABIBk1FBkwTBkvbAAE-AADaBk0fBkzlAAA8AAD0AABIAACgBlahBk5HAAAmBlLFBlCBBk9fAAEaBlBTBlAbAAE-AABSAABIBlKdBlFTAAFqBlJfBlInAADIAAECAABIAADqBlZBBlOfAAEaBlYTBlXbBlSdAABOBlWnBlVZAADKAABaAAEAAABSAABIAACgAADYBmFjBmCHBl3BBlghAAEWBlyVBlrFBlkbAAAsBlmfAAB8BloTAAFABlqnAAFSAACkBltZAABmBlvdAADqBlxlAACqAAE2Bl2FBl1nAAFSAADuAAEGBmBFBmAbBl7ZAAAcBl9nAAFSBl_dAAACAAEoAAEeAACgBmEZAABmAAAUBnHFBmqHBmfbBmYVBmLBAAAsBmNTAABgBmXfBmQnAAFiBmWhBmTdAAACBmVZAAAcAAEoAADuAABIBmenBmbTAABgBmdfAAFiAABIAAECBmpVBmoBBmlfBmkhAAF4AADaBmnTAAFAAABIAAEeAABSBm-BBm9lBm8ZBm1hBmwVAAGGBmyTAADKBm0fAAA8AABIBm7VBm4TAADKBm6fAAA8AABIAADYAAAIAAAgBnGVBnFhBnEZBnDlAAGGAAAgAAAIAAEgAADeBndVBnSHBnRBBnQhBnNfAAF4BnPTAAFAAABIAAE0AACgBnchBnbdBnaZBnXTAADKBnZlAAGGAAAgAAAIAAAQAAE0AAEGBqQFBojjBnyHBnjnAAFSBnxhBnmBAAEWBnoDAAAmBnwbBnrZAAAcBnvTBnudAAACAAEoAADmAAEeAADuBoCBBn_DBn2hAAEgBn8VBn5ZAABmBn7nAAFQAADuBn-nAAFQAADuBoBlAACqAAAgBocDBoFnAAFQBoTVBoMTBoLhBoKfAAA6AACSAADuBoSfBoRdBoQZAABmAAEqAACMAACSBobdBoahBoZTBoYZAABmAACOAAAoAADuAACMBoiVBohTBoglAACqAAAgAADmAADeBpxhBpCHBo3bBowVBopBAAAsBornAADgBovTBoufAAA6AACSAADyBo2nBozBAABEBo1DAAAmAADeAAECBpBfBpAVBo9BBo8TAAA6AABMBo_DAAAmAAEeAABSAAC-BpSBBpPVBpGbAAAsBpOfBpLDBpKTAAA6AABMBpNTAAA6AABMAAC-BpRnAABEAAECBpqDBphVBpcTBpXfAAA6BpbnBpabAADgAAC-AACSBpgnBpfbAADgAABMAADyBppnBpoTBpnbBpmfAACkAAEKAABSAAAoAAECBpwVBpvTBpufAAA6AADkAADmAADeBqPVBp6HBp5bBp2BAAAsBp4DAAAmAAEgAADaBqEBBqDTBqADBp_bAAAsAADaBqCbAAAsAADaAAF-BqODBqNTBqMnBqLbBqKfAACkAAA0AADaAADuAAF-AAEgAADYBq2DBqTHAAAmBq1BBqmVBqXZAADsBqlTBqkbBqffBqchAAA6BqenAACkAADuBqjhBqinAADgAACSAAA0AAAcAAEyBqqjBqplAACqAAEIBq0TBqzfBqyhBqxnBqwbAACkAABSAAECAADYAAEKAAAoAACgBrWBBrJHBrAjBq7hAAEWBq_VBq-lAACqAAE2AAEGBrIVBrHhBrGfBrFTAAA6AABUAACuAAE0AAEGBrNjBrMlAACqAAAgBrVZBrUlBrTTBrSfAAGiAACuAABUAAAgAAAIAACgBuZVBtUBBsThBr2HBr1bBreFAAAsBroJBrhfAAF4BrjTAAFABrlZAACOBrnnAADgAAC8BrwfBrrZAACOBrtnAADgBrvdAADQAAE4Br0jBrzlAAD0AAB6AAB8AACKBr6FBr5bAAAsAACKBsSDBsRZBsIJBsBfBsAlAAA8AAESBsDTAADKBsHbBsGjAAEgAABIAACKBsMfBsLTAAA6AABiBsQbBsPlAAGGAAB6AACKAAC2AABeBszJBsiHBshbBsYFAAAsBsaTAAFABsgfBsfDBsejAAC6AAE6AABeAADOAACKBsmFBslbAAAsAACKBsyZBsxDBswbBsrTAADKBsvfBsujAAByAAE6AADOAACKAABeAAC2BtTbBtGHBs3FAAAsBtFfBtEDBtDjBs8ZAAAIBs-dAADQBtCnBtBTAACkAABiAADuAAE6AABeAAA0BtIFAAAsBtSDBtRTBtQfBtPZBtOlAAGiAAESAAC2AAA0AABiAABeAACKBt6HBt5FBt4bBtnJBtaTAABgBtifBtdnAAFiBtfZAAAcBthdAAACAAE4BtmnBtlhAADgAADOAAC8BtxhBtqnAADgBtwfBttZAAAcBtvdAAACAAE4AACSBt3fBt2nBt1TAACkAABiAADuAAA0AACKAACgBuYFBuXDBuShBuRdBuIJBuBfAAGIBuDTAAFqBuHZBuGlAAGGAAAaAAAGBuQTBuLfAAA6BuPnBuOjAAFQAAB8AACSAABiAADoBuWjBuVnAAFQAADuAAE6AAAMAACgAAAuCFSLB6HPB0KJBxTHBvWFBuhBAACgBu9ZBusjBulDAAAIBunbAAAcBupfAAC0BurVAABaAADeBuuVAABaBu8hBuxfAAA0Bu7TBu0bAAAcBu6DBu3NAABeBu5dAABsAAC4AADeAABIAADYBvVNBvADAABeBvUVBvJfBvEhAAA0BvGbAABSBvInAACSAACeBvLTAAAoBvNbAABSBvTnBvQhAADuBvSpAAAiAACcAACkAADeAAB4BwSBBv3jBvmNBvbDAAAMBvdhAAE6BvlbBvgdAAD6BviVAABSBvklAACaAAFKAAAeBv2dBvpVAADqBvxhBvsnAACMBvuDAAEgBvwbAAD6AAAeBvzbAAD6Bv1nAACMAADgAAC4BwDVBv6dAADqBwCNBv9DAAAMBwBnBwAbAABSAAAeAAFQAAC4BwRhBwGnAADuBwQDBwJNAAAMBwLfAAA0BwPTBwOdAAD2AAC4AABIAAFQAADYBwyVBwVbAABSBwdhBwYfAAA0BwaTAAAoBwcnAADuAACkBwxDBwsNBwrnBwqjBwjZAAAIBwlfAAB8BwnTAAAoBwplAAAwAAA4AABCAABEBwwjBwvZAAAIAAB4AABCAAAeBxIhBxHDBw6NBw3jAAE6Bw5nAADuAAFGBw-jBw9ZAAAIAAB4BxAfAAA0BxGTBxFZBxEbAABMAAAsAABmAABIAADeBxSDBxRjBxQbBxNZAAAIBxPlAAAwAAFKAAAsAADYAADeBzDDBxoFBxXBAACgBxZNAABeBxnVBxgjBxdhAAE0BxfZAAGUAAB4BxmhBxjfAAA0BxlTAAAoAABIAAEWAADUByaBBxrNAAAMByHjBx4nBxvfAACSBx3ZBxyVAAGOBx0hAADuBx2dAAGSAAC4AAB4Bx-bBx7VAABSBx9hAAEgAAFUByGdByBhAAEgByFVByEZAAGOAAAcAADgAAACByZnByObByLfAACSByNTAABMAABIByYZByRfAACSByXdByUVAAEAByWhAADuAADYAAACAAAcAAFSByuVBylhByebAABSBygnAADuByifAAA0BykTAAAoAACkBynbAABSBytjBysnByrdAAEAAAACAABEAABCBy4hBy3bByynAADuBy2NBy1jAAE6AAFGAADUAAAsBzCbBzBjBzAnBy9fAACSBy_TAABMAAA6AABEAADYAAAsBzfBBzGFAACgBzebBzVnBzKfAACSBzMVAABSBzUZBzPhAADuBzTlBzSTAABMAAA6AAAgAAAUBzdNBzcjBzbdBzaZAAAOAAAUAAAQAAFQAAAmAAAeB0JVBz0hBzjnAADuBzvFBzuNBznfAAA0BzpTAAAoBztlBzsZAAGGAAAUAAAgAAAmBzzdBzybAABSAAAeAAAQB0IjBz3bAABSB0HFB0GNBz7fAAB8Bz9TAAAoB0FZB0ElB0DnB0CdAAEAAAAQAACeAAAgAAAUAAAmAAAeAAEgAADeB3qNB2THB08BB0fZB0QjAAAKB0SVAACOB0ehB0VFAACgB0XnAADuB0bTB0aDAAAMAAFQB0dlAAEuAABAAADYB07TB0iFAACgB0kDAAAMB02nB0nhAADuB0tVB0qdAACMB0sbAABSAAAAB01lB00bB0xdAACMB0zfAACkAAGIAAAeAAFKB06dB05bAAD6AAAeAAFyAAA-B1WFB1DZB1ADAABeB1CVAABaAADeB1VTB1GDAABeB1UVB1JbAABSB1PhB1MfAAA6B1OnAADuAACYB1TnB1SpAAAiAACcAACeAADeAAA-B2ADB1tVB1aZAABQB1sTB1lnB1ebAABSB1ghAADuB1idAAAyB1kpAAAkAAA2B1nbAABSB1rhB1qfAAA6AACYAABEAAA-B17hB10TB1xnAADuB1zjAAE6AAFGB16ZB13jAAAIB15nAADuAAFGAAA-B1_jB1-lAAAwAAFKAADYB2OhB2NVB2ITB2FnAADuB2HbAABSAAAeB2MZB2LbAABSAAAeAAA-AADeB2SVB2RbAABSAAAeAADeB3DDB2WFAABeB26TB2ZBAAAMB2rhB2gVB2dnAADuB2ffAAA6AAFiB2inAADuB2qdB2pfB2oZB2njAAE6AAFGAACOAAFiAADqB2zVB2ubAABSB2ynB2xdAAEAAAACAABEB25bB24fB23nAACkAABEAAF4AAAsB3CbB3BZB2-VAABSB3ABAAAMAAFAAAA-AABgB3pTB3ijB3HhAAE6B3VVB3KbAABSB3UFB3NBAACgB3TlB3SZB3RfAAGiAAF4AAAUAAAgAAAeB3hBB3YFAACgB3gbB3ffB3elB3dZAAGiAAAUAAAgAAFYAAAeAADeB3oZB3nlB3mfAAGiAAC6AAAgAAAIAABWB6GTB5NfB4aHB4ZZB3-FB3xhAAGKB3zVAABaB31bAAAcB39nB38jB35DAAAIB37BAACgAADeAADYAADgB4GBB4BhAAF2B4DVAACOB4FlAAGiAAFKB4QVB4JhAAA6B4LbAABSB4PDB4OjAAAIAABCAAAeB4YDB4TjAAAIB4XhB4WnAADuAAFGAADYAADeAAB4B5MDB47VB4ehAAA6B4mFB4jjB4iZAAGUAAB4B4lBAACgAAEWB4obAABSB4yBB4xZB4wdB4tjAAGOB4vnAAEAAAFSAAACAAAcB46jB45dB44ZB43nAAEAAABEAAAcAAACAABCB5LBB4-FAACgB5GnB5FZB5ChAADuB5ElAAGiAAFKAAB4B5KhB5JjAAEgAAFSAAFUAADUAAAmB5vHB5ujB5bBB5SFAACgB5adB5VVAADqB5ZhB5YlAAD0AAA8AAEEAAC4B5jDB5gFB5fZAAAIAAB4B5ilAAAwAAA8B5tVB5mbAABSB5snB5rFB5qZAABaAAB4AAAeAADAAADeAAB8B6FDB6EjB55FB50BAACgB54VB53hAAE0AAF4AADUB6DnB6AVB59bAABSB5_dAAEAAAACB6ChAADuAAEEAAFiAAB8AAAmAABiCC7NB-wJB7_DB6MBAAAMB7aHB7JbB6iFB6RVAABkB6bjB6UZAAAIB6WfAAB8B6YTAAE-B6alAAAwAAA4B6dTAAE-B6hfB6ghAAA0AADYAABIB66VB6thB6mZAABQB6ofAAA0B6qTAAAoB6sjAAE6AABIB6vZAABQB6xTAAAoB61fB60jAAB8AAB0B65lB64jAAAwAABIAAA4B7EhB69jAAE6B6_fAAA0B7DTB7CZAADEAADcAABIB7IjB7HlAAAwAAB2AADYB7ZZB7ShB7NfAAA0B7PjAAAIB7RTAADEAABIB7UVAABQB7YFB7XjAAAIAADYAAAsAABGB7-FB7tVB7ebAABkB7ohB7hfAAA0B7jTAAAoB7nZB7mjAAE6AABIAABGB7sjB7rnAAFQAAEUAAEiB73hB72bB7xjAAE6B7zTAAE-B71fAAA0AABIAADSB79bB78jB77nAAFQAAEUAADYAADSAABoB-LFB9WHB8pbB8UBB8LhB8GdAAACB8IjAAE6B8KnAABEAABuB8NVAAAsB8TjB8QZAAAKB8SlAACaAAFKAADYB8oVB8hhB8YfAAA0B8aTAAAoB8cZAAAcB8enAADgB8gdAAACAABuB8jdAAACB8lpAAAEB8nZAAAcAACcAADeB9BBB80hB8tjAAE6B8vfAAA0B8zTB8ydAAD2AAAqAABIB84VB83dAADqAAAqB9AnB87fAAFcB8_TB8-dAAD2AAAqAAA6AADgB9PhB9EfAAA0B9ITB9HVAAAoAADeB9OZB9NnB9MdAAGAAAAqAACkAABGB9VVB9UnB9TpAAAiAACQAACeAADeB90BB9zbB9mhB9bfAAA0B9djAAE6B9llB9kZB9hVAAAsB9jdAACGAAAQAAAIAAAgB9oVAAAsB9ylB9xjB9sfAAB8B9wdB9vZAAFaAAAUAAAQAADYAAAgAAEYB-AhB9_VB9-bB95jAAE6B99lB98ZAAGGAAAIAAAgAAEYAADeB-KVB-JjB-IbB-HZB-GdAACmAAAQAAAUAAEYAAEgAADeB-vHB-aBB-ZdB-SjB-RZAAAKAACwB-UVAADqB-YlB-XhAAEuAADYAAFIAACoB-khB-jVB-ibB-fjAAE6B-hnAADgAAFQAAAeAADeB-ubB-tjB-sVB-rZB-qdAACmAACoAACwAADeAAEgAAAeAABoCBkHCApbB_uFB-1ZAAAcB_tTB_EVB-5BAAAsB-_nB-8fAACkB--pAAAEAACWB_DfB_CdAAACAABuAACSB_ahB_PBB_InAABEB_KjAAE6B_OfB_NdAAACAABuAAByB_VnB_SjAAE6B_UfAACkAAByB_ZfB_YdAAACAABuAACSB_mfB_dnAACkB_llB_kjB_hBAACaB_jDAAAwAADeAADYAAFKB_slB_rjB_qdAAACAAGIAAByAAA8AAA-CASDB_xBAAAMCANTCAEfB_5hB_2VAAA6B_4ZAAF6AADcB__VB_8ZAABQB_-nAACkAABECADlCACjAAAwAADYAAB2CAMhCAHjAAE6CALVCAKZAABQAAByAAEMAAGQCARZCAQVAABQAADGAAA-CAolCAdBCAWjAACaCAcTCAbfCAaZAAGiAACwAACuAABUCAnZCAmVCAhhAAGGCAlfCAkTAAGiAABUAAGQAADeAACwAAFICBjTCBSfCBRZCA4BCAvhAAF2CAxDAAAMCA3FCA0VAACOCA2jAAAKAADYAAAeCBEDCA7hAAF6CBBFCA-jAAAICBAVAABQAADYCBDVAABQAAAsCBQFCBJhCBIVAAA6AADeCBPnCBOVCBNdAAGAAAAqAADeAACeAAAeAABGCBijCBXBCBWZAAAKAABGCBdFCBcnCBbpAAAiAACQAACSCBhDCBghAAE6AAGQAAAeAAC-AABMCC6FCCPDCBoBAAAMCB-bCBrVAABkCB9TCB4hCB1fCBwnAACkCB0dCBzjAAE6AAFOAABuCB3jAAE6AAFCCB8fCB7nAACkAAEUAAF4AAFACCOTCCJfCCIVCCDhAAA6CCHjCCGnAAFQAAEUAAEiAADSCCNhCCMjAAE6AAC-AAF4AABMCC5TCC4bCCnBCCgfCCbhCCWnAABECCadCCZlAACGAAAgAAAQCCflCCeZAAGiAAAUAAAgCCmjCCjhAAE6CClVAAAsAAFYAAC6CCvhCCuVCCrfAAA6CCtjAAE6AAC6AADeCC3jCC2fCC1lCC0ZAAGiAAAUAAAgAAF4AAEgAAEYAABWAABoCFRZCDwHCDvbCDAFAAAcCDuDCDVBCDEjAAAICDGVAACOCDOfCDNhCDKTAAF2CDMJAAA0AABiAADYCDUJCDTTCDSdAAD2AAC4AABIAAB8CDphCDgJCDfVCDaTAAAoCDcfAAA0CDejAAAIAABIAAEQCDoTCDlfCDkVAAA6AAEQCDnjAAAIAAB8AABiCDtlCDsjAAAIAACCAAB2AABeAACKCFQFCEfJCEeDCENBCEMbCEFhCD4nAABECD6fAAA0CEETCD9VAAAoCEDdCEAjAAEgCEClAACGAACqAABuAAC8CEHVAAAsCELnCEKjAAFQAADYAAD8AACKCEdVCEYhCEXbCESTAAAoCEUnAADgCEWfAAA0AAC8AACKCEcjCEbnAAFQAAEUAAEWAADUAAAmCE9fCE8TCE7bCE6DCExhCEmVAAA6CEwBCEpnAABECEvdCEslAACGCEujAAEgAACqAABuAADUCE3BCE0VAAAsCE2nAACkAAD8CE5nAACkAAEUAAAmAACKAABiCFPbCFODCFJhCFIlCFFBCFEnAABEAACSCFHVAAGGAADUAAA8CFNVCFMBAAAsAAF4AAEEAAAmAACKAABoAAB4CVCNCP7PCLEJCHtDCFYFAABeCHAHCGfhCFqBCFdjAAEgCFjVCFgfAAEaCFiTAADCAABICFlfAAEaCFpTCFoZAADEAABwAABICF-nCFtfAACSCFzZCFwjAAAICFyTAADEAABICF9VCF4TCF3bAABMAAGqCF8lCF7bAADgAAGqAAA4AABwCGaVCGHZCGCfAAEcCGETAADECGGjAAAIAABICGPfCGObCGLTAAA6CGNpAACUAAFgAAGqCGTTCGSbAABMAAGqCGZlCGYbCGXjAAAwAABIAACkAAA4CGeZCGdjAAAIAAFGAABwCG7VCGsBCGjZAACOCGlTAADCCGrfCGodAADqCGqjAAB8AAEkAADWCG6nCGvfAACSCG1TCGyZAADECG0bAABMAAGqCG5ZCG4jAAAIAABIAADWAABECG_lCG-jAAAwAADYAAEmCHsBCHVhCHKbCHFfAAEaCHHTAABMCHJjAAEgAABICHUVCHNfAAEaCHPTAADCCHTZCHSjAAEgAABIAAAcAAB-CHhVCHgnCHZfAACSCHbTAADCCHfZCHejAAGOAABIAADWAAGCCHrbCHqlCHpnCHmfAACSCHoTAABMAAA6AAGCAAEmAAB-AACACKTBCJIHCIdFCIChCH3bCH0VAAAsCH2ZAAAcAABwCH5fAAGQCH_TCH8VAADGCH-lAAEuAAFoCIBlAAEuAAA4CISVCIFbAAAsCINfCIIZAACOCIKdAADqCIMnAACSAAGmCIPTAADGCIRZAACOAADWCIclCIVfAACyCIbTCIYbAABMCIadAABsAABqAAA6AAEmCIxhCIuVCIhZAACOCItbCIofCIlnAACSCIndAADQAAFyCIqTAABMCIslAAEuAAA4AAAeCIwlAAEuAAFoCI9VCI0dAADqCI8nCI3fAACSCI7TCI6bAABMAAAeAAGEAAGmCJHlCJGbCJDfCJCjAAB8AADYCJFTAABMAAA6AAAeAAEmCJ2FCJbhCJMfAAGQCJalCJZZCJUbCJRTAABMCJTdAACGAAAQCJWTAAGgCJYjAACCAABIAAAUAAAgCJ1lCJ0jCJffAAB8CJrTCJiVAADGCJqZCJpdCJmbAAAOCJonAAGeAADgAAAQAAAUCJzZCJydCJvbAAAOCJxnAAGeAACkAAAQAAAUAAGoAAAgCKSbCKLnCJ6fAACSCKKZCKJlCKEhCKDdCKAjAAAOCKCTAABMAABIAAAQCKIjCKHdAAAOAAAQAAGoAAAgAAAUCKRjCKQdCKPZAAAOAAAUAAAQAAFQAAAeCLDHCKqFCKpZCKYbAAAcCKmhCKdfCKclAACyAAGcCKldCKgTAABsCKklCKjnAAGAAACkAAA4AAFwCKojAABYAAEgAAFuCLCZCK1hCK0VCKxnCKwbAADgAAAeCKzlAAGGAAGcAADeCLBnCLAbCK5fAACSCK_lCK-jCK9dAAAOAAFwAAEgAAEmAAAeAABEAAFuAACACOyTCNThCMeBCLnHCLcFCLLjAACCCLTVCLObAAAsCLQfAAA6CLSZAACOAAByCLbfCLYbCLXZAAAcAABwCLaZAAF2AABwAAEKCLkVCLfZAACOCLhfAAA6CLjlAAEuAAA8CLmlAAEuAAFoCLzFCLqDAABeCLsjAACCCLyfCLxlCLwZAAGiAAAIAAAgAAC6CMNDCMCVCL3fAAA6CMBnCL6bAADgCMAZCL9jAAEgCL_lAAGGAAA8AAAcAAFiCMMbCMJfCMGnAACkCMIjAAEgAAFmCMLjAAEgAAEKAAB-CMdZCMclCMbbCMSfAAGiCManCMVVAADgCMZjCMYdAAAOAAAQAAC6AAFiAAAeAAAgAAAUCNCDCMvVCMifAAA6CMkFAABeCMunCMtHCMqZCMplAAGGAAA8CMsbAADgAAGqAACAAAFcCNBHCMyFAABeCM8nCM7ZCM2jAAAICM6fCM5bAACkAAAsAAEKAABwCNAZCM_jAAAIAAFGAABwAACACNSVCNRZCNGfAAA6CNQHCNLFCNKlAAGGAAA8CNPnCNOlAAGGAAA8AAFcAACAAAFuAADeCORBCOKVCNrHCNYZAACOCNadAADqCNqfCNhFCNgnCNfpAAAiAAGkAAGmCNpnCNkbAACkCNoDCNnpAAAkAAGkAAAAAAGmAAA0CN5DCNuFAABeCN4nCN3fCNybAACkCN2ZCN1lAAGiAAEmAAAcAAA0AAGCCOJjCOCFCOBlCOAfCN_ZAAGiAAAUAAA0AAAgCOInCOHbCOGfAACkAAA0AAAeAAGCAAGoCOQlCOPfCOOZAAGiAABwAAA0AAEmCOhDCOgHCOVFAABeCOfnCOelCOZjAAAwCOdfCOcbAACkAABCAAA0AAEmAABEAACACOxHCOwZCOpFCOolCOnfAAGiAAA0AAEmCOvnCOulCOtfAAGiAAA0AAEmAABEAAFuAACACP6ZCPXHCPIhCO7BCO4jAAEsCO6VAACOAAAoCPHDCO-FAABeCPEnCPDVCPClAAGGAABAAAAoCPGjAAAIAAFeAADmCPWlCPVjCPUdCPNDAAAICPPFAABYCPTBCPSVAACOAAAoAADmAAFqAAF-AABACPrhCPqBCPdFCPcDAABeAABWCPpbCPolCPjjCPidAAAOAAFqCPnnCPmVAADgAAAoAAFkAABAAABgAACACP5BCP4lCP3dCP2jCPzFCPyDAABeAABWCP1bAAAOAABgAAF-AAFqAABAAACAAAA-CTfFCR-bCRBhCQeBCQHHCQCVAAAsCQEnAABECQGlAAEuAAFoCQJVAAAsCQVJCQQDCQNnAABECQPjAAEgAAECCQUlCQTdAACGAAAQAAAgCQdTCQYnAABECQclCQbdAACGAABuAAFoAAAoCRAHCQhZAAAcCQ_DCQuTCQnnCQmVAADgAABwCQtVCQqJAAE-CQsfAAA6AACSAABwCQ-JCQznCQyVAADgAABwCQ9VCQ4fCQ3dAAACAABuCQ8lCQ7dAAACAABuAAA4AABwAAA-AAFuAACACRhHCRaVCRFdAAACCRZnCRQTCRNDCRKZAAAcCRMpAAAEAAGkCRPBAAAsAAFwCRYJCRTZAAAcCRXfCRWjAAB8AAEkAADWAAFqAABuCRglCRfnCReZAAAcAABwAADuAAEmCR9BCRkVAAAsCR8lCR7jCR0JCRznCRqfAAB8CRyTCRtDAAE-CRxZCRwdAAGYAAAQAAAUAAA6AADuCR6TCR5nCR4fAACkAAA0AADuAAAoAADYAAEmAACACTeVCSxhCSYBCSFHCSEZAACOAABGCSXDCSQJCSJfAAEaCSLTAADCCSPZCSOjAAEgAABIAABGCSWTCSTfAAA6CSVjAAEgAAC-AABMAAEYCSwDCSlJCSkHCSjZCSefAAEcCSgjAAAICSiTAADEAABIAABGAACACSvTCSofAAA6CSunCStpCSsHAAAiAACAAACQAACSAABMAAEeCTNBCS-JCS3HCS2ZAACOAABGCS9DCS8jCS7nAAFQAADuAADaAAEYCTMTCTLfCTEHCTDZAACOAABGCTKDCTJZCTIjAAGOAADaAABGAAEYAAA0AABMCTdDCTcHCTVJCTUjCTTnAAFQAADuAADaCTbTCTanCTZjAAFQAADaAADuAABMAACAAAEeAABSCU1DCU0HCULhCUKBCT5VCTmZAACOCTwJCTvbCTqfAAEaCTsTAADCCTulAAEuAAA4AABGCT4TCT3bCT0fAAA6CT2jAAEgAAByAABGAAA-CT7jAAEgCUBJCUAbCT_lAAEuAAFoAABSCUJTCUIfCUHbCUGnAACkAAECAABSAAEKAAAoAACgCUtVCUsBCUdJCUQZAACOCUSdAADqCUUTAADCCUcfCUbbCUanCUZjAAB8AAEkAABuAAAqAADWCUpTCUofCUhZAACOCUnbCUkdAADQCUmnAACkAABuAABGAAA0CUrZAACOAAA-AACgCUzbCUylCUxjAAAwAADYAAEmAABSAABoCVBBCVAHCU_VCU8hCU7ZAACOAACwCU-dAADqAACoAAEGAABoAACgCWCHCVrhCVqZCVJBCVIVAACOAAAuCVpDCVoVCVNlAAGGCVjJCVWFCVRbAAAcCVVPCVUjAAAIAACqAACKCViPCVdnCVafAACSCVcjAAAIAACqCVhdCVgjAAAIAACqAAAYAACgCVnfCVmTAAA6AABAAAA8AAAuAAAMAAB4CWBVCWAZCVvBAACOCV3FCVybAAAcCV2DCV1jAAAIAAE6AAAMCV_PCV-lCV9DCV8jAAAIAAE6AAAMAAEmAACgAAB4AAAuCXGBCXFDCW2hCWbFCWaVCWJbAAAsCWZPCWSJCWNjAAEgCWPfAAGQCWRTAADGAABICWYTCWVfAAA6CWXjAAEgAAB8AABiAACKAAAuCW1PCWsJCWrVCWqZCWhjAAEgCWpnCWkbAADgCWmfAACSCWolAAGGAACqAAFSAAB4AAAuCW0TCWzVCWwfAAA6CWyjAAEgAAB8AAAuAABiAABoCXEVCXDZCXClCW9nCW8jAAGOAAE6CXBFCXAbAAAsAADiAAGCAAEmAAB4AAAuAAAmAACA"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 5, 9), (2, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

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

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_024 : witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_025 : witnesses025.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses025.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_026 : witnesses026.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses026.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_024
#print axioms checked_025
#print axioms checked_026

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05021
