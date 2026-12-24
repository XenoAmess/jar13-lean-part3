module

public import FiniteTopologyR865ElevenRoofFourMixedModel16661MaskWindow007
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007086 : MaskForcesClause (m := 22) fixedMasks 96 132 := by
  exact mask_tree_join 3 forces_007087 forces_007334
theorem forces_007730 : MaskForcesClause (m := 22) fixedMasks 34 196 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 8 (.pivot 0 (.pivot 4 (.leaf 6) (.pivot 15 (.pivot 9 (.leaf 12) (.pivot 11 (.leaf 149) (.pivot 14 (.leaf 242) (.pivot 10 (.pivot 13 (.pivot 17 (.leaf 141) (.leaf 51)) (.leaf 53)) (.leaf 3))))) (.pivot 11 (.leaf 149) (.pivot 14 (.leaf 242) (.pivot 13 (.pivot 10 (.pivot 17 (.pivot 21 (.leaf 184) (.leaf 77)) (.leaf 51)) (.leaf 3)) (.leaf 53)))))) (.pivot 4 (.pivot 15 (.pivot 18 (.pivot 9 (.leaf 10) (.pivot 11 (.leaf 87) (.pivot 10 (.leaf 183) (.leaf 3)))) (.pivot 9 (.leaf 10) (.pivot 10 (.pivot 14 (.pivot 20 (.leaf 38) (.leaf 106)) (.pivot 13 (.pivot 17 (.leaf 141) (.leaf 101)) (.leaf 123))) (.leaf 4)))) (.pivot 18 (.pivot 11 (.pivot 9 (.leaf 9) (.pivot 13 (.pivot 16 (.leaf 20) (.pivot 10 (.leaf 183) (.leaf 234))) (.pivot 16 (.leaf 20) (.pivot 14 (.pivot 10 (.leaf 183) (.leaf 234)) (.leaf 123))))) (.pivot 10 (.leaf 183) (.leaf 3))) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 16 (.leaf 150) (.leaf 254)) (.leaf 33)) (.pivot 14 (.pivot 17 (.pivot 9 (.leaf 10) (.pivot 12 (.leaf 21) (.leaf 253))) (.leaf 33)) (.leaf 123))) (.leaf 4)))) (.leaf 13))) (.pivot 4 (.pivot 15 (.pivot 18 (.pivot 0 (.leaf 6) (.pivot 9 (.leaf 19) (.pivot 17 (.leaf 166) (.pivot 11 (.pivot 20 (.pivot 14 (.leaf 168) (.pivot 13 (.pivot 16 (.leaf 20) (.pivot 21 (.leaf 167) (.leaf 100))) (.leaf 36))) (.pivot 13 (.pivot 16 (.leaf 20) (.pivot 19 (.leaf 28) (.leaf 248))) (.leaf 36))) (.leaf 51))))) (.pivot 0 (.leaf 6) (.pivot 10 (.pivot 17 (.pivot 9 (.leaf 31) (.leaf 247)) (.leaf 101)) (.leaf 4)))) (.pivot 0 (.leaf 6) (.pivot 18 (.pivot 11 (.pivot 9 (.leaf 9) (.pivot 14 (.pivot 16 (.leaf 20) (.leaf 14)) (.pivot 13 (.pivot 20 (.pivot 10 (.pivot 16 (.leaf 20) (.leaf 14)) (.leaf 122)) (.leaf 35)) (.leaf 36)))) (.pivot 17 (.pivot 10 (.pivot 13 (.pivot 20 (.pivot 9 (.leaf 19) (.pivot 16 (.leaf 20) (.leaf 14))) (.leaf 35)) (.leaf 36)) (.leaf 3)) (.leaf 33))) (.pivot 10 (.pivot 11 (.pivot 9 (.leaf 9) (.leaf 247)) (.leaf 87)) (.leaf 4))))) (.pivot 15 (.pivot 0 (.pivot 11 (.pivot 9 (.leaf 9) (.pivot 18 (.pivot 14 (.pivot 12 (.leaf 21) (.pivot 10 (.pivot 20 (.pivot 16 (.leaf 20) (.pivot 17 (.pivot 13 (.pivot 21 (.leaf 44) (.leaf 245)) (.leaf 69)) (.leaf 252))) (.leaf 244)) (.leaf 119))) (.leaf 64)) (.leaf 246))) (.leaf 104)) (.leaf 13)) (.pivot 11 (.pivot 0 (.pivot 14 (.pivot 9 (.leaf 9) (.pivot 10 (.pivot 17 (.pivot 20 (.pivot 18 (.pivot 13 (.pivot 21 (.leaf 44) (.leaf 77)) (.leaf 69)) (.leaf 246)) (.leaf 82)) (.leaf 76)) (.leaf 119))) (.leaf 64)) (.leaf 13)) (.leaf 104))))) (.pivot 0 (.pivot 8 (.pivot 10 (.pivot 15 (.pivot 17 (.leaf 141) (.pivot 18 (.pivot 11 (.leaf 87) (.leaf 51)) (.leaf 92))) (.pivot 4 (.leaf 6) (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 16 (.leaf 180) (.pivot 19 (.leaf 160) (.pivot 11 (.pivot 14 (.pivot 18 (.pivot 21 (.leaf 44) (.leaf 77)) (.leaf 74)) (.leaf 257)) (.leaf 179)))) (.leaf 82)) (.leaf 76)) (.pivot 21 (.pivot 14 (.pivot 18 (.pivot 11 (.pivot 16 (.leaf 180) (.pivot 19 (.leaf 232) (.leaf 258))) (.leaf 53)) (.leaf 74)) (.leaf 83)) (.leaf 77))))) (.pivot 18 (.pivot 11 (.pivot 15 (.leaf 87) (.pivot 4 (.leaf 6) (.pivot 14 (.pivot 21 (.pivot 16 (.leaf 233) (.leaf 236)) (.leaf 77)) (.leaf 78)))) (.leaf 0)) (.leaf 1))) (.pivot 4 (.leaf 6) (.pivot 10 (.pivot 15 (.pivot 17 (.pivot 13 (.pivot 20 (.pivot 9 (.leaf 174) (.pivot 18 (.pivot 12 (.leaf 171) (.pivot 11 (.pivot 14 (.pivot 21 (.leaf 44) (.leaf 245)) (.leaf 64)) (.leaf 104))) (.leaf 246))) (.pivot 18 (.pivot 21 (.pivot 9 (.leaf 174) (.pivot 14 (.pivot 19 (.leaf 34) (.leaf 250)) (.leaf 64))) (.leaf 41)) (.leaf 40))) (.leaf 69)) (.pivot 18 (.pivot 21 (.pivot 11 (.pivot 14 (.pivot 9 (.leaf 264) (.leaf 252)) (.leaf 64)) (.leaf 51)) (.leaf 88)) (.leaf 92))) (.pivot 17 (.pivot 20 (.pivot 13 (.pivot 18 (.pivot 11 (.pivot 14 (.pivot 21 (.leaf 44) (.leaf 77)) (.leaf 64)) (.leaf 104)) (.leaf 74)) (.leaf 69)) (.leaf 82)) (.leaf 76))) (.leaf 119)))) (.pivot 8 (.pivot 15 (.pivot 4 (.pivot 10 (.pivot 17 (.leaf 141) (.pivot 18 (.pivot 11 (.leaf 87) (.leaf 51)) (.leaf 92))) (.pivot 18 (.pivot 11 (.leaf 87) (.leaf 0)) (.leaf 1))) (.leaf 13)) (.pivot 4 (.pivot 18 (.pivot 21 (.pivot 11 (.pivot 14 (.pivot 16 (.leaf 235) (.pivot 17 (.pivot 20 (.pivot 19 (.leaf 111) (.pivot 10 (.pivot 13 (.leaf 44) (.leaf 256)) (.leaf 234))) (.leaf 35)) (.leaf 33))) (.pivot 13 (.pivot 10 (.pivot 19 (.leaf 111) (.leaf 255)) (.leaf 78)) (.leaf 83))) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 16 (.leaf 150) (.leaf 178)) (.leaf 33)) (.leaf 53)) (.leaf 0))) (.leaf 218)) (.leaf 128)) (.leaf 13))) (.pivot 4 (.pivot 15 (.pivot 14 (.pivot 18 (.pivot 11 (.pivot 21 (.pivot 9 (.leaf 265) (.pivot 13 (.pivot 20 (.pivot 10 (.pivot 17 (.leaf 44) (.leaf 238)) (.leaf 122)) (.pivot 19 (.leaf 28) (.leaf 248))) (.leaf 36))) (.pivot 13 (.pivot 20 (.pivot 12 (.leaf 169) (.leaf 126)) (.leaf 41)) (.leaf 36))) (.leaf 18)) (.pivot 10 (.pivot 17 (.pivot 20 (.pivot 13 (.pivot 9 (.leaf 31) (.leaf 224)) (.leaf 36)) (.leaf 40)) (.leaf 92)) (.leaf 1))) (.leaf 138)) (.pivot 18 (.pivot 14 (.pivot 11 (.pivot 21 (.pivot 17 (.pivot 20 (.pivot 13 (.pivot 10 (.leaf 44) (.leaf 122)) (.leaf 36)) (.leaf 35)) (.leaf 33)) (.leaf 218)) (.leaf 18)) (.leaf 138)) (.leaf 128))) (.leaf 13))))) 34 196 (by decide +kernel)
theorem forces_008176 : MaskForcesClause (m := 22) fixedMasks 40 198 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 15 (.pivot 11 (.pivot 18 (.leaf 87) (.pivot 16 (.leaf 54) (.leaf 57))) (.pivot 10 (.pivot 17 (.leaf 141) (.leaf 51)) (.leaf 3))) (.pivot 0 (.pivot 4 (.pivot 11 (.leaf 149) (.pivot 12 (.leaf 110) (.leaf 72))) (.pivot 11 (.leaf 149) (.pivot 10 (.pivot 19 (.pivot 17 (.pivot 12 (.pivot 16 (.pivot 14 (.leaf 222) (.pivot 13 (.pivot 21 (.leaf 162) (.leaf 77)) (.leaf 53))) (.leaf 52)) (.leaf 72)) (.leaf 51)) (.leaf 75)) (.leaf 3)))) (.pivot 4 (.pivot 16 (.pivot 12 (.leaf 110) (.pivot 10 (.leaf 150) (.leaf 79))) (.leaf 30)) (.leaf 13)))) (.pivot 4 (.pivot 15 (.pivot 16 (.leaf 26) (.pivot 10 (.pivot 17 (.pivot 20 (.pivot 12 (.leaf 169) (.pivot 13 (.pivot 9 (.leaf 31) (.pivot 0 (.pivot 18 (.pivot 21 (.pivot 11 (.pivot 14 (.leaf 44) (.leaf 96)) (.leaf 52)) (.leaf 63)) (.leaf 57)) (.leaf 12))) (.leaf 84))) (.leaf 68)) (.leaf 32)) (.leaf 15))) (.pivot 0 (.pivot 11 (.pivot 18 (.pivot 16 (.leaf 159) (.pivot 19 (.pivot 12 (.pivot 9 (.leaf 27) (.leaf 14)) (.pivot 10 (.pivot 13 (.pivot 20 (.pivot 17 (.pivot 21 (.pivot 9 (.leaf 27) (.leaf 14)) (.leaf 63)) (.leaf 32)) (.leaf 68)) (.leaf 67)) (.leaf 15))) (.pivot 10 (.pivot 13 (.pivot 20 (.pivot 17 (.pivot 9 (.leaf 27) (.leaf 14)) (.leaf 32)) (.leaf 42)) (.leaf 47)) (.leaf 15)))) (.pivot 10 (.pivot 19 (.pivot 16 (.pivot 12 (.pivot 9 (.leaf 27) (.leaf 263)) (.pivot 20 (.pivot 9 (.leaf 27) (.leaf 263)) (.leaf 95))) (.leaf 57)) (.leaf 103)) (.leaf 4))) (.pivot 16 (.pivot 10 (.pivot 19 (.pivot 12 (.pivot 18 (.leaf 159) (.leaf 87)) (.leaf 72)) (.leaf 43)) (.leaf 3)) (.leaf 52))) (.pivot 16 (.pivot 19 (.pivot 12 (.pivot 18 (.pivot 17 (.pivot 13 (.pivot 10 (.pivot 20 (.pivot 9 (.leaf 29) (.leaf 12)) (.leaf 35)) (.leaf 122)) (.leaf 36)) (.leaf 33)) (.pivot 10 (.pivot 9 (.pivot 17 (.pivot 20 (.pivot 13 (.leaf 29) (.leaf 36)) (.leaf 35)) (.leaf 33)) (.leaf 12)) (.leaf 4))) (.leaf 97)) (.leaf 34)) (.leaf 30)))) (.pivot 15 (.pivot 10 (.pivot 12 (.pivot 11 (.pivot 0 (.pivot 19 (.pivot 9 (.pivot 14 (.pivot 16 (.pivot 18 (.pivot 21 (.leaf 39) (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 29) (.leaf 107)) (.leaf 100)) (.leaf 69))) (.pivot 17 (.pivot 20 (.pivot 13 (.leaf 29) (.leaf 69)) (.leaf 106)) (.leaf 101))) (.pivot 17 (.pivot 20 (.pivot 13 (.pivot 18 (.pivot 21 (.leaf 44) (.leaf 63)) (.leaf 57)) (.leaf 69)) (.leaf 68)) (.leaf 32))) (.leaf 64)) (.leaf 251)) (.pivot 14 (.pivot 18 (.pivot 17 (.pivot 20 (.pivot 13 (.pivot 21 (.leaf 44) (.leaf 102)) (.leaf 47)) (.leaf 42)) (.leaf 48)) (.leaf 103)) (.leaf 64))) (.leaf 13)) (.leaf 104)) (.leaf 65)) (.leaf 119)) (.pivot 0 (.pivot 19 (.pivot 11 (.pivot 10 (.pivot 12 (.pivot 16 (.pivot 14 (.pivot 9 (.pivot 21 (.pivot 18 (.leaf 39) (.pivot 17 (.pivot 20 (.pivot 13 (.leaf 29) (.leaf 69)) (.leaf 82)) (.leaf 76))) (.leaf 77)) (.leaf 251)) (.leaf 64)) (.leaf 58)) (.leaf 65)) (.leaf 119)) (.leaf 104)) (.leaf 75)) (.leaf 13))))) 40 198 (by decide +kernel)
theorem forces_008423 : MaskForcesClause (m := 22) fixedMasks 32 206 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 18 (.pivot 15 (.pivot 11 (.leaf 87) (.pivot 10 (.pivot 21 (.pivot 4 (.pivot 9 (.leaf 10) (.leaf 9)) (.pivot 14 (.pivot 17 (.leaf 141) (.leaf 51)) (.pivot 13 (.pivot 17 (.leaf 141) (.leaf 51)) (.leaf 53)))) (.pivot 17 (.leaf 141) (.leaf 51))) (.leaf 0))) (.pivot 4 (.pivot 21 (.pivot 10 (.pivot 11 (.pivot 19 (.leaf 111) (.pivot 14 (.pivot 0 (.pivot 16 (.leaf 150) (.pivot 17 (.pivot 20 (.pivot 13 (.leaf 44) (.leaf 47)) (.leaf 42)) (.leaf 32))) (.leaf 34)) (.leaf 49))) (.pivot 13 (.pivot 17 (.pivot 12 (.leaf 110) (.leaf 72)) (.leaf 51)) (.leaf 53))) (.pivot 11 (.pivot 14 (.pivot 16 (.leaf 235) (.leaf 15)) (.leaf 78)) (.leaf 0))) (.pivot 12 (.leaf 110) (.leaf 70))) (.pivot 0 (.pivot 21 (.pivot 10 (.pivot 19 (.pivot 11 (.pivot 14 (.pivot 17 (.pivot 20 (.pivot 13 (.leaf 44) (.pivot 9 (.pivot 12 (.pivot 16 (.leaf 39) (.leaf 58)) (.leaf 84)) (.leaf 226))) (.leaf 82)) (.leaf 76)) (.pivot 13 (.pivot 17 (.pivot 12 (.pivot 16 (.pivot 9 (.pivot 20 (.leaf 29) (.leaf 82)) (.leaf 225)) (.leaf 58)) (.leaf 21)) (.leaf 76)) (.leaf 83))) (.pivot 17 (.pivot 13 (.pivot 12 (.pivot 16 (.pivot 9 (.pivot 20 (.leaf 29) (.leaf 82)) (.leaf 9)) (.leaf 52)) (.leaf 72)) (.leaf 53)) (.leaf 51))) (.leaf 75)) (.pivot 14 (.pivot 11 (.pivot 16 (.pivot 19 (.pivot 9 (.pivot 12 (.leaf 39) (.leaf 79)) (.leaf 11)) (.leaf 75)) (.leaf 15)) (.leaf 0)) (.leaf 78))) (.leaf 77)) (.leaf 13)))) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 141) (.pivot 4 (.pivot 16 (.leaf 150) (.leaf 20)) (.leaf 74))) (.leaf 92)) (.leaf 1))) (.pivot 0 (.pivot 10 (.pivot 4 (.pivot 21 (.pivot 18 (.pivot 14 (.pivot 11 (.pivot 15 (.pivot 17 (.pivot 9 (.leaf 31) (.pivot 13 (.pivot 20 (.leaf 44) (.pivot 16 (.leaf 26) (.leaf 68))) (.leaf 226))) (.pivot 16 (.leaf 26) (.leaf 32))) (.pivot 17 (.pivot 13 (.pivot 20 (.leaf 44) (.pivot 9 (.pivot 12 (.pivot 16 (.pivot 19 (.leaf 39) (.leaf 42)) (.leaf 68)) (.leaf 95)) (.leaf 227))) (.pivot 9 (.pivot 12 (.pivot 16 (.pivot 19 (.leaf 39) (.leaf 47)) (.leaf 67)) (.leaf 84)) (.leaf 226))) (.pivot 16 (.pivot 9 (.pivot 12 (.pivot 19 (.leaf 39) (.leaf 48)) (.leaf 90)) (.leaf 241)) (.leaf 32)))) (.pivot 15 (.pivot 17 (.pivot 9 (.leaf 31) (.leaf 9)) (.leaf 51)) (.pivot 16 (.pivot 12 (.pivot 9 (.pivot 17 (.pivot 19 (.pivot 13 (.pivot 20 (.leaf 29) (.leaf 37)) (.leaf 53)) (.leaf 43)) (.leaf 51)) (.leaf 9)) (.leaf 72)) (.leaf 52)))) (.pivot 13 (.pivot 15 (.pivot 12 (.pivot 9 (.leaf 265) (.leaf 225)) (.leaf 21)) (.pivot 17 (.pivot 12 (.pivot 19 (.pivot 16 (.pivot 9 (.pivot 20 (.leaf 29) (.leaf 38)) (.leaf 225)) (.leaf 55)) (.leaf 49)) (.leaf 21)) (.leaf 89))) (.leaf 83))) (.pivot 17 (.pivot 15 (.pivot 9 (.leaf 31) (.leaf 19)) (.pivot 13 (.pivot 20 (.pivot 9 (.pivot 16 (.pivot 19 (.pivot 12 (.leaf 29) (.leaf 91)) (.leaf 45)) (.leaf 20)) (.leaf 19)) (.leaf 40)) (.leaf 94))) (.leaf 92))) (.pivot 17 (.pivot 13 (.pivot 20 (.pivot 12 (.pivot 15 (.leaf 169) (.pivot 16 (.pivot 19 (.pivot 9 (.leaf 29) (.leaf 228)) (.leaf 46)) (.leaf 56))) (.leaf 70)) (.leaf 41)) (.leaf 93)) (.leaf 88))) (.pivot 15 (.pivot 21 (.pivot 18 (.pivot 14 (.pivot 11 (.pivot 9 (.pivot 12 (.pivot 16 (.pivot 19 (.leaf 39) (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 44) (.leaf 42)) (.leaf 48)) (.leaf 47))) (.pivot 17 (.pivot 13 (.pivot 20 (.leaf 44) (.leaf 68)) (.leaf 69)) (.leaf 32))) (.leaf 65)) (.leaf 251)) (.leaf 104)) (.leaf 64)) (.pivot 9 (.pivot 17 (.pivot 14 (.pivot 12 (.pivot 16 (.pivot 19 (.pivot 20 (.pivot 13 (.leaf 29) (.leaf 69)) (.leaf 40)) (.leaf 45)) (.leaf 20)) (.leaf 65)) (.leaf 64)) (.leaf 92)) (.leaf 19))) (.pivot 12 (.pivot 17 (.pivot 13 (.pivot 20 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 29) (.leaf 46)) (.leaf 56)) (.leaf 251)) (.leaf 41)) (.leaf 69)) (.leaf 88)) (.leaf 65))) (.pivot 18 (.pivot 14 (.pivot 21 (.pivot 11 (.pivot 9 (.pivot 19 (.pivot 12 (.pivot 16 (.leaf 39) (.leaf 58)) (.leaf 65)) (.leaf 75)) (.leaf 251)) (.leaf 104)) (.leaf 77)) (.leaf 64)) (.leaf 74)))) (.pivot 18 (.pivot 4 (.pivot 14 (.pivot 21 (.pivot 11 (.pivot 15 (.pivot 9 (.leaf 265) (.leaf 11)) (.pivot 9 (.pivot 16 (.pivot 12 (.pivot 19 (.leaf 39) (.leaf 125)) (.leaf 79)) (.leaf 15)) (.leaf 11))) (.leaf 0)) (.pivot 15 (.pivot 16 (.leaf 26) (.leaf 15)) (.leaf 121))) (.leaf 78)) (.leaf 119)) (.leaf 1))) (.pivot 15 (.pivot 4 (.pivot 12 (.pivot 18 (.pivot 11 (.pivot 13 (.pivot 9 (.leaf 265) (.leaf 12)) (.leaf 36)) (.leaf 18)) (.pivot 10 (.pivot 9 (.pivot 17 (.leaf 31) (.leaf 92)) (.leaf 12)) (.leaf 1))) (.leaf 97)) (.leaf 13)) (.pivot 4 (.pivot 10 (.pivot 14 (.pivot 18 (.pivot 21 (.pivot 11 (.pivot 17 (.pivot 20 (.pivot 13 (.leaf 44) (.leaf 36)) (.leaf 35)) (.leaf 33)) (.leaf 18)) (.leaf 218)) (.leaf 128)) (.leaf 138)) (.leaf 122)) (.leaf 13))))) 32 206 (by decide +kernel)
theorem forces_008175 : MaskForcesClause (m := 22) fixedMasks 32 198 := by
  exact mask_tree_join 3 forces_008176 forces_008423

#print axioms forces_007086
#print axioms forces_007730
#print axioms forces_008176
#print axioms forces_008423
#print axioms forces_008175

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007729 : MaskForcesClause (m := 22) fixedMasks 32 196 := by
  exact mask_tree_join 1 forces_007730 forces_008175
theorem forces_007085 : MaskForcesClause (m := 22) fixedMasks 32 132 := by
  exact mask_tree_join 6 forces_007086 forces_007729
theorem forces_008830 : MaskForcesClause (m := 22) fixedMasks 66 164 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 9 (.pivot 8 (.pivot 0 (.leaf 12) (.pivot 15 (.pivot 10 (.leaf 279) (.pivot 18 (.leaf 19) (.leaf 4))) (.pivot 10 (.leaf 279) (.pivot 18 (.leaf 19) (.leaf 4))))) (.pivot 10 (.leaf 279) (.pivot 15 (.pivot 18 (.leaf 19) (.leaf 4)) (.pivot 16 (.pivot 18 (.leaf 19) (.leaf 4)) (.leaf 217))))) (.pivot 8 (.pivot 0 (.pivot 12 (.leaf 97) (.pivot 13 (.leaf 148) (.leaf 188))) (.pivot 10 (.pivot 15 (.pivot 18 (.leaf 2) (.leaf 7)) (.pivot 18 (.leaf 2) (.leaf 7))) (.leaf 185))) (.pivot 15 (.pivot 10 (.pivot 18 (.leaf 2) (.leaf 7)) (.leaf 185)) (.pivot 16 (.pivot 18 (.leaf 20) (.leaf 7)) (.leaf 14))))) (.pivot 0 (.pivot 8 (.pivot 9 (.leaf 12) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 141) (.pivot 13 (.pivot 4 (.leaf 69) (.pivot 19 (.leaf 160) (.leaf 28))) (.leaf 193))) (.leaf 195)) (.leaf 185))) (.pivot 15 (.pivot 10 (.pivot 17 (.pivot 9 (.leaf 174) (.pivot 13 (.pivot 20 (.pivot 4 (.leaf 76) (.leaf 10)) (.pivot 18 (.pivot 4 (.leaf 76) (.leaf 10)) (.leaf 7))) (.leaf 193))) (.pivot 18 (.pivot 21 (.pivot 9 (.leaf 264) (.leaf 195)) (.leaf 88)) (.leaf 92))) (.pivot 18 (.pivot 9 (.leaf 264) (.leaf 185)) (.leaf 1))) (.pivot 10 (.pivot 9 (.pivot 20 (.pivot 17 (.pivot 13 (.pivot 4 (.leaf 267) (.pivot 16 (.pivot 19 (.pivot 12 (.leaf 29) (.leaf 110)) (.leaf 28)) (.leaf 26))) (.pivot 19 (.pivot 16 (.pivot 12 (.pivot 14 (.pivot 11 (.pivot 21 (.pivot 18 (.leaf 39) (.leaf 94)) (.leaf 93)) (.leaf 53)) (.leaf 83)) (.leaf 188)) (.leaf 198)) (.leaf 136))) (.pivot 18 (.pivot 21 (.pivot 14 (.pivot 4 (.leaf 267) (.pivot 16 (.pivot 19 (.pivot 12 (.pivot 11 (.leaf 39) (.leaf 51)) (.leaf 110)) (.leaf 28)) (.leaf 26))) (.leaf 89)) (.leaf 88)) (.leaf 92))) (.pivot 18 (.pivot 21 (.pivot 14 (.pivot 4 (.leaf 267) (.pivot 12 (.pivot 16 (.pivot 19 (.pivot 11 (.leaf 39) (.leaf 37)) (.leaf 28)) (.leaf 26)) (.leaf 110))) (.leaf 38)) (.leaf 41)) (.leaf 40))) (.pivot 18 (.pivot 21 (.pivot 14 (.pivot 4 (.pivot 11 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 44) (.leaf 192)) (.leaf 195)) (.leaf 193)) (.leaf 17)) (.leaf 10)) (.leaf 191)) (.leaf 194)) (.leaf 7))) (.pivot 18 (.pivot 9 (.pivot 21 (.pivot 14 (.pivot 11 (.pivot 16 (.pivot 12 (.pivot 19 (.leaf 39) (.leaf 142)) (.leaf 216)) (.leaf 217)) (.leaf 0)) (.leaf 78)) (.leaf 121)) (.leaf 185)) (.leaf 1))))) (.pivot 8 (.pivot 15 (.pivot 4 (.pivot 17 (.leaf 76) (.pivot 20 (.leaf 82) (.pivot 18 (.pivot 21 (.pivot 10 (.leaf 119) (.pivot 11 (.leaf 87) (.leaf 0))) (.leaf 41)) (.leaf 40)))) (.leaf 85)) (.pivot 18 (.pivot 4 (.pivot 21 (.pivot 10 (.leaf 119) (.pivot 14 (.pivot 16 (.pivot 11 (.pivot 20 (.leaf 105) (.leaf 35)) (.leaf 0)) (.leaf 165)) (.leaf 78))) (.leaf 218)) (.leaf 85)) (.leaf 128))) (.pivot 15 (.pivot 9 (.pivot 12 (.pivot 10 (.pivot 4 (.pivot 17 (.leaf 76) (.pivot 21 (.pivot 11 (.pivot 18 (.pivot 14 (.pivot 16 (.leaf 236) (.leaf 186)) (.leaf 138)) (.leaf 92)) (.leaf 18)) (.leaf 88))) (.leaf 85)) (.leaf 122)) (.leaf 163)) (.leaf 62)) (.pivot 18 (.pivot 14 (.pivot 21 (.pivot 11 (.pivot 4 (.pivot 10 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 44) (.leaf 35)) (.leaf 33)) (.leaf 36)) (.leaf 62)) (.leaf 122)) (.leaf 85)) (.leaf 18)) (.leaf 218)) (.leaf 138)) (.leaf 128)))))) 66 164 (by decide +kernel)
theorem forces_009103 : MaskForcesClause (m := 22) fixedMasks 2 228 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 9 (.pivot 8 (.pivot 0 (.leaf 12) (.pivot 15 (.pivot 16 (.leaf 14) (.pivot 19 (.leaf 60) (.pivot 17 (.pivot 20 (.pivot 10 (.leaf 141) (.leaf 16)) (.leaf 132)) (.leaf 133)))) (.pivot 16 (.pivot 19 (.pivot 12 (.pivot 18 (.leaf 19) (.pivot 10 (.pivot 17 (.pivot 14 (.leaf 21) (.pivot 13 (.pivot 20 (.leaf 29) (.leaf 35)) (.leaf 123))) (.leaf 33)) (.leaf 4))) (.pivot 18 (.leaf 19) (.pivot 10 (.pivot 20 (.pivot 14 (.leaf 225) (.leaf 25)) (.leaf 35)) (.leaf 4)))) (.leaf 144)) (.leaf 219)))) (.pivot 15 (.pivot 4 (.pivot 16 (.pivot 19 (.pivot 12 (.pivot 0 (.leaf 30) (.pivot 11 (.leaf 9) (.pivot 10 (.pivot 17 (.pivot 13 (.pivot 18 (.leaf 19) (.pivot 20 (.leaf 29) (.leaf 106))) (.leaf 36)) (.leaf 51)) (.leaf 3)))) (.pivot 10 (.pivot 13 (.pivot 18 (.leaf 19) (.pivot 20 (.pivot 17 (.pivot 0 (.leaf 30) (.pivot 14 (.leaf 225) (.leaf 25))) (.leaf 101)) (.leaf 106))) (.leaf 118)) (.leaf 215))) (.pivot 18 (.leaf 19) (.leaf 157))) (.pivot 17 (.pivot 10 (.pivot 20 (.pivot 13 (.pivot 18 (.leaf 19) (.leaf 152)) (.pivot 14 (.leaf 225) (.leaf 123))) (.leaf 197)) (.leaf 16)) (.leaf 186))) (.pivot 12 (.pivot 16 (.pivot 0 (.leaf 30) (.leaf 13)) (.pivot 10 (.pivot 17 (.pivot 14 (.leaf 21) (.leaf 64)) (.leaf 186)) (.leaf 16))) (.leaf 110))) (.pivot 4 (.pivot 16 (.pivot 19 (.pivot 12 (.pivot 18 (.leaf 19) (.pivot 11 (.leaf 9) (.leaf 87))) (.pivot 18 (.leaf 19) (.leaf 189))) (.pivot 18 (.leaf 19) (.leaf 157))) (.pivot 10 (.pivot 17 (.pivot 20 (.pivot 13 (.pivot 14 (.leaf 225) (.leaf 196)) (.leaf 198)) (.leaf 197)) (.leaf 186)) (.leaf 16))) (.pivot 16 (.pivot 19 (.pivot 12 (.pivot 11 (.leaf 9) (.leaf 104)) (.leaf 110)) (.leaf 28)) (.leaf 26))))) (.pivot 8 (.pivot 10 (.pivot 17 (.pivot 13 (.pivot 0 (.pivot 14 (.leaf 242) (.leaf 191)) (.pivot 15 (.leaf 141) (.pivot 20 (.pivot 18 (.pivot 4 (.pivot 14 (.pivot 16 (.leaf 20) (.leaf 219)) (.leaf 191)) (.leaf 13)) (.leaf 7)) (.leaf 35)))) (.leaf 193)) (.leaf 117)) (.leaf 8)) (.pivot 4 (.pivot 15 (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 18 (.pivot 14 (.pivot 0 (.pivot 12 (.leaf 21) (.pivot 16 (.leaf 20) (.pivot 21 (.pivot 11 (.leaf 44) (.leaf 17)) (.leaf 61)))) (.leaf 156)) (.leaf 191)) (.leaf 7)) (.pivot 19 (.pivot 16 (.pivot 0 (.leaf 30) (.leaf 156)) (.leaf 197)) (.leaf 132))) (.leaf 117)) (.leaf 193)) (.leaf 8)) (.pivot 10 (.pivot 17 (.pivot 20 (.pivot 13 (.pivot 18 (.pivot 16 (.leaf 20) (.leaf 14)) (.leaf 7)) (.leaf 193)) (.leaf 192)) (.leaf 117)) (.leaf 8))) (.leaf 10)))) (.pivot 0 (.pivot 10 (.pivot 19 (.pivot 8 (.pivot 9 (.leaf 12) (.pivot 13 (.leaf 160) (.leaf 193))) (.pivot 15 (.leaf 34) (.pivot 9 (.pivot 12 (.pivot 16 (.pivot 17 (.pivot 13 (.pivot 20 (.leaf 29) (.pivot 21 (.pivot 18 (.pivot 4 (.pivot 11 (.pivot 14 (.leaf 39) (.leaf 38)) (.leaf 37)) (.leaf 82)) (.leaf 40)) (.leaf 41))) (.pivot 14 (.pivot 21 (.pivot 18 (.pivot 11 (.leaf 39) (.leaf 53)) (.leaf 94)) (.leaf 93)) (.leaf 83))) (.pivot 18 (.pivot 21 (.pivot 14 (.pivot 11 (.leaf 39) (.leaf 51)) (.leaf 89)) (.leaf 88)) (.leaf 92))) (.pivot 17 (.pivot 13 (.pivot 20 (.pivot 4 (.pivot 18 (.pivot 14 (.pivot 21 (.pivot 11 (.leaf 44) (.leaf 54)) (.leaf 199)) (.leaf 196)) (.leaf 152)) (.leaf 26)) (.leaf 197)) (.leaf 198)) (.leaf 186))) (.pivot 20 (.pivot 17 (.pivot 13 (.pivot 4 (.pivot 18 (.pivot 14 (.pivot 21 (.pivot 11 (.leaf 44) (.leaf 269)) (.leaf 61)) (.leaf 25)) (.leaf 189)) (.leaf 110)) (.leaf 118)) (.leaf 190)) (.leaf 120))) (.pivot 18 (.pivot 17 (.pivot 13 (.pivot 20 (.pivot 21 (.pivot 14 (.pivot 11 (.leaf 44) (.leaf 17)) (.leaf 191)) (.leaf 194)) (.leaf 192)) (.leaf 193)) (.leaf 117)) (.leaf 7))))) (.pivot 17 (.pivot 13 (.pivot 20 (.pivot 15 (.pivot 8 (.leaf 141) (.pivot 18 (.pivot 14 (.pivot 21 (.pivot 9 (.leaf 174) (.pivot 11 (.leaf 44) (.leaf 17))) (.leaf 130)) (.leaf 151)) (.leaf 153))) (.pivot 8 (.pivot 18 (.pivot 14 (.pivot 21 (.pivot 11 (.leaf 44) (.pivot 4 (.pivot 9 (.leaf 12) (.leaf 17)) (.leaf 28))) (.leaf 130)) (.leaf 151)) (.leaf 153)) (.pivot 18 (.pivot 14 (.pivot 21 (.pivot 11 (.leaf 44) (.leaf 270)) (.leaf 130)) (.leaf 50)) (.leaf 153)))) (.leaf 132)) (.leaf 131)) (.leaf 133))) (.pivot 18 (.pivot 14 (.pivot 8 (.pivot 16 (.pivot 11 (.leaf 233) (.leaf 0)) (.leaf 16)) (.pivot 15 (.pivot 12 (.pivot 9 (.leaf 264) (.leaf 8)) (.leaf 215)) (.pivot 21 (.pivot 4 (.pivot 11 (.pivot 9 (.pivot 12 (.pivot 16 (.pivot 19 (.leaf 39) (.leaf 142)) (.leaf 16)) (.leaf 215)) (.leaf 8)) (.leaf 0)) (.leaf 119)) (.leaf 121)))) (.leaf 78)) (.leaf 1))) (.pivot 8 (.pivot 15 (.pivot 10 (.pivot 17 (.leaf 141) (.pivot 19 (.pivot 9 (.leaf 60) (.leaf 117)) (.leaf 133))) (.pivot 18 (.pivot 14 (.pivot 11 (.leaf 87) (.leaf 0)) (.leaf 78)) (.leaf 1))) (.pivot 18 (.pivot 21 (.pivot 4 (.pivot 14 (.pivot 16 (.pivot 17 (.pivot 13 (.pivot 20 (.pivot 10 (.pivot 11 (.leaf 44) (.pivot 9 (.pivot 12 (.pivot 19 (.leaf 29) (.leaf 144)) (.leaf 269)) (.leaf 17))) (.pivot 11 (.pivot 9 (.pivot 12 (.pivot 19 (.leaf 39) (.leaf 144)) (.leaf 215)) (.leaf 8)) (.leaf 0))) (.leaf 35)) (.pivot 19 (.pivot 12 (.pivot 9 (.pivot 11 (.leaf 39) (.leaf 53)) (.leaf 193)) (.leaf 118)) (.leaf 131))) (.leaf 33)) (.leaf 165)) (.pivot 13 (.pivot 10 (.pivot 17 (.pivot 19 (.pivot 20 (.pivot 9 (.pivot 12 (.pivot 16 (.leaf 29) (.leaf 165)) (.leaf 25)) (.leaf 191)) (.leaf 35)) (.leaf 144)) (.leaf 33)) (.leaf 78)) (.leaf 83))) (.leaf 13)) (.leaf 218)) (.leaf 128))) (.pivot 15 (.pivot 9 (.pivot 12 (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 4 (.pivot 20 (.pivot 19 (.pivot 16 (.leaf 29) (.pivot 11 (.pivot 14 (.pivot 18 (.pivot 21 (.leaf 44) (.leaf 199)) (.leaf 152)) (.leaf 138)) (.leaf 18))) (.pivot 14 (.pivot 18 (.pivot 21 (.pivot 11 (.leaf 44) (.leaf 18)) (.leaf 130)) (.leaf 153)) (.leaf 138))) (.pivot 19 (.pivot 16 (.pivot 21 (.pivot 11 (.pivot 14 (.pivot 18 (.leaf 39) (.leaf 40)) (.leaf 138)) (.leaf 18)) (.leaf 41)) (.leaf 197)) (.leaf 132))) (.leaf 13)) (.pivot 11 (.pivot 18 (.pivot 21 (.pivot 4 (.pivot 19 (.pivot 16 (.pivot 14 (.leaf 39) (.leaf 138)) (.leaf 186)) (.leaf 133)) (.leaf 13)) (.leaf 88)) (.leaf 92)) (.leaf 18))) (.leaf 36)) (.leaf 122)) (.leaf 163)) (.leaf 62)) (.pivot 9 (.pivot 4 (.pivot 16 (.pivot 12 (.pivot 19 (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 29) (.leaf 35)) (.leaf 33)) (.leaf 36)) (.leaf 122)) (.leaf 144)) (.leaf 163)) (.leaf 165)) (.leaf 13)) (.leaf 62)))))) 2 228 (by decide +kernel)
theorem forces_008829 : MaskForcesClause (m := 22) fixedMasks 2 164 := by
  exact mask_tree_join 6 forces_008830 forces_009103

#print axioms forces_007729
#print axioms forces_007085
#print axioms forces_008830
#print axioms forces_009103
#print axioms forces_008829

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009642 : MaskForcesClause (m := 22) fixedMasks 0 166 := by
  exact ColourTree.checkMasks_sound (.leaf 112) 0 166 (by decide +kernel)
theorem forces_008828 : MaskForcesClause (m := 22) fixedMasks 0 164 := by
  exact mask_tree_join 1 forces_008829 forces_009642
theorem forces_007084 : MaskForcesClause (m := 22) fixedMasks 0 132 := by
  exact mask_tree_join 5 forces_007085 forces_008828
theorem forces_004822 : MaskForcesClause (m := 22) fixedMasks 0 4 := by
  exact mask_tree_join 7 forces_004823 forces_007084
theorem forces_000000 : MaskForcesClause (m := 22) fixedMasks 0 0 := by
  exact mask_tree_join 2 forces_000001 forces_004822

#print axioms forces_009642
#print axioms forces_008828
#print axioms forces_007084
#print axioms forces_004822
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 2016, 2032, 2032, 384, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 148, 152, 257, 258, 276, 280, 513, 546, 548, 552, 578, 580, 584, 1025, 1058, 1060, 1064, 1090, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[20, 136, 144, 264, 272], [129], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056], [257], [513], [130]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨263180, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨263240, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨3264, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨263300, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨263360, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨262816, ⟨[(1,5), (3,5), (1,8), (3,8)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1632, ⟨[(1,5), (2,5), (1,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2570, ⟨[(1,5), (3,5), (1,7), (3,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨816, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1542, ⟨[(1,5), (2,5), (1,7), (2,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨99072, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨66566, ⟨[(1,5), (2,5), (1,7), (2,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66656, ⟨[(1,5), (2,5), (1,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2720, ⟨[(1,5), (3,5), (1,8), (3,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2317, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨262666, ⟨[(1,5), (3,5), (1,7), (3,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨327690, ⟨[(1,5), (3,5), (1,7), (3,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨20490, ⟨[(1,6), (3,6), (1,7), (3,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨22028, ⟨[(2,4), (3,4), (1,5), (2,5), (1,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1379, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨20640, ⟨[(1,6), (3,6), (1,8), (3,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨98352, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2617, ⟨[(1,5), (3,5), (0,7), (3,7), (0,8), (1,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨557104, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1783296, ⟨[(1,5,9), (2,5,9), (1,6,9), (2,6,9), (1,5,10), (2,5,10), (1,6,10), (2,6,10)], [546]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨164400, ⟨[(1,5), (2,5), (0,8), (1,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨196614, ⟨[(1,5), (2,5), (1,7), (2,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨163845, ⟨[(0,7), (2,7), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨557059, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1081349, ⟨[(0,7), (2,7), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨8453, ⟨[(0,7), (2,7), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1083780, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1097984, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨2972160, ⟨[(1,5,9), (3,5,9), (1,6,9), (3,6,9), (1,5,10), (3,5,10), (1,6,10), (3,6,10)], [546]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1310732, ⟨[(2,4), (3,4), (2,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨3145740, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1572870, ⟨[(1,6), (2,6), (1,7), (2,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨559494, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(2,5,9), (3,5,9), (2,6,9), (3,6,9), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [548]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786446, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2621454, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨532486, ⟨[(1,6), (2,6), (1,7), (2,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨655366, ⟨[(1,7), (2,7), (1,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨540686, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨573696, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨133252, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨67718, ⟨[(2,4), (3,4), (1,5), (3,5), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10372, ⟨[(2,4), (3,4), (2,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨100608, ⟨[(1,5), (3,5), (0,9), (3,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨114958, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2162702, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨327814, ⟨[(2,4), (3,4), (1,5), (3,5), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨98390, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2825, ⟨[(1,5), (3,5), (0,7), (3,7), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨557824, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2101408, ⟨[(1,6), (3,6), (1,8), (3,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨937, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2162822, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨16848, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨4438, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨67926, ⟨[(1,5), (3,5), (1,7), (2,7), (0,8), (2,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨106758, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1114118, ⟨[(1,7), (2,7), (1,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8528, ⟨[(0,8), (2,8), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2101262, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2101382, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨6278, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨6158, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨295000, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨557142, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨163920, ⟨[(0,8), (2,8), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130064, ⟨[(0,8), (3,8), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨17420, ⟨[(2,4), (3,4), (2,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨5126, ⟨[(1,7), (2,7), (1,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨557206, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨3204, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1081424, ⟨[(0,8), (2,8), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨24588, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,7), (2,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨295941, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨297216, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2228236, ⟨[(2,4), (3,4), (2,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨180492, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨168198, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨299278, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨393228, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105356, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨303372, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1052678, ⟨[(1,6), (2,6), (1,7), (2,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨20614, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨4355, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨133456, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨541014, ⟨[(1,6), (3,6), (1,7), (2,7), (0,8), (2,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨2228356, ⟨[(2,4), (3,4), (2,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393348, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2621574, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨786566, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2512, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1065296, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1310852, ⟨[(2,4), (3,4), (2,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨3145860, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨133430, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8502, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨4400, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨788784, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨166, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1313078, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨22088, ⟨[(2,4), (3,4), (1,5), (2,5), (1,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨89, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨133381, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨131680, ⟨[(1,5), (2,5), (1,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨12384, ⟨[(1,6), (2,6), (1,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(0,8), (2,8), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1052768, ⟨[(1,6), (2,6), (1,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2131212, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1285, ⟨[(0,7), (2,7), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨24708, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1428, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558342, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2101517, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨20749, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨294925, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2654221, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2621544, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨532576, ⟨[(1,6), (2,6), (1,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(1,6), (2,6), (1,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655456, ⟨[(1,8), (2,8), (1,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨655524, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2621600, ⟨[(1,6), (3,6), (1,8), (3,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨532644, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1573028, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨16653, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1334, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨133312, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165120, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨558500, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨558432, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨557157, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1589, ⟨[(1,5), (2,5), (0,7), (2,7), (0,8), (1,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2105416, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨3145800, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨8521, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2313, ⟨[(0,7), (3,7), (0,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨66864, ⟨[(1,5), (2,5), (0,8), (1,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨540832, ⟨[(1,6), (3,6), (1,8), (3,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨327840, ⟨[(1,5), (3,5), (1,8), (3,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨786536, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨540776, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨153, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨869, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786592, ⟨[(1,8), (3,8), (1,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨170, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨327737, ⟨[(1,5), (3,5), (0,7), (3,7), (0,8), (1,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨532739, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨532784, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨2101513, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨4521, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨66985, ⟨[(1,5), (2,5), (0,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98473, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨426042, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨3178554, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1097786, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1085488, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1097891, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1085443, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3178659, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426147, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨164355, ⟨[(1,5), (2,5), (0,7), (1,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨263587, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨24648, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨163939, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨100365, ⟨[(2,4), (3,4), (1,5), (3,5), (0,7), (2,7), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨100440, ⟨[(2,4), (3,4), (1,5), (3,5), (0,8), (2,8), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨66819, ⟨[(1,5), (2,5), (0,7), (1,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24890, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2105658, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨263482, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2105609, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1700, ⟨[(2,4), (3,4), (1,5), (2,5), (1,8), (3,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨196772, ⟨[(2,4), (3,4), (1,5), (2,5), (1,8), (3,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1052836, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨12452, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299424, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨168356, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨17056, ⟨[(1,8), (3,8), (1,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1082276, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨8868, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2130848, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨131748, ⟨[(2,4), (3,4), (1,5), (2,5), (1,8), (3,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨115104, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114276, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨106916, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2162848, ⟨[(1,8), (3,8), (1,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨20584, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2101352, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨299368, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨168288, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨17000, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1082208, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨8800, ⟨[(1,8), (2,8), (1,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨262760, ⟨[(2,4), (3,4), (1,5), (3,5), (1,8), (2,8)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2130792, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨115048, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1114208, ⟨[(1,8), (2,8), (1,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨106848, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨327784, ⟨[(2,4), (3,4), (1,5), (3,5), (1,8), (2,8)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162792, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨196704, ⟨[(1,5), (2,5), (1,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨5216, ⟨[(1,8), (2,8), (1,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨5284, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨66724, ⟨[(2,4), (3,4), (1,5), (2,5), (1,8), (3,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2129933, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨98405, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨295525, ⟨[(1,5), (3,5), (0,7), (2,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081417, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨20745, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1053001, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,9), (1,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨262921, ⟨[(1,5), (3,5), (0,7), (3,7), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨16906, ⟨[(1,7), (3,7), (1,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨8778, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1082186, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨2130698, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24768, ⟨[(2,4), (3,4), (2,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨8547, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1065315, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨540931, ⟨[(1,6), (3,6), (0,7), (1,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨67843, ⟨[(1,5), (3,5), (0,7), (1,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨99333, ⟨[(1,5), (2,5), (0,7), (2,7), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨67888, ⟨[(1,5), (3,5), (0,8), (1,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨99408, ⟨[(1,5), (2,5), (0,8), (2,8), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133475, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨131913, ⟨[(2,4), (3,4), (1,5), (2,5), (0,7), (3,7), (0,9), (1,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨393288, ⟨[(2,4), (3,4), (2,5), (3,5)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨196682, ⟨[(2,4), (3,4), (1,5), (2,5), (1,7), (3,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨131658, ⟨[(2,4), (3,4), (1,5), (2,5), (1,7), (3,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨16649, ⟨[(0,7), (3,7), (0,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨163913, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1053008, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2101712, ⟨[(2,4), (3,4), (1,6), (3,6), (0,8), (2,8), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨263120, ⟨[(2,4), (3,4), (1,5), (3,5), (0,8), (2,8), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨263045, ⟨[(2,4), (3,4), (1,5), (3,5), (0,7), (2,7), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1573637, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨263000, ⟨[(2,4), (3,4), (1,5), (3,5), (0,8), (2,8), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1573712, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨854, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨131920, ⟨[(1,5), (2,5), (0,8), (2,8), (0,9), (1,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨275076, ⟨[(2,4), (3,4), (1,5), (3,5), (1,6), (2,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨360581, ⟨[(2,4), (3,4), (1,5), (3,5), (0,7), (2,7), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨573453, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨565253, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨573528, ⟨[(2,4), (3,4), (1,6), (3,6), (0,8), (2,8), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨565328, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨315493, ⟨[(1,6), (3,6), (0,7), (2,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨319493, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27142, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨163894, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨262790, ⟨[(2,4), (3,4), (1,5), (3,5), (1,7), (2,7)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨295427, ⟨[(1,5), (3,5), (0,7), (1,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨295472, ⟨[(1,5), (3,5), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨296035, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1619, ⟨[(1,5), (2,5), (0,7), (1,7), (0,8), (2,8)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨327827, ⟨[(1,5), (3,5), (0,7), (1,7), (0,8), (3,8)], [20, 136, 144, 264, 272]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6248, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨559464, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨164506, ⟨[(1,5), (2,5), (1,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨22208, ⟨[(2,4), (3,4), (1,5), (2,5), (1,6), (3,6)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨332176, ⟨[(1,5), (3,5), (0,8), (3,8), (0,9), (1,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2131272, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨5194, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨558410, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17480, ⟨[(2,4), (3,4), (2,9), (3,9)], [20, 136, 144, 264, 272]⟩⟩,
  .edge ⟨66634, ⟨[(2,4), (3,4), (1,5), (2,5), (1,7), (3,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩,
  .edge ⟨1610, ⟨[(2,4), (3,4), (1,5), (2,5), (1,7), (3,7)], [34, 68, 72, 516, 520, 544, 1028, 1032, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BLWFAoBPAMyLAAFDAADgAIhNAFOHAClBABaRAAdfAAMTAAB8AAOJAAAaAAQhAAFKAASZAAFGAAUnAAEgAAWVAAD0AAYbAABIAAajAABCAAcpAABGAAA6AAfTAAB8AAhZAAFGAAjVAAD0AAlbAABIAA1jAAoXAAAkAAqlAAC4AAsrAACwAAuJAAAaAAwnAAEKAAyhAAF0AA0dAAEUAABOAA3JAAAaABFpAA6nAAEIAA8hAAGKAA-rAABSABAXAAAkABCdAAEUABElAABQAABOABPnABIdAAEUABKlAAEyABMrAAEEABOXAAAkAABYABZhABSXAAAkABUdAAEUABWlAAEwABYrAAGOAABYAAA6ACWfABdlAAEAABfrAAG0ABhJAAAaABzdABkbAACmABmVAACcABojAABCABqnAAEgABspAABGABuTAAF-ABwZAAAyAByhAAFKAAA6AB1hAAFKAB3jAABCACBbAB6nAAEGAB8ZAADsAB-TAAGCACAXAABqAABOACDpAABGACNVACGXAAAAACITAAAQACKZAAGuACMnAAEgAABOACVXACQTAAAiACSZAAIaACUnAAEgAAA6AABYACeVACZlAAACACbdAACcACdXAAAAAACuACkjAChnAAEKACjTAADqAAB4AAEaADFVAColAAACACqdAACcADARAC7fACurAADyACwJAADuACyXAAAAAC0TAAAQAC2ZAAGuAC4hAAAgAC6nAAEcAABOAC9ZAAGuAC_TAAAQAAIQADChAAAgADEXAAAAAAHSADxnADIjAAEKADKbAAEGADMpAAEIADkfADXRADQlAAEyADSdAABkADUrAAEEADWXAAIcAABYADZlAAEyADbdAAEuADdrAAEEADjXADgJAAA4ADiTAAAiAAAYAABYADwRADnlAAEyADpdAAEuADrrAAEEADvTADuXAAAiAABYAAFcAAEaAFJRAFIfAEDTAD2lAAAOAD4jAADqAD6bAAGCAD8pAAGAAD-rAAGEAEAdAAF-AECXAAAiAABYAEVZAEGpAADwAEIjAAF8AEKbAADsAEMJAADcAEOlAAF6AEQdAAAyAESrAAB6AEUXAAIaAABYAEnhAEYjAAF0AEabAAGMAEcpAAGKAEeJAAA0AEglAAEwAEidAAGIAEkrAAGOAEmXAABsAABYAExjAEqlAAC4AEsrAACwAEudAACyAEwXAABmAABOAE7bAE0dAACmAE2rAAC6AE4lAAC8AE6XAABqAABOAFHpAE-rAABSAFAlAABQAFCJAACkAFEXAABKAFGdAABMAABOAAA6AABEAFNTAFMbAAGCAAFAAAAYAGUTAF9RAFSJAAAUAFgfAFVVAAAQAFXjAADqAFZpAAGAAFbbAAGCAFdlAAAOAFfhAAAcAAAoAFiVAAAQAFkbAAGCAFmjAADqAFupAFpnAAEIAFrhAAGKAFtBAAE4AAA8AFwlAAAOAFydAAF-AF0BAAE4AF8ZAF7hAF4rAAB6AF6XAAAiAABYAAAoAAAqAF_VAAAQAGBjAADqAGDbAAGCAGRBAGQfAGHpAABGAGJlAAAOAGLJAAAaAGNdAAF-AGPhAAG2AAAoAAEaAGTdAAF-AAHkAH4RAG5fAGgJAGZhAAA0AGbnAAA4AGdZAADcAGfXAADQAAASAGshAGjVAAAgAGljAAF0AGnpAAGKAGpbAAGMAGrdAAGIAAHCAGwnAGvlAAE6AAAmAG0ZAGzlAAF6AAAmAG4lAG3XAACuAAASAAAmAHHJAG8ZAADcAHEhAG_VAAAgAHBjAAF0AHDdAACAAAAqAHGBAAAaAAA8AHVhAHKjAAF0AHMVAAAgAHOpAAGKAHSbAHRdAAD2AAHCAHUlAAEwAAAmAHZnAHYlAAE6AAAmAHpZAHcVAAGuAHebAADsAHolAHhpAADUAHjjAADKAHnBAHmdAAAyAAHCAAA8AAAmAH3BAH2XAHtVAAAGAHvjAABmAHxbAABIAH1lAH0pAADUAAA6AAAmAAASAAA8AIgBAIVfAH8hAAG2AH-nAAEgAIIZAIHlAICVAAAIAIEpAABGAIGdAAAyAAHCAAAmAIUlAILVAAAIAINjAABCAITdAIQbAAD2AISpAABGAAA6AAAqAAAmAIfhAIenAIZjAAEKAIbpAAEIAIdVAAAgAAEaAAB4AAAcAAAYAL9HAJwBAJPRAI6fAInlAAEAAIpdAAEUAIrrAAG0AItXAAAkAIvJAACqAIxVAAD0AIzTAAB8AI1bAABIAI3jAABCAI5pAABGAABYAI8TAAB8AI-ZAAFGAJAVAAD0AJCJAACqAJOjAJFrAACwAJHXAAAkAJJlAAC4AJLdAAEUAJNhAAF0AAHYAACYAJhfAJSlAAEAAJUJAACqAJWrAAG0AJgVAJZdAACcAJbhAAFKAJdXAAAAAJfpAABGAADSAADuAJjJAACqAJvjAJupAJnlAABQAJprAABSAJtVAJsXAAAAAACuAADuAACkAACYALuRALTfAKEVAJ1lAAACAJ3TAAFyAJ5rAADyAJ7dAACcAJ9XAAAAAJ_hAAGyAKBZAAGwAKDnAAEcAABOAKWTAKHlAAAOAKJrAAGEAKLdAAF-AKNJAAAUAKPXAAAiAKRbAAGCAKTjAAGGAKVpAAGAAABYAKopAKZlAABQAKbrAABSAKddAABMAKnJAKgZAADcAKihAAA0AKknAAA4AKmXAABKAABOAAIWAK6jAKrlAAC4AKtrAACwAKvdAACyAK5JAKyhAAA0AK0nAAA4AK2ZAADcAK4XAABmAABOAAIWALKbAK9nAAEQAK_hAAGMALBZAAF4ALDdAACmALFXAABqALHrAAC6ALJlAAC8AABOALSJALNhAAA0ALPnAAA4ALRZAADcAAA6AAIWALZVALWlAAACALYTAAFyAAIQALhjALclAAC4ALerAACwALgTAAGGAAIQALtTALkbAAGCALqpALnlAAAOALpJAAAUAACYALsJAAAUAACYAAFcAL8TALxVAAFyALzjAAGGAL7fAL2bAAGCAL6JAL5nAAA4AAFAAACKAAEaAAAYAMZTAMKRAMFfAMChAAAcAMElAAAOAAAoAMHVAAFyAMJlAAAOAAAEAMUBAMNVAAFyAMRfAMQlAAAOAAAEAMTlAAAOAAAEAMYZAMXbAAF4AAEoAADCAMlRAMkVAMhfAMehAAGyAMglAAAIAAAmAMjlAAAIAAAmAAIuAMxBAMsfAMrVAMqlAAAIAAAmAAIuAMwVAMvlAAAIAAAmAAIuAAAYAd-NAXBDATKHARHRANeBANLfAM6JAAAaAM8VAAD0AM-dAAEUANAlAAEAANCrAAG0ANEXAAAkANGjAABCANIpAABGANKbAABIAABYANNJAAAaANPZAADCANXlANSVAAACANUTAAAYANWjAAC4AAA-ANZXAAAkANbbAABIANdTAAAYAAISAN6VANhlAAACANjJAADuANldAACcANrrANofAADyANqhAAAeAAA0ANtXAAAAAN3fANwTAAAWANyhAAAeAN0ZAACeAN2nAAD6AABOAN5TAAAWAAISAPIJAONfAN-lAACUAOAdAACAAOCrAACaAOEXAADQAOGTAAH2AOInAACWAOKZAACCAOMhAAB0AABOAOdrAOQZAACCAOSjAACwAOUbAACKAOWpAABSAOYTAAH2AOahAABwAOcnAABcAAA6AOvlAOgTAAAmAOijAAC4AOkdAACAAOmZAACCAOohAAAoAOqnAABaAOspAABQAOubAACKAAA6AOxdAACAAOzXAADQAO1TAAH2AO3ZAACCAO_hAO6jAABAAO8bAACKAO-pAACIAABYAPHnAPCbAABeAPEjAABgAPGpAABUAABYAABOAParAPLjAACwAPNbAAC6APPpAABSAPRZAACMAPZfAPUhAABwAPWnAABcAPYTAAHIAAA6AAFSAPulAPdjAAC4APrfAPgbAAC8APipAABQAPkTAAAmAPmhAAAoAPonAABaAPqZAAC2AAA6APtTAAAmAAA-AQEdAPxbAACmAP_fAP0jAACyAP2ZAAAqAP4nAABiAP6hAABuAP8TAAHCAP-pAABMAAA6AQBZAAAqAQDTAAHCAAISAQaXAQVfAQIhAABoAQKZAACQAQMTAAASAQOjAABmAQQnAABWAQSbAABqAQUpAABKAAA6AQXjAABmAQZTAAASAAA-AQ6fAQljAQehAABAAQgTAAHiAQiZAAC0AQknAABgAABOAQvbAQoTAAHEAQqZAACoAQshAACGAQunAABeAABOAQ5pAQyTAAHGAQ0ZAAC-AQ2hAACIAQ4nAABUAABOAABYAQ-jAQ9hAABAAAA0ARGTARBbAAHEARFpAREhAACIAAA0AABYAAA-ARTlARKVAAACARMjAAC4ARSfARPJAACUARRhAAAoAAEsAAEaAS1fASSJARXBAAAaARZrAACaARnVARcdAACcAReXAAAAARghAAAeARinAACWARkTAAAWARmZAACeAABOARpnAACWAR3XARsjAABmARubAABqARwZAACQARyhAABoAR0TAAASAR2pAACkAAA6ASFdAR6bAACmAR8jAACYAR-ZAAAqASAhAAB0ASCTAAHCASEpAACkAAA6ASHjAACYASJpAACkASRbASMTAAHEASOZAACoASQhAAB0AABOAABYASWrASVZAACMAADcASeVASZXAAAAASbdAACcASdhAAAeAAHWASmXAShbAABqASjjAABmASlZAACQAADcAS0nASpdAABiASrBAABEASzhASujAABAASwpAABUASybAABeAABYAAEsAADeATJXAS4VAAAAAS8rAS7jAABmAAEaATGJATDdATAbAABqATCjAABmAAEaATFjAABmAAEaATITAAASAAAUAACuAWSRAUfJATofATPBAAAaATRnAACWATTXAADQATVVAADuATXZAACCATZhAAB0ATbdAACAATdTAAH2ATfrAACaATnlATijAACYATkpAACkATmbAACKAAA6AABOATqVAADuATsZAACCATuXAADQATwBAAAaAT-nATzdAACAAT1lAADOAT3jAABgAT5pAABUAT7bAABeAT9rAADMAABYAUATAAH2AUCdAACAAUOhAUFjAABAAUHpAACIAUJbAACKAULlAAByAUNrAAB-AABYAUWlAURjAADKAUTpAADUAUVbAACKAAA6AUerAUZbAACKAUbjAADIAUdpAADWAAA6AABOAV5fAU-BAUjhAAA8AUlnAABEAUnZAADCAUzlAUqVAAAIAUsTAAAYAUujAABCAUwpAABGAUybAABIAAA6AU1jAABCAU3bAABIAU5VAAD0AU7pAABGAU9TAAAYAAA6AVKXAVBhAABoAVDVAAAGAVFnAABWAVHZAACQAVJlAACuAAE-AValAVNVAAAIAVPnAADOAVRhAAByAVXZAVUpAAC-AVWTAAIOAAA2AVZTAAIOAAA2AV4hAVnnAVeVAAAeAVgbAABeAVipAABUAVkjAABAAVmTAAAcAAA2AV1ZAVqVAAAeAVsbAACGAVupAACIAVwjAABAAVyrAAB-AV0TAAAcAAA2AV3TAAAcAAA2AAE-AWRhAV8VAAAeAV-jAABAAWApAACIAWQZAWDbAACoAWPTAWGBAAAYAWIlAAByAWKrAAB-AWMXAABoAWOdAADAAABYAAA-AAFSAAA0AW2fAWdBAWWJAAAaAWYhAAA8AWcZAWbVAACeAAEsAADcAWxJAWwXAWhVAAAGAWjnAACWAWljAABmAWnZAACQAWphAABoAWvdAWsbAABqAWurAACaAAFEAAG8AAEqAW1XAW0ZAACQAADcAAEqAW8XAW5VAAAGAW7jAABmAAEaAXAlAW_hAAByAABsAACuAanHAYyBAX9RAXGJAAAaAXYfAXJlAAEAAXLdAAEUAXNXAAAkAXPrAAG0AXRjAABCAXTpAABGAXVbAABIAXXVAAD0AABYAXadAAEUAXmlAXdVAAACAXfjAAC4AXhpAABQAXjbAABIAXlTAAHAAAA-AXoXAAAkAXwrAXrbAABIAXtpAABSAXvZAAD8AAFSAX8TAXzbAABIAX3pAX2nAAHwAAA4AX5VAAD0AX7jAAHcAABYAAISAYjfAYAJAAAaAYClAAEAAYErAAG0AYOXAYHVAAAAAYJbAABqAYLjAABCAYNhAAFkAAEsAYWdAYRbAACmAYTVAACcAYVnAAH-AADeAYihAYZjAABCAYbpAABGAYhnAYeVAAHUAYgbAAIAAABYAADeAAHWAYlJAAAaAYrVAYolAAACAYqXAAAAAACuAYxjAYulAAC4AYwXAABmAACuAAEaAZuRAZtJAY2VAADuAZGfAY5jAACYAY7pAACkAY9bAACKAY_lAACUAZBXAADQAZDdAACAAZFrAACaAABYAZSjAZJlAAC4AZLrAACwAZNXAABmAZPdAACAAZRTAAH4AAIQAZUbAACKAZgpAZXlAABQAZZrAABSAZfTAZcdAACAAZenAAH0AABEAAFcAZsTAZjlAAHsAZrZAZmXAADQAZodAACAAZqrAAHqAABYAAFWAAFcAAAMAZ-VAZxlAAACAZzXAAAAAZ9fAZ8JAZ3dAACcAZ5rAACaAZ7hAAHYAAHSAAAMAACuAagfAafJAaObAaDrAACaAaFdAACmAaHlAACUAaJXAABqAaNhAaMnAAIEAAHQAAFoAaQjAACYAaSpAACkAaehAadnAaWXAAFmAaYdAAICAaalAACUAacrAACaAABYAAFAAAFoAAAMAamjAajlAAC4AalXAABmAACuAAEaAcjRAbYJAa_fAasXAADQAauBAAAaAawdAACAAa-TAazVAADuAa1jAACYAa3pAACkAa5lAAHsAa7bAACKAa9rAACaAABYAAASAbBBAAAaAbDXAADQAbXTAbGlAAHsAbIdAACAAbWZAbLVAADuAbNpAAHoAbVhAbQjAAH4AbSbAACKAbUrAAHqAABYAAAoAAAqAAASAcAfAb_BAbilAbdVAAAIAbfXAACuAbhTAAHuAAASAbwXAbljAABCAbnVAAAGAbpbAABIAbrpAABGAbvTAbuhAAAcAAAoAAAmAb-TAb7dAb0bAABIAb2pAABGAb4VAAD0Ab6hAAAcAAAoAb9hAAAcAAAoAAASAAAMAcKlAcJBAcEVAAAIAcGjAADKAcITAAHuAAA-AAAMAciBAchTAcgjAcPXAABmAcXpAcSbAABIAcWhAcVnAAHwAAA4AAAoAcfdAcabAABIAcehAcdrAADIAAFOAAAoAAFQAAFMAAAmAAAMAdhBAcmJAAAaAdMfAc5lAcqVAAAIAc0bActdAAD2AcvjAABCAczTAcyZAAH6AAAqAAAUAc2jAABCAc4hAAH8AAEsAc9XAc8VAAAGAAFuAdLTAdGbAdFhAdCdAAD2AdEVAAHUAAFuAAAoAdKhAdJVAAHUAAFuAAAoAAASAdalAdZTAdQVAAAIAdWdAdTbAAD2AdVjAADKAAEaAdYpAADUAABMAAAUAdgTAdfXAdeVAAAGAAFuAACuAAAUAd9JAdwfAdvXAdudAdnbAABqAdpVAAAGAdrjAABmAdtrAACaAAFwAAHkAAEqAd8TAd7XAd6dAd1VAAAGAd3bAABqAd5jAABmAAEaAAHkAAEqAAAYAAAMAkKHAg9DAfeRAeTBAeOfAeFlAAEAAeHnAABEAeJZAADCAeLhAAA8AeNjAABCAAEKAeQZAADCAeSVAAD0AAGuAeZlAeWhAAAoAeYVAAACAAAgAezZAecrAACMAeeVAACeAegdAAAqAeiXAACQAeyhAevnAemjAABAAeuTAepfAAAcAerpAABUAetbAABeAABYAAAQAexjAABAAAEKAAAgAfBnAe4fAe3VAAD6AAGuAe6rAABcAfAVAe9XAAAAAe_pAABUAADwAAGuAfLhAfGfAfFVAAAeAAGuAfKbAfJVAAAeAAGuAADsAfdVAfcjAfPfAAEaAfbbAfapAfTrAABSAfVXAAAAAfXdAACcAfZJAAD4AAA0AADwAADsAAEKAAAgAf-nAfhlAABaAfxZAfkrAABcAfmXAACQAfwfAfpdAAAqAfrJAACgAfvhAfupAABUAADSAAHWAACuAf9JAf0fAACgAf6hAf3rAABcAf5VAAAeAAGuAf8bAABeAADsAADcAgyfAgbhAgClAAAoAgSZAgFrAABwAgHXAABoAgRJAgKBAAA8AgMdAAAqAgOVAAAeAgQjAABAAAEKAADeAgaJAgVrAABwAgXBAAA8AgZVAAAeAAGuAADcAgfZAgeVAACeAAAgAgxJAgwjAgjlAAC4AglrAACaAgvVAgoTAAAWAgubAgrXAAAAAgtdAACcAABOAADsAAAgAAEKAADcAg8JAg3hAg2VAAAeAAEeAg7VAg6TAAAWAAAcAAAgAAA4Ah_BAhiRAhNfAhCVAAD0AhEbAABIAhGjAABCAhIpAABGAhMTAhLhAAAcAAAgAAAQAhPVAAD0AhRJAACqAhhjAhUbAABIAhgpAhXlAABQAhZrAABSAhbXAAAkAhfTAhenAAHwAAA4AAAQAACkAACYAhwfAhlJAACqAhvVAholAAACAhubAhrXAAAAAhtjAABCAADEAACKAADuAhyJAACqAh-jAh9pAh8VAh3lAAACAh7bAh6XAAAAAACuAACKAADuAACkAACYAjnRAjcfAijVAiEjAAEaAiSpAiHlAAACAiJXAAAAAiLrAABSAiNdAABMAiRTAiQnAAB4AAEKAADqAiebAiVXAAAAAiXdAACcAiZlAAACAidhAicJAAD4AAAMAAGkAiinAihTAAB4AADqAAEGAjDjAiypAinlAABQAiprAABSAirdAABMAixTAiuXAABKAiwhAAAcAAAgAAAQAi-bAi1lAAC4Ai3dAACmAi5rAACwAi9hAi8TAAAcAAAQAAAgAjCTAjBhAAAcAAAgAAAQAjRpAjQTAjNbAjIlAABQAjKdAABMAjMhAAAcAAAgAjPhAAAcAAAgAAAQAjXbAjWhAjVTAAAcAAAQAAAgAjbTAjahAAAcAAAgAAAQAjmjAjjVAjglAAACAjiJAAD4AAAMAjllAAC4AAIUAAFiAkJVAkCjAkBbAjslAAACAjuXAAAAAkAfAjxdAACcAjzrAACwAj_JAj-pAj9TAj8ZAj7hAj6nAAA6AAHQAAHSAADCAAAYAAHOAAAMAACuAAHMAkIfAkHbAkGXAAAAAAHaAAHMAAFiAAAwAmWDAlNRAkwnAkbfAkQBAABEAkYhAkTVAAAeAkXZAkWlAAByAAAEAAGuAkaVAAD6AAAgAknhAkkZAkfBAADCAkhlAAByAkjjAABAAAHeAkmVAAAeAAGuAkrZAkqlAADOAAGoAkvVAkulAAAIAAGoAAAgAlChAk7fAk0BAAA8Ak4ZAk3lAAByAAEyAk6VAAAeAAGuAk_ZAk-lAAByAAEyAlBVAAAeAAGuAlIZAlHlAlGVAAAIAAAgAAEyAlMlAlLVAAAIAAAgAAEyAllfAlcBAlRhAAA8AlTnAABEAlZZAlYlAlXpAABGAAEIAAEyAlbJAACqAADcAlgZAlfbAACoAAEoAlkJAljrAACaAAFEAADcAmLJAl8ZAlzhAlwnAlrlAAByAltrAAB-AlvVAAAeAAAEAlyVAAAeAAEeAl3nAl2bAABeAAGmAl7TAl6VAAAWAAAgAAAcAmAhAl_lAAByAAGUAmEnAmDlAADOAAGUAmKdAmJlAmIjAADKAAEKAAEyAABkAmVhAmUnAmTZAmSTAmRlAAByAACUAAAUAADcAAA4AAA0Am8RAmlfAmgTAmbhAAAcAmflAmeVAAAIAAAgAAAoAmkVAmjlAAAIAAAmAAAQAmxJAmoVAAD4AmwTAmvZAmulAmthAAIiAAAgAAAEAAGuAAAQAm3TAm2BAm1lAAHuAACUAAAMAm7jAm6lAADKAAAmAAA-AnaBAnLfAnGVAnBlAAAIAnFTAnEhAAHUAAAoAAAmAnKTAnJJAACqAADuAAAQAnNJAACqAnZTAnYhAnXnAnWZAnVlAnUbAAH6AACKAACUAADcAAA4AAA0AAAUAoATAntfAnsZAnrbAnmhAnhlAAH6AnlJAnkdAAD2AAHkAAAMAnqVAnplAAAIAAAoAAAgAAEoAADCAn_JAn-ZAn9hAn8nAn7bAn6jAn1lAADKAn5VAn4XAABmAACuAAAEAAFiAAEoAABEAAA8AADCAAAMAAAYA9DHAyiNAr_LAoGDAAAsAp2BAo1RAocfAoLJAAAaAoNdAAEUAoPrAAG0AoRlAAEAAoTXAAAkAoVjAABCAoXpAABGAoZbAABIAobVAAD0AABYAoeJAAAaAogdAAEUAo0rAojbAABIAolZAAD8AonjAACwAoppAABSAorVAAD0AotTAAE4AovXAAAkAoxhAAGqAoznAAEEAAA6AACaApVfAo4lAAEAAo6JAAAaAo8rAAG0ApGdAo_VAACcApBnAAEgApDZAAGQApFhAAG2AAIiApIhAAG2ApUZApLpAABGApNjAABCApPbAADsApRVAAGuApTXAAIaAABYAAIiAphVApYdAACcApalAAACAperApdpAABSAABMApgJAAAaAACaApprApknAAEEApmbAAC6ApojAACwAAEaAptlApsjAAC4AAEaApzdApwbAACmApyJAAAaAACaAp1JAAAaAACaArMRAq7fAqKJAp7VAADuAp9nAAA4Ap_TAAAUAqBZAADcAqDhAAA0AqFbAACKAqHjAACYAqJpAACkAAA6AqUVAqNdAACcAqPlAAACAqRrAADyAqThAAAgAAIYAqklAqXnAAEyAqZbAAC8AqbjAAC4AqdpAABQAqfhAAGoAqhZAAGUAqjTAAGeAAA6AqqdAqnbAACmAqphAAGiAAIYAqurAqthAAGqAAIYAq6hAqxTAAAcAqzXAABsAq1bAAGmAq3jAAGsAq5pAAGkAABYAAIYArBlAq-VAAACArAnAAEyAABEArFJArETAAAUAAIQArLrArIbAAC6ArKhAAGqAAA8AACaArwfArVlArQVAAACArSnAAEyArUhAAGoAAFoArvZArYdAAGQArarAAGSArqhArdJAAA0ArfVAAAgArpnAripAADwArkbAADsArmjAAEKAroXAAIaAABYAAHQArunArtJAAA4AAIYAAHQAADCAr-nAr9hAr0lAAEyAr2rAAEEAr8TAr5dAAE0Ar7pAAEIAABMAAAYAAA8AABEAuVDAtSRAsPBAsIfAsFTAAAYAsHdAAEUAAF-AsKTAAAYAsMZAADCAsOdAAEUAAAyAsjTAsSVAAAWAsUJAAH2AsarAsXfAAHIAsZnAABcAAA4AsifAsddAAHCAsflAAAmAshhAAAcAAEwAACaAs7fAsoVAsndAACcAAF-As6dAsrnAABiAsthAABuAs5lAswZAAAqAs4rAszbAACmAs1pAABMAs3jAACwAAA6AAB6AAAOAAF-AtRlAs-VAAACAtOrAtBjAACwAtDpAABQAtFbAAC6AtHnAABaAtJZAACMAtNJAtMhAAAoAAA6AAA4AtQnAABaAAEOAAAOAuAfAtZBAtWlAAEAAtYnAABEAAE6AtfVAtclAAACAtehAAAeAAEwAt3nAtiJAACWAtkrAABcAt2hAt1TAtojAABAAt0ZAtrbAABeAttlAAAmAtvdAAAqAtxpAABUAtzXAAASAABYAAB6AAAUAAEsAt_rAt-lAt7hAAAoAt9JAACUAAEsAAE6AAEOAuQTAuDVAAAWAuJrAuGhAABwAuIdAAHCAAGIAuPhAuOnAuNjAABAAAEaAAEOAAGOAuUhAuTlAAAoAAAOAAAcAwFBAu8RAunfAuadAAEUAucrAAG0AuelAAEAAugJAAAaAuiXAAAkAumTAulnAAB4AAEOAAAOAupdAAEUAurJAAAaAu7rAuubAABIAu0lAuxjAACwAuzTAAHAAAA-Au6TAu3XAAAkAu5ZAAD8AAAyAAAOAACaAvYfAu_lAAEAAvBJAAAaAvDrAAG0AvXhAvWnAvHdAAH-AvVTAvUZAvLjAABCAvNpAABGAvPVAAHUAvRXAAFkAvTbAAIAAABYAAAyAAAOAAEOAAEwAvaJAAAaAvolAvnrAvkdAvfVAAACAvhbAACmAvjjAACwAAEaAvmpAABQAABMAACaAwETAv5dAv4rAvtVAACcAvvbAACmAv3hAv2nAv1ZAv0jAACwAAEaAADcAAA4AAA0AACaAwDhAwCnAwBZAwArAv_pAABSAABMAACaAAAyAAA4AAA0AAAOAw9fAweRAwdJAwKlAACUAwQdAwNVAACcAwPnAABkAAE6AwYrAwTVAADuAwXTAwWnAAB4AAEuAAAOAwcTAwbnAAB4AAEOAAAOAAAMAw8JAwhlAACUAwldAwkVAACcAAFeAw7nAwyrAwxTAwqbAAC6AwwhAwtpAABSAwvVAAHYAAFeAAEwAAAOAw6hAw5TAw4ZAw3VAAHYAAFeAAAyAAAOAAEwAAEuAAAMAxxRAxwJAxPlAxMdAxDVAAACAxFpAABQAxHbAACKAxJjAAC4AxLTAAHyAAFcAxOpAABQAAFUAxldAxcrAxTbAACKAxbTAxWVAACcAxYpAABSAxajAACwAAFaAAAOAxkTAxfVAACcAxjnAxipAADSAAFYAABEAAAOAxvTAxqrAxppAABSAAFUAxunAxtpAAH0AAFUAABEAAAOAAAMAyNlAyGdAx1VAAACAx9rAx8hAx5bAACmAx7jAACwAAEaAAA8AyFhAyEJAyDTAyCjAAC4AAEaAAAYAAAMAAA8AyMnAyLhAyKpAABQAABMAAA8AABEAyhTAyghAyfnAyeZAydVAyUdAAAuAycpAyXrAABSAybJAyaXAAAAAACuAAAMAABMAAFeAADCAABEAAA8AAAOA4ALA1lRA0ODAy3BAyufAypdAAEUAyrVAAD0AytXAAAkAAAGAywJAAAMAyydAAEUAy0XAAAkAy2VAAD0AAAGAzXJAy6VAAEWAzEfAzDlAy-jAAC4AzAbAAC8AzCXAACuAAAGAAAKAzGbAADaAzWXAzVlAzKnAABaAzMTAAASAzOZAACSAzQhAAAoAzSjAAC4AzUpAABQAAA6AAAKAAAGAz_fAzqVAzbdAACcAzdlAAACAzfrAADyAzhhAAAeAzjZAACeAzlnAAD6AznXAAAAAzpTAAAWAABOAz-lAz5dAzunAABaAzwhAAAoAzyZAAAqAz0TAAAmAz2jAACyAz4XAACuAAAGAz7ZAAC2Az9TAAAmAAIgAAAKA0HVA0GrA0DZAACMA0FjAACwAACYAACaA0NrA0KnAABcA0MbAAC6AAIEAACaA0eBA0XfA0SdAAEUA0UXAAAkA0WVAAD0AAAGA0ZXAAAkA0bdAAEUA0dVAAD0AAAGA1KfA0_VA0yJA0jdAACcA0llAAACA0nhAAA0A0prAADyA0rTAAAUA0tXAAAAA0vZAADcA0xnAAA4AABOA00dAACcA02lAAACA04rAADyA0-hA07XAAAAA09jAAEaAAEYAAIYA1FJA1ElA1DXAACuAAAGAAAKA1JlA1IXAACuAAAGAAAKA1YJA1RVA1OlAAACA1QTAAAUAAIQA1XlA1WXA1VnAADeAABEAAAGAAAKA1gVA1fjA1clAAACA1erAACwAACaAACYA1kjA1jlAAC4AAAKAACYA2tDA2cJA2NfA1qBAAAMA1sjAAIMA14VA1vdAACcA1xZAACeA1zhAAAeA11lAAACA13XAAAAAAEYA1-pA17ZAAC-A19lAABQAAAKA2MXA2BTAAASA2DZAACSA2FnAAA4A2HhAAA0A2LbA2KdAACmAAIgAAA6AAAGA2VVA2QdAACcA2ShAAAeA2UTAAAWAAAcA2blA2YnAABaA2aTAAAmAAB4AAAKA2ofA2nVA2kBA2hlAAACA2jdAACcAACAA2mdAACcAACAAADuA2sVA2rdAACcAACAAADuA3XfA3IBA3BJA2ylAAEAA3AVA21rAAG0A23dAACcA25hAAA0A27TAAEiA29XAAAAA2_jAABCAAEYAAAKA3HVA3ElAAACA3GdAACcAACAAADuA3SJA3PVA3MdAACcA3OnAAA4AAHQA3RhAAA0AAFoA3WVA3VdAACcAACAAADuA37JA3oBA3hVA3cdAACcA3eXAAAAA3glAAACAACuA3nXA3mlA3ljAAC4AAEaAAAKAAAGA30VA3rdAACcA3znA3uXAAAAA3yhA3xlAAACAACuAAA8AABEA36hA35lA34jAAC4AAEaAAAKAAA8A3_VA3-dAACcAACAAADuA6ERA4pBA4YfA4PDA4GnAABEA4IZAADCA4KhAAA8A4MTAAAYA4OVAAD0AAAQA4RdAAEUA4TVAAD0A4XTA4WXAAAkAAAGAAAQA4adAAEUA4oTA4dDAAAYA4fXAAAkA4jrA4ibAABIAAHKA4nnA4mVAAD0AAAGAAEOAAF-A5XDA5AnA41VA4ufAAD6A4wZAACeA4yTAAAWA40jAABgAADqA4_TA4-hA45fAAAcA49ZA48lAAAmAAAKAAGuAAAgAAAQA5IZA5DVAACeA5HhA5GlAAAoAAAKAAAgA5ShA5PTA5MfAAAcA5OVAAAWAAGuA5RVAAAeAAAQA5WVA5VdAACcAAAyAAAgA5nfA5iVA5bdAACcA5dlAAACA5hTA5gnAAB4AAEuAAAOA5mTA5lhAAAcAAAgAAAQA6DjA5qlAAC4A6CVA6BnA6ATA5_hA56ZA5xdAAAuA55pA50rAABSA54JA53bAAA6AAHKAAAMAAFUA5-pA59rAABSAAB6AADwAAA8AAAOAABEAAAKAAFiA7UDA63nA6iTA6PZA6KVAAAWA6OhA6NlAAAmAAAKAAAgA6ZhA6WfA6TBAAA8A6VVAAAWAAGuA6YVAAAWAAGuA6dfA6clAAAmAAEwA6hJA6glAAAmAAEwAAA0A6sfA6nZA6mVAACeAAAQA6rVA6qlAAACAAAOAAAQA62JA61hA6yZA6xVAAAeAAAQA60VAAAeAAAQAAAcAAAUA7NfA7ETA7BZA68VAAAWA7AhA6_lAAAmAAAKAAAgA7DlAAAmAAE6A7MJA7LVA7IhAAAeA7KlAAACAAAOAAAQAAAUA7TJA7STA7RVAAAWAAEeAAB4AAA4A8CfA7pBA7kVA7ZlAAACA7jnA7cdAACcA7iJA7frAAECA7hhAAHUAAEwAACAAAE6A7oJA7nlAAEAAAAKAADuA8BVA8AJA7tdAACcA7_nA7-TA79ZA78bA75hA72jA71pAAA6AAHOA74XAAAAAAEYA77XAAAAAAHSAAHKAAAyAAAYAAEuAAAMAAAwA82JA8jBA8eTA8TVA8IdAACcA8SnA8RhA8QZA8NlAAACA8PXAAAAAACuAAAyAAGIAABkA8dhA8cnA8bZA8alA8ZjAAC4AAEaAAAKAAGuAAEeAAAgA8iVA8hdAACcAAF-AAAQA81VA80TA8ndAACcA8znA8ypA8xhA8wZA8vjA8ubAAA6AAHKAAFiAAAyAAA8AABMAABEAAAYAAAwA9CTA9BhA9AnA8_ZA8-VA89dAAAuAACAAADuAADcAAA4AAA0AAAUBBlNA_SLA9HDAAAsA-VBA94fA9dRA9MJAAAaA9OTAAE4A9QhAAG2A9SnAAEgA9clA9VVAACsA9bdA9YZAAIGA9aXAACuAAASAAHCAAAmA9fJAAAaA9hhAAG2A9lTA9klAAG4AAAoA93lA9onAAEgA9sZA9rdAAIGAAHCA92dA9vVAACsA9xbAAIIA9zjAABCA91pAABGAAA6AAAqAAAmA-ERA97JAAAaA99TAAE4A-DjA-AhAAGsA-CXAADoAAASAAIeA-KTA-HVAAAQA-JjAADqAAEaA-UhA-TnA-OjAAEKA-QpAAEIA-SVAAAgAAEaAAB4AAAcA-1RA-0JA-pfA-aTAAAUA-chAAA0A-enAAA4A-gZAADcA-odA-jpAABMA-nlA-mXAACuAAASAAAmAAAqA-rTAAAUA-tZAADcA-zhA-ynA-xjAAEKAAFcAABEAAA8AAE2A_RTA_GfA_FJA_EZA-7hAAA0A-9bAADsA-_jAAA-A_BpAACkA_DVAAAQAAFoAADCAAE2A_QhA_PZA_OnA_LVAAAQA_NjAADqAAEaAABEAADCAAA8AAAYBBkDBAbRA_6JA_rfA_YBAAAaA_anAACWA_chAAB0A_eZAACCA_gTAAH2A_qdA_plA_kpAABMA_orA_nXAACuAAAiAAB6AAAOAAAyA_tBAAAaA_vZAACCA_5hA_yTAAH2A_4dA_1nAADGA_3XAACEAAAiAAAyAAFKBAaBBAPfA_-nAABEBAAhAAA8BACZAADCBAOlBAFTAAAYBANdBAMrBAJVAACsBALXAACuAAAiAAB6AAAyAAEwBAZnBASTAAAYBAYhBAVZAADCBAXjAABAAAA-AAA0AAA4AAE2BA5BBAofBAfJAAAaBAhhAAA8BAjnAABEBAnlBAmTAAIQAAAUAAEwBAqJAAAaBA4hBA3nBA2TBA1ZBAwVAAAWBAypAABUBA0jAABAAAEaAADcAAAUAAA4AAA0BBjTBBiZBBZhBBKnBA_VAAAWBBBpAABUBBDbAABeBBFjAABABBJfBBIJAAB0AAE2AAEaBBYJBBNVAAAWBBPfAAB0BBXdBBWXBBTbAACoBBVjAABAAAEaAAEqAABkAAE2BBhfBBgJBBdnAACWBBfVAAAWAAFIAAE2AAFKAAFGAAB8AAE8BHBLBDyDBCpRBCIJBB5fBBsBAAAMBBuVAAEWBBwbAADaBByjAAIMBB4dBB3lBB2XAACuAAAGAAAEAAFgBB7VAAEWBB9bAADaBB_BAAAMBCHjBCGdBCFpBCEXAADYAAAGAAG6AAFgAAHmBCcfBCbBBCMVAAD0BCObAABIBCadBCRnAABEBCTjAABCBCVpAABGBCZlBCYXAACuAAAGAAAEAAFgAADmBCoBBCfVAAD0BChbAABIBCndBCmjBClnAABgAAIEAACYAAFgAADmBDXJBCsBAAAMBC6fBC5bBCwZAACoBCyjAAIMBC4TBC1VAAAWBC3lAAISAAAEAAHcAAEoBDIVBDHbBDGpBC_ZAACeBDBTAAAWBDFjBDEhAAAeAAAcAAHcAAG6AAEoBDWdBDVjBDUXBDTbBDSpBDPnAABUBDRTAAIKAAB4AAG6AAEoAAAGAAEaAAHkBDxBBDkfBDjVBDcpAABGBDejAABCBDibBDhTAAAWAAH4AACKAADuBDwVBDvpBDohAAAeBDuXBDtbBDsTAAAWAAAcAACKAABsAACkAADuAADmBEuRBENfBEAVBD3BAAD0BD_JBD6TAAAUBD8hAAA0BD-jAAEaAAHgAADmBEMTBEDJAAAUBELBBEKdBEJlBEIXAACuAAAGAAAEAAIqAADmAAIuBEbJBEQTAAAUBEaVBETBAAD0BEZjBEYbBEXhAAEsAAA8AAHEAAFcAAIuBEtBBEeVAAD0BEsTBErlBEqdBEphBEoXBEnrBEmjAADoAACYAACaAAAGAAHYAAIqAAAEAAIuAADmBGQBBFJfBE8JBE3VBE0TAAEiBE2jAABCAAHiBE7TBE6lAAISAAAEAAIuBFIVBFFTBFEbBFBjAABCBFDlAACsAAHeAACKBFHlAACsAAAmAADuBFtJBFcTBFNVAAEiBFbdBFalBFZXBFYrBFXhBFWZBFVnAABOAAIoAAImAAIsAAIkAAAGAAAEAAIqBFsVBFrdBFqXBFpjBForBFnlBFmbBFlpAABYAAHGAAHEAAAmAAHIAAHiAAASAAHCAAIuBF_TBF-VBF9dBF8XBF7rBF6lBF5bBF4jBF3pAABYAACkAACYAACKAACUAACaAADQAACAAADuBGPVBGOjBGNdBGMlBGLpBGKXBGJbBGIrAABYAACaAACKAAASAACkAAAmAACAAACYAADuBHAJBG_TBGefBGdZBGWhAAA0BGcVBGbbBGajAAA-AAHgAAEoAAFoAADCBGwVBGvdBGuXBGtZBGsbBGrhBGqjBGppBGonAAA6AABEAAG6AAHmAAA8AAEoAADCAAEqAAHkBG-dBG9hBG8ZBG7XBG6lBG5nBG4rAABOAAIkAABEAAAEAAAGAADCAAA8AAHkAAAYAADmBI1RBI0DBHpnBHMBBHHfAABEBHJZAADCBHLVAAD0AAGuBHkhBHZTBHQfAAAcBHWZBHTVAAAWBHVpAABUAAG6BHYpAABUAADwBHdZBHcVAAAeAAAQBHjdBHgfAABkBHijAABAAADqAAAyBHofBHnVAAD6AAAgAAFKBILhBH2fBHtBAAA8BH1dBHwVAAAeBH0lBHzXAABsAAAGAAAEAAEuBIEZBH5VAAAeBIDlBICdBH9BAADCBIBJBIApAACIAAEIAAA4AAEuAAAEBIKdBIJJBIIVAAAeAAGuAAA4AAAyBIzlBIeZBIXfBIQBAADCBIWdBIVrBIUjAAC0AAEKAAEEAAEuBIdJBIcrBIbBAADCAAFKAAEEAAA0BIydBIxrBIqfBIlBBIkVAACsAAAgBIpVBIojAAEaAAEKAAAgBIwJBIvVBIuBAAD0AAFKAAAgAAA0AAB6AAAyAAEwAAE8BKtTBKQBBJHfBJGDBI7nAABEBJBZBI-hAAA8BJAlAAIQAAEwBJDhAAA8BJFlAAIQAAEwAAE8BKFJBJohBJXnBJSZBJRDBJOVAAAWBJQjAABAAAEaAAE8BJWDBJVVAAAWAAGuAAE8BJdZBJcVBJbDAAAWAAE8AAEeBJndBJmVBJllBJkrBJjDAAAWAAE8AAB6AAEyAAEeAAAyBJ6nBJvZBJuDBJtVAAAWAAAgAAE8BJ5dBJ4lBJ3rBJ2DBJ1VAAAWAAAgAAE8AAB6AAEwAAAyBKEdBKDlBKCrBKBVBKADAAAWAAE8AAAgAAEEAAEwAABkBKPhBKOnBKNZBKMDBKLVAAAWAADuAAE8AADcAAA4AAA0BKsDBKrZBKmhBKbnBKWVAAAWBKaJBKZbAABeAAEoAADmBKlJBKeVAAAWBKkdBKjlBKibAACoAAEGAAAEAAEuAADmBKqJBKpVAAAWAAAgAADmAAFGAAE8BLVJBLUDBK_fBK-BBKznAABEBK9dBK8lBK3hAAA8BK7rBK6VAACsAAAQAAEEAAAOAAEuAAB8BLHZBLGhBLFnBLEVAAAeAAAQAAB4AAAcBLTdBLSlBLRrBLQBBLPjBLOhAABAAAAcAADqAAB8AAB6AAAOAAAyAAE8AAAUBusPBZrHBVKNBPvLBN8RBMFTBLeJAAAUBLgDAAE8BL2fBLvZBLkdAAAyBLmlAAAOBLorAAB6BLqBAAB8BLsjAADqBLuhAAAcAABABLxhAAAcBLznAAB4BL1VAAAQAAAeBL4BAAB8BMEnBL7dAAEuBL9lAAAOBMDhBMArAAEEBMCVAAAQAACsAAA8AABEBMjBBMIDAAE8BMKZAAFGBMQhBMNJAADmBMPVAAAgAAAWBMcnBMTJAADmBMbVBMWdAAEuBMYlAAAEBMabAAEGAACoAAAWBMiVBMfJAADmBMhbAAEoAABeAAAWBNtfBMwJBMnhAAA0BMpnAAA4BMrZAADcBMtDAAE8BMvVAADuAAAWBNOhBM9nBM0dAABkBM2lAAEwBM4rAAEEBM6VAAAgBM8DAAE8AAAWBNJZBNAdAAAyBNClAAEwBNErAAB6BNGDAAE8BNIVAAAgAAAWBNLDAAE8BNNVAAAgAAAWBNgnBNbZBNSdAAAyBNUVAAEeBNWlAAEyBNYrAAB6BNaDAAE8AAAWBNdVAAEeBNfDAAE8AAAWBNmZBNjDAAE8BNlVAAGuAAAWBNoDAAE8BNsVBNrjAAEaAABAAAAWBNvDAAE8BN7nBN2ZBN1hBN0lAAEwAAIQAAA8BN6hBN5lAAEwAAIQAAA8AABEBN-DAAE8BPKnBOphBOClAAEwBOYZBOFdAAAyBOHrAAB6BOPfBOKJAAA0BOMVAAAgBOOBAAFKAAD0BOVBBOSVAAAgBOUjAAEKAAEaBOXVAAAgAACsBOgfBObJAAA0BOdrAAEEBOfBAAFKAADCBOoBBOjdAAEuBOlrAAEEBOnjAAEKAAC0AADCBO_fBOyZBOtdAAAyBOvJAAA4BOxVAAGuAAAeBO-VBO1lAAAEBO3dAAEuBO9BBO6JAAA4BO8pAAEIAACIAADCAAAeBPJBBPCdAAEuBPIVBPFlAAAEBPHXAAAGAABsAAAeAAA8BPoBBPRhBPOfAAFKBPQVAAAgAAD6BPdTBPaZBPVdAAAyBPZfBPYjAADqAABAAABkBPcVAAAQAAAeBPnfBPiZBPhpAADwAABUBPmVBPlpAAG6AABUAAAWAAAcBPufBPtZBPsVAAGuAAD0AADCAABEBS_DBSERBQjBBP0JAADmBP2TAAAYBQYfBQHVBP6dAAHkBP8hAAA8BP-ZAADCBQAXAAAGBQClAAAEBQEnAABEBQGrAAIkAABOBQJdAAHkBQLXAAEqBQNZAADCBQPbAAEoBQRhAAA8BQTjAAHmBQVpAAG6BQXnAABEAAA6BQaZAADCBQihBQdVAAFoBQfbAAEoBQhjAAHgAAA-AAA0BRrfBRIJBQ3TBQoVAADuBQqjAACYBQsdAACABQulAAAmBQwpAACkBQyXAAASBQ0bAACKBQ2rAACaAABYBQ5VAADuBQ7dAACABQ9XAADQBQ_rAACaBRBlAACUBRDbAACKBRFjAACYBRHpAACkAABYBRaTBRLVAAIuBRNdAAHCBRPXAAASBRRjAAHiBRTrAAHIBRVlAAAmBRXbAAHEBRZpAAHGAABYBRqVBRddAAIqBRflAAAEBRhXAAAGBRjrAAIkBRlhAAIsBRnZAAImBRpnAAIoAABOAAEiBR5JBRuVAADuBRyTBRxlAAAmAACsBR0bAACKBR4jBR3lAAHeAACsAABCBR_VBR8TAAIuBR-lAAAEAAISBSDTBSCjAAHiAABCAAEiBSmfBSZJBSIBAADmBSYVBSLTAAIuBSNlAAAEBSPdAAIqBSRhAAHYBSTXAAAGBSVrAACaBSXjAACYAADoAAD0BSlTBScVAAIuBSkBBSfjAAFcBShbAAHEBSjhAAA8AAEsAAD0AAAUBS0VBSpTAAIuBSzJBSsBAADmBSudAAIqBSwlAAAEBSyXAAAGAACuAAAUBS-BBS3JAADmBS9TBS8hBS7jAAHgAAEaAAA0AAAUAAD0BUJRBTcJBTDBAADmBTRfBTGVAADuBTIpAACkBTQhBTLXAABsBTNbAACKBTPTAAAcAAAWAAAeBTTVAADuBTbpBTajBTXbAACKBTZTAAH4AAAWAABCAABGBUIBBT7fBTuVBThdAAHkBTjjAAEaBTlXAAAGBTnbAAEoBTppAAG6BTtnBTsTAAB4AAIKAABUBTwbAAEoBTypAAG6BT6ZBT5TBT2jAAHcBT4hAAAcAAAeAAAWAACeBT9bAAEoBUHZBUGjBUBTAAHcBUFVBUElAAAEAAISAAAWAAIMAACoAAAMBUrJBUYfBUNBAADmBUXVBUWbBURdAAFgBUTjAACYBUVnAAIEAABgAABIAAD0BUaBAADmBUqVBUpbBUedAAFgBUonBUnjBUmpBUjlAAAEBUlXAAAGAACuAABGAABCAABEAABIAAD0BU7fBU6VBU5bBU4BBUxjAAHmBUzdAAFgBU1pAAG6BU3XAAAGAADYAAAMAADaAAEWBVJBBVIVBVHbBVGjBVBdAAFgBVDlAAAEBVFXAAAGAACuAAIMAADaAAEWAAAMBXeLBVNDAAE8BWXRBV6BBVRTAAB8BVTZAAFGBVdhBVWfAAFKBVYJAAE2BVcnBVbVAAFIAAAWAACWBVtnBVgJAAE2BVsVBVrfBVkdAABkBVmXAAEqBVqbBVpjAAEaAABAAACoAAB0AAAWBV5VBV4pBV3bBV2jBVzfAAEaBV1JAAE2AAB0AABAAABeAABUAAAWBWMfBWLJBV-hAAA0BWAnAAA4BWCTAAAUBWEZAADcBWKVBWJpBWIjAAEaAABAAABUAAAWAAAaBWWJBWVhBWUnBWRlAAEwBWTTAAAUAAIQAABEAAA8AAAaBW5JBWaBAAE2BWmfBWdnAAA4BWlTBWghAAA0BWkZBWjjAAA-AABAAADCAAAYBW4nBW3hBW2ZBWrlAAEwBW1TBWudAAAyBWwrAAB6BW0VBWzXAAAiAACuAACsAAAYAADCAAA8AABEBXJfBXIBBXHZBW-hAAFKBXGTBXBdAAAyBXFnBXEXAAAiAACEAADGAAH2AACCAAAaBXdBBXcnBXbhBXaZBXZTBXQdAAAyBXSlAAAOBXYpBXVrAAB6BXXXAAAiAACuAABMAAH2AACCAAB0AACWAAAaBZqDBYdBBX-RBXjTAAAYBXvfBXmhAAA8BXoZAADCBXqnAABEBXuVBXtjAAEaAADqAAAQBXxJAAE2BXzZAADCBX9hBX8bBX7jBX6pBX5VAAFoAAAQAACkAAA-AADsAAA0BYAJAAE2BYMfBYLTBYKZBYFhAAA8BYHnAABEBYJjAAFcAAEKAADcAAAUBYcTBYbhBYanBYZZBYSdAAAqBYYpBYVlAAAmBYXXAAASAACuAABMAADcAAA4AAA0AAAUBY7fBYwRBYrTBYihAAAcBYknAAB4BYqjBYppBYoVAAEaAAAgAAEIAAEKBYvVBYujAAEaAADqAAAQBY6JBY5TBY0jAAIeBY4hBY3XAAASAADoAAGsAAE4AAAaBZXRBZWJBZVhBZSTBZBlAAAmBZRnBZOZBZFdAAAqBZNVBZMbBZLjBZKpAAA6AABGAABCAAIIAACsBZQdAAHCAAIGAAEgBZUlAAAoAAG4AAG2AAAaBZpJBZoTBZnhBZmnBZdlAAAmBZlVBZgdAAHCBZkZBZjXAAASAACuAAIGAACsAAEgAAG2AAE4AAAaAAAsBkNNBewLBctRBbeDBaxfBZ-JBZzTAAAUBZ1hAAA0BZ3nAAA4BZ5ZAADcBZ7VAADuBZ9dAACAAAAuBaSBBaBVAAAwBaDTAAAYBaRdBaGnAABEBaIpAABMBaKhAAA8BaMZAAAyBaOjAAFiBaQbAAHKAAA6AACcBaYTBaVVAAAQBaXdAAF-AACcBakVBabhAAAgBadnAAEeBafZAAGuBahlAAAKBajjAAEaAAC4BawdBannAABkBaphAAGIBarZAAAyBavlBauXAACuAAAAAAACAACcBbLBBa0VAAAwBa2JAAAMBbKdBa5nAAEuBa7TAAAYBa9ZAAAyBa_bAAHKBbDhBbCXAAHSAAAABbHjBbGXAAEYAAAABbJpAAHOAAA6AACcBbRVBbOJAADuBbQlAAAKAAEABbdlBbUnAAE6BbcdBbXJAACABbbrBbahAAEwAAHUAAECAACcAAACBb8nBbnfBbiJAAA4BbkTAAB4BbmVAAEeAAAWBbxTBbqJAAAUBbsVAAAQBbwhBbvlAAAOAAACAAAeBb1ZBb0lAAE6AAAmBb7VBb4hAAAgBb6lAAAKAAAmAAAWBcSTBcJfBcAJAAAUBcChAAAcBcGZBcFVAAAQAAAeBcIVAAAQAAAeBcPZBcMVAAAQBcOlAAAOAAACBcRVAAAQAACeBcmZBcdhBcafBcXJAAA0BcZlAAEwAAAmBcclAAEwAAAmBchfBcgVAAGuAAAWBclBBckVAAGuAAAWAAA8BcsVBcphAAAgBcrlAAAKAAAmAAAWBeJBBdcDBdNfBcyjAAFiBdMlBc1VAAAKBc3nAABEBc5TAAAOBc7hAAA8BdBZBc-pAADwBdArAAB6AABSBdLdBdEpAAFUBdKrBdHJAAAMBdJbAAHKAAA6AABSAAAuAAC4BdTVBdQTAAAQBdShAAAgAAAcBdbdBdalBdXTAAAOBdZnAAEuAAB4AAACAACcBd0nBdtZBdkhBdhVAAAgBdjdAAAyAACcBdoTBdnVAAAQAAAeBdsfBdrVAAGuAAAWAAAcBdzVBdwhAAAgBdylAAAKAAAoAACeBeAVBd3TAAAQBd5hAAAgBd_fBd8ZAAGuBd-lAAAKAAAmAAAcBeIfBeHZBeGTBeFjAADqAABgAAAWAACeAAD6BebfBeadBeNTAAF-BeZDBeYXBeVrBeSnAAEOBeUVAAAGAAD0BeXbAAHKAABIAAAkAAAYAAEUBelDBekdBejVBegTAAAQBeiXAAAGAAAkAAD0AAEUBevnBeuZBethBesTBerVAAAQAAD0AAAYAAA8AADCAABEBhMRBgFDBfcfBe5JBe2VAADuBe4dAACAAACcBfNBBfCVBe9hAAA8Be_lAAAKBfBjAAEaAAC4BfMdBfFnAABEBfLXBfIhAAA8BfKlAACuAAACAAAAAACcBfVVBfQXAAAGBfSlAAAKBfUjAAEaAAC4BfbdBfaXBfZlAACuAAACAAAAAACcBfsBBfjJBfgVAADuBfidAACAAACcBfnVBfmhAAFoAAA0BfrdBfqnAAHQAAA4AACcBf0JBfvVAADuBfzlBfydAACAAACcAAACBgElBf3VAAAKBgDrBgCdBgBhBgATBf_XBf-jAAEYAABCAAAAAAEiAAA0AACcAAG0AAEABgXJBgMfBgJVAADuBgLdAACAAACcBgOVAADuBgSBBgRdAACAAACcBgWlBgVdAACAAACcAAACBgnfBggVBgblAAAKBgfnBgeTAAB4AAAmAABaBgmdBglhBgkTAAAcAAAWAAAeAACcBhLBBhKjBg_VBg6pBgtXAAAGBg5TBg4ZBg3nBg2hBgzbAAA6Bg1dAAIgAACmAAA0AAA4AACSAAASBg-ZBg9lAAAKAABQAAC-BhJdBhIZBhHhBhGlBhFXAAEYAAAAAAACAAAeAACeAACcAAIMAAAMBikDBiVBBhqfBhdJBhWVBhTjAACYBhVlAAAKAAC4BhYjAACYBhclBhbrAACaAACwAAACBhlVBhglAAAKBhiXAAAGBhknAABEAADeBhplBhoTAAIQAAAUAAACBh2VBhxJBhulAAAKBhwXAAAGAACuBhzlAAAKBh1XAAAGAACuBiEJBiDdBiClBiBrBh8hAAIYBiAXBh_jAAEYAAEaAAAAAADyAAACAACcBiUdBiTlBiShBiRrBiQTBiPXBiOZBiNnAABOAAA4AADcAAAAAAAUAADyAAA0AAACAACcBidfBicXBibdBiaVAAAGAAD0AAEUAAAkBijdBiiXBihVAAAGAAD0AAAkAAEUBj8BBjdJBi2fBivVBiqrAACaBiunBitbAAIEAAC6AABcBixrAACaBi1ZBi0jAACYAACwAACMBjMVBi5lAAAKBi_dBi-ZBi9TAAIgAAAmAAC2BjLnBjKhBjJZBjITBjHjBjGXAAAGAACuAACyAAAmAAAqAAAoAABaBjcdBjblBjarBjZhBjYZBjXnBjWXBjVTAABOAAAWAAAAAAD6AACeAAAeAADyAAACAACcBj7VBjyfBjxbBjiXAAAGBjklAAAKBjwnBjvTBjuZBjthBjsjBjrpAAA6AABQAAC4AAAoAACSAAASAABaAADaBj0lAAAKBj6jBj5bBj4XAAAGAACuAAC8AAC4AAEWBkGfBkFJBkEdBkDXBkCVAAAGAAD0AAAkAAEUAAAMBkMdBkLVBkKXAAAGAAAkAAD0AAEUBqxLBocDBmtBBl2fBlDRBkolBkVTAAAOBkXhAAA8BkZnAABEBkbZAADCBkdVAAFeBkndBkgpAABMBkmrBkjJAAAMBklXAACuAAAAAABSAAAuBkwdBkrnAABEBkthAAA8BkvpAABMAABQBlCVBk7rBk0hAAA8Bk2JAAAMBk4TAAAYBk6jAAEaAAC4Bk9hAAA8BlBbBlAjAAEaAACwAACmAAACBlFJAAAMBlnlBlSdBlJTAAAOBlPrBlMnAABEBlOpAAFUAAH0BlRpAAFUAABSBlcrBlVTAAAOBlbVBlYnAABEBlapAAFYAADSAACcBlmbBlfTAAAOBllVBlkpBljjAAFaAACwAABSAACcAACKBlrdBlqpAAFUAABQBl1VBl0pBlzbBlyjBlxTAAFcAAHyAAC4AACKAABQAAACBmWRBl5JAAAMBmVlBmSdBl9nAAEuBmHrBmAhAAEwBmCTAAAOBmEZAAAyBmGVAAFeAAHYBmJTAAAOBmRbBmMhAAEwBmQpBmPVAAFeAAHYAABSAAC6BmUVAAFeAACcAACUBmYJAAAMBmslBmndBmgrBmdTAAAOBmfnAAEOAAB4BmmVBmjTAAAOBmlnAAEuAAB4AADuBmrVBmqnAAE6AABkAACcAACUBn3RBncfBnbJBnOlBmzTAAAOBm_dBm2hAAA0Bm4nAAA4Bm6ZAAAyBm8rAACaBm-pAABMAABSBnBrAACaBnNVBnMbBnFhAAA0BnHnAAA4BnJZAADcBnLjAAEaAACwAACmAACcBnQrAACaBnUdBnTpAABMAABQBnaVBnZbBnYjAAEaAACwAACmAAACAAAaBn2lBn1JBn0rBnhhAAEwBnjnAAEOBnzdBnmTAAAOBnoZAAAyBnyjBnxpBnwVBnvXBnubAABYAAIAAAFkAAHUAABGAABCAAH-AAG0AAAaAAEABoNfBoMdBoLJBn8rAACaBoKbBoFlBoATAAAOBoEXBoDZAAAyAAD8AAAkBoJjBoITAAA-AAHAAACwAABIAAAaAAEUBobdBoarBoZlBoYJBoXXBoUTAAAOBoWnAAEOAAB4AAAkAAAaAAEAAAG0AAEUBpgRBozfBokTBohhAAAcBojlAAAOAAAoBoyVBotrBoohAAGOBoqnAAEOBosjAAEaAABABoxhBowdAAGIAAHCAABwAAAWBpbBBpWVBo_nBo4rAAEOBo6lAAE6Bo-hBo9JAAEsAACUAAAoBpVJBpUrBpDhAAEsBpFTAAAUBpTjBpIZAAB6BpSbBpRlBpQdBpPpBpOXAABYAAASAABUAAAqAAAmAABeAABAAABcAACWBpalBpZhAAEwAAAeAAACBpflBpenAAE6AABEAAEABqkBBqRTBp6fBpllAAAOBp5VBpqrBppnAAEOAABaBp4jBp3pBp2bBp1nBp0ZBpxJAAA4BpzhAAA6AAAoAACMAABaAAC6AABQAACwAAACBqOVBp9dAAF-BqNnBqMhBqBlAAAOBqLZBqErAAB6BqKbBqJpBqIjAAA6AACwAABMAACmAAAqAABuAABiBqQdAAF-AACcBqjVBqiJBqdrBqWfAACaBqcdBqblBqahAAEwAAAcAAAmAAHCBqhfBqgnAAA4AABcAAHIAAH2AAAWBqsfBqrTBqqZBqpdAAAyAAEUAADCAAAYBqwTBqvdAAF-AAEUAAAYBurDBs8BBrnRBrEfBq3nAABEBq5hAAA8BrDlBrCrBq9TAAAYBrBdBrApAABMAAEIAAE0AAEEAAEyBrglBrHZAADCBrfdBrerBrPhBrMnAAHQBrOJAAIYAAA4BrdJBrcVBrTnAAHQBrbpBrabBrZjBrYXAABYAAIaAAEKAADsAADwAAAgAAA0AAGSAAGQBrmVBrlnBrkhAAFoAAGoAAEyAAACBr5fBr0lBrxJBrsrAACaBrwbBrvhAAA8AAGqAAC6BrzTAAIQAAAUBr4VBr3nAABEAAEyAAACBsrJBsiVBsTlBsOdBsLrBsAhAAIYBsKTBsJXBsIbBsHjBsGpAABYAAGkAAGsAAGmAABsAAAcBsNhAAIYAAGqBsSbBsRhAAIYAAGiAACmBshnBsgbBsfjBsepBsdhBscZBsbTAAA6AAGeAAGUAAGoAABQAAC4AAC8AAEyBsqdBsplBsorBsnhAAIYAAAgAADyAAACAACcBs7VBs6nBs5TBs4ZBs3hBs2bBs1jBs0pAAA6AACkAACYAACKAAA0AADcAAAUAAA4AADuBt-RBtffBtUVBtNrBtKlBtFdBtEJAACaAAAaBtJbBtIJAACaAAAaAACmBtMjAAEaAAC4BtTnBtSbBtRjAAEaAACwAAC6AAEEBtedBtdlBtarBtZJAACaAAAaBtcpAABMAABSAAACAACcBt9lBt8JBt7rBtydBtxhBtmZAAIiBtwpBtvjBtubBttVBtsXAABYAAIaAAGuAADsAABCAABGAAG2Bt6VBt5nBt4ZBt3hAAIiAAG2AAGQAAEgAACcAAG0AAAaAAEABuYfBuXJBuWdBuDrAACaBuVbBuUZBuTjBuSpBuRVBuQTBuPXBuOhBuNnAAA6AAEEAAGqAAAkAAE4AAD0AABSAACwAAD8AABIAAEUAAAaBuqJBupdBuorBunlBumXBuljBukpBujbBuiVAABYAAD0AABIAABGAABCAAAkAAEAAAG0AAEUAAAaAAAsCJ8LB4xNBymHBwbDBv2RBvZBBu0TAAAYBvIfBu3JAAAMBu5ZAADCBu7hAAA8Bu9nAABEBu_bAAEoBvBjAAFiBvHlBvEVAAAEBvGXAACuAABmAADKBvKZAADCBvMbAAEoBvShBvPVAAAgBvRlAAAoAAAIBvYlBvVJAAAMBvXdAAHkAAD2AAH6BvpfBvoJBvdTAAAUBvfhAAA0BvhnAAA4BvjZAADcBvllAACUBvnbAACKAAH6AACqBvvVBvsTAAAQBvuJAADuAACqBv1lBvyTAAAmBv0hAAAoAAHUAAAIBwOfBwDJBv-TBv7jAAA-Bv9lAAAmAADKBwABAAAMBwClAACUAAHuBwNVBwGTAAAQBwIZAAGuBwKlAAAEBwMhAAAgAAIiAAD4BwUTBwRVAAAQBwTlAAAmAAAIBwahBwXlAAAoBwZVAAAgAAAIAAAcBxlRBxOfBwpJBwghAAA0BwinAAA4BwkZAADcBwmTAAAUBwolAACUAAByBw5ZBw2hBwznBwudAABkBwwlAAEyBwyjAAEKAADKBw1lAAGUAADOBw4lAAGUAAByBxDhBxAnBw9TAAAcBw_VAAAgAAAWBxCbAAGmAABeBxHnBxGVAAEeAAAeBxNlBxMrBxLVAAAEAAAeAAB-AAByBxYBBxVZBxSJAADcBxUrAAFEAACaBxXbAAEoAACoBxkhBxjnBxeZBxdJAADcAACqBxglAAEyBxipAAEIAABGAABEAAA8ByDnBxyhBxtZBxqlAAEyBxsVAAAgAAAIBxvlAAEyBxxVAAAgAAAIBx6fBx3ZBx2VAAGuAAAeBx5lAAEyAAByByCBBx_ZBx-VAAGuAAAeByBlAAEyAAByAAA8ByZfByOhByLZByIVAAAgByKlAAGoAAAIByNlAAGoAADOBySZByRVAAGuAAAeByYBByXlByWjAAHeAABAAAByAADCBylBByehBydVAAAgAAD6BykVByhZAAGuByjlAAAEAAByAAAeAABEB10DB0zBBzMRByrVAAAwByzjByufAAFiBywbAAHMByyXAAHaAAAABy1bAAHMBzLlBzKXBy5fAACuBzJdBzIrBy9JAAAMBy_pAAHOBzBTAAAYBzDZAADCBzFhAAHSBzHnAAHQAAA6AACwAACcAAAAAAACBzYfBzPjAAFiBzTVBzSlAAIUAAC4BzXlBzWJAAAMAAD4AAACB0SVBzzjBzmpBzhbBzeTAAAQBzghAAAgAAAcBzjhAAAgBzlTAAAQAAAcBzoTAAAQBzsbBzrhAAAgAAAcBzylBzxdBzwhAAAgAAAcAABMAABQB0FpBz6bBz3TAAAQBz5hAAAgAAAcB0ElB0DdB0CrBz_hAAAgB0BTAAAQAAAcAACwAACmAAC4B0RlB0QrB0PdB0KTAAAQB0OXB0NhAAAgAAAcAABKAABMAABSAABQB0yjB0lpB0abB0XnAAEGB0ZTAADqAAB4B0kXB0jdB0ilB0fhAAGkB0hJAAAMAAD4AAACAACcAAAAB0xlB0wXB0vrB0udB0rTAADqB0tnAAEKAAB4AABMAABSAAAAAAACAAEaB1RRB1EfB1DJB04jAACYB06pAACkB08VAADuB1ClB0_bAACKB1BXAACuAAAAAAACAACqB1QJB1HVAADuB1PlB1KbAACKB1OXB1NjAADEAABCAAAAAAACAACqB1nfB1mVB1lJB1WjAACYB1kbB1ZpAACkB1jlB1irB1hXB1eTAAAQB1gnAAA4AAHwAAAkAABSAABQAABIAACqAAD0B1zVB1ybB1xjB1wpB1tTAAAQB1vhAAAgAAAcAABGAABCAABIAAD0B3URB21nB2CfB15JAAA4B1_hB18VAAAgB1-TAAAcAAAWB2BVAAEeAAAeB2ahB2XZB2GJAADcB2IjAAEKB2WlB2VrB2MVAAAgB2UTB2PbAADsB2TXB2SdAABOAACcAAAAAAAWAACaAAC4B2ZVAAAgAACeB20lB2lZB2eJAADcB2krB2jBB2iVAAGuAAAeAAA8AABwB2zrB2yXB2pJAADeB2xBB2wdB2vVB2ujAAEKAABAAAAeAAAqAAA8AABoAABwAAAoB3TlB3EZB25JAADcB3DfB2-hB29bAADsAABeB3CrB3BVAAGuAAAeAABcAACgB3SrB3RXB3IfAACuB3QdB3PJB3MhAAHWB3OpAADSAABUAACgAAAqAACQAABcAABaB4gBB4blB4CZB31nB3shB3bVAAAgB3djAAEKB3rfB3gbAADsB3ipAADwB3qrB3pXB3odB3nJAAA0AAD4AACcAAAAAABSAAEaB3yfB3vbAADsB3xVAAGuAAAeB30VAAGuAAAeB3_fB3-rB35VAAGuB39XB38pAADwAABUAAAAAABcB4BVAAGuAAD6B4arB4ZVB4YdB4XXB4IhAAAgB4MnB4LjAAEKAABAB4WjB4PTAAAQB4VfB4UpB4TbAABYAABeAABUAAAcAABAAACQAAAqAACeAACMB4fhB4eVAAAgAAACAAAoB4mfB4lZB4kVAAGuAAD0AADCB4wlB4vnB4uZB4thB4sjAAEKAABCAAA8AADCAABEAAEAB_vDB8KHB6PRB5SBB43JAAAMB5FfB46TAAAYB48XAAEqB4-dAAHkB5EVB5DbB5CjAAEaAABmAABqAAAGB5HXAAEqB5JdAAHkB5RbB5QVB5PjB5OrAAFwAACaAABmAAAGAABqB6OJB5pfB5clB5XTAAAUB5ZXAACuB5bVAAFuAAAGB5eTAAAUB5oVB5jdB5ipAABMAADUB5nbB5mjAAEaAADKAAD2AAAIB59lB56XB5tTAAASB5zbB5whAAAoB5yVAAFuAAHUB51hAAAoB55dB54VAAFuAAHUAAD2B58VAAFuAAAGB6NVB6EbB6DjB6ChAAEsAAH8AABCB6MdB6LjB6ITAAAUB6KZAAAqAAH6AABCAAD2AAAIAAAaB7bJB60fB6rlB6UBAAAMB6WTAAAmB6YjAAFMB6qXB6jpB6cdAAFQB6ibB6fhAAAoB6hrAAFOAADIAABIB6pbB6mhAAAoB6onAAA4AAHwAABIAABmB6tBAAAMB6zVB6yjB6xTAAA-AAHuAADKAAAIB62BAAAMB7UlB7HXB66TAAASB6-dB69hAAAoAAAcB7GbB7FpB7EVB7DhAAAoAAAcAAD0AABGAABIB7TjB7SVB7RbB7QpB7NTAAAmB7PhAAAoAAAcAABGAABIAAAGAABCB7aVB7ZXB7YTAAASAAHuAACuAAAIB71fB70BB7zXB7gTAAASB7ylB7xdB7kZAAAqB7wVB7vpB7ohAAAoB7ujB7tbB7srAABYAAHqAACKAAH4AAHoAADuAACAAAHsAADQAAAaB8JXB8IBB8HdB76TAAASB8GVB8FjB8EpB8DlB8CbB8BrAABYAACaAACKAAHsAACkAACYAADuAACAAAAaAADQB-ABB9FRB82VB8VfB8QjAAEaB8UlB8TXAACuAABmAAC4B8XJAAAMB8pbB8ojB8npB8chAAFoB8enAAFAB8mXB8ldB8klB8jrAABYAACaAACUAAICAAFmAACkAACYB81rB80dB8zlB8yXB8vhAAFoB8xnAAHQAAIEAABqAACUAACmAACaB9ElB9DXB86fAACuB88JAAAMB9CdB9BrB9AhAAHSAAHYAACaAACcAAAAAAACB9HJAAAMB9_VB9wfB9ljB9kbB9ZpB9OTAAFcB9YlB9RZAAFWB9XXB9WdB9VrAABYAAHqAACAAADQAAHsB9jlB9irB9dTAAFcB9hdB9gnAABEAAH0AACAAABSAABQAACKB9vlB9urB9tXB9sdB9rTAAIQAAH4AACAAABmAACwAAC4B9-jB99pB98bB97lB96XB95dB94rAABYAACaAACAAADQAACUAACKAACkAACYAADuB-2RB-RfB-QJB-LVB-GjAAEaB-KlB-JXAACuAABmAAC4B-PlB-OXAACuAAAAAAACAAAaB-1JB-0lB-zrB-qXB-jdB-YhAAHWB-ijB-hpB-cnAADeB-gVB-fbAABYAAIAAAHUAABGAABCB-pbB-oVB-nnAADeAAH-AACcAACmB-yVB-xbB-wjB-vhAAEsAAFkAABCAABqAAAAAAG0AAEAAAAaB_uJB_dfB_cdB_RlB_QXB_JrB--TAAISB_IbB_FpB_EVB_DjAABYAAHcAAD0B_HnAAA4AAHwAABIB_PbB_OpB_NZAAFSAAD8AABSAABIAAAkB_bVB_ajB_ZpB_YbB_XTAAA-AAHAAABIAABQAAC4AAACAAEUB_tlB_sdB_rXB_qrB_pjB_opB_nbB_mVAABYAAD0AABIAABGAABCAAG0AAAkAAEUAAEAAAAaCDnHCAgRB_9fB_4XB_1lAACuB_3hAABsAAByB_8VB_7jAAEaAABmAAAGCAXBCAEJCABXAAEqCADZAADcAACQCAGXAAEqCAWVCAVnCAUjCATZCAShCANdAAG8CARbCAQrAAFEAACaAABqAABoAACQAABmAACWAAAGCAfJCAehCAbZAADcCAdVAAEsAACeAAA8AAAaCCUJCA7fCAkhAAA0CA6VCA5jCA4pCApZAAFSCA3bCAsTAAA-CA2BCA1lCA0rCAzXCAydAABYAADAAABoAAB-AAByAAAYAACoAACIAABAAAAeCB3BCBsXCBdlCBAhAAE-CBSnCBFZCBETAAA2AAAcCBRVCBQbCBPpCBOjCBNrCBMTAAA2AAAcAAB-AABAAACIAACGAAAeCBcVCBbbCBapCBZjCBYTAAA2AAAcAABAAABUAABeAAAeCBrVCBqnCBphCBkZCBjTAAA2AAIOCBopCBnTAAA2AAIOAAC-AAByAADOAAAICB2hCB1VCB0nCBzZCBylAAE-AACuAACQAABWAAAGAABoCCThCCSnCCRZCCGlCCFjCCEbCCDVCCCpCCBTAAA6AAAYAABGAAD0AABIAABCCCQVCCPTCCOjCCNpCCMbAAA6AABIAABGAABCAAAYAAAIAADCAABEAAA8CDMfCDLVCDKZCDJXCDIBCC7nCC6TCC5dCCuhCCnlCCgrAABOCCmbCCljCCkpAAA6AADWAADIAACKCCtjCCspCCrbAAA6AACKAADUAADKCC4jCC3pCC2bCC1lCC0rAABYAAB-AAByAACKAACIAABAAACAAAH2CDHdCDGlCDFjCDEpCDDbCDCrAABYAADMAABeAABUAABgAADOAACAAAAaAADQAACCAADuCDmBCDlnCDkXCDjVCDiZCDhhCDgdCDfTCDerCDXlAABOCDdjCDcpCDbbAAA6AACKAACkAACYAACaAAH2AACAAAB0AACCAADuAADQAACWAAAaCFrRCFglCD_fCDsXAACuCD-VCD7rCDyJCDxTAAAUAAASCD2dCD1jAAEaAABmCD6bCD5jAAEaAABmAABqCD9jAAEaAABmAAAACEjJCEgrCEZVCESXCEFnAADeCERdCEQBCEJhAAEsCEPjCEOpCENbAABYAABeAABUAABAAABEAABiCEYbCEXjCEWZAADcAACQAABmAABqCEfXCEedCEdhAAHWAAAeAACcAAAACEiZAADcAACMCFfBCFerCFRVCFQnCFDXCE2dCE1jCE0pCEtbAABYCEzTCEyZCExhAABOAAB0AACoAAHEAACkAACYCFCbCFBjCFAZCE_hCE-TCE9pAAA6AACkAAHCAAB0AAAqAACYAACmCFPjCFObCFNZCFMhCFLTCFKpAAA6AACkAAASAABoAACQAABqAABmAACWCFddCFcXCFbhCFanCFZTCFYZAABOAACeAAAWAACWAAAeAAAAAACcAACaAAAaCFqVCFpjCFkfAAEaCFoJCFnhAAEsAAAoAACUAAC4AAACCJVBCI6VCHtJCHcrCHJlCG0dCGfXCGAfCF9jCF2TAAA-CF8bCF5pAABYCF7hAAA0AACIAAHECF_hAAA0AABACGWjCGNbCGEpAABYCGMTCGLZCGKhCGJnAABOAABUAACIAAC-AAHGCGVTCGUZCGThCGSnAABOAABeAACGAACoAAHECGehCGdTCGcZCGbnAABOAABgAAC0AAHiAABACGlfCGkjCGjTAAA-AAASAABmCGzhCGyZCGxTCGwjCGvnCGubCGtpAAA6AABKAABqAABWAABmAAASAACQAABoCHIbCG7fCG6ZCG5TAAISAAHCAAAqCHHjCHGZCHFnCHEhCHDTCHCpAAA6AABMAAHCAABuAABiAAAqAACyAACmCHbjCHOfCHNTAAA-AAAmCHabCHZpCHYTCHXhCHWnCHVZAAA6AAC2AABaAAAoAAAmAABQAAC8AAC4CHsjCHrbCHqpCHpZCHifAAFSCHohCHnnCHmTAAA6AAHIAABcAABwAACMAABSAAC6AACwCIpfCIarCIJlCIIdCIHXCIGTCIFZCH-hCH3nAABOCH9bCH8jCH7pAABYAABUAABgAABeCIEjCIDbCICpAABYAACIAACKAABAAACCAAH2AADQAACACIZTCIYjCIXdCIWZCIVhCIUnCITpCISbAAA6AACKAABQAABaAAAoAACCAACAAAC4AAAmCIoZCInjCImbCIlpCIkTCIjhCIinAAA6AABcAABwAAH2AABSAACKAACwAACCCI5lCI4dCI3rCI2XCI1TCI0nCIzZCIyhAABOAAB0AACCAACWAAH2AADQAACaAACAAACUCJUlCJTJCJSdCJNrCJMXCJDfCJCTAAISAAAWCJLTCJKhCJJZCJInAABOAAD6AACeAAAeAAAWAAAACJRfCJQhAAA0AAAeAADyAACcAADuAAACCJpfCJoJCJnZCJglCJfXCJebCJdTAAISAAAYAABIAAAkCJmVCJlTCJkjAAA-AAC4AAAYAAACAADCAAAaCJ7JCJ6VCJ5dCJ4lCJ3rCJ2XCJ1jCJ0pCJzbAABYAABIAABGAABCAAAkAAG0AAEAAAEUAAD0AAAaCWqDCOPNCK0HCKZTCKORCKDBAAAYCKJfCKGVAAIuCKIlAAAmAAAICKLVAAIuCKNlAAAmAAAICKQVAAIuCKUfCKTlAAAmAAAICKYhCKXlAAAmAAAIAAGyCKpRCKgBCKdZAADCCKfbAAEoAAF4CKoVCKlfCKklAAAEAAAOCKnlAAAEAAAOAAFyCKvfCKuVCKtlAAAEAAAOAAFyCKzhCKylAAAoAAAOAAAcCNCBCLFRCK4TAAAYCLEVCLDjCK8fAAEaCLCbCK_JAACKCLBnAAFAAAA4AAGCAAGGAAFyCLhfCLcVCLVjCLKTAAFcCLUbCLPpCLOJAACYAAAUCLTlCLSJAACYAAAUAAAOAAGCCLblCLarCLZTAAIQAAGGAACwAAC4CLglCLfTAAIQAAFyAAACCMxVCMgTCMPpCL-jCLvbCLoJAAIWCLuhCLtnCLsZAAA6AADcAAA4AAA0CL9nCL8hCL7ZCL6dCL5XCL4rCL3lAABOAAC8AAC6AABqAACmAAF4AAGMAAEQCMOlCMNrCMMdCMDJAAIWCMLhCMKnCMJZCMIXAABOAABmAADcAAA4AAA0AACyAACwAAC4CMflCMerCMddCMUJAAIWCMcZCMbhCManCMZXAABOAABKAAA4AAA0AADcAABMAABSAABQCMwlCMvrCMudCMtJCMsXCMrbCMqjCMppAABYAAGAAAGGAAGCAAAiAAAUAAF-AAGEAAAOCNBlCNATCM_rCM-dCM9XCM8hCM7ZCM6nAABOAAEcAAGwAAGyAAAAAACcAADyAAFyAAACCNkRCNTfCNSJCNHjAACYCNJpAACkCNRlCNQrCNNVAADuCNPXAACuAAAAAABSAABQAACqCNjlCNiJCNhrCNYVAADuCNgdCNfhCNeXCNdpAADSAABGAAAAAAFKAACcAAG0AACqAAEACN6fCN5TCN4ZCN3VCN2JCNrjAACYCN1rCN0XCNzlCNydCNxhAAHYAAF0AAEUAAC4AAAkAACwAACqAAD0AAFGAAB8COOlCONdCOMrCOLXCOKJCOJVCOITCOHbCOGjCOFpAABYAABGAABCAABIAAB8AAD0AACqAAAkAAG0AAEUAAEACRjHCQeTCO7RCOUBAAAYCOgfCOXhAAAcCOZnAAB4COfjCOepCOdVAAEaAAAgAAEIAAEKCO6hCO5nCOwZCOllAAAmCOvVCOujCOpdAAAqCOtbCOspAAA6AABGAAD2AABCAAAICOylAAAmCO4VCO3pCO2dAAHCAAAyAABGAAAIAAEgAAG2CP7fCPuJCPhhCPenCPPZCPCBAAA8CPEXAAASCPOVCPNjCPMbCPJlAAAmCPLpAAA6AADUAABIAABmAAAGCPdVCPcbCPTlAAAmCPbpCPajCPXBAAA8CPZdAAHCAAAyAADKAADUAADsAAGuCPglAAAmAAE6CPtjCPsVCPrpCPobCPnlAAAmAAEwCPqdAAHCAAD2AAGKAAAgAAF0CP6ZCPzhCPyBAAA8AAAaCP5VCP4jCP3dAAAqAACAAAF0AAAgAADcCQVJCQKhCQHnCQEZCQBlAAAmCQDXAAASAACuCQGlAAAmAAF6CQJlAAAmAAE6CQUVCQTjCQSpCQRbCQQdAAHCAAGIAAGMAAGKAAF0AAAgCQdhCQcnCQbZCQaXAAASAADQAADcAAA4AAA0CQ2RCQ1VCQ0jCQzbCQmBCQldAAHkAAF-CQofAAEaCQypCQxlCQwJCQvdCQuhAAAoAAG2AAF-AAAaAAAOAABGAAGCAADqAAAQCRiJCRVfCRUVCRTbCRSjCRLpCRKlCRJdCRIBCRBZAAAqCRDhAAAoCRHrCRGXAABYAAAiAAB6AAE4AAF-AAAOCRRnCRQhCRPBAAA8AAE4AAGKAAEIAADqAAGCAAAQCRhVCRgjCRfpCRebCRdlCRchAAAoAAAcAAAOAAGCAAGAAADqAAAQAAAUCUNBCTuVCTDnCRsRCRpTAAAYCRrbAAFAAAGCCRufAABECS0TCSjZCSShCSJjCSAbCR1pAAA6CR_rCR-lCR9JCR8XCR7dAABOAABMAABKAACkAABQAABSCSIdCSHrCSGlCSFXAABOAABqAAC8AAC6AACmCSRlCSQrCSPdCSOXAABOAABmAACyAACwAAC4CSijCShbCSgpCSfJCSelCSddCScrCSbXAABYAABsAAGOAAGIAAEwAAA0AAGKAAGMAAF0CSzpCSyjCSxbCSwJCSvlCSudCStrCSsXAABYAAIaAAB6AAAyAAF6AADcAADsAAF8AADwCTClCTBjCTAbCS_pCS-rCS9dCS8XAABYAAAiAAF-AAGEAAGAAAGCAADqAAAOCTtjCTsbCTrpCTUfCTJRAAEaCTTlCTSdCTRrCTOTAAFcCTQXAABYAAAiAAEEAAEuAAEyCTiRCThlCTgdCTfrCTaXAABYCTeJCTdTAAAYAAAiAAA4AAEEAAEuAAEyCTqlCTpdCTorCTnXAABYAAIcAAEEAABkAAEyAAEIAAEGAAEKCUMlCULdCT2RCT1hCT0XAAHSAAAAAAAgCT8fCT7ZCT6TAAIQAAAQAAGuCUKrCUJJCUIXCUHTCUGZCUFhCUEnAABOAAEcAAAgAAGuAAAQAAAAAADuAADyAACcAAACCVZRCUefCUXVCUSjAAEaCUWnCUVTAAB4AADqAAEKCUdlCUcdCUbXAACuAAAAAACcAAACCVYlCVXrCVWJCVFdCVEhCVDjCU6bCU5pCUwVCUpXAABYCUvTCUuZCUtnAAA6AAEgAAIaAAAiCU4XCU3TCU2ZCU1nAABOAAEgAAGuAAAQAAAAAABGCVCnCVBZCVATCU_XAABOAABqAAGCAADsAAEGAABCAAFKCVVbCVUVCVTjCVSnCVRpCVQTCVPZCVOhAAA6AAFKAAAyAAF-AABGAAEgAABCAACcAACmAAAaAAG0AAEACWXfCWWTCWVZCWUVCWTbCWEjCWDJCV2pCVtnCVkhAAA6CVsXCVrdCVqlCVprAABYAAGOAAEwAAEUAAAkCV1dCV0lCVzrCVyXAABYAAAkAAEEAAEyAAEUCWCnCWBhCWArCV_XCV-dCV9lAABOAABQAAEUAAAkAABSAAGKAAEIAAAaCWSXCWRlCWQrCWPJCWOnCWNhCWMdAABOAAEUAAF0AAEKAAAaAACwAAC4AAAkAABIAAD0AAFGAAB8CWpTCWoJCWnhCWmZCWlnCWkVCWjbCWijCWhpAAA6AABGAABCAABIAAD0AAEgAAFGAAFKAAAaAAB8AADg"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 5, 9), (1, 5, 10), (1, 6, 9), (1, 6, 10), (2, 4, 7), (2, 4, 8), (2, 5, 9), (2, 5, 10), (2, 6, 9), (2, 6, 10), (3, 4, 7), (3, 4, 8), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model16661
