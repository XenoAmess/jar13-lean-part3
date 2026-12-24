module

public import FiniteTopologyR865ElevenRoofFourMixedModel03555MaskWindow006
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_005075 : MaskForcesClause (m := 21) fixedMasks 4 8 := by
  exact mask_tree_join 0 forces_005076 forces_006779
theorem forces_008306 : MaskForcesClause (m := 21) fixedMasks 66048 12 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 5 (.pivot 10 (.leaf 22) (.pivot 8 (.pivot 15 (.leaf 35) (.pivot 14 (.pivot 7 (.leaf 13) (.pivot 0 (.pivot 1 (.leaf 112) (.pivot 6 (.pivot 18 (.leaf 223) (.leaf 47)) (.pivot 17 (.leaf 50) (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 47)) (.leaf 83))))) (.pivot 18 (.pivot 6 (.leaf 223) (.pivot 11 (.leaf 36) (.leaf 19))) (.leaf 37)))) (.pivot 0 (.pivot 6 (.pivot 17 (.leaf 50) (.pivot 11 (.leaf 28) (.pivot 1 (.pivot 12 (.leaf 10) (.pivot 7 (.leaf 3) (.leaf 94))) (.leaf 83)))) (.pivot 1 (.pivot 17 (.leaf 50) (.pivot 7 (.leaf 3) (.leaf 94))) (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 47)) (.pivot 7 (.pivot 17 (.leaf 50) (.leaf 83)) (.leaf 102))))) (.pivot 18 (.pivot 6 (.leaf 223) (.pivot 11 (.leaf 36) (.pivot 7 (.pivot 17 (.leaf 50) (.leaf 87)) (.leaf 19)))) (.leaf 98))))) (.pivot 7 (.pivot 14 (.leaf 13) (.pivot 15 (.pivot 1 (.pivot 0 (.leaf 113) (.pivot 6 (.pivot 18 (.leaf 223) (.leaf 98)) (.pivot 17 (.leaf 50) (.pivot 18 (.pivot 11 (.leaf 36) (.leaf 87)) (.leaf 96))))) (.pivot 11 (.pivot 6 (.leaf 28) (.pivot 18 (.leaf 36) (.leaf 86))) (.leaf 7))) (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 58)) (.pivot 17 (.leaf 50) (.leaf 42))))) (.pivot 18 (.pivot 17 (.leaf 50) (.pivot 11 (.leaf 36) (.pivot 15 (.pivot 0 (.pivot 1 (.pivot 6 (.leaf 223) (.pivot 14 (.leaf 29) (.leaf 94))) (.leaf 7)) (.leaf 19)) (.leaf 42)))) (.pivot 0 (.pivot 1 (.pivot 15 (.pivot 6 (.pivot 12 (.leaf 10) (.pivot 11 (.leaf 28) (.pivot 14 (.leaf 29) (.leaf 93)))) (.pivot 14 (.leaf 29) (.pivot 17 (.leaf 50) (.leaf 94)))) (.leaf 58)) (.leaf 86)) (.leaf 37)))))) (.pivot 6 (.pivot 18 (.leaf 223) (.pivot 8 (.pivot 15 (.leaf 35) (.pivot 0 (.pivot 1 (.pivot 14 (.leaf 112) (.pivot 11 (.leaf 28) (.pivot 7 (.leaf 3) (.leaf 93)))) (.leaf 47)) (.pivot 7 (.pivot 14 (.leaf 13) (.leaf 98)) (.pivot 11 (.leaf 28) (.leaf 153))))) (.pivot 11 (.leaf 28) (.pivot 1 (.pivot 15 (.pivot 0 (.pivot 7 (.leaf 113) (.pivot 14 (.leaf 29) (.leaf 93))) (.pivot 7 (.pivot 14 (.leaf 13) (.leaf 98)) (.leaf 153))) (.leaf 73)) (.leaf 68))))) (.pivot 10 (.pivot 17 (.leaf 76) (.pivot 15 (.pivot 18 (.leaf 244) (.leaf 38)) (.pivot 1 (.pivot 0 (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 38)) (.leaf 2)) (.pivot 14 (.pivot 7 (.leaf 13) (.pivot 8 (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 38)) (.leaf 2)) (.leaf 216))) (.leaf 215))) (.leaf 60)))) (.pivot 8 (.pivot 0 (.pivot 15 (.leaf 35) (.pivot 1 (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 203)) (.leaf 1)) (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 47)) (.leaf 1)))) (.pivot 7 (.pivot 14 (.leaf 13) (.pivot 18 (.pivot 11 (.leaf 36) (.leaf 1)) (.leaf 98))) (.leaf 18))) (.pivot 1 (.pivot 0 (.pivot 15 (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 203)) (.leaf 1)) (.pivot 18 (.pivot 11 (.leaf 36) (.leaf 1)) (.leaf 58))) (.pivot 7 (.pivot 14 (.leaf 13) (.pivot 15 (.pivot 18 (.pivot 11 (.leaf 36) (.leaf 1)) (.leaf 98)) (.leaf 108))) (.leaf 18))) (.leaf 79)))))) (.pivot 0 (.pivot 1 (.pivot 10 (.pivot 15 (.pivot 8 (.leaf 35) (.pivot 7 (.leaf 113) (.pivot 6 (.pivot 5 (.pivot 18 (.leaf 203) (.pivot 11 (.leaf 1) (.pivot 13 (.leaf 119) (.pivot 14 (.leaf 29) (.leaf 93))))) (.pivot 18 (.leaf 244) (.pivot 17 (.leaf 76) (.leaf 120)))) (.leaf 89)))) (.pivot 17 (.leaf 76) (.pivot 11 (.pivot 18 (.leaf 36) (.pivot 5 (.pivot 6 (.leaf 1) (.leaf 89)) (.leaf 120))) (.pivot 5 (.pivot 8 (.pivot 6 (.pivot 18 (.leaf 203) (.pivot 7 (.leaf 3) (.pivot 13 (.leaf 119) (.pivot 14 (.leaf 112) (.leaf 93))))) (.leaf 89)) (.leaf 72)) (.leaf 5))))) (.pivot 5 (.pivot 15 (.pivot 7 (.leaf 113) (.pivot 6 (.pivot 8 (.leaf 35) (.pivot 14 (.leaf 29) (.pivot 17 (.pivot 11 (.leaf 2) (.pivot 18 (.leaf 38) (.leaf 93))) (.leaf 94)))) (.leaf 89))) (.pivot 8 (.pivot 6 (.pivot 14 (.leaf 112) (.pivot 7 (.leaf 3) (.pivot 17 (.pivot 11 (.leaf 2) (.pivot 18 (.leaf 38) (.leaf 93))) (.leaf 94)))) (.leaf 89)) (.pivot 17 (.pivot 6 (.pivot 18 (.leaf 38) (.leaf 58)) (.leaf 89)) (.leaf 42)))) (.pivot 6 (.pivot 15 (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 202)) (.leaf 0)) (.pivot 8 (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 202)) (.leaf 0)) (.pivot 18 (.pivot 11 (.leaf 36) (.leaf 0)) (.leaf 58)))) (.leaf 89)))) (.pivot 8 (.pivot 15 (.leaf 35) (.pivot 5 (.pivot 6 (.pivot 18 (.pivot 10 (.leaf 203) (.pivot 11 (.leaf 36) (.pivot 17 (.leaf 38) (.leaf 83)))) (.leaf 47)) (.leaf 89)) (.pivot 6 (.pivot 18 (.pivot 11 (.leaf 36) (.pivot 17 (.pivot 10 (.leaf 76) (.leaf 0)) (.leaf 5))) (.leaf 47)) (.leaf 89)))) (.pivot 10 (.pivot 11 (.pivot 6 (.pivot 5 (.leaf 1) (.pivot 18 (.leaf 36) (.pivot 17 (.leaf 76) (.leaf 120)))) (.leaf 89)) (.leaf 68)) (.pivot 5 (.pivot 11 (.pivot 18 (.leaf 36) (.leaf 86)) (.leaf 7)) (.leaf 128))))) (.pivot 7 (.pivot 14 (.leaf 13) (.pivot 18 (.pivot 11 (.leaf 36) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 203) (.pivot 8 (.pivot 17 (.leaf 38) (.leaf 87)) (.pivot 15 (.pivot 1 (.pivot 17 (.leaf 38) (.leaf 87)) (.leaf 7)) (.leaf 106)))) (.leaf 89)) (.pivot 17 (.pivot 10 (.leaf 76) (.leaf 0)) (.leaf 5)))) (.leaf 98))) (.pivot 11 (.pivot 18 (.leaf 36) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 1) (.leaf 37)) (.leaf 89)) (.pivot 10 (.pivot 17 (.leaf 76) (.leaf 120)) (.leaf 30)))) (.leaf 153))))) 66048 12 (by decide +kernel)
theorem forces_008754 : MaskForcesClause (m := 21) fixedMasks 528 65548 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 18 (.pivot 11 (.leaf 28) (.pivot 17 (.pivot 5 (.leaf 38) (.pivot 8 (.pivot 15 (.leaf 124) (.pivot 14 (.pivot 7 (.leaf 135) (.pivot 0 (.pivot 1 (.leaf 241) (.leaf 16)) (.leaf 153))) (.pivot 7 (.pivot 0 (.pivot 1 (.leaf 3) (.leaf 16)) (.leaf 95)) (.leaf 159)))) (.pivot 7 (.pivot 1 (.pivot 15 (.pivot 0 (.leaf 240) (.pivot 14 (.leaf 135) (.leaf 95))) (.leaf 157)) (.leaf 68)) (.pivot 0 (.pivot 1 (.pivot 15 (.pivot 14 (.leaf 29) (.leaf 159)) (.leaf 157)) (.leaf 68)) (.leaf 153))))) (.leaf 199))) (.leaf 193)) (.pivot 5 (.pivot 8 (.pivot 15 (.pivot 17 (.leaf 125) (.pivot 18 (.pivot 11 (.leaf 73) (.leaf 199)) (.leaf 52))) (.pivot 1 (.pivot 0 (.pivot 14 (.pivot 17 (.leaf 235) (.pivot 18 (.pivot 11 (.leaf 118) (.leaf 199)) (.leaf 52))) (.pivot 7 (.leaf 3) (.pivot 18 (.pivot 10 (.leaf 22) (.pivot 17 (.pivot 13 (.leaf 49) (.leaf 158)) (.leaf 94))) (.leaf 193)))) (.pivot 14 (.pivot 7 (.pivot 17 (.leaf 136) (.pivot 18 (.pivot 11 (.leaf 93) (.leaf 199)) (.leaf 52))) (.pivot 18 (.pivot 10 (.leaf 22) (.pivot 11 (.pivot 13 (.pivot 17 (.leaf 49) (.leaf 191)) (.leaf 34)) (.leaf 19))) (.leaf 193))) (.leaf 95))) (.leaf 16))) (.pivot 15 (.pivot 1 (.pivot 0 (.pivot 7 (.pivot 17 (.leaf 236) (.pivot 18 (.pivot 11 (.leaf 75) (.leaf 199)) (.leaf 52))) (.pivot 14 (.leaf 29) (.pivot 18 (.pivot 10 (.leaf 22) (.pivot 17 (.pivot 13 (.leaf 49) (.leaf 158)) (.leaf 94))) (.leaf 193)))) (.pivot 14 (.pivot 7 (.pivot 17 (.leaf 136) (.pivot 18 (.pivot 11 (.leaf 93) (.leaf 199)) (.leaf 52))) (.pivot 18 (.pivot 10 (.leaf 22) (.pivot 11 (.pivot 13 (.pivot 17 (.leaf 49) (.leaf 191)) (.leaf 34)) (.leaf 19))) (.leaf 193))) (.leaf 95))) (.pivot 11 (.pivot 14 (.pivot 18 (.pivot 7 (.leaf 93) (.pivot 13 (.pivot 10 (.leaf 22) (.pivot 17 (.leaf 49) (.leaf 190))) (.leaf 41))) (.leaf 193)) (.pivot 7 (.pivot 18 (.pivot 20 (.pivot 10 (.leaf 22) (.pivot 17 (.pivot 13 (.leaf 49) (.leaf 41)) (.leaf 190))) (.leaf 151)) (.leaf 193)) (.leaf 103))) (.leaf 68))) (.pivot 1 (.pivot 0 (.pivot 17 (.pivot 18 (.pivot 13 (.leaf 49) (.leaf 156)) (.leaf 193)) (.pivot 11 (.pivot 10 (.leaf 22) (.leaf 42)) (.leaf 72))) (.pivot 7 (.pivot 14 (.pivot 17 (.leaf 136) (.pivot 11 (.pivot 18 (.leaf 93) (.leaf 52)) (.leaf 72))) (.leaf 95)) (.leaf 88))) (.leaf 16)))) (.pivot 17 (.pivot 8 (.pivot 15 (.pivot 10 (.leaf 42) (.pivot 7 (.pivot 11 (.leaf 72) (.leaf 1)) (.pivot 0 (.pivot 11 (.leaf 72) (.leaf 1)) (.leaf 18)))) (.pivot 1 (.pivot 0 (.pivot 10 (.pivot 14 (.leaf 92) (.pivot 7 (.leaf 3) (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 193)) (.leaf 158)) (.leaf 159)) (.leaf 161)) (.leaf 162)))) (.pivot 7 (.leaf 3) (.pivot 14 (.pivot 18 (.pivot 11 (.leaf 118) (.leaf 1)) (.leaf 193)) (.leaf 212)))) (.pivot 7 (.pivot 14 (.pivot 10 (.leaf 94) (.pivot 18 (.pivot 11 (.leaf 93) (.leaf 1)) (.leaf 193))) (.leaf 95)) (.pivot 14 (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 193)) (.leaf 34)) (.leaf 153)) (.leaf 161)) (.leaf 164)) (.leaf 18)) (.leaf 95)))) (.leaf 16))) (.pivot 15 (.pivot 1 (.pivot 0 (.pivot 7 (.pivot 10 (.leaf 43) (.pivot 11 (.leaf 74) (.leaf 1))) (.pivot 14 (.leaf 29) (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 193)) (.leaf 158)) (.leaf 159)) (.leaf 161)) (.leaf 162)) (.leaf 212)))) (.pivot 7 (.pivot 14 (.pivot 10 (.leaf 94) (.pivot 18 (.pivot 11 (.leaf 93) (.leaf 1)) (.leaf 193))) (.leaf 95)) (.pivot 14 (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 193)) (.leaf 34)) (.leaf 153)) (.leaf 161)) (.leaf 164)) (.leaf 18)) (.leaf 95)))) (.pivot 7 (.pivot 10 (.pivot 20 (.pivot 14 (.leaf 94) (.pivot 18 (.pivot 13 (.pivot 19 (.pivot 11 (.pivot 12 (.leaf 65) (.leaf 66)) (.leaf 68)) (.leaf 161)) (.leaf 41)) (.leaf 193))) (.leaf 151)) (.leaf 79)) (.pivot 14 (.pivot 10 (.pivot 12 (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 193)) (.leaf 161)) (.leaf 41)) (.leaf 68)) (.leaf 66)) (.leaf 79)) (.leaf 103)))) (.pivot 1 (.pivot 0 (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 7 (.pivot 18 (.pivot 14 (.leaf 93) (.pivot 13 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 156))) (.leaf 193)) (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 193)) (.leaf 156))) (.leaf 157)) (.leaf 161)) (.leaf 163)) (.leaf 211)) (.pivot 7 (.pivot 14 (.pivot 10 (.leaf 94) (.leaf 211)) (.leaf 95)) (.leaf 88))) (.leaf 16)))) (.leaf 213)))) 528 65548 (by decide +kernel)
theorem forces_009143 : MaskForcesClause (m := 21) fixedMasks 512 65564 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 6 (.pivot 18 (.pivot 11 (.pivot 10 (.leaf 1) (.pivot 17 (.leaf 2) (.pivot 8 (.pivot 7 (.pivot 14 (.leaf 93) (.pivot 20 (.pivot 0 (.pivot 1 (.leaf 3) (.pivot 15 (.leaf 73) (.leaf 16))) (.leaf 95)) (.leaf 151))) (.pivot 0 (.pivot 14 (.pivot 1 (.leaf 118) (.pivot 15 (.leaf 73) (.leaf 16))) (.leaf 94)) (.leaf 191))) (.pivot 15 (.pivot 1 (.pivot 0 (.pivot 7 (.leaf 75) (.pivot 14 (.leaf 29) (.leaf 94))) (.pivot 7 (.pivot 14 (.leaf 93) (.leaf 95)) (.leaf 191))) (.leaf 190)) (.leaf 42))))) (.pivot 8 (.pivot 17 (.leaf 38) (.leaf 199)) (.pivot 1 (.pivot 15 (.pivot 0 (.pivot 10 (.leaf 203) (.pivot 17 (.leaf 38) (.leaf 199))) (.pivot 7 (.pivot 17 (.leaf 38) (.leaf 199)) (.leaf 153))) (.leaf 157)) (.leaf 68)))) (.leaf 193)) (.leaf 89)) (.pivot 6 (.pivot 17 (.pivot 15 (.pivot 10 (.pivot 8 (.leaf 42) (.pivot 1 (.pivot 0 (.pivot 7 (.leaf 43) (.pivot 14 (.leaf 29) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 150)) (.leaf 193)) (.leaf 158)) (.leaf 111)) (.leaf 159)))) (.pivot 14 (.pivot 7 (.leaf 94) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 150)) (.leaf 193)) (.leaf 34)) (.leaf 152)) (.leaf 153))) (.leaf 95))) (.pivot 14 (.pivot 7 (.leaf 94) (.pivot 0 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 150)) (.leaf 193)) (.leaf 41)) (.leaf 155)) (.leaf 68)) (.leaf 3))) (.pivot 7 (.pivot 0 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 150)) (.leaf 193)) (.leaf 41)) (.leaf 155)) (.leaf 68)) (.leaf 95)) (.leaf 103))))) (.pivot 18 (.pivot 11 (.pivot 8 (.leaf 72) (.pivot 1 (.pivot 0 (.pivot 7 (.leaf 74) (.pivot 14 (.leaf 29) (.leaf 130))) (.pivot 7 (.pivot 14 (.leaf 93) (.leaf 95)) (.leaf 30))) (.leaf 128))) (.leaf 0)) (.leaf 193))) (.pivot 1 (.pivot 0 (.pivot 8 (.pivot 10 (.pivot 14 (.leaf 92) (.pivot 7 (.leaf 3) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 150)) (.leaf 193)) (.leaf 158)) (.leaf 111)) (.leaf 159)))) (.pivot 18 (.pivot 7 (.leaf 3) (.pivot 14 (.pivot 11 (.leaf 118) (.leaf 0)) (.leaf 130))) (.leaf 193))) (.pivot 10 (.pivot 11 (.pivot 7 (.pivot 18 (.pivot 14 (.leaf 93) (.pivot 12 (.pivot 13 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 150)) (.leaf 156)) (.leaf 85))) (.leaf 193)) (.pivot 14 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 150)) (.leaf 193)) (.leaf 156)) (.leaf 85)) (.leaf 11))) (.leaf 157)) (.leaf 131))) (.pivot 7 (.pivot 14 (.pivot 10 (.leaf 94) (.pivot 18 (.pivot 8 (.pivot 11 (.leaf 93) (.leaf 0)) (.leaf 131)) (.leaf 193))) (.leaf 95)) (.pivot 14 (.pivot 8 (.pivot 10 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 151)) (.leaf 150)) (.leaf 193)) (.leaf 34)) (.leaf 152)) (.leaf 153)) (.leaf 30)) (.leaf 88)) (.leaf 95)))) (.leaf 16))) (.leaf 50)) (.leaf 89))) 512 65564 (by decide +kernel)
theorem forces_008753 : MaskForcesClause (m := 21) fixedMasks 512 65548 := by
  exact mask_tree_join 4 forces_008754 forces_009143

#print axioms forces_005075
#print axioms forces_008306
#print axioms forces_008754
#print axioms forces_009143
#print axioms forces_008753

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008305 : MaskForcesClause (m := 21) fixedMasks 512 12 := by
  exact mask_tree_join 16 forces_008306 forces_008753
theorem forces_009401 : MaskForcesClause (m := 21) fixedMasks 65536 524 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 18 (.pivot 6 (.leaf 223) (.pivot 5 (.pivot 8 (.pivot 15 (.pivot 10 (.leaf 58) (.pivot 11 (.leaf 73) (.leaf 26))) (.pivot 7 (.pivot 14 (.pivot 10 (.leaf 130) (.pivot 11 (.leaf 93) (.leaf 26))) (.pivot 10 (.leaf 227) (.pivot 11 (.pivot 0 (.pivot 1 (.leaf 3) (.pivot 17 (.leaf 50) (.leaf 82))) (.pivot 17 (.leaf 50) (.leaf 110))) (.leaf 26)))) (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 227) (.pivot 11 (.pivot 14 (.leaf 118) (.pivot 17 (.leaf 50) (.leaf 94))) (.leaf 26))) (.pivot 14 (.pivot 10 (.leaf 227) (.pivot 11 (.pivot 17 (.leaf 50) (.leaf 82)) (.leaf 26))) (.leaf 12))) (.leaf 27)))) (.pivot 1 (.pivot 0 (.pivot 15 (.pivot 7 (.pivot 10 (.leaf 59) (.pivot 11 (.leaf 75) (.leaf 26))) (.pivot 10 (.leaf 227) (.pivot 11 (.pivot 14 (.leaf 29) (.pivot 17 (.leaf 50) (.leaf 94))) (.leaf 26)))) (.pivot 10 (.leaf 227) (.pivot 17 (.leaf 50) (.leaf 42)))) (.pivot 7 (.pivot 14 (.pivot 10 (.leaf 130) (.pivot 11 (.leaf 93) (.leaf 26))) (.pivot 15 (.pivot 10 (.leaf 227) (.pivot 11 (.pivot 17 (.leaf 50) (.leaf 110)) (.leaf 26))) (.leaf 139))) (.leaf 27))) (.leaf 6))) (.pivot 8 (.pivot 10 (.pivot 15 (.leaf 58) (.pivot 7 (.pivot 1 (.pivot 12 (.pivot 11 (.pivot 14 (.leaf 93) (.pivot 0 (.leaf 3) (.pivot 19 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 65) (.leaf 149)) (.leaf 215)) (.leaf 24)) (.leaf 167)))) (.leaf 145)) (.leaf 160)) (.pivot 17 (.pivot 20 (.pivot 14 (.leaf 94) (.pivot 13 (.pivot 19 (.pivot 11 (.pivot 12 (.leaf 65) (.leaf 160)) (.leaf 145)) (.leaf 64)) (.leaf 24))) (.leaf 62)) (.leaf 60))) (.pivot 0 (.pivot 1 (.pivot 12 (.pivot 14 (.pivot 11 (.leaf 118) (.leaf 145)) (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 65) (.leaf 146)) (.leaf 228)) (.leaf 24)) (.leaf 145)) (.leaf 166))) (.leaf 160)) (.pivot 14 (.pivot 12 (.pivot 11 (.pivot 19 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 65) (.leaf 62)) (.leaf 60)) (.leaf 24)) (.leaf 64)) (.leaf 145)) (.leaf 160)) (.leaf 12))) (.leaf 27)))) (.leaf 17)) (.pivot 1 (.pivot 0 (.pivot 15 (.pivot 11 (.pivot 7 (.leaf 75) (.pivot 14 (.leaf 29) (.pivot 12 (.pivot 10 (.pivot 19 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 65) (.leaf 146)) (.leaf 228)) (.leaf 24)) (.leaf 166)) (.leaf 17)) (.leaf 160)))) (.leaf 145)) (.pivot 10 (.pivot 12 (.pivot 17 (.pivot 19 (.pivot 7 (.pivot 11 (.pivot 14 (.leaf 93) (.pivot 13 (.pivot 20 (.leaf 65) (.leaf 143)) (.leaf 24))) (.leaf 145)) (.pivot 20 (.pivot 11 (.pivot 13 (.leaf 65) (.leaf 24)) (.leaf 145)) (.leaf 143))) (.leaf 165)) (.leaf 243)) (.leaf 160)) (.leaf 17))) (.pivot 7 (.pivot 14 (.pivot 11 (.leaf 93) (.leaf 145)) (.pivot 15 (.pivot 10 (.pivot 12 (.pivot 11 (.pivot 19 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 65) (.leaf 149)) (.leaf 215)) (.leaf 24)) (.leaf 167)) (.leaf 145)) (.leaf 160)) (.leaf 17)) (.leaf 139))) (.leaf 27))) (.leaf 6))))) (.pivot 8 (.pivot 7 (.pivot 5 (.pivot 15 (.pivot 10 (.leaf 131) (.leaf 204)) (.pivot 14 (.pivot 10 (.leaf 130) (.leaf 204)) (.pivot 0 (.pivot 1 (.leaf 3) (.leaf 47)) (.leaf 98)))) (.pivot 6 (.pivot 15 (.pivot 14 (.leaf 11) (.pivot 0 (.pivot 10 (.pivot 17 (.leaf 42) (.pivot 13 (.leaf 132) (.leaf 24))) (.leaf 204)) (.leaf 98))) (.pivot 11 (.pivot 14 (.leaf 25) (.pivot 0 (.pivot 1 (.leaf 3) (.leaf 47)) (.leaf 98))) (.leaf 145))) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 42) (.pivot 1 (.pivot 0 (.leaf 3) (.pivot 14 (.leaf 94) (.leaf 98))) (.leaf 47))) (.leaf 38)) (.leaf 17)))) (.pivot 0 (.pivot 14 (.pivot 5 (.pivot 15 (.pivot 10 (.leaf 131) (.leaf 204)) (.pivot 1 (.pivot 10 (.leaf 209) (.leaf 204)) (.leaf 47))) (.pivot 6 (.pivot 15 (.pivot 10 (.pivot 17 (.leaf 42) (.pivot 13 (.leaf 132) (.leaf 24))) (.leaf 204)) (.pivot 1 (.pivot 10 (.pivot 12 (.pivot 13 (.leaf 117) (.leaf 24)) (.pivot 17 (.leaf 92) (.leaf 51))) (.leaf 204)) (.leaf 47))) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 42) (.pivot 1 (.leaf 92) (.leaf 47))) (.leaf 38)) (.leaf 17)))) (.leaf 196)) (.leaf 27))) (.pivot 15 (.pivot 1 (.pivot 0 (.pivot 5 (.pivot 7 (.pivot 10 (.leaf 210) (.leaf 204)) (.pivot 14 (.leaf 29) (.leaf 196))) (.pivot 6 (.pivot 14 (.leaf 29) (.pivot 7 (.pivot 10 (.pivot 17 (.leaf 43) (.pivot 12 (.pivot 13 (.leaf 115) (.leaf 24)) (.leaf 51))) (.leaf 204)) (.leaf 196))) (.pivot 10 (.pivot 17 (.pivot 7 (.leaf 43) (.pivot 14 (.leaf 29) (.leaf 196))) (.leaf 38)) (.leaf 17)))) (.pivot 7 (.pivot 14 (.pivot 5 (.pivot 10 (.leaf 130) (.leaf 204)) (.pivot 6 (.pivot 11 (.leaf 25) (.leaf 145)) (.pivot 10 (.pivot 12 (.pivot 17 (.leaf 94) (.leaf 38)) (.leaf 160)) (.leaf 17)))) (.leaf 98)) (.leaf 27))) (.leaf 6)) (.leaf 198)))) (.pivot 6 (.pivot 5 (.pivot 11 (.pivot 18 (.pivot 10 (.leaf 1) (.pivot 17 (.leaf 2) (.pivot 8 (.pivot 7 (.pivot 14 (.leaf 93) (.pivot 0 (.pivot 1 (.leaf 3) (.pivot 15 (.leaf 73) (.leaf 82))) (.leaf 110))) (.pivot 0 (.pivot 14 (.pivot 1 (.leaf 118) (.pivot 15 (.leaf 73) (.leaf 82))) (.leaf 94)) (.leaf 27))) (.pivot 15 (.pivot 1 (.pivot 0 (.pivot 7 (.leaf 75) (.pivot 14 (.leaf 29) (.leaf 94))) (.pivot 7 (.pivot 14 (.leaf 93) (.leaf 110)) (.leaf 27))) (.leaf 6)) (.leaf 42))))) (.pivot 10 (.leaf 1) (.leaf 204))) (.leaf 145)) (.pivot 10 (.pivot 8 (.pivot 17 (.pivot 15 (.leaf 42) (.pivot 7 (.pivot 1 (.pivot 14 (.leaf 94) (.pivot 0 (.leaf 3) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 149)) (.leaf 148)) (.leaf 98)) (.leaf 24)) (.leaf 10)) (.leaf 145)))) (.pivot 14 (.leaf 94) (.pivot 0 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 62)) (.leaf 154)) (.leaf 47)) (.leaf 24)) (.leaf 10)) (.leaf 145)) (.leaf 29)))) (.pivot 0 (.pivot 1 (.pivot 14 (.leaf 92) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 146)) (.leaf 147)) (.leaf 196)) (.leaf 24)) (.leaf 10)) (.leaf 145))) (.pivot 14 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 62)) (.leaf 154)) (.leaf 47)) (.leaf 24)) (.leaf 10)) (.leaf 145)) (.leaf 12))) (.leaf 27)))) (.pivot 18 (.pivot 15 (.leaf 58) (.pivot 1 (.pivot 0 (.pivot 11 (.pivot 7 (.leaf 3) (.pivot 14 (.leaf 118) (.leaf 136))) (.leaf 5)) (.pivot 7 (.pivot 11 (.pivot 14 (.leaf 93) (.leaf 181)) (.leaf 5)) (.leaf 27))) (.leaf 80))) (.leaf 120))) (.pivot 1 (.pivot 15 (.pivot 0 (.pivot 7 (.pivot 17 (.leaf 43) (.pivot 18 (.leaf 59) (.leaf 120))) (.pivot 14 (.leaf 29) (.pivot 17 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 146)) (.leaf 147)) (.leaf 196)) (.leaf 24)) (.leaf 10)) (.leaf 145)) (.leaf 136)))) (.pivot 7 (.pivot 14 (.pivot 17 (.leaf 94) (.pivot 11 (.pivot 18 (.leaf 93) (.leaf 120)) (.leaf 5))) (.pivot 17 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 65) (.leaf 149)) (.leaf 148)) (.leaf 98)) (.leaf 24)) (.leaf 10)) (.leaf 145)) (.leaf 181))) (.leaf 27))) (.pivot 17 (.pivot 0 (.pivot 18 (.pivot 20 (.pivot 7 (.pivot 11 (.pivot 14 (.leaf 93) (.pivot 12 (.pivot 13 (.pivot 19 (.leaf 65) (.leaf 144)) (.leaf 24)) (.leaf 10))) (.leaf 145)) (.pivot 19 (.pivot 11 (.pivot 12 (.pivot 13 (.leaf 65) (.leaf 24)) (.leaf 10)) (.leaf 145)) (.leaf 144))) (.leaf 143)) (.leaf 198)) (.pivot 7 (.pivot 14 (.leaf 94) (.leaf 139)) (.leaf 27))) (.leaf 125))) (.leaf 6))) (.leaf 22))) (.leaf 89))) 65536 524 (by decide +kernel)
theorem forces_010018 : MaskForcesClause (m := 21) fixedMasks 0 66060 := by
  exact ColourTree.checkMasks_sound (.pivot 18 (.pivot 11 (.pivot 5 (.pivot 8 (.pivot 15 (.leaf 73) (.pivot 6 (.pivot 13 (.pivot 10 (.leaf 1) (.pivot 17 (.leaf 2) (.leaf 76))) (.leaf 24)) (.pivot 1 (.pivot 0 (.pivot 14 (.leaf 118) (.pivot 7 (.leaf 3) (.leaf 13))) (.pivot 7 (.pivot 14 (.leaf 93) (.leaf 95)) (.leaf 27))) (.leaf 16)))) (.pivot 15 (.pivot 6 (.pivot 1 (.pivot 0 (.pivot 10 (.leaf 1) (.pivot 17 (.leaf 2) (.leaf 76))) (.pivot 7 (.pivot 10 (.leaf 1) (.pivot 14 (.leaf 93) (.leaf 95))) (.leaf 27))) (.leaf 6)) (.pivot 1 (.pivot 0 (.pivot 7 (.leaf 75) (.pivot 14 (.leaf 29) (.leaf 13))) (.pivot 7 (.pivot 14 (.leaf 93) (.leaf 95)) (.leaf 27))) (.leaf 6))) (.leaf 35))) (.pivot 6 (.pivot 15 (.pivot 8 (.leaf 73) (.pivot 1 (.pivot 7 (.pivot 0 (.leaf 75) (.pivot 14 (.leaf 93) (.leaf 95))) (.pivot 14 (.pivot 0 (.leaf 29) (.leaf 27)) (.leaf 13))) (.leaf 6))) (.pivot 8 (.pivot 7 (.pivot 1 (.pivot 14 (.leaf 93) (.pivot 0 (.leaf 3) (.leaf 95))) (.leaf 16)) (.pivot 14 (.pivot 0 (.pivot 1 (.leaf 118) (.leaf 16)) (.leaf 27)) (.leaf 13))) (.leaf 35))) (.pivot 8 (.pivot 7 (.pivot 15 (.leaf 73) (.pivot 1 (.pivot 14 (.leaf 93) (.pivot 0 (.leaf 3) (.leaf 95))) (.leaf 16))) (.pivot 14 (.pivot 0 (.pivot 15 (.leaf 73) (.pivot 1 (.leaf 118) (.leaf 16))) (.leaf 27)) (.leaf 13))) (.pivot 15 (.pivot 1 (.pivot 7 (.pivot 0 (.leaf 75) (.pivot 14 (.leaf 93) (.leaf 95))) (.pivot 0 (.pivot 14 (.leaf 29) (.leaf 13)) (.leaf 27))) (.leaf 6)) (.leaf 35))))) (.leaf 145)) (.leaf 193)) 0 66060 (by decide +kernel)
theorem forces_009400 : MaskForcesClause (m := 21) fixedMasks 0 524 := by
  exact mask_tree_join 16 forces_009401 forces_010018
theorem forces_008304 : MaskForcesClause (m := 21) fixedMasks 0 12 := by
  exact mask_tree_join 9 forces_008305 forces_009400

#print axioms forces_008305
#print axioms forces_009401
#print axioms forces_010018
#print axioms forces_009400
#print axioms forces_008304

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_005074 : MaskForcesClause (m := 21) fixedMasks 0 8 := by
  exact mask_tree_join 2 forces_005075 forces_008304
theorem forces_000000 : MaskForcesClause (m := 21) fixedMasks 0 0 := by
  exact mask_tree_join 3 forces_000001 forces_005074

#print axioms forces_005074
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1664, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 144, 260, 264, 272, 513, 514, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [129], [130], [260], [513], [132], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3132, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133216, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨858, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨133180, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨774, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨3338, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨137482, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137808, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4656, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨49536, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨49798, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨82560, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨50358, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨53430, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1644, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨1257, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨3209, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85200, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219344, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨94416, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8716, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84176, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3596, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨645, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2640, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1205, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨12384, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532576, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12425, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8329, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99072, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨330240, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨263305, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8784, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107018, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8458, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165120, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨164995, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1052768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328458, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294922, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3285, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨401968, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨196656, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨397836, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458764, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397904, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558336, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨458832, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1053264, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98394, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨296192, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨296067, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨163946, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨100874, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081354, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103018, ⟨[(1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557162, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4458, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨197482, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨2314, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590698, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114890, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168192, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨166144, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨297216, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166019, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨297091, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨198144, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨133301, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨99946, ⟨[(1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1386, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨163894, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨164277, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165382, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨165898, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329861, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨102704, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨263434, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149513, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98693, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨92, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110928, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052938, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148739, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨280704, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨148608, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨81925, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨409609, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543753, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278537, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨729, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨49882, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨50410, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨52362, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82310, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨198918, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨329990, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52489, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50009, ⟨[(0,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨50537, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1053196, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148997, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨86192, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨82691, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨98947, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102579, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨110803, ⟨[(3,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86323, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨94547, ⟨[(3,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280835, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨9312, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393276, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410252, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426764, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393913, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426832, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164656, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨394042, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426377, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1334, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨8534, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83120, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨99632, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨106832, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1117696, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨409994, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410320, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148144, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨3414, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101712, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49925, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨52565, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397449, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨459401, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082124, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557872, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨2572, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065612, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541360, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨540725, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1064969, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589872, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1114124, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4277, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2185, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557110, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4406, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨106764, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100620, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90252, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84108, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4716, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨589932, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86252, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨102764, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨4329, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨557932, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨541420, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨540777, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1081737, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557545, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98777, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨53609, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨57609, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82009, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨51465, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53482, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨57482, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51338, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065354, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541162, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨82394, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨147509, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨149589, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114761, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165974, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590569, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557747, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨541491, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨90633, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86633, ⟨[(0,7), (4,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨197894, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197765, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨84489, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327692, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328329, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295305, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279180, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281093, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨295692, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198668, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278922, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297478, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263228, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263692, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263510, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312534, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263760, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨345296, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83251, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99507, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨99692, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨83180, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨196716, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨147946, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨147561, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨164329, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨410070, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨409685, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426453, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426070, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147894, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨2261, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327760, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101434, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83561, ⟨[(0,7), (4,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133430, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨328752, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨148204, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨85049, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295990, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨560214, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294998, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197353, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279605, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨148275, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨164531, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨543829, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278613, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50485, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨426707, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410451, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52438, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164716, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨329216, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BPSHAc1FALuTACFhAAGlAAGCAAIXAAEiABOLAAtNAAaRAANfAABGAAPDAAAMAAVPAASBAAA2AAUdAAAaAAA6AAZBAAYdAAC-AAC6AACWAAkPAAddAAAaAAfBAAA2AAjfAAiDAAAgAADsAACSAAsfAAnDAAAgAArdAAqBAAC-AAAGAAC6AACSAA_fAAwRAABGAA4PAAzdAAAaAA1BAAA2AA3DAAAgAADsAA6DAAAgAA-dAA9BAAC-AAAGAAC6ABNRABCDAAAMABIPABFdAAAaABHBAAA2AAA6ABMBABLdAAC-AAC6AACWAACSABuRABRfAABGABfNABUDAAAMABaBABXPAAA2ABZdAAC-AAC6ABePABddAAAaAAA6AACWABhDAAAMABpBABkPAAA2ABoVABndAAC-AAC6AAACABtVABsjAACYAAAEAAACACEfAB9NAByDAAAgAB4BAB1PAAA2AB3dAAC-AAC6AB8dAB7PAAAaAAAGAADsAB_bAAAwACDVACCjAACYAAAEAAACAACSAFrJACINAACyAE-LACLVAAAsADhRACODAAAMACwfACRjAAD6ACXBACUPAAA2ACWdAAEWAAC8ACZlAAGMACbpAAEeAClPACenAAEgACgXAAEiACiZAAAUACkbAAAwAACCACnXAAEiACvdACqZAAAUACsbAAAwACunAAEgAACCAAC6ADKBACzPAAA2ADDdAC2jAAFqAC4XAAEiAC6ZAAAUAC8bAAAwAC-lAADEADAnAAEoADCpAAEqAACCADJjADGXAAAKADIlAADwAAC6AAC8ADcPADbdADOjAAEQADQXAAEiADSZAAAUADUbAAAwADWlAAGIADYnAAEmADapAAEkAACCAAA6ADgjADflAADwAAB2AABWAD3jADklAADwAD2fADnDAACgADvBADqPAAA2ADsXAAAKADudAAFqAAC6ADxXAAAKAD1PAD0dAAEQAADsAAAGAAB0AE9fAEaPAD7BAAA2AELDAD-dAAAYAEAXAAEiAECZAAAUAEEbAAAwAEGlAABeAEInAAE0AEKpAAB8AACCAEZdAEOXAAEiAEQZAAAUAESbAAAwAEUlAAGIAEWnAAEmAEYpAAEkAACCAAC4AEsDAErdAEeBAAA6AEgXAAEiAEiZAAAUAEkbAAAwAEmlAABeAEonAAE0AEqpAAB8AACCAAC8AE8dAE7BAEwXAAEiAEyZAAAUAE0bAAAwAE2lAADEAE4nAAEoAE6pAAEqAACCAAAGAAC8AABUAFAXAAEiAFElAFDVAAGYAAACAFqVAFpjAFWRAFJfAABUAFLDAAAMAFRBAFOPAAA2AFQdAADcAAC6AFVPAFUdAAC8AAA6AACWAFgPAFZBAAA2AFbdAAC8AFfDAFefAACkAACSAADsAFodAFjBAADcAFnDAFmfAACkAACSAAAGAAC6AAAEAAACAIBlAGkRAFvfAAGMAFxDAAAMAGFBAF0PAAA2AF2dAADEAGCLAF_NAF6VAAAiAF8ZAAFAAF-jAABMAAC8AGBXAAEiAAAyAGEVAAGYAAEEAGdLAGQNAGJVAAAiAGLjAABMAGPPAGOdAAGIAAA6AABWAGcdAGTPAAGIAGVVAAGYAGbjAGYZAABmAGabAAAwAADmAABWAAA6AGhPAGgdAAGIAAA6AGjVAAGYAAGkAHQPAGnBAAA2AGpdAAGIAHHLAG0NAGtVAAAiAGvjAABMAGzfAGyDAABeAAC4AABUAHAfAG3DAABeAG5VAAGYAG9ZAG8jAABmAAC4AG_bAAAwAADqAHCVAAGYAHGjAHFbAAAwAAEIAABUAHNfAHKDAABeAHMVAAGYAAGiAHPVAAGYAAEGAH0LAHfNAHUVAAAiAHWjAABMAHefAHZDAABeAHdBAHcdAADEAAC8AAAGAABUAHpfAHiXAAEiAHodAHlBAADEAHnDAABeAAAGAAAyAHzdAHsBAADEAHuVAAGYAHyjAHxbAAAwAAEIAABUAAAWAH-fAH7dAH4BAADEAH6DAABeAAAGAH9VAAGYAAEEAIAVAAGYAAEGALtNAKULAJLRAIGDAAAMAIeBAIJPAAA2AIbdAIMfAAEWAIOVAAAiAIQZAAFAAISXAAEiAIUnAAFOAIWbAAAwAIYjAAGuAIapAAEqAACCAIdXAAEiAAC6AI4fAIhVAAAiAIjZAAFAAIljAAHmAInnAAFKAIvPAIqpAAEeAIsXAAEiAIubAAAwAACCAIxXAAEiAI3dAI0bAAAwAI2pAAEeAACCAAC6AI6XAAEiAJKPAJJdAI-ZAAFAAJAVAAAiAJCnAAFMAJEbAAAwAJGjAAHIAJIpAAEkAACCAAA6AACWAJNVAAAiAKTfAJyPAJRBAAA2AJhDAJUdAAAYAJWZAAFAAJYXAAEiAJanAACAAJcbAAAwAJejAAB4AJgpAAB8AACCAJjZAAFAAJvdAJmnAAFMAJoXAAEiAJqbAAAwAJsjAAHIAJupAAEkAACCAJxXAAEiAADsAKCDAJ1jAAB4AJ3pAAB8AKBdAJ6bAAAwAJ8nAACAAJ-XAAEiAKAZAAFAAACCAAC8AKEZAAFAAKGXAAEiAKSdAKRBAKKnAAFOAKMbAAAwAKOjAAGuAKQpAAEqAACCAAAGAAC6AAB0AK-RAKXDAAAMAKpBAKaPAAA2AKkdAKdfAAEWAKjVAKgXAAA0AKijAADcAABkAAHGAKoVAKnXAAA0AAC6AAEEAKvfAKuVAKtjAABUAABkAAHGAK5PAK4VAKzXAAA0AK3dAK2jAAC8AABkAAA6AAHGAK9VAK8XAAA0AACWAAB2ALofALVPALCBAAA2ALMDALFdAAAYALLVALIXAAA0ALKjAACkAABkAAHGALUVALPXAAA0ALTdALSjAAC8AABkAADsAAHGALjdALiVALZXAAA0ALdBALcjAADcAABkALhDALgjAACkAABkAAAGAAHGALnVALmXAAA0AAC6AAEEALsVALrXAAA0AACSAAB0AAG-AV2hAPxJAOwLALzNAACyAL1jAABkANTfAL4DAAAgAMYBAMNPAL8dAAC-AL-RAACwAMAVAAA8AMCXAAEyAMEZAAEwAMGbAABEAMIlAAGCAMKnAAEsAMMpAAEuAACCAMPdAAC-AMXVAMSlAAGCAMURAAEGAMWXAAAAAAC6AAC8AM4RAMbVAAEGAMdXAAE6AMrPAMgdAAAWAMiZAACqAMkbAAE4AMmlAAGCAMonAAEsAMqpAAEuAACCAMtlAAGCAM3dAMwZAACqAMybAAE4AM0nAAEsAM2pAAEuAACCAAC6ANCVAM7lAAGCANBPAM-dAAEEANAXAAAAAADsAAAGANSdANRPANGXAAE-ANIZAADeANKbAAE8ANMlAAGCANOnAAEsANQpAAEuAACCAAAGAAC4ANnVANWlAAGCANYXAAAAANmRANbDAAEAANhBANePAAA8ANgdAAC-AAC6ANlPANkdAAEEAAA6AACUAACQAOvRAOMDAN7dANsPAADOANuBAAC-ANwXAACIANyZAAE2AN0bAABSAN2lAAGCAN4nAAEsAN6pAAEuAACCAOLPAN-BAAAGAOAXAACIAOCZAAE2AOEbAABSAOGlAAGCAOInAAEsAOKpAAEuAACCAAC8AOeBAOPdAAC-AOdPAOSXAAEyAOUZAAEwAOWbAABEAOYlAAGCAOanAAEsAOcpAAEuAACCAAC8AOuPAOtdAOiXAAE-AOkZAADeAOmbAAE8AOolAAGCAOqnAAEsAOspAAEuAACCAAA6AABWAABUAOyNAACyAO0lAAGCAPIXAPFRAO4DAACIAO6fAAE6APABAO9PAAEyAO_jAAGOAABMAPEVAPDjAAGOAABMAAGWAPHjAAGOAABMAPwVAPvjAPaRAPNfAABUAPPDAAF8APVBAPSPAAF-APUdAAC-AAC6APZPAPYdAAC8AAA6AACWAPkPAPdBAAF-APfdAAC8APjDAPifAAAgAACSAADsAPudAPnpAAEuAPpBAAC-APtDAPsfAAAgAACSAAAGAAC6AAAEAAACAVJNAS2LAP1jAAGqARxRAQafAP5DAAAgAQBBAP8PAACwAP-dAAC-AQAVAAGmAAC8AQDVAAGmAQFZAAFGAQHnAAFCAQJXAAE6AQRPAQMbAAE4AQOlAAGCAQQpAAEuAACCAQTlAAGCAQZdAQWbAAE4AQYpAAEuAACCAAC6AQ-DAQtPAQedAADOAQgVAACeAQiZAACEAQkXAACIAQmbAABSAQonAAFCAQqlAAGCAQspAAEuAACCAQvVAACeAQxpAAEuAQ9dAQ0lAAGCAQ2bAABSAQ4nAAFCAQ6XAACIAQ8ZAACEAACCAAC8ARaBARRPARCdAAC-AREVAAAkARGZAAFIARInAAFCARKXAAEyARMbAABEAROlAAGCARQpAAEuAACCARTdAAC-ARZVARWlAAGCARYXAAACAAC6AAC8ARsPARrdAReVAAGoARgZAAFEARinAAFCARkXAAE-ARmbAAE8ARolAAGCARqpAAEuAACCAAA6ARwVARvXAAACAACUAABWASrfAR0DAAAgASQBASHPAR4dAAC-AR6VAAAkAR8ZAAFIAR-nAAFCASAXAAEyASCbAABEASElAAGCASGpAAEuAACCASJdAAC-ASPVASMlAAGCASOXAAACAAC6AAC8ASaVASZPASUdAAGoASWlAAGCASYXAAACAADsAAAGASqdASpPASeZAAFEASgnAAFCASiXAAE-ASkbAAE8ASmlAAGCASopAAEuAACCAAAGAAC4AS1VASyPASvBAAAkASxXAAACAACQAS0XAAACAACQAABUAUWRATRfAS6DAAAgATGBAS9PAACwAS_dAAC-ATFjATCXAACQATElAABoAAC6AAEQATMjATJXAACQATLVAABUAAAsATOlAAGCATQbAAE4AABiATtDATUXAACIATidATXPAADOATZlAAGCATbpAAEuAThVATejAAF8ATgbAABSAABiAAAsATklAAGCATsPATnbAABSATrVATqjAAF8AABiAAAsAAC6AUDBATwdAAC-AT8PATzlAAGCAT7VAT2XAAAmAT4bAABEAT6jAAF-AABiAAAsAUCjAT_lAABoAUBXAAGOAAC6AAEQAUPPAUOdAUHlAAGCAUNVAUKjAAC8AUMbAAE8AABiAAAsAAA6AUVjAUSlAABoAUUXAAGOAACWAAHYAVCfAUZDAAAgAUvBAUcdAAC-AUoPAUflAAGCAUnVAUiXAAAmAUkbAABEAUmjAAF-AABiAAAsAUujAUrlAABoAUtXAAGOAAC6AAEQAU7dAU6PAUzlAAGCAU5VAU2jAAC8AU4bAAE8AABiAAAsAAAGAVBjAU-lAABoAVAXAAGOAADsAAHWAVIjAVFlAABoAVHXAAGOAACSAAD6AVLlAAGCAV1XAVOjAAGOAV0LAVjRAVaPAVTBAAEyAVVDAACIAVXfAAE6AVZdAAE-AAA6AVcDAACIAVefAAE6AViBAVhdAAC-AAEOAAHgAVzfAVsdAVnPAAE-AVpBAAC-AVrDAAAgAAAGAVyPAVvBAAEyAVxDAAAgAAHiAAEOAAD4AABMAAA4AY6JAWjBAWIPAV7XAAEyAWHlAWCLAV_VAAA8AWBjAADwAACYAWENAACyAWGVAABKAAACAABIAWidAWLlAADEAWhXAWSLAWPjAAAKAWRVAAAAAACYAWUNAACyAWgVAWdRAWYfAADUAWaDAAAOAWcjAACuAABMAWfjAACuAABMAAGWAABIAAAaAXRDAW4RAWtVAWoLAAEAAWqXAAAOAWslAACsAABIAWvXAACIAWxNAACyAW3LAW2lAW1jAADwAACYAABIAAACAXQfAXFLAW8NAACyAW-lAABeAXEXAXBjAAAKAXDVAAAAAACYAABIAXHNAACyAXJlAABeAXPVAXOXAXNjAACmAABMAABIAAGWAABGAYLVAXmLAXVNAACyAXhfAXcRAXZlAAB0AXbXAAAAAABIAXeXAAAAAXglAAGUAABIAXjXAAAAAXllAAGUAABIAX8fAXvRAXqjAABUAXsNAACyAXulAAB0AABMAXxNAACyAX7dAX6PAX1jAAC8AX5XAX4lAAC6AABMAAAEAAAGAADgAYKPAX_NAACyAYJRAYIdAYDjAAC8AYHXAYGlAAC6AABMAAAEAAA6AABGAADiAYlfAYkjAYdXAYQLAAAKAYSRAACQAYUNAACyAYclAYbPAYabAYZdAAC6AADgAADuAAAGAAGWAYjlAYgLAADwAYiNAACyAAACAABIAACYAY5RAY4PAYpNAACyAYvLAYulAYtjAADwAACYAAHoAY3lAY2XAY1bAY0dAAC6AAA6AADuAAACAAGWAADiAABGAauLAaHNAZuVAZXRAZADAACeAZMBAZDPAAAkAZLdAZGfAADYAZIlAADEAZKXAAACAABIAAAaAZSfAZPlAAB0AZRXAAACAABIAZUXAAACAZWlAAGWAABIAZhBAZaPAAAkAZgdAZdlAADEAZfXAAACAABIAAAaAZtfAZoDAZlXAAACAZnlAABeAABIAZqXAAACAZslAAGWAABIAABGAaGjAaDfAZyDAAB4AZ-BAZ1dAAGuAZ9PAZ4RAAGwAZ6XAAAEAZ8lAABMAABIAAAaAaAXAAAEAaClAABMAABIAaFlAABMAAHoAACYAatlAaaRAaZXAaMDAACIAaOfAACSAaUBAaRPAAEyAaTdAADEAAAaAaYPAaXdAAC6AAA6AADiAAA4AasfAajBAagPAafXAAEyAAA4AaidAADEAAAaAalDAABeAardAaqXAapPAAC6AAAGAAA4AADgAABGAAG-Ac0VAbzRAbUPAbFlAa0BAABKAa2DAACsAa4fAAB0Aa-NAa9dAa8jAAC8AABkAAA6AbEZAbDXAbCdAAC6AAA6AAA4AAAUAbTjAbSXAbJfAABUAbLBAAAmAbNDAAAOAbRNAbQdAAC8AAA6AAG-AABIAABkAbydAbdfAbaXAbZjAABUAABkAbclAAB0AABIAblDAbgXAAAOAbkNAbjlAACsAABIAAA4AbxBAbuNAbtjAbqlAADAAbsXAACuAABIAABkAbwlAADEAAG-AADiAAAaAczfAccdAcBBAb4lAADEAcANAb_XAb8PAAAmAb-jAACuAABkAABIAAG-AcRNAcMDAcJXAcGPAADMAcIjAACmAABkAcLlAABeAABIAcQjAcPPAAC8AAAGAABkAcbjAcaXAcVDAACmAcZZAcYPAAC8AAAGAAAUAAA4AABkAcyPAclBAcglAABKAckNAcjXAAAmAABIAAG-AcxDAcuNActjAcqXAACmAcslAABeAABIAABkAcwlAABeAAG-AADgAAAaAABGAAAsA0rBAmcDAgzRAdsfAc7PAAAGAc9dAAA6Ac_XAACIAdpNAdWLAdDVAACeAdNTAdGJAAAIAdIhAABGAdKZAACEAdMjAAB4AAC8AdVhAdQJAAByAdSZAACEAdUjAAB4AAC8AAAaAdghAdZTAABGAdbJAAByAdfVAdelAABeAAC6AAAsAdkJAdjTAAAIAAAaAdoVAdnlAABeAAC6AAEEAdrlAABeAAC6AduPAAAGAfmdAdxXAACIAe1NAeYLAeHTAd2hAADgAd4JAAAIAd6VAACeAd8ZAACEAd-jAAGuAeAnAAFOAeCbAABSAeElAADEAeGpAAEqAACCAeJlAADEAeXhAeMZAACEAeOVAACeAeQnAAFOAeSjAAGuAeUbAABSAeWpAAEqAACCAABIAekTAebhAADgAedJAAAIAeflAADEAejVAeijAAC4AABkAAHGAemlAADEAe0hAepJAAFaAezVAeyZAetpAAC2AevbAABSAexjAAC4AABiAAAUAAAsAABIAffLAfKTAe5hAADgAe7lAADEAfJJAe-VAAAsAfAZAAAUAfCbAABSAfEjAAHWAfGnAAF2AfIpAAEqAACCAAG-AfeJAfbhAfOVAAGiAfQZAADoAfSjAABkAfUbAABSAfWlAADEAfYnAAEsAfapAAEqAACCAfdlAADEAABIAAA4AfhlAADEAflVAfkjAAC4AAAEAAACAfoXAACIAgUNAf9LAf8lAftVAACeAf3TAfwJAAAIAfyZAACEAf0hAABaAf2jAABMAAC8Af7hAf6jAABMAAC8AAAaAAC6AgJTAgAJAAAIAgEhAgDlAABaAAC6AgIVAgHlAACsAAC6AAEEAgThAgOJAgNlAAG-AAC6AgSVAgRlAACsAAC6AAAsAAAaAgsJAgnLAgeTAgdlAgaVAAAsAgcjAAD8AAC8AAC6AgmhAgllAgiVAACsAgkjAABkAAC8AAC6AAAaAgrVAgqlAACsAAC6AAACAgyhAgxTAgwlAABaAAC6AAA4AAAyAkxfAisPAg3dAAA6Ag5lAABeAh5NAhgLAhPTAg-hAADiAhAJAADGAhCXAAEyAhEbAABEAhGpAAB8AhIVAAAkAhKZAAFIAhMjAAB4AhOnAACAAACCAhRVAAAkAhfhAhUZAAFIAhWjAAB4AhYnAACAAhaXAAEyAhcbAABEAhepAAB8AACCAAHoAhsTAhjhAADiAhlJAADGAhnXAAEyAhrVAhqjAABWAABkAAHGAhuXAAEyAh4hAhxJAAByAhzbAABEAh3VAh2jAABWAABiAAAsAABIAilLAiOTAh9hAADiAiNJAiAXAAEyAiCVAAAsAiEZAAAUAiGbAABEAiIjAAHYAiKnAAF0AiMpAAB8AACCAAG-AiiJAifhAiSXAAEyAiUVAAGkAiWZAADkAiYbAABEAiajAABkAicnAAEsAiepAAB8AACCAihXAAEyAABIAikXAAEyAAA4AinXAAEyAirVAiqjAABWAAAEAAACAiudAAA6AjoNAjDLAiyjAAB4AjCVAi9TAi2hAACcAi4JAAAsAi6lAABeAi8XAAACAAC6Ai_lAABeAjBXAAACAAC6AAC8AjPJAjMTAjHhAAByAjJXAAA4AjLlAABeAAC6AjOhAAByAAAaAjdhAjWTAjTXAAB6AjVlAABeAAC6AjcjAjZXAACmAjblAABeAAC6AAEQAjnTAjmVAjljAjiXAACmAjklAABeAAC6AABkAAEEAAAaAkWLAkFJAj6hAjxTAjuVAAAsAjwjAABkAAC8AjzjAABkAj5VAj2lAABeAj4XAAHAAAC6AAC8AkETAj9lAABeAj_VAAAsAkDXAkCjAACmAAC8AAC6AAAaAkThAkMTAkJXAAB6AkLlAABeAAC6AkOlAABeAkSXAkRjAACmAAEOAAA4AkVlAABeAAG-AkeJAkZlAABeAkdXAkcjAACmAABMAAC6AkuhAknTAkiXAAB6AkmVAkllAABeAAC6AAACAktjAksVAkrXAACmAAA4AAAsAAEQAkwlAABeAAG-AljPAk4VAk1XAAAmAk3lAABKAACSAlilAlhjAk8dAADAAlOTAk_hAAEcAlHJAlCNAADGAlELAAD2AlGbAABEAADuAlNLAlKNAABMAlMbAABEAAEIAAEGAlYLAlRNAABMAlVJAlUhAABkAABGAlXbAABEAABOAlgJAldNAlchAABuAABGAlfbAABEAADuAAAsAABUAAB0AmbdAlsjAlnlAADAAlrVAlqXAACuAACSAAB0AmaVAmFLAlyNAlxXAAACAACQAl6JAl1TAAAsAl5XAl4hAAHKAABGAACQAmCTAl_hAl-XAAGAAACQAmBlAADEAABuAmElAADEAAD4AmTJAmONAmLTAmKXAAA4AACQAmNhAAFaAABGAmSXAmRlAADEAABMAAAEAmZTAmYhAmXXAAGAAACQAABkAAD6AABUAAAWAr6PAnZlAmgdAADEAmiVAABKAnARAmlfAAGGAmpTAmohAAGEAAAgAm3LAmuNAmtjAABMAACkAm2jAmzJAmyhAABkAAAgAm1XAAEyAAA4AACkAm_JAm8NAm7hAAG-AAAgAm-bAABEAADuAAAsAnYTAnDhAAGEAnNJAnMjAnHNAADGAnJLAAD2AnLbAABEAADuAAF8AnXLAnSNAnRjAABMAAF8AnWfAnVXAAEyAAESAAAgAAEAAAAMAp5NAoyLAoZTAoChAnfdAAAaAnhJAADGAnjVAAAkAnzRAnmfAABGAnoZAAFIAnqnAAFyAnsXAAEyAnubAABEAnwjAAHSAnypAAFuAACCAoBfAn2ZAAFIAn4nAAFyAn6XAAEyAn8bAABEAn-jAAHSAoApAAFuAACCAAB0AoEXAAEyAoYRAoXfAoIdAAAWAoKZAAFIAoMVAAAkAoOnAAFSAoQJAADGAoSbAABEAoUjAAGwAoWpAAFQAACCAAAgAADSAobXAAEyAoxRAowfAofdAAAWAovhAoiZAAFIAokVAAAkAomnAAFSAooJAAFUAoqbAABEAosjAAGwAoupAAFQAACCAABIAAGSAAAMAo-JAo1TAADGAo3XAAEyAo9hAo8fAo7RAAFUAAAMAAGSAABIApifApRRApCdAAAWApMVApFjAABUApLhApITAABGApKbAABEAABiAABkApQhApPTAABGAAAsAAHGApdhApcTApVXAAEyApXdAAAaApbVApajAACYAAHEAAEAAAAMAphVApgXAAAmAADSAAEAAp0RApzhApuTApndAAAaAptVApqXAAAmApsjAACYAACgAAHMApyVApxXAAAmAAGSAAAsAAAgAp4VAp3XAAAmAACSAAB0ArlJArSLAq3hAqgTAp_dAAAaAqBVAAAsAqRRAqEfAABGAqGZAAAUAqIXAAEyAqKbAABEAqMjAABkAqOnAAEsAqQpAAFuAACCAqffAqUZAAAUAqWXAAEyAqYbAABEAqajAABkAqcnAAEsAqepAAFuAACCAAB0Aq2RAqzfAqkdAAAWAqmVAAEGAqoZAACqAqqXAAEyAqsbAABEAqujAABkAqwnAAEsAqypAAFQAACCAq1XAAEyAAGSAAAMArPTArMRArLfAq8dAAAWAq-VAAAsArAZAAAUArCXAAEyArEbAABEArGjAAD6ArInAAEgArKpAAFQAACCAAAgArOXAAEyAADSArRXAAEyAABIArUXAAEyArkVArjjAreRArZfAABUArdTArchAACYAAAgAAGSAriTArhhAACYAADSAAAMAAAEAAACAr5fAruRArpXAAEyArtTArshAABGAAG-AAA4Ar4VArxXAAAmAr3TAr2hAr1bAABEAAECAADSAAAMAAGaAAHQAxYdAu7NAteLAr_jAAGuAsTVAsMhAsDTAAHCAsLRAsGfAADYAsIlAADEAsKXAAACAAGSAAAMAsQRAsPfAADYAAAgAsSXAAACAADQAtJhAs2TAsXJAAFaAsnRAsafAABGAscZAAF6AsenAAFOAsgXAAGAAsibAAF4AsklAADEAsmpAAEqAACCAs1fAsqZAAF6AssnAAFOAsuXAAGAAswbAAF4AsylAADEAs0pAAEqAACCAABUAtIfAtHRAs6JAAFaAs8ZAAFWAs-nAAFOAtAXAAFcAtCbAAFYAtElAADEAtGpAAEqAACCAAAMAACkAtdRAtcTAtbfAtOJAADWAtQZAAFWAtSnAAFOAtUXAAFcAtWbAAFYAtYlAADEAtapAAEqAACCAAAgAACYAAF8At0JAthhAAFaAtrTAtkXAAA4AtmlAADEAtqRAtpfAADWAAAgAADSAtzRAtyfAtvXAAFcAtxlAADEAABIAAAgAAAMAueRAuJfAt4XAAFcAt6lAADEAuEhAt9TAABGAuDVAuAjAABUAuCbAAFYAABiAAAsAuIVAuHjAABUAABkAAHGAudhAuUTAuNlAADEAuTVAuQXAAGAAuSjAACYAACgAAHMAucjAuXlAADAAubVAuaXAACuAAGSAAAsAACgAAAgAuyfAuxTAuohAujXAAGAAunVAumjAACYAAHEAAEAAuwjAurlAADAAuvVAuuXAACuAADSAAEAAABkAAAMAu6jAu5hAu4TAu3VAACYAAEAAAAMAAAgAACgAu9lAADEAw1JAweLAv7hAviTAvDVAAAsAvTRAvGfAABGAvIXAAGAAvKZAAAUAvMbAAF4AvOjAABkAvQnAAEsAvSpAAEqAACCAvhfAvWXAAGAAvYZAAAUAvabAAF4AvcjAABkAvenAAEsAvgpAAEqAACCAAB0Av6RAvzfAvmVAAEGAvojAABkAvqXAAFcAvsZAACqAvubAAFYAvwnAAEsAvypAAEqAACCAv5XAv2jAABkAv4VAAHKAACkAAGSAAAMAwXTAwORAwNfAwAjAAD6AwCVAAAsAwEXAAFcAwGZAAAUAwIbAAFYAwKnAAEgAwMpAAEqAACCAAAgAwWXAwRVAAAsAwVfAwUjAACuAAF8AAAgAADSAwdRAwcfAwbXAAFcAABIAAAgAAAMAwkXAwjVAwijAACuAABMAAGWAw0VAwzjAwuRAwpfAABUAwtTAwshAACYAAAgAAGSAwyTAwxhAACYAADSAAAMAAAEAAACAxXfAxCRAw5XAAFcAxBTAw-LAw9hAABGAAG-AxAhAABGAAG-AAA4AxOLAxNTAxMhAxLVAxIXAAGAAxKbAAF4AAECAAGaAAG-AAAMAxWVAxVjAxUTAxThAACYAAG-AAAMAABMAAEAAAHQAy4JAyXTAx4hAxnLAxiNAxfVAAAsAxhjAABkAAC8AxkVAAAsAxmjAABkAAC8AxtNAxqlAAG-AxsXAAA4AAC6AxzVAxwlAAHoAxyjAACYAABMAx3lAx2XAABIAAACAAGWAyWRAyVfAyIjAx9LAAD6AyDNAyAXAAA4AyClAAD4AAC6AyFVAABUAyHXAACQAAACAyUVAyLLAAAsAyRNAyOlAAB0AyQXAAA4AAC6AyTlAAB0AABMAAC8AAAgAADOAy3hAy2fAy1RAyoVAydLAAEGAyjNAyglAAB0AyiXAAEUAAC6AyljAABUAynlAAB0AABMAy0jAyrLAABkAyxNAyulAABuAywXAACQAAC6AyzXAACQAAACAAC8AAAMAAAYAAAaAz-LAzRNAzAVAy9lAAGWAy_XAAACAAC6AzQjAzHRAzEXAAAEAzGlAABMAAC6AzPfAzOhAzLXAAAEAzNlAABMAAC6AADOAAAWAAC8Az1hAzoTAzhfAzWRAABGAzcVAzZlAAHoAzbjAACYAAGyAzglAzfXAABIAAESAAGaAznlAzkVAAHoAzmXAABIAAHkAAHQAz0fAzzRAzujAztXAACQAAA4AzylAzxVAAB0AAC8AAEOAAAMAAAYAz9lAz8RAz7fAz6XAACSAAAyAAAgAADOAAG-A0WfA0NRA0IhA0DTAABGA0HjA0GVAABUAAAsAAEQA0MVA0LjAABUAABkAAEEA0VhA0UTA0TVA0SjAACYAAG6AAEAAAAMAADOA0qRA0hNA0gTA0fhA0eVA0djAACYAACgAAAcAAAgAAAYA0pVA0oTA0nhA0mjAACYAACgAAAgAAAYAAAcAAAWBFJDA7YRA2JfA0wXAACIA1sNA1PLA1ChA01TAABGA03VAACeA05JAAByA1BPA08dAAAWA0-ZAACEA1AjAAB4AADcAAA2A1EVAACeA1MTA1HjAAB4A1LPA1KdAAAWAAC-AAF-A1OlAABeAABIA1XJA1ShAAByA1UTAAAIA1WlAABeAABIA1jPA1adAAAWA1ihA1dTAABGA1hVA1glAABeAAGKAAAsAAC-A1rVA1mlAABeA1qTA1phAABGAACoAAA2AAA8A1ulAABeA2EJA1_LA14TA1zhAABGA13PA12dAAAWAAC-AACoA1-hA19dA18PAAAWAAA2AAGKAABIA2DVA2CjAABUAAAEAAACA2ITA2HhAABGAAG-AAA4A5BNA3oLA2NVAACeA3FTA2QJAAAIA2qhA2TjAACGA2VpAACMA2XbAABSA2ZlAABaA2hPA2cnAACKA2eXAACIA2gZAACEAACCA2jXAACIA2pdA2mZAACEA2onAACKAACCAAC6A2sZAACEA3EdA27PA2wjAAGsA2ynAAFmA20XAACIA22bAABSA24lAAGQA26pAAFkAACCA29XAACIA2_bAABSA3DjA3ClAABMAACoAAF-AAC-A3hhA3QjA3PPA3KdAAGsA3MXAAAEA3OlAABMAAGKAAA2A3gdA3fPA3UZAACEA3WnAAFmA3YXAACIA3alAAGQA3cbAABSA3epAAFkAACCAAA2AADcA3njA3kXAAAEA3mlAABMAABIAACYA3-JA3rTAAAIA31hA30PA3vdAAFoA3xlAAG-A3zXAACIAAGKAAA2A33XAACIA39lA38PA37dAAGQAAC-AAA2AABIA4sPA4ZdA4ClAAGQA4ShA4FTAAAaA4RVA4IXAAAOA4QZA4LpAAC2A4NbAABSA4PjAAC8AABiAAAUAAAsA4YVA4VXAAAOA4XjAAC8AABkAAHGA4rhA4kTA4dlAABaA4jVA4gXAAAOA4ijAACYAAFqAAHUA4qVA4nXAAAOA4plAACsAAGKAAAsAAC-A5AVA4_TA42hA4xXAAAOA4zlAABaA41jAACYAACaA44XAAAOA4-dA49jA48lAACsAACoAABkAAC-AAA2AAA8A5DXAACIA61JA6iLA6BTA5ohA5JlAABaA5ZPA5MdAAAaA5OVAAAsA5QZAAAUA5SbAABSA5UjAABkA5WnAAEsA5YpAACMAACCA5bVAAAsA5dZAAAUA5fjAABkA5ndA5ibAABSA5knAAEsA5mpAACMAACCAAC6A6AdA55PA5sjAAEQA5uVAAAsA5wZAAAUA5ybAABSA50lAAGQA52nAAEmA54pAAFkAACCA5_lA58VAAAsA5-jAAD8AAF-AACoAAC-A6bhA6aPA6TdA6GVAAEEA6IZAADeA6KjAABkA6MbAABSA6OlAAGQA6QnAAEsA6SpAAFkAACCA6ZlA6WVAACsA6YjAABkAADcAAGKAAA2A6hlA6gPA6fdAAGQAAC-AAA2AABIA60VA6llAACsA6zjA6uPA6pdAAC8A6tTA6shAACYAAC-AAGKA6yTA6xhAACYAACoAAA2AAAEAAACA7HLA7GTA6_hA66lAABaA6-dA69PAAAaAAG8AAHcA7FdA7EPA7DlAAGQAAG-AAG8AAC-AAA4A7XPA7QlA7LdAAGQA7PTA7OhAABaAAC-AAA4A7WTA7VdA7UhAAAaAAG-AAHcAAA4AAG8BBKfA-bNA9ELA8ZhA76TA7fJAAByA7hVAACcA7jXAAB6A7lZAAB-A7nnAACAA7pjAAB4A7xPA7sbAABQA7ulAABeA7wpAAB8AACCA7zlAABeA75dA72bAABQA74pAAB8AACCAAC6A78JAAByA7-jAAB4A8IVA8HPA8CdAADKA8ElAABeA8GXAAACAAGKAAA2A8YdA8XPA8MZAAFeA8OnAACAA8QXAAFiA8SbAAFgA8UlAABeA8WpAAB8AACCAAA2AADcA87TA8cjAAB4A8oVA8fJAAAsA8ndA8iPAADKA8klAABeA8mXAAACAACoAAC-A86PA85dA8sJAADIA8uZAAFeA8wnAACAA8yXAAFiA80bAAFgA82lAABeA84pAAB8AACCAAC-AAF-A9BVA8-XAAACA9AlAABeAABIA9DjAAB4AACYA9aJA9HhAAByA9RTA9KXAAA4A9MlAABeA9QPA9PdAADIAAC-AACoA9ZPA9YdA9VXAAFiA9XlAABeAABIAAC-AAA2A-GPA9zdA9eXAAFiA9qhA9hTAAAaA9pVA9kbAAFgA9mjAAC8A9olAABeAABiAAAsA9slAABeA9yTA9xVA9wjAAC8AABkAAHGAABIA-FhA98TA93lAABeA97jA96VAACYAAHUAAFqA-EjA9_lAABeA-DVA-CXAACmAAGKAAAsAAFqAAC-A-aTA-PhA-KXAAB6A-OVA-NjAACYAACaAAA8A-ZdA-YjA-TlAABeA-XVA-WXAACmAACoAAA8AABkAAC-AAA2BAhJBAGLA_fhA_CTA-hVAAAsA-jXAAB6A-zPA-mdAAAaA-obAABQA-qZAAAUA-sjAABkA-ulAABeA-wnAAEsA-ypAAB8AACCA-1jAABkA-3lAABeA_BdA-6ZAAAUA-8bAABQA--nAAEsA_ApAAB8AACCAAC6A_ePA_VdA_GVAAEEA_IXAAFiA_KZAADeA_MbAAFgA_OjAABkA_QlAABeA_SnAAEsA_UpAAB8AACCA_XjAABkA_dVA_alAABeA_cXAAHAAAGKAADcAAA2A_9TA_8dA_zPA_kXAAFiA_mjAAEQA_oVAAAsA_qZAAAUA_sbAAFgA_ulAABeA_wnAAEmA_ypAAB8AACCA_1lAABeA_3VAAAsA_7XA_6jAACmAAF-AACoAAC-BAFPBAEdBABXAAFiBADlAABeAABIAAC-AAA2BAOXBAJlAABeBANVBAMjAACmAABMAAGWBAQlAABeBAgVBAfjBAaPBAVdAAC8BAZTBAYhAACYAAC-AAGKBAeTBAdhAACYAACoAAA2AAAEAAACBA7LBAuXBAllAABeBAtdBAqTBAphAAB6AAG-BAsPAAFiAAA2AAHcBA6TBA3dBA2PBAzhAAAaBA1lAABeAAG-AAG8BA5lAABeAAHcAAA4BA9lAABeBBJdBBIVBBHjBBCPAAC8BBGTBBFhAACYAAG-AAA2AABMAAGWAAHcBDcJBCbTBB4VBBdhBBQLAAAsBBWNBBTlAAGeBBVXAAA4AACSBBYjAACYBBcXBBblAABIAABMAAAEBBlNBBgLAAAsBBiXAAA4BBklAAGeAACSBBnLAAAsBBtjBBsPBBrdAAC8AAC-AACwBB3XBB2ZBB1PBB0dBBzlAAC6AABMAAC-AACwAACOAAAEBCajBCFNBCElBB9hAABuBB_LAABMBCDPBCCdAAEOAAC-AACwAAB0BCNLBCIhAABkBCMPBCLdAAEQAAC-AACwBCZlBCYbBCXXBCShAABIBCWPBCVdAAC6AAC-AACwAAACAADuAAB0AABUBDbhBC6jBCfLAABkBCpNBCilAABuBCodBCnPBCmVAAC8AAB0AAA2AAEWBCvVBCudBCtPAAC8AAA2AAEWBC5lBC4bBC3PBC2XBC1dAAC6AAEWAAACAAA2AADuAAB0BDaVBDHLBDCNBC_lAAGWBDBXAAACAACQBDGdBDFPAAEEAAA2AAEWBDPNBDOdBDNPBDMXAAAoAACQAAA2AAEWBDZXBDYZBDXPBDWdBDVlAAC6AABMAAEWAAA2AACOAAAEAABUAABGBEiLBDpNBDkVBDhXAAACBDjlAAGWAACSBDojBDnlAABMAAB0AABUBERhBEATBD3VBDulAAHoBDwjAACYBD2XBD1dBD0PAAAaAAG2AAG0AACQBD7XBD6lAABIAAB0BD_dBD-PAAAaAABgAAEYBEQXBEHlBEGdBEFPAAC6AAA2AAEWBEPjBEOVBENdBEMPAAC8AAA2AAEWAAB0AAD4AAA4BEhTBEglBEfPBEedBEbVBEYjAAC8BEaXAAC6AACQBEdXAAC6AAEUAAC-AACwAAG-AABGBFAVBExjBEshBEnTAACYBErdBEqPAAC8AAA2AAEWBEwPBEvdAAC8AAC-AACwBE_TBE-hBE9XBE2lAABIBE8NBE7PBE6dAAAaAAFqAACiAABMAACQAABkAAD6BFIhBFHTBFGdBFFPAAAaAAA8AAHeAAAsAAEGBJvJBIGTBGThBFyLBFfNBFQVAAAsBFSjAABkBFafBFVRAABGBFZdBFYPAAAaAAAGAAC4BFePBFddAAAaAAA6AABWBFhVAAAsBFrfBFkRAABGBFqPBFndAAAaBFpjAABkAAC4AAAGBFvPBFudAAAaAAA6BFxjAABkAABWBGINBF1lAAG-BF_fBF4RAABGBF6XAAA4BF-dBF9PAAAaAAAGAADsBGBXAAA4BGHPBGGRBGFdAAAaAAA6AACSAACWBGOVBGLjAACYBGNlAAHoAABMBGSlBGRXAABIAAACAAGWBIFfBHGRBGfLBGYjAAD6BGaVAAAsBGePBGddAAAWAAC-AAF-BG5NBGqjBGjlAAD4BGlXAAA4BGpPBGodAAAWAAC-AACoBG0VBGtlAAB0BGvXAAA4BGzPBGydAAAWAAC-AACoBG4PBG3dAAAWAAC-AAF-BG_VBG8jAABUBG-lAAB0AABMBHFXBHCjAACQBHElAACSAABMAAACBHcNBHRLBHKVAAAsBHQjBHNXAAAEBHPlAABMAADSAAF8BHTXAAA4BHblBHajBHZPBHYdAAEOAAC-AAAGAADQAADSBHmLBHlPBHkdBHhjAAEQBHjVAAAsAAF8AAC-AAAGBH4VBHxXBHwPBHvdBHsjAAC8BHulAAC6AABMAAC-AAAGBH3jBH2PBH1dAAC8AAC-AAAGAAAEBIEjBIDXBICbBIBPBIAdBH_lAAC6AAGWAAC-AAAGAADuAAACAAF8AAAgBJUhBJTRBIwfBITLBIMVAAEGBIOjAABkBISdBIRPAAAWAAA2AADcBIjNBIWlAAG-BIiPBIZdAAAWBIdVBIcXAAEUAAGKBIhjBIgXAACQAAGKAADcAAA2BIpVBImjAABUBIolAAB0AABMBIvXBIsjAACQBIulAACSAABMAAACBJSPBJRdBI-LBI5NBI2VAAEEBI4jAABkAACkBI7VAAEEBI9jAABkAACkBJENBJBlAAG-BJDXAAAyAAGSBJMVBJHjAAC8BJLXBJKlAAC6AABMAAAEBJQXBJPlAAC6AAGWAAACAAA6AAA2AAAMBJuRBJtfBJiVBJZlAAB0BJhXBJcjAABUBJgPBJfdAAAWAAC-AAA2AABIBJsjBJlXAACQBJrlBJqPBJpdAAAWAAC-AAA2AABIAACYAAAgAAAMBNbLBMCNBLRfBKsRBKFVBJ2lAAB0BJ4XAAACBKAPBJ7dAAAWBJ_TBJ-hAABGAAC-AAGKBKETBKDhAABGAACoAAA2BKdjBKIXAAAEBKKlAABMBKUTBKNhAABGBKTPBKQZAACOBKSdAAAWAAC-AACoBKchBKbPBKYZAACOBKadAAAWAAGKAAA2AABIBKlTBKghAABGBKkPBKjdAAAWAAC-AAF-BKrhBKqdBKpPAAAWAAA2AADcAACYBK6VBKvXAAACBKxlAAGWBK5hBK4TBK3PBK2dAAAaAADsAAAGAAAMAADSBLIjBLHTBK-XAAAEBLAlAABMBLGPBLFdBLEhAAAaAADSAADsAAAGAAAMBLQhBLPdBLOPBLNTAAAaAAAMAAAGAAC4AAF8BLzRBLgVBLVXAAACBLXlAAGWBLfPBLedBLdTBLchAAAaAAAgAAGSAAA6AACWBLuPBLthBLsdBLlTAAAaBLrjBLoXAAAEBLqlAABMAAGSAACkAAA6AAAgBLyjBLxlAABMAAB2AABWBL9VBL8hBL7TBL4XAAACBL6lAAGWAACSAAAMAAAgBMBjBMAlAABMAAB0AABUBM8fBMfRBMSlBMHXAACSBMRTBMKVAAB0BMQPBMNdAAAWBMPhAABGAAC-AABgAAA4BMWTBMVhAABGAAG-BMedBMdVBMajAABUBMcPAAAWAAA2AAGeAAHcBM7TBMuhBMpVBMklAAHoBModBMnPAAAaAAAGAAHcBMtXBMslAABIAAGaAAESBM6dBM5lBM4PBMzXAAC6BM3VBM2jAAC8AADQAAESAAAGAAG-AAC-AAAMBNalBNRRBNIXBNDTBNChAABIAAAgBNHPBNGdAAC6AAA6AAA2BNQPBNPTBNOdBNNhAAAaAAAgAAA6AAA4AAG8BNZhBNYTBNVXAABIBNXVAAHoAAESAAAMAAAgAAHQBOffBN8RBNtVBNgjAABUBNqNBNpdBNkPAAAWBNoTBNnhAABGAABkAAA2AAFqBNslAAB0AABMBN3NBN2PBNxdAAAWBN1hBN0TAABGAAAsAAC-AAA8BN7lBN6XAACSAAACAAGWBOWdBOJNBOIPBOHTBOChAAAaBOGjBOFVAAC8AAEAAABkAAAMAAAGBOVVBOUTBOPhBOOPAAAaAAAGBOTjBOSPAAC8AAAGAABkAAAMAAEABOehBOdTBOcVBObjAACYAAFqAAEAAAAMAAC-BPJRBPAPBOtNBOsdBOrhBOmTAAAaBOqVBOpjAAC8AACgAAAsAAAgAAA6BO_lBO-jBO9nBO4TBO3hBO0VAACYBO2XAABIAAACAAAgBO8VBO7dAAC8AAA6AAAsAAE0AACgAAHQBPIVBPHTBPGhBPFjAACYAACgAAAgAAA2AAA8BPRVBPQjBPPhBPOTAACYAAAMAAAgAACgAAEACBwFBp7BBZeDBU5JBROLBQLfBPiRBPbVAAEABPdjAACgBPfhAAAgBPhTAAAMAACYBPsPBPlVAAA8BPnTAAA2BPphAAAgBPrjAACgAACYBQANBPvlAAHQBPxjAACgBPznAAE0BP5TBP2VAAAsBP4dAAA6AAC8BP7hAAAgBP_VBP-XAAACAABIAACYBQCdAAA6BQEhAAAgBQKTBQHVAAAsBQJjAACgAAC8AAAaBQvRBQWdBQPhAAC-BQRTAAAMBQTVAAEABQVjAAFqAACYBQkNBQZVAAEABQbTAAAMBQhhBQejAABkBQgPAAAGAAC8BQjPAAAGAAAaBQmPAAAGBQoTAAAMBQuhBQrjAABkBQtVAAEAAAC8AAAaBQ_VBQ2NBQzlAAGWBQ1XAAACAACSBQ4PAAA8BQ-dBQ7hAAC-BQ9TAAAsAABGAAAWBRNjBRENBRDlAABMAAB0BRGdAAFqBRMPBRJTAAA2BRLhAABkAABGAAAWAABUBSoNBRvfBRSlAAHQBRcRBRVhAAAgBRXTAAAMBRbXBRaVAAESAAHoAABIBRmXBRfPAAG8BRhTAAA4BRjdAAA6BRlhAAAgAAAaBRsTBRpPAAA2BRrdAAA6AAC6BRuhAAAgAABIBSNRBRyTAAAMBSAhBR1dAAC-BR3lAAG-BR5PAAAGBR_XBR8VAAESBR-jAADQAAC8AAC6BSGVBSDXAAESBSFlAAGaAABIBSMlBSJdAAHcBSLPAAAGAAAaAAHoBSblBSYTBSRdAAHcBSTVAAGeBSXjBSWPAAA2AAAWAABUBSahAAG-AABGBSnXBSeTAAA4BSmVBShPAABgBSldBSkhAAC-AABGAAAWAAB0AACSBTafBS5RBSwVBStjAABUBSvlAAB0AABMBSyhAAAgBS0TAAAMBS4XBS3lAACSAAGWAAACBTNVBTAPBS9jAABWBS_lAAB2AABMBTChAAAgBTEdAAA6BTMTBTHjAACkBTLXBTKlAAGSAABMAAAEAAAaBTZXBTYlBTRPAACWBTTdAAA6BTVTAAGSBTXhAAAgAAAaAAGWAAACBUARBTzVBTmjBTfhAAF8BThdAAC4BTjPAAAGBTlTAAAMAAAaBToTAAAMBTyXBTxlBTsPAAAGBTudAADsBTwhAADSAAAaAABMAAAEBT_XBT-lBT3hAADSBT5TAAAMBT7PAAAGBT9dAADsAAAaAAGWAAACBUoVBURjBUKTBUFhAACYBUHdAADcBUJPAAA2AAAWBUQhBUNPAAF-BUPdAAC-AAAWAABGBUnXBUmlBUdTBUWhAABIBUYPAAA2BUcZBUbdAAGKAAAWAACOBUlhBUgPAACoBUkZBUjdAAC-AAAWAACOAABGAABMAAAEBU4lBU3XBUwPBUtTAAA2BUvhAACoAABGBU2dBUzTAAGKBU1hAAC-AABGAAAWAAACAAB0BWjTBVWhBU9RAAAMBU_fAAAgBVLVBVCjAACYBVKXBVFlAABIBVHPAAA2BVJdAAC-AAAWAACQBVVlBVOXAABIBVUjBVRPAAA2BVTdAAC-AAAWAABUAAB0BVYRAAAMBV8fBVbPAAA2BVddAAA6BVxLBVsNBVlVBViXAAACBVklAAGWAAC6BVrjBVoXAAAEBVqlAABMAAC6AAC8BVwlBVvXAAGSAAAyAAG-BV3NBV2VBV1jAACkAABkAAEEBV7VBV6jAACkAABkAAEEBWaLBWLNBWGVBWBXAAACBWFjBWElAABMAACSAACQBWKjBWJlAABMAAB0AABUBWZlBWOPAAA2BWYdBWVVBWSjAADcBWUXAAGKAACQBWXXAAGKAAEUAAAWAAG-BWiVBWhjBWedAADcBWgPAAA2AAAWAABkAAEGBYXhBWmfAAAgBXmRBXRNBXILBW3VBWsjAAF8BWuXAAACBWwbAADuBWyPAAAGBW0dAAC-BW2lAAGWAAC6BW_XBW6jAAAEBW8PAAAGBW-dAAC-AAC8BXBPAAAGBXDdAAC-BXHjBXGlAABMAAC6AAC8BXKPAAAGBXMdAAC-BXQjBXPVAAF8AAAsAAEQBXdLBXcXBXVlAADSBXXjAADQBXZPAAAGBXbdAAC-AAEOAAA4BXlVBXgjAAF8BXkXBXjlAADSAABMAAAEAAAsBYOLBX1NBXwVBXrXAAACBXvjBXulAABMAACSAACQBX0jBXzlAABMAAB0AABUBYFjBX8VBX5PAAF-BX7dAAC-AAAWBYElBYDXBYAPAACoBYCdAAC-AAAWAAA4AAB0BYNlBYMXBYJPAACoBYLdAAC-AAAWAAA4AAD4BYWjBYVVBYSPAAF-BYUdAAC-AAAWAAAsAAD6BY5LBYkNBYfVBYclAAGWBYeXAAACAABIBYjjBYilAABMAAHoAACYBY4lBYvfBYuXBYpPAACWBYrRAACSBYtdAAA6AAAaAAA4BY3RBY2XBYzdAADsBY1PAAAGAAAaAAA4AABGAAG-BZNNBZMVBZDfBZAPBY_jAABWAABkBZCdAAA6AAAaBZLRBZGPAAAGBZKdBZJjAAC4AABkAAAaAABGAAAsBZdVBZcjBZVfBZSPAABWBZUdAAA6AAAaBZbRBZYdAAC4BZaPAAAGAAAaAABGAABkAAAsBjQRBdffBbOJBaJLBZsVBZlhAAEGBZnTAAAsBZpdAAHeBZrPAAA8AAAaBZ8jBZvTAAD6BZxhAABkBZzXAACQBZ7lBZ2NAABMBZ4PAACiBZ6dAAFqAAAaAABIBaChBZ_PAACwBaBdAAC-AAC8BaITBaFdAAEWBaHPAAA2AAC8AACYBbDNBachBaNTAABGBaPlAAG-BaRPAACwBaTdAAC-BaXVBaWXAAEUAAC6BabjBaaXAACQAAC6AAC8BauTBafXAAA4BaplBaijAAD4BakVAAB0BamdAAEWBaoPAAA2AAC8BardAAEWBatPAAA2AAC6Ba4VBa1XBaydAAEYBa0PAABgAAAaBa3lAAB0AABIBbClBbBjBa8XAACQBa-dAAG0BbAPAAG2AAAaAACYAAHoBbJVBbGjAABUBbIlAAB0AABMBbNXBbMlAACSAAGWAAACBcQTBbRhAABGBbzjBbUVAABUBboLBbhNBbYXAAAEBbaZAACOBbcPAAA2BbedAAEWBbglAABMAAC6BbjdAAEWBblPAAA2BbnXAACQAAAoBbuNBbrdAAEWBbtPAAA2AAEEBbylBbxXAACQAAACAAGWBcPLBcGNBcBVBb4lAAB0Bb6bAADuBb8PAAA2Bb-XAAACBcAdAAEWAAC6BcDdAAEWBcFPAAA2AAC8BcOlBcJdAAEWBcLPAAA2BcNVAAB0AAC8AABuAABkBc0VBcTjAABUBcpNBciLBcXlAAB0BcZbAADuBcbXAAACBchhBcePAACwBcgdAAC-AAC6AABIBcohBclPAACwBcndAAC-AAEQAABkBcrlAAB0BczhBcyLBcvPAACwBcxdAAC-AAEOAABMAABuBdQhBdJNBdILBdDjBc6XAAAEBc8ZAACOBc-PAACwBdAdAAC-BdClAABMAAC6BdFPAACwBdHdAAC-AAC8AAAsBdPLBdOXBdNlAACSAAGeAAA4AAAsBdeLBdZNBdYjBdVXAAAEBdXlAABMAABIAACYBddlBdcXAACSAAA4AAGeAAAsBgPNBeKJBdxLBdwlBdldAAHcBdnVAAGWBdpjAABMBdvPBdsTAAA2BduhAAG-AACYAAC8AABeBd_XBd0TAAA4Bd4dBd3lAAHcAABeBd6PAAG8Bd-hBd9lAAG-AABeAAAaBeJlBeCdAAHcBeGTBeFPAAA2AAFiBeIhAAG-AAB6AABeBemLBefXBeelBePVAAACBeRjAAAEBeXPBeUTAAA2BeWhAACoAACYBeddBeaTAAGKBechAAC-AACYAAC8AABeBellBeiVAAGWBekjAABMAACmAABeBfOhBexTBeqPAAA2BesdAAC-BewXBevlAABIAABeAAFiBezdAAC-Be9PBe8lBe7VBe4XAACoBe6jAAF-AACmAAAsAABeBfNXBfMjBfLVBfKZBfJbBfIlBfHnBfGpAACCAAB8AAEmAABeAAFgAAAUAAAsAAEQAAFiBfsTBfRPAAA2BfbdBfajBfVVAADcBfZlBfYXAAGKAAHAAABeAABkBfrVBfqXBfpZBfobBfnjBfmlBflnBfkpAACCAAB8AAEsAABeAABkAAFgAADeAAFiAAEEBgOVBgNXBf-PBf9jBf8lBfzdAAC6Bf7ZBf6bBf5nBf4pAACCAAB8AAEsAABQAAAUAABeAABkBgMdBgLbBgKZBgJjBgIlBgHnBgGpAACCAAB8AAEsAABeAABkAAAUAABQAAAaAAB6AAAsBhnLBhSJBgnPBgUTAAA2BgghBgXdAAC-BgZjAABkBgflBgcVAAA8BgeXAACoAACmAABeBgmXBgjVAAA8BgljAACaAACYAAB6Bg7dBgqhAAC-Bg0TBgtjAAFqBgzlBgwVAAAsBgyXAAGKAACmAABeBg6lBg3jAAFqBg5VAAHUAACYAABeBhRXBhGhBhFlBhATAABIBhCVAAHGBhEjAABkAAC8AABeBhQTBhJVAAAsBhPbBhOjBhNlAABiAABeAAC8AAFgAAAaAAFiBhmhBhdTBhWPAAA2BhYdAAC-BhcXBhblAABIAABeAAFiBhlXBhklBhhPAACoBhjdAAC-AADIAABeAAA4AAByBiThBhyTBhtVBhsjAACYAAB4BhxXBhwlAABIAABeAAACBiSjBiHVBh2PAAF-Bh4dAAC-BiGJBiFZBiEnBiDXBiCbBiBlBiApAACCAAB8AABeAAFgAAFiAACAAAFeAADIBiRJBiKdAAC-BiQPBiPlBiOXAACoAAACAABeAADKAAAsAAB4BizTBiyJBixjBioVBiZdAADcBibPAAA2BinZBimnBilXBikbBijlBiipAACCAAB8AABeAAFgAAFiAACAAAFeBiqPAAA2BiwdBivlBiuXAAGKAAACAABeAADKAAB4AAByBjPJBjOVBjNXBjMZBjLnBjKjBjDPBjClBi9dAAC6BjBbBjApAACCAAB8AABQAABeBjJbBjIlBjHpAACCAAB8AABeAABQAAB4AACAAAB-AAB6AACcAAByBogfBlpNBloXBj3JBjmLBjXPAAG8BjflBjaTAAA4BjcdAAHcBjehAAG-AAAaBjldBjiTAAA4BjkhAAC-AABaAAGQBjoTAAA4BjwhBjrdAAC-BjtPAAG8BjvlAAG-AAGQBj2lBjzdAAHcBj1PAAG8AAAaAABaBkLLBj6VAAACBkKlBj9jAAAEBkDPBkATAAA2BkChAACoAACYBkJdBkGTAAGKBkIhAAC-AACYAAC8AACsBktTBkUhBkPlAABIBkRPAAA2BkTdAAC-AAGQBkWPAAA2BkedBkZlAAGKBkdVBkcjAADcAABkAACsBksVBkrZBkqjBkpbBkolBknnBkmpAACCAAFkAAEsAAGQAABSAABkAADeAAEEBlHhBkwdAAC-Bk4PBkzlAACoBk3VBk2jAAF-AAD8AAAsBlGjBlFVBlEZBlDbBlClBlBnBlApAACCAAFkAAEmAAGQAABSAAAUAAAsAAEQBlnlBlYPBlXVBlWZBlVjBlOdAAC6BlUbBlTnBlSpAACCAACMAAEsAABSAABkAAAUAAAsBlmdBllVBlkZBljbBlijBlhnBlgpAACCAACMAAEsAABkAABSAAAUAAAsAAAaAABaAACIBnDLBmuJBmBPBluVAAA8BlwTAAA2Bl6hBl5XBl0dAAC-Bl2jAABkBl4lAACoAACsAAAOBmAXBl_lBl-jAACaAACYAABaAAAOBmVdBmEhAAC-BmMTBmHVAAAsBmLXBmKlAAGKAACsAAAOBmUlBmPVAAHUBmTXBmSjAAFqAACYAAAOAABaBmtlBmehBmZVAAHGBmdXBmcjAABkAAC8AAAOBmsTBmhVAAAsBmrXBmkZAAAUBmqpBmpbBmojAABiAAC8AABSAAC2AAAOAAAaAAGQBnCTBm5hBm4XBmzlAABIBm1PAAA2Bm3dAAC-AAGQAACIBm7PAAA2BnBdBnAlBm_XAAGKAACIAAG-AAFoAAAIBofVBnoTBnNhBnIjAACYBnMXBnLlAABIAABMAAAEBnfjBnQdAADcBnSPAAA2BneZBndnBncXBnblBnabBnZpAACCAAFkAABSAAGQAACIAAFmAACEBnhPAAA2BnndBnmXBnllAAGKAABMAAAEAAGsBoeJBoFhBoEZBntdAAC-Bn3PBn2XBn1bBnyjAAF-Bn0lAACoAABMAABSAACIBoDjBoCnBoBXBoAbBn_lBn-pAACCAAFkAAGQAABSAACIAAFmAAGsAACEBodjBocpBobbBoalBoTPBoSXBoNdAAC6BoRZBoQnAACCAACKAACEAACIBoZnBoYXBoXZAACCAACEAACIAACKAABaAABSAACMAACGAAAIAACeBp6XBo_NBo-lBopJBomTAAA4BoohAAG-AABGBovLBosVAAACBoujAAAEAABUBo3TBoyhAABIBo0dAAGKBo2PAAA2AAAWBo9hBo6PAACoBo8dAAC-AAAWAABGAABeBpdLBpWJBpLPBpEVAAA8BpKlBpHTAAA2BpJhAACoAABGAABeBpVdBpOhAAC-BpUTBpRVAAAsBpTlAAGKAABeAABGAAAWBpchBpbTBpalAABIAABeAAAIAAByBprhBpqVBpjTBpilAABIAABeBppjBpmPAAF-BpodAAC-AAAWAAB4AACeBp5TBp4VBp3JBpwPAAA2Bp2dBp1ZBp0jAADcAAB4AACEAAAWAAByAACeAABGAACIB4LDByuPBtRdBryJBqtLBqWfBqDRAAAWBqNNBqGVAAAcBqITAAAYBqKhAAAgBqMjAACgAACYBqPTAAAYBqRhAAAgBqTVAAAcBqVjAACgAACYBqgRBqZhAADOBqbTAAAMBqdVAAEABqfjAAG6AACYBqmhBqjVAAEEBqljAABkAABUBqsTBqpjAAEQBqrVAAAsAABUAABGBrbNBq4hBqxlAAG-BqzRAADOBq1fAAAgBq3XAAAyAACSBrGTBq7fAAAYBq9RAAAMBrDjBrAlAAEOBrCVAAC8AAB0BrFXAAA4AACQBrOfBrJlAAHQBrNVBrMXAAHkAABIAAHoBraRBrVVBrSlAAGaBrUXAAESAABIBrZlBrYjAAGyAACYAAHoAABGBrtVBrejAAC8BroRBrhfAAAWBrjhAADOBrnXBrmlAAC6AABMAAAEBrsXBrrlAAC6AABMAAAEBrxlBrwXAAC6AAACAAGWBsUTBr1hAAAaBr3fAAAYBr5RAAAMBsHVBr8jAAC8BsGLBsBNBsAXAAACAACQBsFlBsEXAAC6AACQAABuAABkBsTLBsONBsNjBsMlAABMAAB0AABUBsSlBsRXAAC6AAEUAAB0AAEGBs0hBsXRAADOBsZfAAAgBsnjBscVAAC8BsmLBshNBsglAABMAAB0BsllBskXAAC6AAA4AAB0AAAsBszLBsuNBstVBssXAAACAACQAABUBsyXBsxlAAC6AAD4AAA4AAD6BtGLBtBNBs8VBs5lAAGWBs7XAAACAABIBtAlBs_jAABMAACYAAHoBtFlBtEXAAC6AAA4AAG-BtMNBtLVBtKjAAC8AABkAAAsBtQVBtPjAAC8AABkAAAsBvvNBvulBt3JBtWfAAHQBtsRBthLBtaVAAEABtcjAABMBteTAAAMBtghAAG-AACYBtjTAAAMBtlhAAG-BtnVAAGaBtrXBtqbAAECAAF4AAGABt2XBtvTAAA4BtzLBtyhAAG-AABGBt1hAAG-AABGAAFcBuPLBuKXBt7VAAACBt9jAAAEBuDRBuATAAAMBuChAADSAACYBuJfBuGTAAGSBuIhAAAgAACYAABUBuMVAAGWBuOjAABMAACuBuzhBuYTBuTRAAAMBuVfAAAgBuXXAABIAAFcBuiRBubXAADSBuhVBuefAAAgBugjAAF8AACuAAAsBukfAAAgBuyjBuxVBuwXBuvZBuubButnBuspAACCAAEqAAEgAAFYAAAUAAFcAAAsAAD6BvNTBu2RAAAMBu-fBu5XAAGSBu9jBu8VAACkAAHKAABkBvMVBvLjBvKXBvJZBvIbBvHnBvGpAACCAAEqAAEsAAFYAACqAAFcAABkAAEGBvtVBveRBvRfAAB0BvdXBvcZBvbbBvajBvZnBvYpAACCAAEqAAEsAABkAAF4AAAUAAGABvsfBvrXBvqZBvpbBvojBvnnBvmpAACCAAEqAAEsAABkAAF4AAAUAAGAAABGAAAsAADEBxNLBw4JBwPRBv8fBv1jAACgBv3hAAAgBv5TAAAMBv7VAAEAAACYBv-TAAAMBwIhBwBjAABkBwHlBwEVAAEABwGXAADSAACuAADABwOXBwLVAAEABwNjAAHEAACYAAGABwlfBwShAAAgBwcTBwVjAACgBwblBwYVAAAsBwaXAAGSAACuAADABwklBwfVAAHMBwjXBwijAACgAACYAAGAAADEBw3XBw2lBwthBwqVAAHGBwsjAABkAABUBw1TBwwVAAAsBw0jBwzbAABiAAFYAABUAABGAADEAAFcBxMhBxDTBw8RAAAMBw-fAAAgBxCXBxBlAABIAADEAAFcBxLXBxKlBxHRAADSBxJfAAAgAADWAADEAAA4AAFaBytjByaVBxlhBxSRAAF8BxUTAACYBxWfAAAgBxkJBxjZBxinBxhXBxgbBxflBxepAACCAAEqAADEAAFYAAFcAAFOAAFWAADWBx5TBxofAACkBxqRAAAMBx4JBx3ZBx2nBx1XBx0bBxzlBxypAACCAAEqAADEAAFYAAFcAAFOAAFWAAFaByZJByKRBx9fAABUByJZByInByHXByGbByFlByEpAACCAAEqAADEAAF4AAGAAAFOAAF6ByYfByXZByWnByVXByUbByTlBySpAACCAAEqAADEAAF4AAGAAAFOAAF6AABGAAFaByihByfRByeXAADQAAACByhfAAAgAADYBysTBylRAAAMByrfByqlBypXAAGSAAACAADEAADYAAHCAAGuB3QlB0xNBzGJByzfAAHQBy_RBy2VAAGaBy-XBy5TAAAMBy7hAADSBy9bAAECAABEAAAmBzFXBzCTAAA4BzEhAAG-AABGAAEyBzaLBzZXBzKVAAACBzMjAAAEBzSRBzPTAAAMBzRhAADSAACYBzYfBzVTAAGSBzXhAAAgAACYAABUAAEyBz2hBzfTBzeXAABIAAEyBzjRBziXAADSAAEyBzlfAAAgBz1dBz0VBzzZBzyXBzxbBzwjBzvnBzupAACCAAFQAAEgAAD6AABEAAEyAAAUAAAsAAAWB0OTBz5RAAAMBz9fBz8XAAGSAAEyB0NdB0MVB0LZB0KXB0JbB0IjB0HnB0GpAACCAAFQAAEsAABkAABEAAEyAACqAAEGAAAWB0wdB0vVB0gRB0TfAAB0B0fZB0eXB0dbB0cjB0bnB0apAACCAAFuAAEsAABkAABEAAEyAAAUB0ufB0tZB0sXB0rbB0qjB0pnB0opAACCAAFuAAEsAABkAABEAAEyAAAUAABGAAAsAAAaB15LB1uJB1LfB06RB03VAAB0B05XAACSAAAmB08hAAAgB1CTB0_VAAAsB1BXAAGSAAAmB1KdB1FVAAHMB1JXB1IjAACgAACYAAAmAAAaB1dRB1ShB1PVAAEAB1RXAADSAAAmB1UTAAAMB1cXB1bdB1YVAAEAB1ajAAHEAACYAAAaAAEyB1tdB1kVB1hhAAHGB1jTAAAsAABGB1sjB1nhAABkB1rTB1qbAABiAABEAABGAABUAAAWB14TB13XB1yhAABIB10fAAGSB12RAAAMAAFUAAEyAADGB2TTB2SXB19RAAAMB1_fAAGSB2RdB2ChAABIB2QZB2PVB2OnB2NJB2MbB2LjB2KpAACCAAFQAAGwAABEAAFUAAFSAAAkAAFIAAAWAAEyB2rhB2qXB2XRAADSB2ZfAAAgB2pdB2oZB2nVB2mnB2lJB2kbB2jjB2ipAACCAAFQAAGwAABEAADGAAFSAAAkAAFIAAAWAAEyB3PdB3OJB3NVB2-RB2xfAAB0B29ZB28nB27XB26bB25jB24pAACCAAFuAAHSAABEAAEyAAFyAAFIB3MfB3LZB3KnB3JXB3IbB3HjB3GpAACCAAFuAAHSAABEAAEyAAFyAAFIAABGAAAkAADGAAAaB4KdB4JVB3sRB3VTAAAMB3rhB3iJB3ZLAAEAB3fNB3cfAAAgB3eXAAESAAEyB3hjAAF8AABMB3kjAAF8B3qNB3pLB3obAADuAABEAAD2AADGAAGEB4IfB4FTB34LB3xJAAAsB31NB30bAADuAABEB33hAAAgAAG-B4CNB37jAACkB3_JB3-XAAA4AAEyB4BhAAAgAABkB4EjAACkAABMB4HhAAAgAAGEAAGGAABKAADEB91RB54fB5HPB4QdAAAWB5AjB4TVAABUB4pLB4cJB4XTAAD6B4ZhAABkB4bXAACQAAGAB4iNB4fXAAAEB4hlAABMAADEB4mTB4lhAABGAAFaB4oXAACQAAA4B49NB42JB4vTB4ulAAD4AADEB4zhB4ylAABuAADEB41XAACQAAGAB48TB45XAACQB47hAABGAAHKAAAsB4_XAACQAAACB5GlB5DVAAB0B5FXAACSAACuAADAB5zVB5KlAAB0B5MjAABUB5ydB5hTB5YLB5RJAAAsB5VNB5UbAADuAABEB5XhAABGAABuB5gNB5dJB5cbAABOAABEB5fhAABGAABkAABMB5xhB5qJB5lLAAEGB5pNB5obAAEIAABEAABMB5wNB5vLB5ubAADuAABEAAD2AADGAAEcAADAB53XB52lAACSAABKAAAmB7-PB79dB7ENB6XLB6QJB6BhB6AlAAG-AABeB6JTB6EjAAEQB6GVAAAsB6IXAAA4AACmB6PXB6MVAAACB6OlAAC6AABeAAB6B6WlB6TXAAC6B6VjAABMAACmAABeB6pJB6chB6blAAG-AABeB6kTB6jlB6gXAAA4B6ijAAEOAACmAABeB6oXB6nlAAC6AABeAAB6B61hB6sTAAAaB60lB6zVB6wXAAC6B6yjAAC8AACmAAAsAABeB6_TB6-jB65VAAC8B69lB68XAAC6AAHAAABeAABkB7DVB7CjAAC8AABkAAAsB7qLB7fJB7ShB7JTAAAaB7LVAAEEB7NjAABkB7RXB7QlAAC6AABeAACmB7aTB7VjAAEQB7ZXB7YlAAC6AABeAACmB7eXB7dlAAC6AABeAAB6B7jTB7ihAAAaAAByB7phB7oXB7nlAAC6AABeAAA4AAByB78jB7tVAAC8B7zTB7ylB7xXAAC6AAACAABeB77hB76JB75lB74XAAC6AAACAABeAAAsAACcAAB4AAA6B90dB9zlB80NB8JLB8IXB8FVAAACB8HjAAAEAABWAAEyB8hTB8OJB8NXAAA4AAEyB8ShB8RXAABIAAEyB8gXB8fVB8eZB8dbB8cjB8bnB8apAACCAAB8AAEsAABkAABEAADkAAGkAAEyB8zhB8kJAAG-B8yXB8xVB8wZB8vbB8ujB8tnB8spAACCAAB8AAF0AAHYAABEAAAUAAAsAAEyAADiB9OLB9DTB9CXB85hAABIB9BJB9AbB89VAAAsB8_jAABiAABWAABEAAByAAEyB9NhB9MJB9LXB9IVAAHGB9KjAABkAABWAAEyAADGAADiB9gTB9fVB9ShAAHoB9eZB9djB9cnB9bXB9abB9ZpAACCAAB8AABEAAEyAACAAAB4AAFIAAAkB9yhB9xJB9wXB9vbB9upB9tVB9sZB9rjB9qnAACCAACAAAB4AAFIAAAkAAB8AABEAAEyAADGAADiAABeAAA6CA9fCA8PB_FdB_EXB-ZNB-CJB99hAAAyB9_TAAA4B-BlAAC6AABaB-ILB-FVAAACB-HlAAC6AACsB-STB-LhAAAaB-NlAAC6B-RVB-QjAAC8AABkAACsB-UlAAC6B-YVB-XjAAC8AAD8AAAsB-xLB-mTB-dhAAAaB-jJB-gVAAAsB-ilAAC6AACsB-llAAC6AAG-B-wJB-thB-qVAAEEB-slAAC6AACsB-vlAAC6AABaAAAIB-zlAAC6B_DVB-6TB-3hAAAaB-5jAAC8AABMB_CJB_BZB_AhB-_jAAC8AABMAABaAACEAAAIAACeAACICA7XB_4NB_PLB_OlB_LVAAACB_NjAAAEAAC4AADEB_lTB_SJAAA4B_WhB_VlAABIAADEB_kVB_jZB_ijB_hbB_glB_fnB_epAACCAAEqAAEsAADEAABSAABkAADoAAGiB_3hB_2lB_pJAAG-B_1VB_0ZB_zbB_yjB_xnB_wpAACCAAEqAAF2AAHWAABSAAAUAAAsAADEAADgCAWLCALTCAKlB_9hAABICAJJCAAVAAAsCACZAAAUCAIpCAHbCAGjAABiAAC4AABSAAC2AAFaAADECAVhCAUJCATlCAQVAAHGCASjAABkAAC4AADEAAAIAADgCAoTCAnlCAahAABICAmZCAlVCAknCAjjCAibCAhpAACCAAEqAABSAAGuAAFOAACeAACEAADECA6hCA5JCA4VCA3ZCA2jCA1nCA0bCAzlCAypAACCAAEqAADEAABSAAFOAAGuAACEAACeAAAIAADgAACIAAAGCBvPCBudCBtXCBENCBDlAAC6AABeCBYLCBPhCBMJCBJVAAEECBLlAAC6AABeCBOTAAAaAAAICBXTCBWJCBTVAAAsCBVlAAC6AABeAAByAABGCBsVCBjTCBchAAAaCBiJCBhZCBgjAAC8AAB4AACEAAByCBrJCBqhCBpZCBojAAC8AAB4AACEAABGAAAIAACeAACIAAA6AAAGCS4TCIxhCFuJCD7LCB2VAAAsCC4RCB5fAABGCCRdCB8PAAAaCCKBCB_DAADgCCDNCCClAAG-AABeCCFjAABkCCJXCCIlAABIAABeAACmCCQlCCNNAAG-CCPXAABIAAAmAABKCCtBCCeNCCVjAABkCCXXAAA4CCdDCCaZAAAUCCcPAAAGAAC8AACmCCkDCChjAABkCCjPAAAGAAC8CCoXCCnlAABIAABeCCsPCCrjAABkAACmAADMCC3lCCwNAAG-CCyXAABICC2PCC1jAABkAACuAAAmAADECDYPCC7dAAAaCDRfCDKDCC_BAADiCDDNCDClAAG-AADECDFjAABkCDJlCDIXAABIAACuAADACDQXCDNNAAA4CDPlAABIAACsAAAOCDVXCDUlAABIAAB0CDXjAABkAABUCDolCDbjAABkCDdXAABICDnfCDmBCDlDCDiNAAG-CDkdAAA6AAC8AAAOAAAmAABUCD6BCD5DCD4fCDzNCDuZAAAUCDwXAAA4CDydAAA6AAC6CD1dAAA6CD3jAABkAAC8AAB0AACsAABKCEjNCD-lAAG-CESRCEBfAABGCELBCEKDCEFdAADgCEHXAAA4CEJPAAAGAAC6AABeCEPPCEOdAAAaAADECERXAAA4AAEyCEUXAAA4CEiDCEhfCEcBCEZPAADiCEbdAAA6AAC6CEgPCEfdAAAaAADEAAEyAACSAACICE9VCEmjAACYCEqfCEplAAHoAABMCE8DCExBCEwXCEvlAABIAABMAAAECE7dCE0PAAAaCE6RCE5XCE4lAABIAABMAAAEAAGwAAGuAAB4CFVRCFMBCFBfAABGCFHDCFGXCFFlAABIAAGWAAACCFLXCFKlAABIAABeAAACCFUPCFPdAAAaCFTlCFSXAABIAAACAADEAAAkCFtDCFiBCFdfCFcXCFblAABIAAGWAAACCFhlCFgXAABIAAACAAB0CFsPCFldAAAaCFrfCFqlCFpXAABIAAACAADEAADYAAAkAACeCIGBCHZDCGgVCGHfCF0RAABGCF2PAADiCGGNCGBLCF6lAAGWCF8XAAACCF-bAADuCGAdAAA6AAC6CGDlAAHoCGFjAACYAADwAACyCGJjAACYCGRXCGMlAABICGQLCGPNAAACAACyAADwCGfLCGeRCGdNCGWlAAGWCGYPAAAGCGabAADuCGcdAADgAAC6AACyAACQAAAKCHGLCGxfCGkPAADiCGwNCGnRAABGCGpdAAA6CGvjCGsXAAAECGulAABMAAC6AAC8AACyCG_RCG-NCG1dAADgCG3PAAAGCG9jCG6XAAAECG8lAABMAAC6AAC8AACyCHFjCHENCHDlAABMAAB0AACyAABUCHYNCHNfCHMXCHLlAABIAAGUAAAACHTRCHSXCHRlAABIAAGUAAAACHXlCHWXAABIAAAAAAB0AACyCHzRCHcfAABGCHoLCHnNCHmlCHhVAAGWCHjXAABICHljAABMAACmAABeAACyCHyNCHxlCHsXAABICHwjCHvVAACYAAAAAAAKAABeAACyCH_VCH-XCH9NCH4LAAACCH6lAABICH8jAACYAADwAACyAACICIFLCIEXCIDlAABIAACsAAAOAAEACIiPCIJdAAAaCIhlCIMXAABICIcLCIbNCIQVAAGWCIURCITjAABMAACuCIafCIZDCIYjAABMAACuAAAOAADUAACyCIgjCIfVAACYAAAAAAAKAADECIwXCIllAABICIrLCIqNCIpVAAACAABKAACyCIvVCIujAACYAADwAAA8AAEyCO3JCJgNCJflCI2XAAA4CJejCI5LAABMCJLRCI8fAAD4CJEdCI_PAAEOCJDBCJCDAAHiAAAgAAEyCJKPCJJBCJIDAAAGAAAgAAC-AAE-CJVPCJUDCJTfCJQBAAHgCJSdAAEOAAC-AAE6AACICJdBCJcDCJbfCJadAAA6AAE-AAE6AACIAAEyAAGOAAGCCL0LCKVRCJqfCJljAAD6CJplCJoXAACSAAGOAABoCKUDCJ_BCJ0dCJvjAAHWCJzlCJyXAADsAAGOAABoCJ2PAAAGCJ-lCJ5VAAAsCJ9jCJ8bAABiAAE8AAC8AAGCCKTdCKIPCKDjAAEQCKHlCKGXAAC6AAGOAABoCKSlCKLVAAAsCKRXCKQbCKPjAABiAAF-AABEAAAmAAGCAAC-AAAgCLbfCLADCKrBCKgPCKbjAAHYCKflCKeXAACWAAGOAABoCKidAAA6CKqlCKlVAAAsCKpjCKobAABiAAE8AAC8AAGCCK_dCK0PCKvjAAEQCKzlCKyXAAC6AAGOAABoCK-lCK3VAAAsCK9XCK8bCK7jAABiAAF-AABEAAAmAAGCAAC-CLaXCLNdCLMlCLFPAAC6CLLbCLIVAAAsCLKjAABiAAF8AABSAAGCCLZPCLYlCLXpCLSVAAAsCLWjCLVbAABiAABSAAF8AAEuAAGCAADOAACICLzDCLoBCLjjCLilCLhbAABiAAE4AAGCCLnXCLmVAAAsAABUAACQCLyPCLxdCLsjAAEQCLwXCLvlAAC6AABoAACQAAC-AACwAAAgCO2jCM7RCMCfCL5VAABUCL9PCL8XAACQAAACCMBBCMAXAACQAAACAAAkCM6DCMfBCMWVCMHdAAC4CMJPAAAGCMVZCMUnCMTXCMSbCMRlCMQpAACCAAEuAAGCAAE8AAE-AAFCAAFECMYPAAAGCMedCMdlCMcXAADsAAACAAGCAAGoCMpPCModCMjVAAC8CMnlCMmXAAC6AAACAAGCAAC-CM5dCM4VCM3ZCM2nCM1XCM0bCMzlCMypAACCAAEuAAGCAABEAAEyAAFCAAFIAAAkAAC-AAAgCOTfCNwDCNVBCNEPCNBVAABWCNDXAACUAAACCNGdAAA6CNUVCNTZCNSnCNRXCNQbCNPlCNOpAACCAAEuAAGCAAE8AAE-AAFCAAFEAAGoCNfPCNedCNZVAAC8CNdlCNcXAAC6AAACAAGCAAC-CNvdCNuVCNtZCNsnCNrXCNqbCNplCNopAACCAAEuAAGCAABEAAEyAAFCAAFIAAAkAAC-COCPCOBVCOApCN1dAAC8CN_lCN-bCN9nCN8XCN7ZAACCAACEAACIAAFCAABSAAGCAAEuAACeCOSdCORVCOQZCOPXCOObCONnCOMlCOLpAACCAAEuAAGCAAFCAABSAACIAACEAACeAADOCO1DCOuBCOtVCOsZCOrnCOqXCOjPCOilCOddAAC6COhbCOgpAACCAAEuAAE4AAGCCOpbCOolCOnpAACCAAEuAAGCAAE4AAE6AAFCAAFGAAGmCO0PCOzdCOyVAAC8AAGmAAC-AACwAAAgAAGqCP5LCP4NCP3lCPkXCO9VAAACCO_jAAAECPVRCPMPCPDdAAC6CPLpCPKBCPHDAAAGCPJfAACSAAAgAAC-AAEuCPUBCPTdCPQDAADsCPSfAACSAAAgAAC8AAF-CPjfCPiDCPdBCPaPAACWCPcdAAA6AAC8CPhPCPgdAAC6AAC-AAF-AAF8AABUCPoRCPnjAABMAAGOCP2DCP1fCPwBCPtVAAGWCPvjAABMAAGOCP0PCPzjAABMAAGOAAEyAAE6AACIAAGCAACyCS3NCS2jCRZfCRGVCP_RAABUCQjDCQSBCQDPAABWCQFdAAA6CQRXCQQZCQPbCQOlCQNnCQMpAACCAAEuAAEsAAGCAAE8AADeAAE-CQidCQVPAAC8CQhXCQgZCQfbCQelCQdnCQcpAACCAAEuAAEsAAGCAABEAAEwAAEyAAC-CQ1dCQmPAAC8CQ0BCQzXCQyZCQxbCQwlCQvnCQupAACCAAEuAAEsAAGCAABSAAE2AACIAAAGCRFPCREBCRDXCRCZCRBbCRAlCQ_nCQ-pAACCAAEuAAEsAAGCAABSAAE2AACIAAC-AADOCRYlCRXXCRKRAACQCRWDCRRBCROPAACUCRQdAAA6AAEECRVPCRUdAAC6AAC-AAA8AAEAAAAAAAGCCS1DCSWBCR3RCRuVCRfdAAC4CRhPAAAGCRtXCRsZCRrbCRqlCRpnCRopAACCAAEuAAEsAAGCAAE8AADeAAE-CR2lCRxPAAAGCR1dCR0XAADsAAAAAAEEAAGCCSVVCSUXCSHPCSGlCR9dAAC6CSFZCSEbCSDnCSCpAACCAAEuAAEsAAE4AACqAAGCCSTdCSSZCSRbCSQlCSPnCSOpAACCAAEuAAEsAAGCAAE4AACqAAAWAAE6AAEGCSiPCShdCSaVAAC8CSglCSfRCSeXAAC6AAAAAAEGAAGCAAC-CS0dCSzRCSyVCSxXCSwZCSvbCSulCStnCSspAACCAAEuAAEsAAGCAABEAAEwAAEyAAA8AACwAAC-AAAgAABkAACyCcihCY9JCWolCS9NAAG-CUXLCTuRCTFfCTCVAAB0CTEXAACSAAA0CTZPCTMdCTJVAAEECTLXAAC6AAA0CTOVAAHGCTYXCTVBCTSDAAAGCTUjAABkAACkCTXjAABkAADcAAA0CTtBCTkDCTdVAAHGCTjXCTgdAADsCTijAABkAAC8AAA0CTsdCTnVAAHGCTrXCTqjAABkAACkAAA0AAAYAAA2CUWDCUFBCUAfCT3PCT0VAAB2CT2XAACWAAA0CT5VAAHGCT_XCT8dAAA6CT-jAABkAAC8AAA0CUCVAAHGCUEjAABkAABUCUVPCUMdCUJVAAEECULXAAC6AAA0CUUfCUPVAAHGCUTXCUSjAABkAADcAAA0AAEWAAA2AAAMCVhRCVgVCUbfAAB0CU9PCUuDCUtZCUsXCUhdAAC6CUjBAAAGCUrnCUqbCUpjCUopAACCAAEqAAGuAAAwAAFOAAEiAAFACU8jCU7pCUydAAC8CU6bCU5nCU4XCU3ZAACCAAFAAAEiAACAAAAwAAB8AAB4CVfBCVQDCVPZCVEdCVDXAADsAAEiCVOnCVNXCVMbCVLjCVKpAACCAAEkAAHIAAAwAAEiAAFMAAFACVedCVdZCVcXCVbnCVabCVZjCVYpAACCAAB8AAB4AAAwAACAAAEiAAFAAAAYAAA2AAAiCWnDCWQBCV3fCV2XCVnPAACWCVpdAAA6CV1ZCV0VCVznCVybCVxjCVwpAACCAAEkAAHIAAAwAAFMAAAiAAFAAAEiCWPVCWOZCWNjCWMnCWFPCWEXCV_dAAC6CWDbCWCpAACCAAEeAAAwAAEiCWLpCWKXCWJbAACCAAAwAAEiAAEeAAFKAAHmAAFAAAAiCWmPCWVdCWUXAAC6AAEiCWlfCWkVCWjZCWiXCWhnCWgbCWfjCWepAACCAAEqAAGuAAAwAAFOAAEiAAFAAAAiAAEWAAA2AAAMCYGRCXbPCW4LCWvfCWuVAAEGAAGYCWzdCWyVAAEEAAGYCW3BCW2DAAAGAABeAADECXONCXFfCW8dAAAWCXEBCXDVCXAjAABUCXCbAAEIAAAwAAGYAADECXNXCXIdAAAyCXMBCXLDAAAGAABeAADEAAEiCXaVCXZjCXSfAABUCXYDCXVBAAAGCXXdAAC8AADEAABeAABMAAAiCYFBCYEdCXnLCXifCXhVAAEGAAGYCXmDCXlVAAGiAAGYAABeCX7NCXwfCXvVCXsjAABUCXubAAEIAAAwAAGYCX6DCX5VCX2ZCX1bAADqAAAwCX4jAAC4AABmAAGYAABeCYDVCYCjCX_fAABUCYBDAAC4AABeAABMAAAiAAGIAAA2CY8fCY7DCYoBCYRLCYOPCYNVAAGkAAGYCYQdAAA6AAGICYfNCYUdAAA6CYePCYdVCYYjAABWCYcZCYbbAADmAAAwAABmAAGYAAGICYnVCYmjCYjPAABWCYldAAA6AAGIAABMAAAiCY6PCY5dCYuLCYtVAAEEAAGYCYyNCYxXAAAyAAEiCY4VCY3ZCY2jAAC8AABMAAFAAAAiAADEAAA2AAAMAAGMCchNCZsLCZrXCZolCZDVAAACCZFjAAAECZZRCZQPCZJdAAC6CZPBCZMDAAAGCZOfAACSAACkAADcCZYBCZXdCZUDAADsCZWfAACSAACkAAC8AAA2CZnfCZmDCZhBCZePAACWCZgdAAA6AAC8CZlPCZkdAAC6AADcAAA2AAAMAABUCZqVAAACAAGYAAEiCcgVCbLRCa2jCZxfAABUCaVPCaEDCZ1dAAC8CZ3BAAAGCaDXCaCZCaBbCaAlCZ_nCZ-pAACCAAEqAAEoAADEAAAwAAAUAAEiCaGdAAC8CaUBCaTXCaSZCaRbCaQlCaPnCaOpAACCAAB8AAE0AABeAAAwAAAUAAEiAAA6Ca1BCamDCaZdAAC4CalXCakZCajbCailCahnCagpAACCAAEkAAEmAAGIAAAwAAAUAAEiCa0dCazXCayZCaxbCawlCavnCaupAACCAAB8AAE0AABeAAAwAAAUAAEiAAAYAAA2CbKlCa5fAAB0CbJDCbCBCbBXCa-PAAAGCbAdAADsAAEQAAAKCbIPCbHXCbGdAAC6AAFqAAAKAAA2AACgAADwCcfDCb-fCblBCbUPCbRjAABWCbTlAAB2AADwCbWdAAA6CbkjCbjXCbiZCbhbCbglCbfnCbepAACCAAEkAAEmAAGIAAAwAAAUAAEiAAEQCb9PCbudCbpjAAC8CbtXCbslAAC6AADwAAAKCb8jCb7XCb6ZCb5bCb4lCb3nCb2pAACCAAEqAAEoAADEAAAwAAAUAAEiAAFqAAA2CcejCcZBCcYlCcXpCcOPCcNXCcGdAAC6CcMZCcLbCcKnAACCAAEgAAAwAAAUAAEiCcWnCcVXCcUZCcTbAACCAAAwAAAUAAEiAAEgAAEeAAGMCcdPCccdAAC8AAEWAAA2AAD6AAAMAAAsAACyCeilCehXCdcLCc9RCcofAACSCcwNCcvbCcsVAAACCcujAAAEAACYAAAwCc8DCc3BCc0dAADsCc2PAAAGAAAaCc7PCc6dAAC6AAC-AAA2AAAgCdbfCdONCdNDCdGBCdDVAAACCdFjAAAEAACYCdMPCdJVAAACCdLdAAC6AAC-AAA2AAAMCdaDCdVBCdSPAACWCdUdAAA6AAAaCdZPCdYdAAC6AAC-AAA2AAAMAABGCd-NCdtfCdgRAACSCdsDCdnPCdkBAACWCdmdAAC6AAC-CdrdCdqBAAA6AAA2AAAaAAAMCd9RCd2PCd1DCdydAAC6Cd0BAAAGAAC-AAAgCd8dCd7BCd6DAADsAAAgAAA2AAAaAABGCeSRCeJPCeCfAACSCeIDCeFdAAC6CeHBAAAGAAC-AAAgCeRdCeQBCeNfAACSCePDAADsAAAgAAA2AAAaCegfCefDCeaPCeXBAACWCeZdAAC6AAC-CeeBCeddAAA6AAAaAAA2AAAMAABGAAEiAAGC"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_027 : witnesses027.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses027.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_028 : witnesses028.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses028.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_029 : witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_027
#print axioms checked_028
#print axioms checked_029

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03555
