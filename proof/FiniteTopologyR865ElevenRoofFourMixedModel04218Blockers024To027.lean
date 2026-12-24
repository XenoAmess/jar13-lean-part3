module

public import FiniteTopologyR865ElevenRoofFourMixedModel04218MaskWindow005
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_006177 : MaskForcesClause (m := 21) fixedMasks 8 96 := by
  exact mask_tree_join 4 forces_006178 forces_006775
theorem forces_004917 : MaskForcesClause (m := 21) fixedMasks 8 64 := by
  exact mask_tree_join 5 forces_004918 forces_006177
theorem forces_007664 : MaskForcesClause (m := 21) fixedMasks 33024 72 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 4 (.pivot 16 (.pivot 9 (.leaf 15) (.pivot 1 (.pivot 2 (.leaf 20) (.pivot 10 (.leaf 127) (.pivot 0 (.pivot 12 (.leaf 104) (.pivot 7 (.leaf 6) (.pivot 17 (.leaf 102) (.pivot 14 (.leaf 85) (.leaf 26))))) (.pivot 17 (.leaf 102) (.pivot 14 (.pivot 7 (.leaf 14) (.leaf 8)) (.leaf 62)))))) (.pivot 17 (.leaf 102) (.pivot 0 (.pivot 2 (.pivot 7 (.leaf 75) (.pivot 14 (.leaf 50) (.pivot 10 (.leaf 127) (.leaf 26)))) (.pivot 10 (.leaf 127) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 28)) (.leaf 77)))) (.pivot 14 (.pivot 7 (.leaf 14) (.pivot 12 (.leaf 104) (.pivot 13 (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 128)) (.leaf 12)) (.leaf 87)))) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 105)) (.leaf 114))))))) (.pivot 9 (.pivot 17 (.leaf 220) (.pivot 1 (.pivot 2 (.leaf 64) (.pivot 0 (.pivot 7 (.leaf 6) (.pivot 14 (.leaf 85) (.pivot 10 (.leaf 111) (.leaf 26)))) (.pivot 14 (.pivot 7 (.leaf 14) (.pivot 10 (.leaf 111) (.leaf 94))) (.leaf 50)))) (.pivot 2 (.pivot 0 (.pivot 14 (.leaf 112) (.pivot 7 (.leaf 8) (.pivot 10 (.leaf 111) (.leaf 26)))) (.pivot 14 (.pivot 7 (.leaf 14) (.pivot 12 (.leaf 33) (.pivot 13 (.pivot 11 (.pivot 18 (.leaf 78) (.leaf 12)) (.leaf 128)) (.leaf 87)))) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 105)) (.leaf 114)))) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 72)) (.leaf 79))))) (.pivot 1 (.pivot 2 (.pivot 17 (.leaf 190) (.pivot 10 (.leaf 13) (.leaf 21))) (.pivot 0 (.pivot 7 (.leaf 6) (.pivot 14 (.leaf 85) (.leaf 19))) (.pivot 7 (.pivot 14 (.leaf 14) (.leaf 50)) (.leaf 8)))) (.pivot 2 (.pivot 0 (.pivot 17 (.pivot 7 (.leaf 192) (.pivot 14 (.leaf 169) (.leaf 19))) (.pivot 14 (.pivot 10 (.leaf 185) (.leaf 21)) (.pivot 7 (.pivot 10 (.leaf 110) (.leaf 21)) (.leaf 19)))) (.pivot 7 (.pivot 14 (.leaf 14) (.pivot 17 (.pivot 11 (.leaf 189) (.pivot 10 (.leaf 18) (.leaf 191))) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 105)) (.leaf 114)))) (.pivot 17 (.pivot 11 (.leaf 189) (.leaf 128)) (.pivot 14 (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 128)) (.leaf 180)) (.leaf 19))))) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 28)) (.leaf 205)))))) (.pivot 1 (.pivot 16 (.pivot 9 (.leaf 15) (.pivot 2 (.leaf 20) (.pivot 0 (.pivot 7 (.leaf 6) (.pivot 14 (.leaf 85) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 16)) (.leaf 39)))) (.pivot 7 (.pivot 14 (.leaf 14) (.pivot 11 (.pivot 17 (.leaf 189) (.pivot 18 (.leaf 78) (.leaf 42))) (.leaf 16))) (.leaf 8))))) (.pivot 14 (.pivot 0 (.leaf 85) (.pivot 11 (.pivot 18 (.leaf 78) (.leaf 47)) (.pivot 9 (.pivot 7 (.leaf 14) (.pivot 2 (.leaf 64) (.leaf 53))) (.leaf 16)))) (.pivot 7 (.pivot 0 (.leaf 6) (.pivot 2 (.pivot 9 (.leaf 64) (.pivot 11 (.pivot 17 (.leaf 189) (.pivot 18 (.leaf 78) (.leaf 47))) (.leaf 16))) (.leaf 50))) (.pivot 9 (.pivot 11 (.pivot 18 (.leaf 78) (.leaf 47)) (.leaf 51)) (.leaf 19))))) (.pivot 9 (.pivot 16 (.leaf 15) (.pivot 2 (.pivot 0 (.pivot 14 (.leaf 112) (.pivot 7 (.leaf 8) (.pivot 11 (.pivot 17 (.leaf 189) (.pivot 18 (.leaf 78) (.leaf 47))) (.leaf 51)))) (.pivot 14 (.pivot 7 (.leaf 14) (.pivot 11 (.pivot 17 (.leaf 189) (.pivot 18 (.leaf 78) (.leaf 47))) (.leaf 128))) (.leaf 103))) (.leaf 0))) (.pivot 0 (.pivot 2 (.pivot 16 (.pivot 7 (.leaf 75) (.pivot 14 (.leaf 50) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 16)) (.leaf 39)))) (.pivot 11 (.pivot 18 (.leaf 78) (.leaf 47)) (.leaf 16))) (.leaf 0)) (.pivot 14 (.pivot 7 (.leaf 14) (.leaf 58)) (.pivot 7 (.pivot 2 (.pivot 17 (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 16)) (.leaf 117)) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 16)) (.leaf 114))) (.leaf 0)) (.leaf 58))))))) (.pivot 1 (.pivot 11 (.pivot 18 (.leaf 78) (.pivot 17 (.leaf 189) (.leaf 4))) (.pivot 4 (.pivot 10 (.pivot 17 (.leaf 18) (.leaf 2)) (.leaf 1)) (.pivot 9 (.pivot 16 (.leaf 15) (.pivot 10 (.pivot 17 (.leaf 18) (.leaf 2)) (.leaf 1))) (.leaf 16)))) (.pivot 17 (.pivot 10 (.leaf 18) (.pivot 4 (.pivot 11 (.leaf 189) (.leaf 1)) (.pivot 9 (.pivot 16 (.leaf 15) (.pivot 18 (.pivot 11 (.leaf 78) (.leaf 1)) (.leaf 3))) (.leaf 111)))) (.pivot 0 (.pivot 16 (.pivot 9 (.leaf 15) (.pivot 11 (.pivot 18 (.leaf 78) (.leaf 4)) (.leaf 2))) (.pivot 2 (.pivot 4 (.pivot 11 (.pivot 18 (.leaf 78) (.leaf 4)) (.leaf 2)) (.leaf 102)) (.leaf 152))) (.pivot 14 (.pivot 7 (.leaf 14) (.pivot 2 (.pivot 11 (.pivot 18 (.leaf 78) (.leaf 4)) (.leaf 2)) (.pivot 16 (.pivot 9 (.leaf 15) (.leaf 8)) (.leaf 152)))) (.leaf 138)))))) 33024 72 (by decide +kernel)
theorem forces_008042 : MaskForcesClause (m := 21) fixedMasks 288 32840 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 1 (.pivot 16 (.pivot 17 (.leaf 102) (.pivot 18 (.pivot 2 (.pivot 10 (.leaf 13) (.pivot 11 (.leaf 229) (.leaf 73))) (.pivot 14 (.pivot 9 (.pivot 0 (.leaf 98) (.pivot 7 (.leaf 19) (.pivot 11 (.leaf 63) (.leaf 73)))) (.pivot 0 (.pivot 11 (.leaf 95) (.leaf 73)) (.pivot 7 (.pivot 11 (.leaf 54) (.leaf 73)) (.leaf 8)))) (.pivot 11 (.pivot 9 (.leaf 63) (.pivot 0 (.pivot 7 (.leaf 6) (.pivot 10 (.leaf 135) (.leaf 26))) (.pivot 10 (.leaf 135) (.leaf 62)))) (.leaf 73)))) (.leaf 76))) (.pivot 9 (.pivot 2 (.leaf 64) (.pivot 7 (.pivot 17 (.pivot 14 (.leaf 101) (.pivot 0 (.leaf 6) (.leaf 50))) (.pivot 18 (.pivot 0 (.leaf 6) (.pivot 14 (.pivot 11 (.leaf 54) (.leaf 73)) (.leaf 50))) (.leaf 76))) (.pivot 0 (.pivot 14 (.pivot 17 (.leaf 100) (.pivot 18 (.pivot 11 (.leaf 95) (.leaf 73)) (.leaf 76))) (.pivot 11 (.pivot 17 (.leaf 99) (.pivot 18 (.pivot 10 (.leaf 111) (.leaf 26)) (.leaf 76))) (.leaf 164))) (.pivot 11 (.pivot 17 (.leaf 99) (.pivot 10 (.leaf 111) (.leaf 94))) (.leaf 157))))) (.pivot 2 (.pivot 11 (.pivot 17 (.leaf 194) (.pivot 18 (.pivot 10 (.leaf 13) (.leaf 21)) (.leaf 76))) (.leaf 156)) (.pivot 0 (.pivot 11 (.pivot 18 (.pivot 14 (.leaf 95) (.pivot 7 (.leaf 6) (.leaf 19))) (.leaf 109)) (.leaf 156)) (.pivot 7 (.pivot 14 (.pivot 18 (.pivot 11 (.leaf 54) (.leaf 156)) (.leaf 109)) (.leaf 50)) (.leaf 8)))))) (.pivot 16 (.pivot 14 (.pivot 7 (.pivot 9 (.leaf 19) (.pivot 18 (.pivot 2 (.pivot 0 (.leaf 50) (.pivot 10 (.leaf 25) (.pivot 11 (.leaf 54) (.pivot 17 (.leaf 102) (.leaf 73))))) (.pivot 10 (.leaf 25) (.pivot 11 (.leaf 54) (.leaf 28)))) (.leaf 109))) (.pivot 0 (.pivot 17 (.leaf 102) (.pivot 18 (.pivot 2 (.leaf 50) (.pivot 9 (.pivot 11 (.leaf 63) (.leaf 73)) (.pivot 11 (.pivot 10 (.leaf 135) (.leaf 74)) (.leaf 28)))) (.leaf 76))) (.pivot 18 (.pivot 9 (.pivot 11 (.leaf 63) (.leaf 128)) (.pivot 11 (.pivot 12 (.leaf 61) (.pivot 13 (.pivot 20 (.pivot 10 (.leaf 135) (.pivot 17 (.leaf 102) (.leaf 89))) (.leaf 88)) (.leaf 87))) (.leaf 128))) (.leaf 109)))) (.pivot 0 (.pivot 17 (.leaf 102) (.pivot 18 (.pivot 11 (.pivot 9 (.leaf 63) (.pivot 10 (.leaf 135) (.pivot 2 (.pivot 7 (.leaf 55) (.leaf 26)) (.leaf 74)))) (.leaf 73)) (.leaf 76))) (.leaf 85))) (.pivot 2 (.pivot 0 (.pivot 9 (.pivot 7 (.leaf 8) (.pivot 14 (.pivot 17 (.leaf 169) (.pivot 18 (.pivot 10 (.leaf 111) (.pivot 11 (.leaf 90) (.leaf 73))) (.leaf 76))) (.pivot 11 (.pivot 17 (.leaf 99) (.pivot 18 (.pivot 10 (.leaf 111) (.leaf 26)) (.leaf 76))) (.leaf 164)))) (.pivot 11 (.pivot 7 (.pivot 17 (.leaf 188) (.pivot 18 (.pivot 10 (.leaf 110) (.leaf 21)) (.leaf 76))) (.pivot 14 (.pivot 17 (.leaf 169) (.pivot 18 (.pivot 10 (.leaf 178) (.leaf 21)) (.leaf 76))) (.leaf 19))) (.leaf 156))) (.pivot 9 (.pivot 14 (.pivot 7 (.pivot 17 (.leaf 101) (.pivot 18 (.pivot 11 (.leaf 54) (.leaf 73)) (.leaf 76))) (.pivot 11 (.pivot 17 (.leaf 99) (.pivot 12 (.leaf 33) (.pivot 18 (.pivot 10 (.leaf 111) (.leaf 89)) (.leaf 12)))) (.leaf 128))) (.leaf 85)) (.pivot 7 (.pivot 14 (.pivot 18 (.pivot 11 (.leaf 54) (.leaf 156)) (.leaf 109)) (.leaf 85)) (.leaf 166)))) (.leaf 20)))) (.pivot 9 (.pivot 16 (.pivot 2 (.pivot 1 (.leaf 64) (.pivot 0 (.pivot 7 (.leaf 8) (.pivot 14 (.leaf 50) (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 164)) (.leaf 109)))) (.pivot 14 (.pivot 7 (.leaf 19) (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 128)) (.leaf 109))) (.leaf 85)))) (.pivot 1 (.pivot 0 (.pivot 14 (.leaf 98) (.pivot 7 (.leaf 6) (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 164)) (.leaf 109)))) (.pivot 14 (.pivot 7 (.leaf 19) (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 53)) (.leaf 109))) (.leaf 40))) (.leaf 0))) (.leaf 43)) (.pivot 16 (.pivot 1 (.pivot 18 (.pivot 11 (.pivot 2 (.leaf 229) (.pivot 14 (.pivot 7 (.leaf 54) (.pivot 0 (.leaf 95) (.leaf 8))) (.pivot 0 (.pivot 7 (.leaf 6) (.leaf 38)) (.leaf 40)))) (.leaf 16)) (.leaf 109)) (.pivot 2 (.pivot 0 (.pivot 18 (.pivot 11 (.pivot 7 (.leaf 55) (.pivot 14 (.leaf 50) (.leaf 38))) (.leaf 16)) (.leaf 109)) (.pivot 7 (.pivot 14 (.pivot 17 (.pivot 18 (.pivot 11 (.leaf 54) (.leaf 16)) (.leaf 109)) (.pivot 11 (.pivot 18 (.leaf 54) (.leaf 76)) (.leaf 16))) (.leaf 85)) (.leaf 58))) (.leaf 0))) (.leaf 43)))) 288 32840 (by decide +kernel)
theorem forces_008401 : MaskForcesClause (m := 21) fixedMasks 256 32872 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 1 (.pivot 17 (.pivot 10 (.pivot 16 (.pivot 2 (.leaf 57) (.pivot 14 (.pivot 7 (.leaf 26) (.pivot 0 (.leaf 34) (.pivot 9 (.leaf 21) (.leaf 8)))) (.pivot 7 (.pivot 9 (.leaf 21) (.pivot 0 (.leaf 6) (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 167)) (.leaf 165)) (.leaf 107)) (.leaf 168)))) (.pivot 12 (.pivot 9 (.leaf 21) (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 107)) (.leaf 163)) (.leaf 164))) (.leaf 162))))) (.pivot 9 (.pivot 7 (.pivot 0 (.leaf 6) (.pivot 19 (.pivot 14 (.leaf 26) (.pivot 2 (.leaf 64) (.leaf 50))) (.leaf 107))) (.pivot 14 (.pivot 0 (.leaf 34) (.pivot 2 (.leaf 64) (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 161)) (.leaf 157)) (.leaf 107)) (.leaf 160)))) (.pivot 12 (.pivot 2 (.leaf 64) (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 107)) (.leaf 163)) (.leaf 164))) (.leaf 162)))) (.pivot 7 (.pivot 14 (.leaf 26) (.pivot 12 (.pivot 0 (.leaf 6) (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 107)) (.leaf 159)) (.leaf 156))) (.leaf 158))) (.pivot 14 (.pivot 12 (.pivot 0 (.leaf 34) (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 107)) (.leaf 159)) (.leaf 156))) (.leaf 158)) (.leaf 19))))) (.pivot 18 (.pivot 11 (.pivot 16 (.pivot 2 (.leaf 228) (.pivot 14 (.pivot 7 (.leaf 54) (.pivot 0 (.leaf 95) (.pivot 9 (.leaf 63) (.leaf 8)))) (.pivot 7 (.pivot 13 (.pivot 20 (.pivot 0 (.leaf 6) (.pivot 9 (.leaf 63) (.leaf 230))) (.leaf 133)) (.leaf 84)) (.leaf 183)))) (.pivot 7 (.pivot 9 (.pivot 0 (.leaf 6) (.pivot 13 (.pivot 14 (.leaf 54) (.pivot 2 (.leaf 64) (.leaf 50))) (.leaf 84))) (.leaf 193)) (.pivot 9 (.pivot 14 (.pivot 0 (.leaf 95) (.pivot 2 (.leaf 64) (.leaf 92))) (.leaf 183)) (.leaf 193)))) (.leaf 1)) (.leaf 3))) (.leaf 132)) (.pivot 17 (.pivot 10 (.pivot 0 (.pivot 16 (.pivot 9 (.leaf 21) (.pivot 2 (.pivot 7 (.leaf 94) (.pivot 14 (.leaf 50) (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 163)) (.leaf 164)) (.leaf 107)) (.leaf 162)))) (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 170)) (.leaf 28)) (.leaf 107)) (.leaf 171)))) (.pivot 2 (.pivot 9 (.pivot 14 (.leaf 62) (.pivot 7 (.leaf 8) (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 163)) (.leaf 164)) (.leaf 107)) (.leaf 162)))) (.pivot 12 (.pivot 19 (.pivot 11 (.pivot 7 (.pivot 18 (.pivot 14 (.leaf 26) (.pivot 13 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 159))) (.leaf 109)) (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 159))) (.leaf 156)) (.leaf 107)) (.leaf 158))) (.leaf 20))) (.pivot 7 (.pivot 14 (.leaf 26) (.leaf 85)) (.pivot 14 (.pivot 12 (.pivot 16 (.pivot 9 (.leaf 21) (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 107)) (.leaf 108)) (.leaf 128))) (.pivot 2 (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 107)) (.leaf 108)) (.leaf 128)) (.leaf 20))) (.leaf 106)) (.leaf 85)))) (.pivot 18 (.pivot 7 (.pivot 9 (.pivot 11 (.pivot 14 (.leaf 54) (.pivot 0 (.pivot 2 (.leaf 8) (.pivot 16 (.leaf 63) (.leaf 20))) (.leaf 85))) (.leaf 1)) (.pivot 2 (.pivot 16 (.pivot 11 (.pivot 14 (.leaf 54) (.pivot 0 (.leaf 55) (.leaf 85))) (.leaf 1)) (.leaf 193)) (.leaf 231))) (.pivot 0 (.pivot 9 (.pivot 14 (.pivot 11 (.pivot 2 (.leaf 90) (.pivot 16 (.leaf 63) (.leaf 20))) (.leaf 1)) (.leaf 183)) (.pivot 16 (.pivot 2 (.pivot 14 (.leaf 50) (.leaf 183)) (.leaf 231)) (.leaf 193))) (.leaf 86))) (.leaf 3))) (.leaf 132))) (.pivot 9 (.pivot 16 (.pivot 17 (.pivot 10 (.leaf 21) (.pivot 18 (.pivot 7 (.pivot 11 (.leaf 63) (.leaf 1)) (.pivot 0 (.pivot 11 (.leaf 63) (.leaf 1)) (.pivot 1 (.pivot 2 (.leaf 64) (.leaf 110)) (.leaf 86)))) (.leaf 3))) (.leaf 132)) (.leaf 43)) (.pivot 16 (.pivot 17 (.pivot 10 (.pivot 1 (.pivot 14 (.pivot 2 (.leaf 57) (.pivot 7 (.leaf 26) (.pivot 0 (.leaf 34) (.leaf 8)))) (.pivot 7 (.pivot 2 (.leaf 57) (.pivot 0 (.leaf 6) (.leaf 40))) (.leaf 38))) (.pivot 2 (.pivot 7 (.pivot 14 (.leaf 26) (.pivot 0 (.leaf 94) (.leaf 85))) (.pivot 0 (.pivot 14 (.leaf 50) (.leaf 38)) (.leaf 58))) (.leaf 0))) (.leaf 111)) (.leaf 132)) (.leaf 43)))) 256 32872 (by decide +kernel)

#print axioms forces_006177
#print axioms forces_004917
#print axioms forces_007664
#print axioms forces_008042
#print axioms forces_008401

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008041 : MaskForcesClause (m := 21) fixedMasks 256 32840 := by
  exact mask_tree_join 5 forces_008042 forces_008401
theorem forces_007663 : MaskForcesClause (m := 21) fixedMasks 256 72 := by
  exact mask_tree_join 15 forces_007664 forces_008041
theorem forces_008795 : MaskForcesClause (m := 21) fixedMasks 32 328 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 15 (.pivot 1 (.pivot 16 (.pivot 2 (.leaf 20) (.pivot 9 (.pivot 7 (.pivot 10 (.leaf 111) (.pivot 11 (.pivot 18 (.leaf 63) (.leaf 10)) (.leaf 9))) (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 130)) (.pivot 17 (.leaf 102) (.pivot 14 (.pivot 12 (.leaf 33) (.leaf 11)) (.leaf 124))))) (.pivot 14 (.pivot 7 (.pivot 10 (.leaf 25) (.pivot 11 (.pivot 18 (.leaf 54) (.leaf 10)) (.leaf 9))) (.pivot 0 (.leaf 85) (.leaf 8))) (.pivot 18 (.pivot 10 (.leaf 135) (.pivot 11 (.pivot 0 (.pivot 7 (.leaf 65) (.pivot 12 (.leaf 61) (.pivot 13 (.pivot 17 (.leaf 102) (.leaf 26)) (.leaf 59)))) (.pivot 17 (.leaf 102) (.leaf 62))) (.leaf 9))) (.pivot 7 (.pivot 0 (.pivot 10 (.leaf 129) (.leaf 10)) (.leaf 122)) (.leaf 126)))))) (.pivot 9 (.pivot 2 (.pivot 17 (.leaf 190) (.pivot 10 (.leaf 111) (.pivot 18 (.pivot 11 (.leaf 56) (.leaf 9)) (.leaf 10)))) (.pivot 7 (.pivot 17 (.pivot 14 (.leaf 101) (.pivot 0 (.leaf 241) (.leaf 50))) (.pivot 12 (.leaf 33) (.pivot 10 (.leaf 111) (.pivot 11 (.pivot 18 (.pivot 0 (.leaf 65) (.pivot 14 (.leaf 54) (.leaf 50))) (.leaf 10)) (.leaf 9))))) (.pivot 18 (.pivot 10 (.leaf 111) (.pivot 11 (.pivot 17 (.leaf 99) (.pivot 0 (.pivot 14 (.leaf 85) (.leaf 26)) (.leaf 94))) (.leaf 9))) (.pivot 14 (.pivot 0 (.leaf 85) (.leaf 144)) (.leaf 126))))) (.pivot 18 (.pivot 2 (.pivot 10 (.leaf 150) (.pivot 17 (.leaf 190) (.leaf 21))) (.pivot 0 (.pivot 11 (.pivot 7 (.leaf 65) (.pivot 14 (.leaf 85) (.leaf 19))) (.leaf 130)) (.pivot 7 (.pivot 14 (.pivot 11 (.leaf 54) (.leaf 130)) (.leaf 50)) (.leaf 8)))) (.leaf 143)))) (.pivot 16 (.pivot 9 (.pivot 7 (.pivot 14 (.leaf 19) (.pivot 10 (.leaf 111) (.pivot 11 (.pivot 18 (.leaf 63) (.leaf 10)) (.leaf 9)))) (.pivot 0 (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 130)) (.pivot 14 (.pivot 10 (.leaf 111) (.leaf 10)) (.leaf 126))) (.leaf 6))) (.pivot 0 (.pivot 2 (.pivot 14 (.leaf 50) (.pivot 7 (.pivot 10 (.leaf 110) (.pivot 11 (.pivot 12 (.leaf 46) (.pivot 17 (.leaf 102) (.pivot 18 (.leaf 55) (.leaf 10)))) (.leaf 9))) (.pivot 18 (.pivot 10 (.leaf 135) (.pivot 11 (.pivot 12 (.leaf 61) (.pivot 13 (.pivot 17 (.leaf 102) (.leaf 26)) (.leaf 59))) (.leaf 9))) (.leaf 126)))) (.leaf 64)) (.pivot 7 (.pivot 14 (.pivot 10 (.leaf 25) (.pivot 11 (.pivot 18 (.leaf 54) (.leaf 10)) (.leaf 9))) (.pivot 18 (.pivot 11 (.pivot 2 (.pivot 12 (.leaf 61) (.pivot 13 (.pivot 20 (.pivot 10 (.leaf 135) (.pivot 17 (.leaf 102) (.leaf 34))) (.leaf 60)) (.leaf 59))) (.leaf 64)) (.leaf 130)) (.leaf 117))) (.leaf 6)))) (.pivot 2 (.pivot 0 (.pivot 9 (.pivot 7 (.leaf 8) (.pivot 14 (.pivot 10 (.leaf 111) (.pivot 11 (.pivot 17 (.leaf 99) (.pivot 12 (.leaf 33) (.pivot 18 (.leaf 90) (.leaf 10)))) (.leaf 9))) (.pivot 18 (.pivot 10 (.leaf 111) (.pivot 11 (.pivot 17 (.leaf 99) (.leaf 26)) (.leaf 9))) (.leaf 126)))) (.pivot 18 (.pivot 14 (.pivot 10 (.leaf 178) (.pivot 11 (.pivot 17 (.leaf 169) (.leaf 21)) (.leaf 9))) (.pivot 7 (.pivot 10 (.leaf 110) (.pivot 11 (.pivot 12 (.leaf 46) (.pivot 13 (.pivot 17 (.leaf 188) (.leaf 21)) (.leaf 59))) (.leaf 9))) (.leaf 19))) (.leaf 143))) (.pivot 7 (.pivot 9 (.pivot 14 (.pivot 17 (.leaf 101) (.pivot 12 (.leaf 33) (.pivot 10 (.leaf 111) (.pivot 11 (.pivot 18 (.leaf 54) (.leaf 10)) (.leaf 9))))) (.pivot 11 (.pivot 17 (.leaf 99) (.pivot 18 (.pivot 10 (.leaf 111) (.leaf 34)) (.leaf 114))) (.leaf 130))) (.pivot 14 (.pivot 18 (.pivot 11 (.leaf 54) (.leaf 130)) (.leaf 143)) (.leaf 98))) (.leaf 6))) (.pivot 9 (.pivot 18 (.pivot 11 (.pivot 7 (.pivot 14 (.leaf 54) (.pivot 17 (.leaf 99) (.pivot 10 (.leaf 111) (.leaf 57)))) (.pivot 0 (.pivot 17 (.leaf 99) (.pivot 10 (.leaf 111) (.leaf 57))) (.leaf 6))) (.leaf 130)) (.leaf 205)) (.leaf 64))))) (.pivot 18 (.pivot 16 (.pivot 11 (.pivot 9 (.leaf 63) (.pivot 14 (.pivot 7 (.leaf 54) (.pivot 0 (.pivot 2 (.leaf 50) (.pivot 12 (.leaf 61) (.pivot 17 (.leaf 102) (.leaf 197)))) (.pivot 1 (.pivot 12 (.leaf 61) (.pivot 17 (.leaf 102) (.leaf 197))) (.leaf 6)))) (.pivot 7 (.pivot 0 (.pivot 2 (.leaf 55) (.pivot 12 (.leaf 61) (.pivot 17 (.leaf 102) (.leaf 197)))) (.pivot 2 (.pivot 12 (.leaf 61) (.pivot 17 (.leaf 102) (.leaf 197))) (.leaf 112))) (.leaf 14)))) (.leaf 130)) (.pivot 9 (.pivot 17 (.pivot 7 (.pivot 14 (.leaf 101) (.pivot 11 (.leaf 99) (.leaf 130))) (.pivot 0 (.pivot 14 (.pivot 2 (.leaf 169) (.pivot 11 (.leaf 99) (.leaf 130))) (.leaf 14)) (.pivot 13 (.leaf 219) (.leaf 113)))) (.pivot 11 (.pivot 7 (.pivot 12 (.leaf 33) (.leaf 197)) (.pivot 0 (.pivot 14 (.pivot 2 (.leaf 90) (.pivot 12 (.leaf 33) (.leaf 197))) (.leaf 14)) (.pivot 1 (.pivot 2 (.pivot 12 (.leaf 33) (.leaf 197)) (.leaf 75)) (.leaf 6)))) (.leaf 73))) (.leaf 15))) (.leaf 109))) (.pivot 15 (.pivot 1 (.pivot 16 (.pivot 9 (.pivot 2 (.leaf 20) (.pivot 0 (.pivot 7 (.leaf 166) (.pivot 14 (.leaf 85) (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 130)) (.leaf 126)))) (.pivot 7 (.pivot 14 (.leaf 19) (.pivot 11 (.pivot 18 (.leaf 63) (.leaf 42)) (.leaf 130))) (.leaf 5)))) (.leaf 7)) (.pivot 18 (.pivot 11 (.pivot 9 (.pivot 7 (.pivot 0 (.leaf 65) (.pivot 14 (.leaf 54) (.pivot 2 (.leaf 56) (.leaf 50)))) (.pivot 14 (.pivot 2 (.leaf 56) (.pivot 0 (.leaf 85) (.leaf 5))) (.leaf 22))) (.leaf 7)) (.leaf 130)) (.leaf 47))) (.pivot 2 (.pivot 16 (.pivot 9 (.pivot 0 (.pivot 7 (.leaf 8) (.pivot 14 (.leaf 50) (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 130)) (.leaf 126)))) (.pivot 7 (.pivot 14 (.leaf 19) (.pivot 18 (.pivot 11 (.leaf 63) (.leaf 130)) (.leaf 117))) (.leaf 6))) (.leaf 7)) (.pivot 9 (.pivot 0 (.pivot 10 (.pivot 7 (.leaf 8) (.pivot 14 (.pivot 11 (.pivot 18 (.leaf 90) (.leaf 47)) (.leaf 130)) (.leaf 22))) (.pivot 18 (.pivot 11 (.pivot 7 (.leaf 8) (.pivot 14 (.leaf 90) (.leaf 22))) (.leaf 9)) (.leaf 10))) (.pivot 14 (.pivot 7 (.pivot 10 (.pivot 11 (.pivot 18 (.leaf 54) (.leaf 47)) (.leaf 130)) (.pivot 18 (.pivot 11 (.leaf 54) (.leaf 9)) (.leaf 10))) (.leaf 6)) (.leaf 103))) (.leaf 7))) (.leaf 0))) (.pivot 16 (.pivot 9 (.pivot 11 (.pivot 18 (.leaf 63) (.leaf 109)) (.leaf 130)) (.leaf 7)) (.leaf 43)))) 32 328 (by decide +kernel)
theorem forces_009310 : MaskForcesClause (m := 21) fixedMasks 0 360 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 15 (.pivot 10 (.pivot 17 (.pivot 12 (.pivot 1 (.pivot 7 (.pivot 9 (.pivot 0 (.leaf 89) (.pivot 16 (.leaf 21) (.pivot 14 (.leaf 26) (.pivot 2 (.leaf 74) (.leaf 50))))) (.pivot 16 (.pivot 0 (.leaf 89) (.pivot 14 (.leaf 26) (.pivot 2 (.leaf 20) (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 141)) (.leaf 122)) (.leaf 113)) (.leaf 130)) (.leaf 121))))) (.pivot 14 (.leaf 26) (.pivot 0 (.leaf 89) (.pivot 2 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 149)) (.leaf 143)) (.leaf 113)) (.leaf 130)) (.leaf 142)) (.leaf 50)))))) (.pivot 14 (.pivot 9 (.pivot 2 (.leaf 74) (.pivot 16 (.leaf 21) (.pivot 0 (.leaf 85) (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 148)) (.leaf 144)) (.leaf 113)) (.leaf 130)) (.leaf 147))))) (.pivot 16 (.pivot 0 (.leaf 85) (.pivot 2 (.leaf 20) (.leaf 8))) (.pivot 0 (.leaf 85) (.pivot 2 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 149)) (.leaf 143)) (.leaf 113)) (.leaf 130)) (.leaf 142)) (.leaf 8))))) (.pivot 9 (.pivot 2 (.leaf 74) (.pivot 16 (.leaf 21) (.pivot 0 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 137)) (.leaf 126)) (.leaf 113)) (.leaf 130)) (.leaf 125)) (.leaf 50)))) (.pivot 16 (.pivot 2 (.leaf 20) (.pivot 0 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 137)) (.leaf 126)) (.leaf 113)) (.leaf 130)) (.leaf 125)) (.leaf 8))) (.leaf 19))))) (.pivot 7 (.pivot 9 (.pivot 14 (.leaf 26) (.pivot 0 (.pivot 16 (.leaf 21) (.pivot 2 (.leaf 8) (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 154)) (.leaf 205)) (.leaf 113)) (.leaf 130)) (.leaf 153)))) (.pivot 16 (.leaf 21) (.pivot 2 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 139)) (.leaf 117)) (.leaf 113)) (.leaf 130)) (.leaf 116)) (.leaf 50))))) (.pivot 2 (.pivot 14 (.leaf 26) (.pivot 0 (.pivot 16 (.leaf 94) (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 149)) (.leaf 143)) (.leaf 113)) (.leaf 130)) (.leaf 142))) (.pivot 16 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 139)) (.leaf 117)) (.leaf 113)) (.leaf 130)) (.leaf 116)) (.leaf 98)))) (.leaf 64))) (.pivot 0 (.pivot 9 (.pivot 14 (.pivot 2 (.leaf 62) (.pivot 16 (.leaf 21) (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 154)) (.leaf 205)) (.leaf 113)) (.leaf 130)) (.leaf 153)))) (.pivot 19 (.pivot 18 (.pivot 11 (.pivot 16 (.leaf 21) (.pivot 20 (.pivot 13 (.leaf 27) (.leaf 113)) (.leaf 137))) (.leaf 130)) (.leaf 126)) (.leaf 125))) (.pivot 16 (.pivot 2 (.pivot 14 (.leaf 50) (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 137)) (.leaf 126)) (.leaf 113)) (.leaf 130)) (.leaf 125))) (.leaf 64)) (.pivot 2 (.pivot 14 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 149)) (.leaf 143)) (.leaf 113)) (.leaf 130)) (.leaf 142)) (.leaf 19)) (.leaf 64)))) (.leaf 6)))) (.leaf 115)) (.pivot 11 (.pivot 18 (.pivot 12 (.pivot 16 (.pivot 14 (.pivot 7 (.leaf 54) (.pivot 1 (.pivot 2 (.leaf 20) (.pivot 0 (.leaf 85) (.pivot 9 (.leaf 63) (.leaf 8)))) (.pivot 0 (.pivot 2 (.leaf 50) (.pivot 9 (.leaf 63) (.leaf 64))) (.leaf 6)))) (.pivot 7 (.pivot 0 (.pivot 1 (.leaf 65) (.pivot 2 (.leaf 55) (.pivot 9 (.leaf 63) (.leaf 64)))) (.pivot 1 (.pivot 2 (.leaf 20) (.pivot 9 (.leaf 63) (.leaf 140))) (.leaf 138))) (.leaf 136))) (.pivot 9 (.pivot 1 (.pivot 7 (.pivot 0 (.leaf 65) (.pivot 2 (.leaf 56) (.pivot 14 (.leaf 54) (.leaf 50)))) (.pivot 14 (.pivot 0 (.leaf 85) (.pivot 2 (.leaf 56) (.leaf 145))) (.leaf 136))) (.pivot 2 (.pivot 14 (.pivot 0 (.leaf 90) (.pivot 7 (.leaf 54) (.leaf 6))) (.pivot 0 (.pivot 7 (.leaf 8) (.leaf 136)) (.leaf 138))) (.leaf 152))) (.leaf 146))) (.leaf 115)) (.leaf 4)) (.leaf 2))) (.leaf 17)) (.pivot 17 (.pivot 10 (.pivot 7 (.pivot 9 (.pivot 12 (.pivot 14 (.leaf 26) (.pivot 16 (.leaf 21) (.pivot 1 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 113)) (.leaf 130)) (.leaf 107)) (.pivot 0 (.pivot 2 (.leaf 8) (.leaf 20)) (.leaf 85))))) (.leaf 115)) (.pivot 16 (.pivot 12 (.pivot 14 (.leaf 26) (.pivot 0 (.pivot 2 (.leaf 94) (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 107)) (.leaf 113)) (.leaf 130))) (.pivot 2 (.pivot 1 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 113)) (.leaf 130)) (.leaf 107)) (.leaf 85)) (.leaf 112)))) (.leaf 115)) (.leaf 15))) (.pivot 14 (.pivot 16 (.pivot 12 (.pivot 11 (.pivot 9 (.leaf 21) (.pivot 13 (.pivot 19 (.pivot 0 (.pivot 2 (.leaf 50) (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109))) (.pivot 1 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 6))) (.leaf 107)) (.leaf 113))) (.leaf 130)) (.leaf 115)) (.pivot 9 (.pivot 0 (.pivot 12 (.pivot 2 (.leaf 62) (.pivot 1 (.pivot 19 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 113)) (.leaf 130)) (.leaf 107)) (.leaf 20))) (.leaf 115)) (.pivot 2 (.pivot 12 (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 18 (.pivot 20 (.leaf 27) (.leaf 133)) (.leaf 109)) (.leaf 107)) (.leaf 113)) (.leaf 130)) (.leaf 115)) (.leaf 75))) (.leaf 15))) (.leaf 14))) (.leaf 17)) (.leaf 132))) (.pivot 15 (.pivot 16 (.pivot 9 (.pivot 10 (.pivot 17 (.leaf 21) (.pivot 11 (.pivot 18 (.leaf 63) (.leaf 4)) (.leaf 2))) (.leaf 17)) (.leaf 7)) (.pivot 10 (.pivot 9 (.pivot 17 (.pivot 1 (.pivot 7 (.pivot 12 (.pivot 0 (.leaf 89) (.pivot 14 (.leaf 26) (.pivot 2 (.leaf 74) (.leaf 50)))) (.leaf 115)) (.pivot 14 (.pivot 12 (.pivot 2 (.leaf 74) (.pivot 0 (.leaf 85) (.leaf 5))) (.leaf 115)) (.leaf 22))) (.pivot 2 (.pivot 14 (.pivot 12 (.pivot 7 (.leaf 26) (.pivot 0 (.leaf 62) (.leaf 6))) (.leaf 115)) (.pivot 0 (.pivot 7 (.leaf 8) (.leaf 22)) (.leaf 103))) (.leaf 0))) (.leaf 102)) (.leaf 7)) (.leaf 17))) (.pivot 16 (.pivot 9 (.pivot 17 (.pivot 10 (.leaf 21) (.leaf 17)) (.leaf 132)) (.leaf 7)) (.leaf 43)))) 0 360 (by decide +kernel)
theorem forces_008794 : MaskForcesClause (m := 21) fixedMasks 0 328 := by
  exact mask_tree_join 5 forces_008795 forces_009310

#print axioms forces_008041
#print axioms forces_007663
#print axioms forces_008795
#print axioms forces_009310
#print axioms forces_008794

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007662 : MaskForcesClause (m := 21) fixedMasks 0 72 := by
  exact mask_tree_join 8 forces_007663 forces_008794
theorem forces_004916 : MaskForcesClause (m := 21) fixedMasks 0 64 := by
  exact mask_tree_join 3 forces_004917 forces_007662
theorem forces_000000 : MaskForcesClause (m := 21) fixedMasks 0 0 := by
  exact mask_tree_join 6 forces_000001 forces_004916

#print axioms forces_007662
#print axioms forces_004916
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1920, 1920, 1888, 1888, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 258, 260, 264, 272, 513, 514, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[130], [40, 80, 528, 544, 1040, 1056], [129], [258], [513], [514], [516], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3168, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133216, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨387, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨792, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨645, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨3400, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263496, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397640, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397515, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1334, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨49536, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨99072, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2640, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨165120, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨82560, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨198144, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨82328, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨197912, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨345296, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83120, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨148608, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2638, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557110, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1081430, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8784, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294998, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4656, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨148739, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1065680, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065045, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541360, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨49816, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨279248, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49181, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨540725, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨278613, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98328, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589872, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨8405, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4277, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨327760, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90320, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86192, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨81925, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨84176, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114192, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2261, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280704, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨329861, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨297478, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨197894, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨667, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨12616, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1053000, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333872, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨148997, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨330240, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨774, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨297091, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨106707, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102579, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557747, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1082067, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295635, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100563, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198734, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165960, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165382, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨98693, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426056, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263758, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297216, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨458830, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12384, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9312, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1195, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨12491, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052875, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164995, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨281093, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨110797, ⟨[(3,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99501, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1151181, ⟨[(3,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197765, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨280835, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨263381, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133678, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨82691, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨133680, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148275, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨148144, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨196656, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨81947, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨102704, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨149579, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4267, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨557096, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8395, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294984, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1205, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1584, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨49925, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨8520, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409675, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4392, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540715, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨278603, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592976, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133416, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨410445, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (1,9), (2,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541485, ⟨[(0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨279373, ⟨[(0,7), (2,7), (1,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197787, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410056, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541096, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨278984, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99632, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨2251, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99507, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2376, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198811, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163880, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1081416, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328859, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨328752, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨147880, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1065416, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147499, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1065035, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148269, ⟨[(0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1065805, ⟨[(0,7), (2,7), (1,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590632, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨328520, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328141, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197037, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨197416, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨590253, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114573, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114952, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295990, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨263760, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196654, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨589870, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114190, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6240, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100936, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100557, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102952, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨107080, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102573, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨106701, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53416, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨57544, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51400, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51789, ⟨[(0,7), (2,7), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98947, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨57933, ⟨[(0,7), (2,7), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53805, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨147509, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8782, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4654, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263510, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3414, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149589, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165974, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165021, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨148765, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨279605, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨279837, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨459467, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨401579, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨197291, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨50344, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨295976, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨50485, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨52565, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296093, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133301, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨166144, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨163894, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨85579, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164277, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨99880, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨133430, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨83499, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149789, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨168192, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨426453, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166045, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨165400, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨8534, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4406, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨90451, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86323, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨327758, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110928, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168472, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨166424, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨83251, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨558616, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨296472, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279595, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨106832, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149019, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨542235, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨280091, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨152091, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨150043, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨401968, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164656, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨557872, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨295760, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2390, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417920, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨401966, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨328750, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨328966, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198918, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨329990, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨50733, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1582, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨198936, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨84307, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100688, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082192, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065811, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541491, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨279379, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591128, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨328984, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨164531, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BM0NAh7HAQQRAINLABEJAAPfAAIhAABWAAKTAAAOAAMjAAEIAAOVAAAiAAAqAA5hAASVAAAiAAUTAAAOAAWjAADMAAmDAAZFAAAAAAfdAAcBAADOAAePAAAsAAAQAAhZAADmAAlPAAkBAAAMAAB8AAA0AAwPAApdAAAsAArZAADmAAvFAAuBAAAKAACqAACUAAyZAADmAA4BAA3dAA2FAABkAACUAAA0AACyAA7TAAAOAA9VAAAiABDjABAXAAAEABClAAAIAAB-AAAqADEfABHjAAEIABJVAAAiACJPABMdAAAcABwhABPTAAAeABfBABSFAACWABUZAADmABWXAAEEABYbAADiABanAADWABclAADaABepAAEKAAA2ABhZAADmABvFABkDAAAoABmnAADWABoXAAEEABqbAADiABslAADaABupAAEKAAA2AAB8AByZAADmAB0XAAEEACITAB3bAADiAB5nAADWACBBAB8DAAAMAB-lAADaACApAAEKAAA2ACHFACElAADaACGpAAEKAAA2AABkAAAqACtTACMhAAAeACOZAADmACsdACfBACSFAADgACUDAACqACWnAADWACYXAAEEACabAADiACclAADaACepAAEKAAA2ACrFACiXAAEEACkbAADiACmnAADWAColAADaACqpAAEKAAA2AAC8AAA0ACvZAADmADDdADChAC3DAC0BAACqAC2FAAAoAAAQAC5nAADWAC7XAAEEAC9bAADiAC_lAADaADBpAAEKAAA2AAAqAAA0ADGVAAAiAEQjADJXAAAEADLlAAAIADNZAADmADthADQTAAEkADeDADTFAAEwADZdADWBAAEUADYPAAEQAAAQADdBADcPAAAMAABsAAC0ADmPADhdAAEQADlBADkFAAEiAABwAACqADsBADrFADqdAABkAABsAABwAACCAD_dADwPAAEQAD4BADzDAAEUAD3FAD2TAAEYAAB-AAAoAD-DAD9FAD8TAACAAAB-AABuAACCAEPPAEIDAEDBAAAMAEHFAEGTAACAAAB-AABkAEOFAENBAEMTAAAQAAB-AACqAAAoAABsAESZAADmAGUDAFTPAEWBAAAMAE2TAEnhAEaFAACAAEcdAAAmAEenAAEcAEgXAAEEAEibAADiAEklAAEeAEmpAAEqAAA2AEpFAACAAE1dAEsnAAD6AEuXAAEEAEwbAADiAEylAAD8AE0pAAESAAA2AABkAFEdAE5nAAD6AE7lAAD8AE9XAAEEAFDhAFApAAESAFCbAADiAAA2AAAqAFSFAFRhAFInAAEyAFKXAAEEAFMbAADiAFOlAAGaAFQpAAE0AAA2AAAqAAB8AFzTAFWFAACAAFydAFlBAFahAADEAFcnAADoAFeXAAEEAFgbAADiAFilAADqAFkpAAEWAAA2AFxhAFonAAEcAFqXAAEEAFsbAADiAFulAAEeAFwpAAEqAAA2AAC8AAA0AGTdAGEBAGDhAF4FAABkAF6nAADoAF8XAAEEAF-bAADiAGAlAADqAGCpAAEWAAA2AAAqAGShAGRFAGInAAEyAGKXAAEEAGMbAADiAGOlAAGaAGQpAAE0AAA2AAAQAAAqAAA0AHgPAG5dAGoTAGZhAAAmAGnFAGcBAAAQAGenAAD6AGgXAAEEAGibAADiAGklAAD8AGmpAAESAAA2AAAoAG4FAG3hAGsBAABkAGunAAD6AGwXAAEEAGybAADiAG0lAAD8AG2pAAESAAA2AAAqAACUAHPTAHKhAHJBAG-FAAAQAHAnAAEcAHCXAAEEAHEbAADiAHGlAAEeAHIpAAEqAAA2AACqAHOBAHNFAAAQAAAoAACqAHfFAHehAHdBAHUnAAEmAHWXAAEEAHYbAADiAHalAAEgAHcpAAEoAAA2AACqAAAqAACUAIETAHzhAHydAHxBAHmFAABkAHonAAEcAHqXAAEEAHsbAADiAHulAAEeAHwpAAEqAAA2AACyAAA0AIDBAICdAIBFAH4nAADyAH6XAAEEAH8bAADiAH-lAAD0AIApAAEaAAA2AAAoAAA0AACyAIMBAILhAIKdAIJFAABkAACUAAA0AAAqAACyAKDJAIYfAIRhAABWAITTAAAOAIVXAAEEAIXlAADaAAB-AJWDAIbFAAAAAJBhAIeTAAAOAIuBAIhdAADOAIjPAAAMAIpVAImlAAAUAIoXAAASAABsAIrXAAEEAItlAABeAABsAI4VAIxlAAAUAIzXAAASAI3PAI2dAAAsAAC0AAAQAJAPAI7dAAAsAI9XAAEEAI_lAABeAAC0AAAQAJDTAAAOAJNBAJGPAAAMAJMdAJJlAADqAJLXAAEEAAB-AAAmAJVPAJUdAJRlAAD8AJTXAAEEAAB-AABkAAAQAJshAJZlAABeAJbXAAEEAJdTAAAOAJlPAJgdAAAsAJkFAJjBAAAKAACqAABwAJrBAJqdAJpFAABkAABwAABsAACCAJuTAAAOAKCFAJ5BAJyPAAAKAJ4dAJ1XAAEEAJ3lAABUAAB-AAAmAKBPAKAdAJ9lAAD8AJ_XAAEEAAB-AACqAAFMAAAoALXfAKGlAADaAKwhAKJTAAAeAKfjAKMXAACSAKcPAKVBAKQDAAAMAKSFAACWAKUZAAGKAABCAKXdAAAcAKbFAKaZAAGKAABCAAC0AKeZAAGKAABCAKrPAKkBAKjbAADiAAG2AKmdAAAcAKqFAKpXAAEEAADGAAFSAKvdAKuXAAEEAADGAADKAKyXAAEEALWTALFdAK2PAAAcAK-BAK5FAADgAK9ZAK8jAAGKAADMAAB6ALEFALDZALCjAAGKAADMAAB6AABuALVPALOBALJDAAAMALNZALMjAAGKAADMAAB6ALUFALTZALSjAAGKAADMAAB6AABkAABsAAB-AONDAM-hALvFALcTAACAALelAAGaALgXAAEEALoPALjBAAAMALnjALmVAAByAADeAADGALudALtjALsVAAByAADeAADGAABsAMPBALyPAAAMAL6TAL1dAADEAL3lAAEeAL5XAAEEAABsAMEdAL9XAAEEAMDjAMAlAADkAMCVAABEAADeAADGAMOjAMNZAMMVAMJXAAASAMLlAAAUAABsAADeAABCAADKAMnTAMSlAAEeAMgdAMVPAAAmAMfVAMYXAAASAMeZAMbbAAB2AMdjAAAqAAF4AABcAADcAMmVAMjXAAASAMljAAAqAAFSAAFkAM9PAMydAMrlAAD8AMxVAMuXAAASAMwjAAA0AADGAADeAM8VAM1XAAASAM7jAM6ZAM5lAAAUAAC0AABCAADGAADeAAAQAN4TANbBANCPAAAMANUdANFlAADqANHXAAEEANJFAACAANTZANMbAAB2ANOpAAB4ANSVANRjAABEAADMAAEOAAB6ANaVANXXAAASANZlAAAUAABsAAAyANdFAACAAN3dANsPANhlAAD8ANrVANkXAAASANqZANnbAAB2ANpjAAA0AADMAAB6AAEOAN2VANvXAAASAN1ZAN0jANzlAAAUAABuAADMAABcAADcAABkAOEPAN7BAAAMAOBlAN-dAAD8AOAVAAAUAADeAODXAAEEAAB-AOMdAOLVAOIXAAASAOKlAAAUAAB-AADeAAAmAPVhAOmTAORlAAEeAOhFAOaBAOVPAAAQAOXdAABkAOZXAAEEAABsAOcXAAEEAOgPAOfdAAAmAACqAACCAOlVAOkjAAAqAAF8AAEsAPMFAO5PAOulAOrdAAD8AOtBAAEgAACqAO4VAOxXAAASAO3jAO0BAAC8AO2dAAA0AACqAADGAADeAPHjAPGZAPFVAO-XAAASAPAlAAAUAPEBAPDdAABkAABsAACCAADeAABCAPLdAPKBAABkAAHiAADKAPUjAPTVAPQlAAAUAPSXAAASAABwAADeAAF8AQPFAP8TAPxdAPglAPbPAAD8APdBAAD0APfVAAAUAAECAPwVAPjXAAASAPnBAPmjAAB8AADMAPvPAPuZAPrbAAB2APtjAAA0AADMAAB6AACCAAEOAP1PAP0BAAAQAACqAP7VAP4XAAASAP6lAAAUAABsAAAyAQIPAQFlAQEjAQBdAAD4AQDZAAAWAABCAADMAQHXAAEEAAB-AQOVAQLXAAASAQNlAAAUAAB-AADeAAAoAcCfAWbLARMJAQ3TAQWhAABWAQYjAAEIAQaVAADeAQoDAQdFAAAAAQjPAQgBAAB0AQidAABMAABkAQndAQmBAACqAAC8AAA0AQwdAQrPAABMAQvFAQuBAABQAAAMAAByAQ2FAQ1PAQ0BAAAQAABEAAA0AAByAQ5hAABWAQ7jAAEIARLVAQ-lAAAGARIPARFBARCDAACsAREFAADcAACAARHXAAACAAB-ARKXAAACAAB-AAAqATuDARPjAAEIAR9VARSlAAAGARmPARVBAACsARdTARYhAAGCARaFAAHOARcdAAFuAABkARfdAAFuARhXAAACARlFARkhAAAoAAB-AAC0ARyTARpFAAHOARrhAAGCARtXAAACARxdARwBAACqAABuAABsAR0XAAACAR8dAR3BAACqAR7FAR6hAAAoAAB-AAAQAABsAShBASePASBdAACqASDZAADUASRhASGFAAAoASIXAAEAASKbAADYASMnAADWASOlAADaASQpAAEKAAA2ASdTASUXAAEAASWbAADYASYnAADWASalAADaAScpAAEKAAA2AAAqASgdAACqAAA0ATNhASkFAAAoAS8TASnZAAE8ASpnAADWASrXAAE4ASzPASubAAE-ASwlAADaASypAAEKAAA2AS1lAADaAS7dAS4bAAE-AS6pAAEKAAA2AAA0ATMdATLPATAZAAFEATCnAADWATEXAAFIATGbAAFGATIlAADaATKpAAEKAAA2AAAQAAB8ATtTATcFATRZAAFWATTnAADWATVXAAA4ATXbAAFUATZlAADaATbpAAEKAAA2ATsPATrdATgZAAFEATinAADWATkXAAFIATmbAAFGATolAADaATqpAAEKAAA2AABkAAC8AAAqATwjAAEIAUgVATzlAAAGAT1XAAACAULhAUAPAT5TAAGCAT7dAAFuAT_BAT-FAAC4AACAAAC-AUCTAAGCAUKBAUFbAACoAUJdAUIFAABkAACAAABsAAAMAUfFAUYdAUPPAAFuAURbAACoAUTpAAEKAUXBAUWTAAHMAAB-AAAMAUePAUdBAUcTAAAQAAB-AAC-AABsAAHIAVwhAVFTAU0PAUldAAAmAUnZAAE8AUzBAUqXAAE4AUsbAAE-AUunAADWAUwlAADaAUypAAEKAAA2AABEAVEdAU3ZAAE8AVDBAU6XAAE4AU8bAAE-AU-nAADWAVAlAADaAVCpAAEKAAA2AAAMAAA0AVnPAVWdAVJZAAFEAVVFAVMXAAFIAVObAAFGAVQnAADWAVSlAADaAVUpAAEKAAA2AACAAVmBAVlFAVaZAAFAAVcnAADWAVeXAAE6AVgbAAFCAVilAADaAVkpAAEKAAA2AACAAABEAVvBAVqnAADWAVudAVtFAABkAACAAAA0AAAMAWaFAWTdAWCPAV1ZAAFEAWBTAV4XAAFIAV6bAAFGAV8nAADWAV-lAADaAWApAAEKAAA2AAAqAWSTAWRBAWGZAAFQAWInAADWAWKXAAFKAWMbAAFOAWOlAADaAWQpAAEKAAA2AAAMAAAqAWZPAWYBAWXTAAAQAAAqAABEAAA0AAByAX5JAXMTAWfhAABWAW7DAWiFAAAAAWyBAWlPAAB0AWndAACqAWtjAWqXAAAgAWslAACYAABsAWvlAADaAWxXAAAgAABsAW0lAADaAW2XAAAgAW6PAW5dAABMAABkAABuAW9lAADaAW_XAAAgAXLFAXGdAXDBAABQAXFPAABMAAAMAXKPAXJBAAAQAAC-AABsAAHKAXOhAABWAXkFAXRDAAAAAXbBAXUdAABQAXaPAXXlAADaAXZXAABqAAB-AAAmAXjdAXiPAXflAADaAXhXAAFIAAB-AAAMAADEAX4DAXvBAXodAACqAXuPAXrlAADaAXtXAAEAAAB-AAAmAX3PAX2dAXzlAADaAX1XAAFIAAB-AABkAAAQAACAAaPDAZGhAX9FAAAoAYdBAYITAYBPAAFMAYDdAACqAYFlAADaAYHXAAE4AABsAYKdAACqAYWPAYNXAAEAAYVjAYUZAYRlAAAYAYTVAACyAADeAABCAADGAYcjAYZlAACYAYbXAACSAABsAADKAYxTAYgXAAE4AYqPAYjdAAAmAYpjAYmlAACYAYoVAAAqAAFkAAFSAYwjAYtlAACYAYvVAAAqAADcAAF4AZFPAY8dAY1XAAFIAY7jAY4lAACYAY6VAAA0AADeAADGAZEjAY_lAACYAZDVAZCXAACSAAC0AADeAAFSAAAQAZYdAZJBAACqAZXjAZMlAACYAZOXAACSAZWTAZVVAZSFAACUAZUPAAA0AABuAAEOAAB-AADMAZ8PAZtBAZclAADaAZqTAZfXAAEAAZpZAZibAACuAZkpAACwAZoVAZnjAACyAADMAAEOAAB6AZsXAAEAAAB-AZ7jAZwlAACYAZ6FAZ3TAZ0XAAA4AZ2VAACUAAEOAZ5XAACSAAB-AABkAADMAaOTAZ_lAADaAaFFAaEVAaDXAAA4AABsAAAyAaNBAaMVAaLXAaKjAACSAADMAABsAAAyAABkAAAmAbZhAauTAalFAacBAaVPAAAQAaXdAABkAaZlAADaAabXAAE4AABsAaeXAAE4AaglAADaAakdAajPAAAmAAAMAAC-AanXAAE4AatjAaqlAACYAasVAAAqAAAaAAGEAbYFAbJPAa4BAazXAAE6Aa3jAa2VAAC8AADeAADGAbCdAa7XAAFIAbBjAa-lAACYAbAVAAA0AADeAADGAbIjAbFlAACYAbHXAACSAAC-AADIAbTjAbMlAACYAbSBAbPdAABkAbRXAACSAABsAAAMAbXdAbWBAABkAAAMAADKAACAAcBjAbclAACYAb8FAbrdAbgXAACSAbqTAblBAbkVAAB8AAEOAbpPAboVAAA0AAEOAAAMAAB-Ab1TAbyBAbvPAAAQAbxXAACSAABsAb0XAACSAAC-Ab7BAb6PAb5XAACSAAB-AAAmAADEAcAVAb_XAACSAAHKAAAaAADMAdKLAc1DAcmjAcVBAcIdAAEUAcUPAcPFAcMhAAEwAcOTAAAQAAAeAcRXAAAEAcTlAAAIAACcAAAcAcfhAcYFAAEwAcaJAADMAccXAAAEAcelAAAIAACcAclTAciXAAAEAcklAAAIAACcAAAeAc0VAcxJAcqTAADeAcwhActlAAAGAcvXAAACAACcAAAeAczXAAACAAF6AAAkAdFXAdAJAc5TAAAgAc_hAc8VAAACAc-jAAAEAAAkAAAeAdCVAAACAdEjAAAEAAAkAdJlAdIjAAAIAAF6AACcAfKJAeNDAdyTAdhBAdedAdRPAAB0AdTFAAAAAdZjAdWlAADkAdYXAAAgAACcAdblAADqAddXAAAgAACcAdgPAAB0AAAcAdjFAAAAAdphAdmXAAAgAdolAABeAACcAdxPAdwdAdtlAABOAdvXAAAgAACcAABkAACWAeMhAd1FAAAAAeBBAd4dAADOAeAPAd7XAAEAAd_jAd-lAABeAACcAAF6AAAcAeLdAeKPAeFXAABmAeJjAeIlAABeAACcAAF6AAAQAADgAAAeAexhAekdAeXPAeSTAAAmAeUXAABmAeWlAABeAACcAejBAeaFAABkAeiTAedXAAAgAehjAeglAABeAACcAAF6AACAAAAMAewBAetXAeoTAAAgAesPAerFAABqAACAAAAcAevlAABeAACcAACqAfJTAfIFAe_BAe2PAAAQAe-dAe5XAAAgAe9jAe8lAABUAACcAAF6AAAcAfHPAfGdAfDlAABOAfFXAAAgAACcAACqAAAMAAAoAAAeAhAhAgNTAf8DAfTFAfQlAAGaAfSXAAA4AACcAftBAfgPAfdjAfYdAAAmAfalAAFoAfcXAAEAAACcAffXAAEAAAF6AfsdAfnjAfklAADkAfmXAADSAACcAfrXAfqVAAF-AAAkAAF6AAAcAf3jAf0dAfxPAAAmAfzVAAAqAADcAf2VAAAqAAFyAf7PAf6dAAAmAAFSAAGAAgIFAgDBAgAPAAAQAgCdAABkAAAcAgHPAgGdAAAmAACqAAAMAgMjAgLVAAAqAAAaAAF8Ag_jAguDAgVFAgSlAACeAgUXAACQAACcAgnBAgcdAgZlAADkAgbXAADSAACcAgmPAglZAggbAACuAgiXAAEAAgklAAAYAACcAABCAAAcAgtdAgsPAgrVAAA0AADeAAAQAADgAg-FAg3BAgydAABkAg2PAg1VAAC8AADeAAAcAg9PAg8dAg7VAAA0AADeAACqAAAMAACAAAG4Ah6TAhlDAhkjAhVBAhKdAhHlAADkAhJXAADSAACcAhUPAhTZAhObAACuAhQlAAAYAhSXAAEAAACcAADQAAAcAhdFAhcVAhZlAACaAhbXAAA4AACcAAD-AhjPAhidAhhVAAA0AAD-AABkAACWAADMAh5FAh4VAhvBAhujAhrdAAB8AhtPAAAQAAAcAADMAh3ZAh2PAh1jAh0dAAA0AACqAADMAAAMAADQAAD-AAAoAAAeA5JLAv0JApthAkGTAiBVAADeAiDXAAAgAjHfAiGRAAAeAiqPAiJdAAAmAibDAiMBAAFMAiOFAAAoAiQbAAA-AiSpAABoAiUjAADMAiWZAABCAiYlAABeAianAABYAAA2AidbAAA-AifjAADMAipBAiiZAABCAiknAABYAimlAABeAiopAABoAAA2AABEAisjAADMAjGdAivnAABYAixZAABCAi7BAi0FAABkAi2bAAA-Ai4lAABeAi6pAABoAAA2AjFDAi-FAAAoAjAbAAA-AjClAABeAjEpAABoAAA2AAAMAAA0AjrdAjKPAAAmAjMjAADMAjqRAjdBAjQDAADEAjSnAABYAjUZAABCAjWFAABkAjYbAAA-AjalAABeAjcpAABoAAA2AjpDAjgZAABCAjibAAA-AjknAABYAjmlAABeAjopAABoAAA2AACyAAAkAjtjAADMAkFRAkEPAjxZAABCAjzbAAA-Aj1nAABYAj9BAj4DAAAMAj6lAABeAj8pAABoAAA2AkDDAkAlAABeAkCpAABoAAA2AACqAAA0AAAkAnCFAkxVAkKlAAAGAkMXAAACAkeRAkPfAAD-AkXdAkSBAABkAkUDAAAaAkWPAAAyAACCAkZDAAAaAkdPAkcBAADcAACqAABsAkoPAkhBAADcAkjdAAAyAknfAkmDAAAoAAC-AACcAkwfAkrDAAAoAkvdAkuBAABkAAAMAABsAACcAkzjAADMAl5fAk2DAAAoAlYdAk5BAABkAk_ZAk8RAADQAk-PAABiAAAMAlLPAlCXAABmAlEbAABgAlGnAABYAlIlAABeAlKpAABoAAA2AlXRAlOnAABYAlQXAAHUAlSbAAGqAlUlAABeAlWpAABoAAA2AAAMAloRAlbZAADQAlnPAleXAAHUAlgbAAGqAlinAABYAlklAABeAlmpAABoAAA2AAA0Al4PAl3BAlsZAABcAlunAABYAlwXAABqAlybAABaAl0lAABeAl2pAABoAAA2AABEAAA0AnBRAmgdAl9BAABkAmJZAmAXAAE2AmCbAACgAmEpAABoAmGDAAGUAmIPAABiAACyAmLnAABYAmVDAmOXAAG-AmQbAAGSAmSlAABeAmUpAABoAAA2AmfPAmYXAABmAmabAABgAmclAABeAmepAABoAAA2AACyAnAPAmnZAmkBAABcAmmDAAGUAACqAmzBAmqXAABqAmsbAABaAmunAABYAmwlAABeAmypAABoAAA2Am_DAm2nAABYAm4XAAG-Am6bAAGSAm8lAABeAm-pAABoAAA2AACqAAA0AAAkAnwVAnFlAAAGAnHXAAACAnbRAnKfAAD-AnSdAnNPAAAyAnRBAnQDAAGiAABwAAAQAnaBAnVbAACoAnZPAnYDAAAMAABwAABsAAC0AnlPAnedAAAyAnkfAnjBAniDAAECAACAAAC0AACcAnvfAnuBAnpbAACoAntdAnsDAACqAACAAABsAAAQAACcAnyjAADMApAfAoVRAn2ZAADQAoGdAn5PAAAcAoFBAn8XAAHUAn-bAAGqAoAnAABYAoClAABeAoEpAABoAAA2AAAQAoUPAoTBAoKXAAHUAoMbAAGqAoOnAABYAoQlAABeAoSpAABoAAA2AAB8AAA0Ao3PAomdAoZZAABiAolDAocXAABmAoebAABgAognAABYAoilAABeAokpAABoAAA2AACAAo2BAo1DAoqZAACGAosnAABYAouXAACOAowbAACEAoylAABeAo0pAABoAAA2AACAAAB8Ao_BAo6nAABYAo-dAo9DAACqAACAAAA0AAAQApsRApjdApSPApFZAABiApRDApIXAABmApKbAABgApMnAABYApOlAABeApQpAABoAAA2AACUApiDAphBApWZAAGYApYnAABYApaXAAHSApcbAAGWApelAABeApgpAABoAAA2AAAQAACUAprBApmlAABeApqPAppDAAAMAACUAAA0AAB8AAAkAvZTAsuFApxXAAAgApzVAADeArPRAqYfAp3DAACAAqJdAp6PAAAcAp8BAADgAp-ZAABCAqAnAAG6AqCjAAG4AqEbAAA-AqGlAAG8AqIpAAHWAAA2AqLjAAG4AqXPAqOZAABCAqQbAAA-AqSnAAG6AqUlAAG8AqWpAAHWAAA2AAA0ArCdAqrBAqcPAAAQAqeDAACAAqgbAAA-AqipAABIAqkjAAFSAqmZAABCAqolAABUAqqnAABSAAA2AqtbAAA-Aq5PAqwZAABCAqyjAADKAq0nAABKAq2lAABOAq4pAABGAAA2Aq7DAACAAq9ZAABCArBjArAlAAAIAACCAACyArEbAAA-ArGDAACAArKPArJBAAAQAACqArOjArNlAAAIAABsAAA0AshfAr4PArTBAAAQArhdArWbAAA-ArYpAABGArajAADKArclAABOArenAABKArgZAABCAAA2ArvDArkbAAA-ArmpAAA8ArojAAF8ArqZAABCArslAABAArunAAA6AAA2ArxbAAA-ArzZAABCAr3jAr2lAAAIAAC-AABEAsKDAr7jAAF8AsJdAr-nAAA6AsAZAABCAsCBAACqAsEbAAA-AsGlAABAAsIpAAA8AAA2AAA0AsadAsZBAsObAAA-AsQpAABIAsSjAAFSAsUZAABCAsWlAABUAsYnAABSAAA2AAAMAscbAAA-AsgjAsflAAAIAABsAAA0AstjAsqdAslPAADKAsnBAAFSAsplAAAIAACcAsslAAAIAACcAAAkAswXAAAgAtalAszVAAAGAs1jAAAIAtJRAs4fAAG8AtAdAs7PAABOAs_BAs-DAAHcAAAoAAC8AtIBAtDZAABCAtHDAtGPAAAMAAA0AAAoAABkAtZfAtYDAtRPAtOBAACMAtQdAABOAABkAtXBAtUZAABCAtWdAACqAAA0AAC8AAByAAAkAuuRAuBfAtwPAtfdAAAcAthZAABCAtvBAtkDAAAMAtmVAADeAtonAAG6AtqbAAA-AtsjAAG4AtupAAHWAAA2AABkAtyjAAG4At0bAAA-AuAdAt_BAt4pAAHWAt6nAAG6At8VAADeAt-ZAABCAAA2AABuAABsAubPAuUdAuFbAAA-AuTDAuIBAAAMAuKpAABGAuMVAADeAuOZAABCAuQjAADKAuSnAABKAAA2AAAoAuWbAAA-AuaBAuZDAAAMAAAoAABkAutBAuebAAA-AusdAurDAuipAAHYAukVAADeAumZAABCAuojAADIAuqnAAHaAAA2AAAoAABsAABuAvYDAvXfAvQPAvBBAu0dAACqAu2bAAA-Au4pAACKAu6VAADeAu8ZAABCAu-jAAHiAvAnAACIAAA2AvPdAvEbAAA-AvGpAABGAvIVAADeAvKZAABCAvMjAADKAvOnAABKAAA2AABkAvSbAAA-AvWdAvVBAACqAABuAABsAACcAAHKAvnFAvgXAvdjAAAEAvfVAAACAAAqAvmlAvjVAAAGAvljAAAIAAAqAAB-AvtXAvqVAAACAvsjAAAEAAAqAvzlAvwjAAAIAvyVAAAGAAAqAAB-A0IVAv3XAAACAxNjAv6lAAAGAwiRAv9fAAAkAwhhAwSdAwLDAwCBAABEAwETAAAqAwGbAACoAwIFAAByAwKPAAA0AAAQAwRFAwOBAABkAwQPAAA0AACCAAAAAwaDAwVFAAByAwZBAwYPAAAMAABsAABQAwgBAwfFAwePAAC8AABsAAAAAACqAABWAxMTAw5PAwmhAAAqAw4fAwxDAwqBAACyAwsbAACoAwuFAACUAwwdAAA0AABkAw3FAw0BAAAQAw2dAAA0AAC-AAAAAABWAxLdAxCFAxBfAw-BAAB8AxADAACUAAAMAACcAxEhAAAqAxKBAxJDAxIfAACqAABWAAAAAAAKAABsAAAOAzVfAyoRAyDDAxqhAxTFAAAoAxfPAxWBAAAMAxYbAACoAxaTAAAeAxcdAAAcAxelAAAGAAC0AxhbAACoAxjlAAAGAxpdAxmBAACqAxoTAAAeAAAQAABsAxsbAACoAx4dAxvBAACqAxxlAAAGAxzPAAAcAx3FAx2TAACAAAB-AABuAx6lAAAGAyCPAx9BAAAMAyBFAyATAACAAAB-AABkAABsAyFbAACoAyXdAyIPAAAcAySBAyRFAyMTAADgAyOhAABkAyQlAAAGAAB-AAAAAyWTAyVhAAAeAAEGAAB0AyjBAyalAAAGAyiPAyhFAyeTAAAQAyghAACWAAB-AAAAAABsAynTAymhAAAeAADOAAG0AzUhAy_DAysbAACoAyuFAAAoAy4BAy3TAyyPAAFMAy0dAACqAy2lAAAGAABsAAAOAy-PAy9TAy8dAAAmAAGIAAAOAAAKAzTTAzCbAACoAzSFAzLPAzGBAAAQAzIdAAAmAzKlAAAGAAC-AzNlAAAGAzRdAzQBAABkAAAMAABsAAAAAAAOAAHQA0HRA0GTAzvDAzaFAACAAzmBAzdbAACoAzfPAAAMAzhlAAAGAzldAzkhAADEAABWAABsAzobAACoAzudAztPAzshAAAmAABWAAGOAABQA0FFAzybAACoAz8BAz1PAAAQAz3lAAAGAz7dAz6hAABkAABWAABsA0EdA0DhA0APAAAmA0ClAAAGAACCAABWAACqAAAAAAGgAAF6A3AjA2TRA1efA0NXAAAEA07DA0QZAAGKA0kPA0TBAAAMA0VdAAAcA0dFA0YTAACAA0ahAAAoA0clAAAIAAB-A0jhA0gTAAAeA0ilAAAIAAC0AABkA0wTA0nFAACAA0phAAAeA0rlAAAIA0vBA0udAACqAABsAABuA0ylAAAIA06dA01BAACqA05FA04hAAAoAAB-AAAQAABsA09ZAAGKA0_lAAAIA1PTA1ChAAAeA1KBA1JFA1GPAAAQA1IdAADgAABsAAAAA1OPA1NdAAAcAADOAAEMA1ZBA1YhA1XFA1UPAACWA1WdAABkAABsAAAAAAB-A1ddA1cPAAAcAAB0AAGwA16DA1hXAAAEA13TA1kFAACAA1uBA1thA1oPAAAMA1qdAADEA1slAAAIAABsAABWA12dA1xlAAAIA11PA10hAAAmAABWAAF2AABQA15lAAAIAAGmA18lAAAIA2STA2RFA2IBA2BXAAAEA2DPAAAQA2HdA2GhAABkAABWAABsA2KXAAAEA2QPA2PdA2OhAAAmAABWAACqAACCAAAAAAGmA29hA28TA2XXAAAEA2ZlAAAIA2rPA2cdAAAmA2kBA2fFAAAQA2jDA2ifAAFMAACcAAAAA2qDA2pFA2ofAAAoAACcAAFmAAC-A21BA20dA2vFAABkA2zDA2yfAACqAACcAAAAAABsA27fA26DA25FAAAoAAAKAAAMAACcAAAOA2_lAAAIAAHgA4mfA4FRA3kDA3VPA3GBAAAMA3OTA3JhAAAeA3LFAACAA3NdAAAcAABkA3QdAAAcA3UFA3ThAAAoAAAqAAB8A3jdA3YBAACqA3eFA3bTAACAA3dhAAAoAAAqA3ihA3hTAAAeAAAQAAC8AAA0A32dA3nPAAAcA3vhA3qTAAAeA3uBA3tFAABkAAAAAAB0A31BA30TA3zFAADgAAAAAAAqAAD2A4ABA3_PA3-FA37hAACWA39TAAAQAAAqAAAAAAA0A4ETA4DhAAAeAADOAAGsA4lhA4WBA4VTA4OPA4LFAAAQA4NDAAFMAAAAA4UdA4RFAABkA4TDAACqAAAAAAA0AAAOA4gdA4fTA4aPAAAmA4eDA4dFAAAoAAAKAAAMAAAOA4kDA4jFAAAoAAFiAABEAAAuA5ITA5HRA44BA43hA4wdA4tFAABkA4vDAADEAAAAA42PA4zFAAAQA41DAAAMAAAAAAA0AABWA5CPA5BhA48dAAAmA5ADA4_FAACAAABQAACqAABWA5GFA5FDAACAAACyAAFgAAAkAAGQBIpJBBCRA75fA6GhA5PTAAAeA5jDA5SFAAAoA5UXAAHUA5cPA5XdAAAcA5ZBAAAMA5blAABeAAC0A5iBA5fdAACqA5hlAABeAABsAAAQA5lXAAHUA6BFA5uBA5pPAACWA5rdAABkA5tlAABeAABsA56dA5xPAAAcA55ZA50bAAGcA52jAAGKA54lAABeAAFqAADUA6AjA59VAAAkA5_lAABeAAGoAAEUA6FjA6EVAAAkAAHOAADCA66TA6bDA6KFAACAA6MlAAG8A6UBA6PPAAAMA6RdAACqA6TXAAAgAABsA6WXAAAgA6aPA6ZdAAAcAABkAABuA6dlAAG8A61FA6mBA6hdAADgA6jPAAAQA6lXAAAgAABsA6wdA6pPAAAcA6tjA6sVAAAkAACsA6vbAAA-AAFqA60jA6zVAAAkAAGoAAEUA65jA64VAAAkAAHEAAEwA7MDA7BFA6-XAAG-A7AlAABAAAB-A7HBA7EPAAAMA7GdAACqAAAmA7LPA7KdAAAcAABkAAAQA70FA7lBA7aPA7RXAABqA7ZlA7UdAAAcA7WjAAGMA7YVAADAAAAqAAB-A7kdA7hXA7ejAAFcA7gVAAF0AAAqA7jlAABUAAB-AAAmA7vjA7sdA7pPAAAcA7rVAAAkAACsA7uVAAAkAAGGA7zPA7ydAAAcAAEUAAFsA74jA73VAAAkAAHOAAEwA-TDA8YFA79TAACAA8RhA8AXAAG-A8ClAABeA8KdA8FBAABkA8JVA8IjAAByAAEIAAFwA8QPA8PVA8OjAAByAAEIAAFwAABsA8XVA8UXAAFaA8WlAAFYAAB-AAGCA9WTA89dA8mhA8dlAABeA8fBAADEA8hPAAAmA8lVA8kjAAAqAAEIAAFwA8uPA8plAABOA8tVA8sjAAA0AAEIAAFwA82BA8xlAAHcA81VA80jAABEAAEIAAFwA88VA85XAAAgA87lAAEuAABuAAC4A9JPA9GhA9BlAABeA9FVA9EjAAAqAAEIAAFwA9IBAAAMAABkA9VVA9QhA9NlAABeA9PXAAAgAABsA9SlAAEuA9UXAAAgAABsAAFuA-ChA9rdA9iPA9blAABeA9dBAAAMA9hVA9gjAAA0AAEIAAFwA9qBA9llAABeA9pVA9ojAABEAAEIAAFwAAAQA93PA9uBAAAMA92VA9xlAABeA91XA90nAADsAADWAAC0AAHMA-BVA96lAABeA-ABA9_XA9-nAADsAADWAABsAAAQAAFuA-SVA-LBA-GPAAAMA-KdA-JjAABEAAEIAAAmA-RPA-QdA-PjAAA0AAEIAABkAAAQAAGCA__hA_SdA-pPA-YTAAAmA-iFA-bBAABkA-dlAABeA-hVA-gjAAA0AAEIAAFwA-klAABeA-oVA-nXAABmAABwAAFwA-_BA-sFAABkA-0TA-vlAABeA-zVA-yjAAAqAAEIAAFwA--VA-9jA-4lAABeA-8XA-7nAADsAADWAABwAAEIAAHOA_HTA_GVA_DlAABeA_FXAAAgAACCAACsA_RVA_KlAABeA_QFA_PXA_OnAADsAADWAACCAAAQAACsA_-BA_jTA_WlAABeA_ePA_ZFAAAQA_dVA_cjAAAqAAEIAAFwA_iVA_hXAAAgAABsAAFuA_1FA_sPA_nlAABeA_rVA_qjAAC8AAEIAAFwA_0VA_vlAABeA_zXA_ynAADsAADWAABsAAFuA_9VA_4lAABeA_8XA_7nAADsAADWAABwAAHOAACqBAlTBAkFBATBBAEPAAAQBAMdBAHlAABUBALjBAKVAAB8AAFwAAEIBASVBAPlAAEuBARXAAAgAABsAAFuBAjdBAcPBAXlAABOBAbVBAajAAA0AAEIAAFwBAiVBAflAAEuBAhXAAAgAACCAACsAACqAAAoBBBFBA4BBA3VBAuPBArlAADABAtXAABqAAB-BA2dBA1jBAyXAAFcBA0lAABUAAB-AAEIAAAmAAGCBBAPBA_dBA-VBA9jAAA0AAEIAAGCAACqAAFMAAAoBGqfBDxDBCMhBBHFAAAoBBvPBBUTBBLdAAAmBBNBAAFMBBTVBBQXAAAgBBSjAAAqAADuAAAiBBcdBBXXAABmBBbVBBajAAA0AADuAAAiBBkBBBfXAACOBBjVBBijAACyAADuAAAiBBujBBnlAABeBBtVBBsXBBrnAADsAADyAAC0AAAiAAEYBB7TBB6VBBzlAABeBB1XAAAgBB5dBB4jAAAqAADuAABsAAAiBB_dBB-BAACqAAAQBCLjBCClAABeBCKBBCJVBCIXBCHnAADsAAD6AABsAAAiAAAQAAEQBDQTBChFBCQlAABABCSXAAAgBCaPBCVBAAAQBCZVBCYjAACUAADuAAAiBCgdBCfVBCejAACUAADuAAAiAABsBC5PBCudBCllAABOBCtVBCoBAACqBCqXAAAgBCsjAAA0AADuAAAiBC4BBC3VBCylAACMBC0XAAAgBC2jAACyAADuAAAiAABkBDFdBC8BAACqBDEVBC_XAAAgBDDjBDClAAEuAABuAADuAAAiBDPjBDIXAAAgBDOBBDNVBDMlAAEuAABsAAAiAABkAAEQBDwjBDhFBDadBDVBAACqBDXlAABABDZXAAFeAAB-BDgPBDdXAAFeBDflAABAAAB-AAAmBDpBBDkdAACqBDoPBDnVAACyAAAiAAAmBDvPBDudBDtVAAA0AAAiAABkAAAQAAEkBFdTBEuPBEJdBD2hAAAmBECFBD5BAAAQBD7lAABOBEBVBD-XAAAgBEAjAAA0AADuAAAiBEElAABOBEIVBEHXAAAgAAHKAAAiBEdBBEMFAAAQBEUhBETVBEQXAAAgBESjAAAqAADuAAAiBEcVBEXXAAAgBEbjBEalAAEuAAHKAADuAAAiBEtVBEkhBEhXAAAgBEjjAAAqAADuBEmXAAAgBEsFBErjBEqlAAEuAAC-AADuAABkAAAiBFcBBFBhBE6dBEzXAAAgBE5VBE2FAABkBE4jAAAqAADuAAAiBFAVBE9lAABeBE_XAAAgAABsAAAiBFTFBFKdBFFXAAAgBFJVBFIjAAB8AADuAAAiBFSjBFRVBFOXAAAgBFQlAAEuAABsAAAiAAEQBFbjBFaVBFXXAAAgBFZlAAEuAAHKAAAiAAEwAAAMBGNhBGMFBF1BBFidAABkBFqPBFpVBFmXAABqBFojAAC8AADuAAAiBF0jBFtlAABeBFzVBFyXBFxnAADsAAD6AABsAAAiAAEQBGLPBGAdBF_VBF6lAAAwBF8XAABmBF-jAAA0AADuAAAiBGKVBGFXBGEnAADsAADoBGJjBGIlAABeAAC-AADuAAAiAAAMAACABGpFBGgBBGfjBGWdBGTXAAFcBGVlAABUAAB-BGePBGdVBGaXAABqBGclAADAAAB-AAAiAAAmAAEkBGodBGnPBGmjBGlVAAA0AAAiAAEkAAAMAADEAACABHyhBHNdBHMjBGzPBGwlAABeBGyVAAA0AAAiBHLVBG2TAAAqBHCBBG5FAABkBG7lAABeBHBDBHAXBG_nAADsAADWAACcAACABHKDBHFlAABeBHJXBHInAADsAADWAACcAAAMAAAiAAEIBHxjBHwPBHTTBHSVAAAqAAAiBHjFBHYBBHXVAAC8AAAiBHalAABeBHiVBHhDBHgXBHfnAADsAADWAACcAACqAAAiBHvBBHuVBHnlAABeBHtDBHsXBHrnAADsAADWAACcAACAAAAiAADgAAAcAAEIBIoTBInjBIQPBIDlBH4dAABOBH-BBH7FAAAQBH9VAAEuAAAiBICDBIBVAAEuAAAiAACqBIPVBIMFBIHBAAAQBIJdAAA0BILXAAAgAACcBIOXAAAgAACcAAAiBImdBIdBBIWFBIVVAAB8AAAiBIcVBIZXAAAgBIblAAEuAACcAAAiBIlFBIkVBIhXAAAgBIjlAAEuAACcAAAiAACWAAAcAAEIAAAeBLdfBKMRBJlDBJKhBIvTAAAeBI9jBIyFAAAoBI2BBI1VAAAkAADeBI8PBI5dAAAcBI7VAAAkAADeAAAQBI_FAAAoBJFBBJCPAAAMBJEdAACqAADKBJJPBJIdAAAcAAFSAAAQBJkjBJNVAAAkBJbdBJalBJRXAACcBJTPAAAcBJZTBJWBAACqBJYFAACAAADcAADeAAEOBJjPBJiTBJfBAAAMBJhFAACAAABkAADeAAAyAADMBJ5jBJoVAAAkBJ4TBJrhAAAeBJzBBJyFBJvdAADgBJxPAAAQAAAyAAAABJ3dBJ2PAAAcAACsAADOAADeBJ9TBJ8hAAAeAADMBKHBBKGhBKFFBKCPAACWBKEdAABkAADKAAAAAADMBKLdBKKPAAAcAAB0AAEUBK6hBK5TBKkFBKZBBKSPAAAQBKUdAABkBKYjBKXVAAAqAAAiAAEQBKbDAAAoBKjPBKedAAAmBKiVBKhjAAAqAAEUAAAiAAAMBK4DBKvBBKoPAAFMBKqdAACqBKujBKtVAAAqAAAiAAEQBK3PBKydAAAmBK2VBK1jAAAqAAFSAAAiAAAKAAAAAAAOBLcjBLbVBLaTBLNDBLGPBLBBAACyBLDdAAA0BLFFAACUAABkBLMdBLJFAACUBLLBAACqAAAKAAAsBLZFBLUdBLRPAAA0BLTBAAB8AAAMBLYBBLXPAAAQAAAsAADOAAAAAAAOAAAiAADMBMRTBMQhBMLRBL2FBLjDAACABLtBBLmPAAAQBLodAABkBLsVBLrjAAAqAAEIAAFuBL1dBLwPAAAmBL0VBLzjAAAqAAEIAACsAACqBMKDBMBBBL6dAADEBL8PAAAMBMAVBL_jAAAqAAEIAAFuBMJdBMEPAAAmBMIVBMHjAAAqAAEIAADcAABQAAAABMPjBMOVAAAqAAAiAAEIAABWBMzjBMyhBMxVBMwRBMjDBMYFAAByBMedBMbPAAA0BMdBAABEAAAQBMiBBMhPAAAMAABMAABQBMvFBMqPBMndAAA0BMpBAAC8AACqBMuBBMtdAABkAABMAAB0AAAAAAAOAADeAABWAAEIB3uHBghLBRCJBOPfBNcTBM7jAAEIBM9hAABWBM_VAADeBNBRAAAOBNPDBNEFAAAABNKPBNHBAAB0BNJdAABMAABkBNOdBNNBAACqAAC8AAA0BNbFBNWdBNTBAABQBNVPAABMAAAMBNaPBNZBAAAQAABEAAA0AAByBNehAABWBNkRBNhjAAEIBNjVAAAiAAAqBN6FBNnDAAAABNxBBNqdAABQBNwPBNtVAADcBNvjAAEIAAAqAAAmBN5dBN4PBN1VAAFuBN3jAAEIAAAqAAAMAADEBOODBOFBBN-dAACqBOEPBOBVAACsBODjAAEIAAAqAAAmBONPBOMdBOJVAAFuBOLjAAEIAAAqAABkAAAQAACABPhRBO0hBOTjAADMBOVVAAAiBOXTAAAOBOlDBOaFAAAABOgdBOdBAADOBOfPAAAsAAAQBOkPBOjBAAAMAAB8AAA0BOtPBOodAAAsBOsFBOrBAAAKAACqAACUBOzBBOydBOxFAABkAACUAAA0AACyBO2TAAAOBPMFBO5DAAAABPDBBO8PAAAKBPCdBO_VAAAiBPBjAAFSAAAqAAAmBPLPBPKdBPHjAAEQBPJVAAAiAAAqAACqAAFMBPYBBPXDBPQPAAAMBPWdBPTVAAAiBPVjAAEUAAAqAAAmAAAoBPgPBPfdBPcjAAEQBPeVAAAiAAAqAABkAAAQBQJDBP2jBPzTBPqBBPndAAEUBPpPAAB0AAAcBPshAADMBPuFAAAABPyPBPxdAADKAABkAACWBP1hAADMAAAeBQIVBP5TAADeBQHhBQABBP9dAADOBP_PAACsAAAcBQCFAAAABQGdBQFPAAAyAAAQAADgAAAeAAAkBQlhBQMjAADMBQkVBQXdBQQPAAAyBQSTAADeBQWBBQVFAABkAACAAAAMBQZlAAEOBQjXBQiPBQdTAADeBQhBBQgFAADcAACAAACqAAAcAACcAAAkBRBTBQ0jBQzFBQuBBQrPAAAQBQtdAAFSAAAcBQyPBQxdAADKAACqAAAMAAAoBRAFBQ9BBQ4PAAAQBQ8dBQ7VAADeAAAkAAAcBQ_VAADeAAAkAAAoAAAeBYqRBTDfBR8hBRHTAAAeBRJjAAEIBRhPBRMdAAAcBRWBBRPFAACWBRRVAAAiBRVXBRUlAACcAAEuAAAgBReFBRZVAAAiBRdXBRclAACcAAEuAAAgBRgVAAAiAAB8BRvlBRkVAAAiBRoFBRnXAACcAAAgBRuBBRtdBRsXAACcAAAgAAA0AAAQBR7dBR2BBRzDAACqBR1VAAAiAAEuBR6FBR5VAAAiAAEuAAAQAABOBSidBR_jAAEIBSBPAAAcBSfTBSQFBSFBAADgBSHVAAAiBSPlBSKDAACABSMXAACcBSOnAADWAADsAABeBScBBSblBSUVAAAiBSWDAACqBSYXAACcBSanAADWAADsAABeBSeVAAAiAAC8BShVAAAiAAAqBSkjAAEIBS-PBSnVAAAiBS9TBSyBBSrDAAAMBSxlBSuXAACcBSwnAADWAADsAABeBS8FBS7lBS2DAACABS4XAACcBS6nAADWAADsAABeAABkAAAqBTClBTBVAAAiAAA0AABeBV9DBUSTBTjhBTIFAACABTSBBTLdAADEBTNPAAAMBTPjAAEkBTRVAAAiAAA0BTUjAAEkBTedBTXPAAAmBTZVAAAiBTdXBTclAAB-AADAAABqBTiXBThlAAB-AABUAAFcBTlFAACABT9BBToPAAAMBT0dBTrVAAAiBTxXBTujAADuBTwlAAC-AABeBTznAADoAADsBT2VAAAiBT8lBT7XBT6jAADuAAA0AABmAAAwBURdBUKPBUBjAAEQBUJlBUEVAAAiBUGXAABsBUInAAD6AADsAABeBUMVAAAiBUQXBUPjAADuAAC8AABqAABkBVCPBUVBAAAMBUxhBUgFBUZjAAEwBUbVAAAiBUfXBUelAAHKAAEuAAAgBUqdBUjjAAEQBUlVAAAiBUpXBUolAABsAAEuAAAgBUwXBUtVAAAiBUvjAADuAAB8AAAgBU5dBU0VAAAiBU4lBU3XAABsAAAgAABeBVBXBU8VAAAiBVAFBU_jAADuAAAqAABkAAAgBVodBVVBBVGVAAAiBVQhBVPXBVKFAABkBVMjAADuBVOlAAC-AAEuAAAgBVUXBVTjAADuAAAqAAAgBVnFBVghBVZVAAAiBVfXBVcjAADuBVelAAHKAAEuAAAgBViVAAAiBVmXBVljAADuAAAqAAAgAAAQBV8hBVxFBVwlBVtVAAAiBVvXAAHKAAAgAABOBV7BBV6lBV1VAAAiBV5XBV4jAADuAAA0AAAgAABOAAAQAAAmBXjhBWgTBWBjAAEkBWRFBWKBBWFPAAAQBWHdAABkBWJVAAAiAAA0BWQdBWNPAAAmBWPVAAAiAACyAACqBWZdBWUPAAAmBWYXBWXlAAB-AABAAAFeBWfBBWelBWdXAAB-AAFeAABAAACqBXQFBW5PBWudBWljAAEQBWtXBWoBAABkBWqVAAAiBWslAABsAAEuAAAgBW4BBWxVAAAiBW3XBW0jAADuBW2lAABuAAEuAAAgAACqBXFdBW8BAABkBW-VAAAiBXElBXDXBXCjAADuAACyAAAgAACMBXPlBXIVAAAiBXOBBXNXBXMjAADuAAA0AAAgAACqAABOBXilBXhXBXaPBXVdAABsBXXVAAAiBXZjAADuAACUBXgBBXdVAAAiBXfjAADuAACUAAAQAAAgAABABYpFBYCPBX3TBX0dBXpjAAEQBXzlBXsBAAAQBXuVAAAiBXwXAABsBXynAAD6AADsAABeBX2BAAAQAACqBX5VAAAiBYBlBYAXBX9dAABsBX_jAADuAAAqAAAgAABeBYeTBYXdBYQBBYHjAAEYBYPlBYKVAAAiBYMXAAC0BYOnAADyAADsAABeBYWXBYTVAAAiBYVjAADuAACyAACOBYdXBYaVAAAiBYcjAADuAAA0AABmBYodBYnBBYiVAAAiBYmXBYljAADuAAAqAAAgAAFMAAAmAAAoBd0fBbbDBZwhBZLTBYwFAAAoBY6BBYzPAAFMBY1dAACqBY3VAAGCBY5jAAEIAAA0BY8VAAGCBZGPBY_dAAAmBZBjAAEIBZFXBZElAAB-AABUAAFcBZKlBZJXAAB-AABqAADABZNFAAAoBZfBBZQdAACqBZYPBZTVAACsBZXlBZWXAACCAAAgAAEuBZelBZbVAAFwBZdjAAEIAAA0AABOBZvPBZodBZjVAAFuBZnlBZmXAABsAAAgAAEuBZulBZrjAAEIBZtVAAFwAAB8AABUAAAQBaedBZzBAACqBaPTBZ-FBZ3VAAHOBZ9lBZ6XAABwBZ8nAADWAADsAABeBaIPBaBVAAFuBaHlBaEXAABsBaGnAADWAADsAABeBaOlBaLVAAFwBaNjAAEIAAC8AABeBadlBaWPBaTVAAFuBaVXAABsAAAgBacFBaZVAAFwBabjAAEIAAAqAAAQAABeBbIPBazBBasTBajVAACsBarlBamFAAAQBaoXAACCBaqnAADWAADsAABeBauVAACsBaylBaxXAACCAAAgAABeBbHFBbATBa3VAAHOBa5jAAEIBa_lBa8XAABwBa-nAADWAADsAABeBbGlBbDVAAFwBbFjAAEIAAAqAABeAABkBbaTBbRFBbQlBbNVAAFwBbPXAABwAABmAABeBbZBBbYlBbVVAAFwBbXjAAEIAAA0AABeAABkAAAmBdXFBcaTBbvhBbgVAAGCBboBBbjPAAAQBbldAABkBbnjAAEIAAA0BbuPBbrdAAAmBbtjAAEIAABEAAAMBcHdBb8PBbzVAAFuBb7lBb2BAAAQBb4XAABsBb6nAADWAADsAABeBcGBBb_VAAHMBcFlBcCXAAC0BcEnAADWAADsAABeAAAMBcRPBcKBAAAQBcQlBcNVAAFwBcPjAAEIAABEAABeBcZlBcYBBcVVAAFwBcXjAAEIAAA0AAAMAABeBc0dBcpPBceVAAFuBckhBcjlBciXAABsAAAgAAEuBcolBcnXAABsAAAgAABeBcthBcsBAABkAAAMBczlBcwVAAFwBcyjAAEIAAAqAABeBdMhBdFPBc-BBc5VAAC4Bc9XBc8lAABuAAEuAAAgBdElBdBVAAFwBdDjAAEIAABEAAHcBdLlBdIVAAFwBdKjAAEIAAA0AABOBdWlBdVBBdUPBdRVAAFwBdTjAAEIAAAqAAAmAADEAABeBdzTBdghBdbVAAGCBdfXBdelAAB-AAFYAAFaBdyXBdxlBdqdBdlPAABsBdnVAAFwBdpjAAEIAAByBdwBBdtVAAFwBdvjAAEIAAByAABkAABeAAG-AACABfohBe1TBekDBd9FBd6jAAEwBd8VAAHOAAAkBeNBBeEjBeBPAAFsBeDdAAEUAAAcBeIdBeHVAAGGAAAkBeMPBeLVAACsAAAkAAAcBeZPBeQdAAAmBeUXBeTlAAB-AABUBeYjBeXVAAAqAAF0AAFcBejXBeclAAB-BeidBehjBegVAAAqAADAAAGMAAAcAABqBewFBerBBeoPAAAQBeqdAABkAAAcBevPBeudAAAmAACqAAAMBe0XBezlAAB-AABAAAG-BfVDBfUlBe9FBe6jAAEwBe8VAAHEAAAkBfNBBfEdBfBjAAEUBfDVAAGoAAAkBfMPBfJjBfIbAAFqAAA-BfLVAACsAAAkAAAcBfTdBfSPBfRXAABsAAAgAAAQAADgAAG8BfnFBfmlBffBBfeXBfbPAABuBfddAABkAAAcAAAgBflPBfkdBfjXAABsAAAgAACqAAAMAAG8AACABggTBgNDBgMXBfxFBfujAADCBfwVAAHOAAAkBgFBBf6dBf1jAAEUBf5VBf4lAAGoAABeAAAkBgEPBf9ZAADUBgDbBgCjBgBlAAFqAABeAAGKAAGcAAAcBgLPBgKdBgJlAABsAABeAABkAACWAAHUBgfFBgeXBgXPBgSBAAAQBgWdBgVlAABsAABeAACqBgddBgcBBgblAAC0AABeAAAMAAAcAAHUAAAoAAAeBp3JBlkVBitjBhIfBgnTAAGQBgpRAAAkBg5BBgwPBgtFAAFgBgvDAACyAACABgyhAABWBg4dBg1DAACqBg3FAABQAACAAAAmBg7hAABWBhDdBg-PAAA0BhCFBhBDAAAAAAAMAAAQBhHFBhGDAAAAAADEAABkBhqRBhLhAAAuBhbBBhSdBhPDAABEBhRFAAFiAAAoBhUTAAAOBhaPBhXDAAAMBhZFAAAKAAAoAAAmBhdTAAAOBhlPBhgdAAA0BhkFBhjDAAAAAACqAABkBhpFBhoDAAAAAAFMAAAQBiMDBh7dBhyBBhvTAAGsBhxhAADOAAAeBh0PAAA0Bh2FAAAABh6hBh5TAAAqAAAQAACWBiLPBiEhBh_BAAD2BiBTAAAqBiDFAAAAAADgBiKTBiHBAAB0BiJFAAAAAABkAAAeAAAcBicPBiPdAAA0BibBBiWFBiThAAC8BiVTAAAQAAAeBiaTBiZhAAAqAAAoAACAAACqBisBBilTBikdBihFAAB8BijhAAAqAAAoAAAcBirhBiqFBipdAABkAAAcAACAAAAeAAAMBjbRBiyhBixlAAHgAAAIBi0TAAAOBjaXBjZlBjIPBi_BBi6fAACcBi8DAAAMBi-FAAAKAAAoBjBdAABsBjHFBjEDAAAABjGfAACcAACqAABkBjYdBjRBBjMDAAC-BjOFAAFmBjQfAACcAAAoBjXFBjUDAAAABjWfAACcAAFMAAAQAAAmAAAIAAAEBkRfBj2DBj1lBjgTAAGmBjiFAAAABjsBBjrXBjmPAACCBjodAACqBjqhAABWAAAmAAAEBj0XBjzPBjwdAABsBjyhAABWAABkAAAQAAAEAAAIBkQXBj7TBj6lAAGmAAAIBkPFBkGBBj_dAABQBkFlBkCPAAF2BkEhAABWAAAmAAAIBkIhAABWBkOPBkNdBkMlAABsAAAIAADEAAAMAACAAAAEBljXBk2DBk1ZBk0lBklTBkcBBkZdAAGwBkbPAAB0AAAcBkehAAB-BkgFAAAABkkPBkjdAABsAABkAACWBkzhBksBBkpPAAEMBkrdAADOAAAcBkuFAAAABkyPBkxdAABsAADgAAAQAAAeAAAIAAGKBliZBlPPBlETBlDlBk8dAABsBlCBBk_FAAAQBlBhAAB-AAAoAACqAAAIBlOFBlNhBlMlBlJBAABuBlLdAABsAACqAAAIAAAeAACABlhBBlgdBlZFBlUhAABkBlYTBlXlAAC0AAAIAAAeBlfTBlehBldlAAB-AAAIAAAoAACAAAAcAAAMAAGKAAAEBp2XBohjBmafBlpRAAF6BlrTAAGgBmDDBluFAAAABmCbBl5BBlydAACqBl0hAABWBl4PBl3lAACCAAAGAAAmBmBPBmAlBl9dAABsBl_hAABWAABkAAAGAAAQAACoBmZFBmOBBmNbBmIdAABQBmKPAAGOBmMhAABWAAAmAACoBmYbBmXPBmWlBmTdAABsBmVhAABWAADEAAAGAAAMAACoAACABnIRBmdhAAHQBmzDBmgTAAAOBmybBmjFAAAABmrPBmqlBmndAABsBmpBAAAMAABkAAAGBmxBBmwdBmvlAAC-AAAGAAAmAAAQAACoBnHbBnGFBm9BBm4PAAAKBm6TAAAOBm8dAAGIAAAmBm_TAAAOBnFPBnEdBnDlAABsAAAGAACqAAFMAAAoAACoBnuDBntbBncdBnRBBnOTAAG0BnQhAADOAAAeBnblBnUPAABsBnWFAAAABnaTBnZhAAB-AACWAAAQAAAGBnsPBnjBBngTAAB0BnihAAEGAAAeBnlFAAAABnrTBnqhBnplAAB-AAAGAABkAADgAAAcAACoBoIhBoHbBn8dBn7lBn0PAABsBn6BBn3FAABkBn5TAAB-AACAAAAMAAAGBoGBBoFlBoEPBoBFAABuBoDTAAB-AACAAAAcAAAGAACqAACoBogFBoVPBoUbBoTlBoOdAABsBoSBBoRTAAAQAAAeAACqAAAGAACoBofBBoebBodTBocdBoblAAC0AAAGAAAcAAAeAACoAAAMAAAoBp1lBpORBolTAAAOBo5PBoodAABsBoyFBoxhBosBAAAKBouDAAAABowfAABWAACqAAAqBo0fAACcBo4BBo3DAAAMAACUAAB8BpNhBo8fAABWBpEDBo_FAAAABpDBBpCdAAC-AAA0AAAQBpMBBpLbBpKFBpJdAABkAAA0AACUAACoAACyAAAqBp0fBpRhAABWBphdBpaDBpVBAACqBpXFAAAABpZPAABsAAC8BpgFBpdBAABQBpfPAABsAAAMAAByBppDBpkFAAAABpoBBpnPAACCAAA0AABkBpzBBpyTBpxbBpwFBpvPAAAQAAA0AAByAACoAAAqAABEAAAkAAAGAAACBv_hBqUTBqHFBqCXBp9lAAB-BqBjBqAVAAAqAAAGAAAIBqGVBqFjAAAqAAAEAAACBqPXBqKlAAB-BqOVBqNjAAAqAAAIAAAGBqTjBqSVAAAqAAACAAAEBtAFBs_XBsWlBrDRBqaDAAHKBqcfAACcBqkPBqjbBqgdAABsBqiBAABuAACqAAA-Bq0BBqndAABkBqzbBqypBqxVBqwZBqvjBqunAAA2AABKAADKAABCAADeAABGAAA-BrCdBrBbBrApBq_VBq-ZBq9jBq8nAAA2AACIAAHiAABCAADeAACKAAA-AACqBrxfBrYPBrHBAABuBrXbBrKdAABsBrMDAAAoBrWpBrVVBrUZBrTjBrSnAAA2AAHaAADIAABCAADeAAHYAAA-BrgdBrfbBrcBAABkBreDAAAoAAAMAAA-BrwbBrjDAAAoBrvBBrupBrtVBrsZBrrjBrqnAAA2AABKAADKAABCAADeAABGAAAMAAA-BsDPBsCjBsBbBr2dAABsBr4BAABuBsApBr_nBr-VBr9ZAAA2AABCAADeAAG6AAHWAAA-AAG4BsVdBsUZBsHBAABkBsTDBsSVBsRnBsQbBsPjBsOpAAA2AAHWAAG4AAA-AAG6AADeAAAMAABCAAAcBs-VBs9jBsqRBsbfAAAkBsdDAAByBslPBsgBAAC8BskZBsjdAAA0AACqAABCBspBBsodAABkAABOAACMBs8fBs1dBsuBAABkBs0ZBsxDAAAoBszPAAA0AAAMAABCBs7PBs4BAAC8Bs6DAAAoAAHcAABOAAG8AAAIAAAGAAAgBv-XBv9VBuiRBtRfBtGjAAAkBtKdBtJlAACcAAAIBtQPBtPBBtOlAACcAAAIAAFSAADKBt7PBtqDBtbdBtabBtXjAAA0BtZlAABsAAAIAAA-BtdBAAAMBtpbBtopBtnjBtmZBtllBtknAAA2AABSAABUAABCAAFSAABIAAA-Bt6jBttdAAA0Bt5nBt4ZBt3BBt2bBt1lBt0pAAA2AAA8AABAAAA-AACqAABCAAA6AAF8BuhBBuUdBuHDBuGbBuFZBuCjAABEBuElAAC-AAAIAABCAAA-BuTbBuSpBuRjBuQZBuPlBuOnAAA2AAA6AABAAABCAAF8AAA8AAA-BugbBufpBuejBudlBucnBubZAAA2AABCAABKAABOAADKAABGAAA-AAAQBvafBuxdBuwbBuvDBusPBupjAAA0BurlAABsAAAIBuuBAACqAAAQAACAAAA-BvJBBvIbBu9PBu8DBu7ZBu4jAACyBu6lAACCAAAIAABCAACABvHZBvGjBvFnBvElBvDpAAA2AABGAABOAABKAADKAABCAAA-BvZPBvYDBvXbBvWpBvVjBvUZBvTlBvSnAAA2AABSAABUAABCAAFSAABIAAA-AACAAAAQBv8DBvrdBvqjBvfPAAA0BvpZBvobBvnnBvmlBvlpAAA2AAHWAAG8AAG6AAA-AABCAAG4Bv7PBv6BBv5ZBv4nBv3jBv2bBv1lBv0pAAA2AAHWAAG8AAA-AAG4AAG6AABCAADgAAAcAACAAADeAAAgB1nTBysFBx_VBx-jBwxfBwGRAAAkBwQdBwJBAAB8BwPlBwMPAAA0BwODAACUAAAMAABeBwiPBwTDAACUBwVBAAAQBwhZBwgnBwfXBwebBwdlBwcpAAA2AABoAABeAAGWAAHSAABYAAGYBwwZBwlDAACUBwvXBwubBwtnBwslBwrpAAA2AABoAABeAABYAABgAABmAABiBxdRBw8PBw1BAAAQBw7nBw4dAAA0Bw6DAACAAACqAABYBxOdBw_BAAB8BxBDAACABxNZBxMnBxLXBxKbBxJlBxIpAAA2AABoAABeAACEAACOAABYAACGBxcZBxRDAACABxbXBxabBxZnBxYlBxXpAAA2AABoAABeAABYAABgAABmAABiBx9ZBxudBxhPAAA0BxjBAAB8BxtXBxsbBxrnBxqlBxppAAA2AABoAABeAABYAAGqAAHUBx8PBxxBAAAQBx7XBx6bBx5nBx4lBx3pAAA2AABoAABeAABYAAGqAAHUAAAcAADQAADMByrlByqXByXRByOPByFfAACcByHBAAAQByNbByKdAABsByMDAACAAACqAACoByWdByRfAACcByTBAAC0ByVDAACAAAECAAAyBypfByidBybBAAC0ByhbByePAABsBygDAABwAAAMAACoByoPBylBAAAQBynDAABwAAGiAAAyAAD-AAACAAAGB0-VB09jBz4fByxRAAAkBzTdBy0PAAA0BzOZBzDBBy4DAACqBzCnBzBXBzAbBy_lBy-pAAA2AABoAABeAAGSAAG-AABYBzNXBzMbBzLnBzKlBzJpAAA2AABoAABeAABYAABaAABqBzSBBzRDAACqAAGUAABcBz3BBzsZBzrnBziDBzZPAACyBzhXBzgbBzflBzepAAA2AABoAABeAABgAABmBzqXBzpbBzolBznpAAA2AABoAABeAAGSAAG-AABYBz2XBz1bBz0pBzzDBzyPAACyAABiAAGUAABoAACgAAE2AABkB08DB0bdB0MRBz9PAAA0Bz_BAABEB0LZB0KnB0JXB0IbB0HlB0GpAAA2AABoAABeAABaAABqAABYAABcB0aZB0PPAAA0B0ZXB0YbB0XnB0WlB0VpAAA2AABoAABeAABYAAGqAAHUAADQB07BB02ZB0rPB0gRAAAMB0qnB0pXB0obB0nlB0mpAAA2AABoAABeAAGqAAHUAABYB01XB00bB0znB0ylB0xpAAA2AABoAABeAABYAABgAABmB06RB05PAAAMAABiAADQAABkAAAoAADMB1mlB1lXB1URB1LPB1EfAACcB1KDB1HdAABsB1JBAAAMAABkAAAoB1TBB1SdB1PfAACcB1RDAAC-AAAoAAAyAADcB1kfB1ddB1cDB1ZPAABsB1bBAACqAADcAAAaB1jBB1iDB1hPAACCAAAyAAAaAABkAAD-AAACAAAGB3tVB3sXB2pfB2GdB2FjB1uRAAAkB1wPAAA0B2EZB2DbB2CnB17BB12DAACqB16lB15pAAA2AABoAABeB2BDB2AlB1_pAAA2AABoAABeAAAMAABYAAA-AABCAADMB2oPB2njB2KRAAAkB2YBB2NDAACyB2XZB2WbB2VnB2UlB2TpAAA2AABoAABeAABYAAA-AABCB2mDB2lnB2kZB2jFB2ibB2hlB2gpAAA2AABoAABeAAA-AABkAABCAABYAADEAADMAAAmB3rRB3IPB3HjB2udAAA0B3GnB3FZB28BB2zDAAAMB27FB26bB25lB24pAAA2AABoAABeAAA-AAAoB3EFB3DbB3ClB3BpAAA2AABoAABeAAA-AABkAABCAABYAADMB3qdB3ZDB3YbB3XjB3OBAABEB3WZB3VnB3UlB3TpAAA2AABoAABeAABYAABCAADMAAA-B3pBB3oFB3nbB3mpB3ljB3kZB3jlB3inAAA2AABYAABeAABCAADMAABoAAA-AAAoAAFMAAAmAAAeAAAgAADeCJaRB9pfB8iLB6jJB4uhB31TAAAeB4LDB34FAAAoB36VAAD-B4EBB39ZAADQB3_PAAAMB4BjAADMB4DdAACqAAA0B4GjAADMB4KdB4JPAAAcAAAQAAB8B4NjAADMB4dBB4WFB4RPAACWB4TdAABkB4VVAAD-AAA0B4YVAAD-B4clB4bXAACcAAA4AACaB4pdB4gPAAAcB4iZAADQB4obB4nlB4mXAACcAAEAAAAYAACuB4tlB4sXAACcAADSAADkB5iTB4xjAAG4B5DDB40FAACAB48BB43PAAAMB45dAACqB47VAADeAAA0B5CdB4_PAAAcB5BVAADeAAC8AABkB5dFB5MBB5HdAADgB5JPAAAQB5LVAADeAAA0B5YdB5PPAAAcB5RZAABCB5XbB5WXB5VlAACcAAAYAAEAAACuB5clB5bXAACcAADSAADkB5hlB5gXAACcAACQAACeB50DB5pFB5mjAAF8B5oVAAAaAAAqB5vBB5sPAAAMB5udAACqAAAmB5zPB5ydAAAcAABkAAAQB6eFB6FBB58jB55PAAGAB57dAAFSAAAmB6AdB5_VAAFyAAAqB6EPB6DVAADcAAAqAAAmB6TPB6IdAAAcB6OjB6LXAAF6B6NVAAAkAAF-B6SlB6RXAACcAADSAADkB6XjB6WXAAF6AAEAB6ddB6clB6bXAACcAAEAAAFoAAAmB6ilB6hXAACcAAA4AAGaB7hDB6-hB6nTAAAeB6pFAAAoB6zBB6sPAAAMB6udAACqB6ylB6xXAACcAAAgAABOB69PB62dAAAcB68XB65jAAF6B67lAACcAABUAAAgAAAQB7MdB7BBAACqB7FXB7ElAACcAABeB7LTB7IPAAAcB7KFAACAAABqAAAgB7aPB7PBAAAMB7ZFB7STAACAB7YXB7VjAAF6B7XlAACcAABeAAAgAABkB7gTB7fXB7elAACcAABeAABmAAAmB79TB7khAAAeB78FB7xBB7odAADgB7qPAAAQB7wXB7tjAAF6B7vlAACcAABeAABmB77dB70PAAAcB76XB73jAAF6B75lAACcAABeAAEAAADOAAAAB8PBB8OFB8JhB8CPAACWB8EdAABkB8IlB8HXAACcAAAgAABOB8NXB8MlAACcAABeAAAgAAAAB8TdB8SPAAAcAAB0B8hPB8gFB8bjB8alB8ZXAACcAAAgAADqB8flB8eXAACcAAAgAADkAAAAAAB0B84DB8pXB8mlAACcB8ojAAF6AAAIB8vJB8uVB8tjAAAkAAAEAAACB83TB8yhAAAeB82VB81jAAAkAAAEAAACAAAgB9IjB87VAAAkB8_JB8-XAAF6AAACB9HTB9ChAAAeB9GlB9FXAACcAAACAAAGAADeB9aBB9RhB9MTAAAeB9QXB9PlAACcAAAIAAAEB9ZFB9YJB9XXB9WlAACcAAAIAAAEAADMAAEwB9odB9dPAAAcB9jFB9iXB9hlAACcAAAIAAAEB9nhB9mTAAAeAAAQAAEwAAEUCDRLCB0JB_fDB-WhB9vjAADMB-VlB92FB9zVAAAaB91XAAHKAACSB-IdB9_TB96BAADEB98PAAAmB9-XAAB-AACSB-DBB-CXAAC-AACSB-HPB-GXAABsAACSAAAQB-UXB-LTAAB-B-RBB-OPAAAMB-QVAAEOAAA0B-TVAAEOAAB8AACSAACYB_CTB-ZFAACAB-pPB-gjB-ddAADKB-fBAAAMAABkB-olB-jBAAAMB-ndB-mXAABsAACSAABkAACYB-7BB-ydB-tjAADIB-xlB-wXAAC-AACSAACYB-6XB-1jAADGB-5lB-4VAADeAAA0AACYAAFIB_BXB--jAADGB_AVAADeAAC8AAE6B_MFB_LXB_GjAAGEB_KlB_JVAAAaAAAqAACYAAE4B_WBB_VXB_UlB_RdAAC-B_TPAAAMAAAmAADaAAE4B_ePB_ddB_clB_bXAABsAAE4AADaAABkAAAQCAphCAYdB_1PB_kTAAAmB_0lB_vFB_oBAABkB_qVAAAyB_sXAABsB_ujAADMAACSB_xVAAAyB_zXAABsAAA4AADaCAFBB_4jAADMCAElB_7FAABkB__TB_-XAAB-AACSCADXCACVAAEOAACUAAA4AACYCAXlCAKTCAJXAAB-AAEACAWXCANZAAB6CAVbCAUpCARVAAEOCATjAADMAACyAACwAACuAAEAAADaCAoBCAbjAADMCAnlCAmXCAfTAAB-CAhVAAEOCAlFCAkPAABuAAA0AACUAACSAACYAACqCBzFCBUBCBBTCAuPAAAQCA4dCAxjAAFSCA3lCA0VAADeCA2XAAC0AACSAACYCBAXCA7jAADGCA_lCA-VAADeAAA0AACYAAFICBTXCBKPCBFjAAF4CBJlCBIVAADcAAAqAACYCBSdCBNjAAFSCBRlCBQVAAFkAAAqAACYAAAmAAE4CBqTCBpdCBePCBZjAADKCBdlCBcXAABsAACSAACYCBoXCBhjAADGCBjZAABCCBnlCBmVAADeAACyAAAYAAEAAACqCByPCBxdCBwlCBvXAABsAAE4AADaAACqAAFMAAAoCCiTCChhCCMFCB5DAACACCDBCB8PAAAQCB-dAABkCCClCCBXAAB-AAFIAADaCCLdCCGPAAAmCCKlCCJXAAB-AAEAAADaAACqCCgDCCXBCCQdAADECCSPAAAMCCWlCCVXAAB-AAFIAADaCCfdCCaPAAAmCCelCCdXAAB-AABqAADaAABQAAAAAABWCDQhCC1DCC0lCCzXCCoFAAHKCCudCCrPAABsCCtBAAC-AAAQCCyBCCxPAAAMAABMAABQAAAgAADaCDPFCDABCC_lCC-XCC7PAABuCC9dAABkAABMAAAgAADaCDOPCDNdCDIjCDHlCDGXAABsAAAgAADaCDMXCDLlAABsAACYAAAgAACqAAB0AAAAAABWCIhJCGADCF_jCFQVCEBhCDYFAAByCDgdCDbPAAA0CDdBAABECDfTAAAqAAAQCDyPCDjTAAAqCDlBAAAMCDxZCDwnCDvXCDubCDtlCDspAAA2AAEKAADaAAFOAAFKAADWAAFQCEAZCD1TAAAqCD_XCD-bCD9nCD8lCD7pAAA2AAEKAADaAADWAAFGAAFIAAFECEtTCEMPCEFBAAAMCELnCEIdAAA0CEKFAACAAABkAADWCEedCEPBAABECERFAACACEdZCEcnCEbXCEabCEZlCEYpAAA2AAEKAADaAAFCAAE6AADWAAFACEsZCEhFAACACErXCEqbCEpnCEolCEnpAAA2AAEKAADaAADWAAFGAAFIAAFECE_PCEwdAAA0CE-ZCEzBAAAMCE9XCE8bCE7nCE6lCE5pAAA2AAEKAADaAADWAAE-AAE4AAE8CFPdCFOZCFDBAABECFNXCFMbCFLnCFKlCFJpAAA2AAEKAADaAADWAAE-AAE4AAE8AAAmCF-lCF9XCFohCFVFAAHICFddCFYPAABsCFaBAAC-CFcTAAB-AAAQCFnPCFmbCFlpCFiBAAAMCFkTAAB-AAHMAAEKAACoAAFuCF0PCFzTCFsBAAAMCFybCFvdAABsCFxFAACAAABkAACoAAGCCF8TCF7dCF4BAAC-CF6FAACAAAC4AAFuAAGCAAACAAAGAAEICIgjCHzVCHQBCGlhCGGTAAAqCGYFCGJPAAC8CGLdAABkCGXZCGWnCGVXCGUbCGTlCGSpAAA2AAEKAADaAAFGAAFIAADWAAFECGkZCGjnCGiXCGhbCGglCGfpAAA2AAEKAADaAAFUAAA4AADWAAFWCHPFCG4TCGpdAAB8CGrPAAAQCG3ZCG2nCG1XCG0bCGzlCGypAAA2AAEKAADaAAFGAAFIAADWAAFECHOZCHNnCHMXCHFPCHElCG_dAAA0CHDbCHCpAAA2AAEKAAE-AADaCHLbCHKlCHJpAAA2AAEKAADaAAE-AAE4AADWAAE8AAAoCHUPCHTdAAA0AACqCHydCHxZCHkhCHZTAAAqCHjXCHibCHhnCHglCHfpAAA2AAEKAADaAADWAADYAAEACHwFCHvXCHubCHtnCHslCHrpAAA2AAEKAADaAADWAADYAAEAAAAoAADUAACqCIflCIMPCIBTCIAXCH5dAABsCH_BCH8FAAAQCH-hAAB-AAAoAACqAAACCILFCIKhCIJXCIGdAABsCIIBAABuAACqAAACAAGCAAHOCIeBCIXTCIWdCIVXCISFAAC0CIUhAAB-AAAoAAACAAFuCIdhCIcFCIbdAABkAAFuAAHOAAGCAACsAAAGAAEICI3TCI2hCI1jCImVAAAqCI0lCIrPCIqXAAB-AAACCIvBCIuXAAB-AAACCIzDCIyFAACAAADcAACsAAAGAAEIAABWCJZhCJYjCJXVCJKDCJDdCI-FAAByCJAPAAA0CJCBAABEAAAQCJJPCJGFAAByCJIBAAAMAABQAABMCJWFCJRPCJOdAAA0CJQBAAC8AACqCJVBCJUdAABkAABMAAB0AAAAAADeAAEIAABWCReLCPpJCOWfCLhDCKahCJhFAAAoCJ1TCJqPCJlVAADeCJpXCJolAAB-AAAUAAASCJulCJtXAAB-AAEECJwjAADMCJ0dCJzZAABCAAAWAAD4CKBdCJ-PCJ5VAAAyCJ9XCJ8lAABsAAAUAAASCKABAACqAAAQCKTlCKEVAAEOCKSXCKPBCKIPAACCCKKZAAB6CKObCKNjAADMAAA0AAB2CKRjAADMAAB8AAASCKZPCKYBCKXVAAECAAAUAAD0AAD8CLKTCKlFCKejAAF8CKgVAADeCKklCKjXAABwAAASAAAUCK5PCKsjCKpdAADKCKrBAAHiAABkCKuZAABCCKwVAADeCK4XCK3lCK0BAACCCK2dAABsAABkAAAUAAASCLFlCK8VAADeCLEXCK_jAADGCLDBCLCdAACqAAA0AAC8AAASCLJdCLIBAACqAAEgAAD8CLglCLRFCLOVAAEsCLQjAAF8AAAqCLZBCLYXCLVPAACCCLXdAACqAAAmAAEECLfPCLedCLdXAABsAAEEAABkAAAQAAEeCMxhCL4TCLtPCLmdAAAmCLoVAADeCLsXCLrlAAB-AAAUAAASCL3BCLylCLxXAAB-AAEECL2dCL1VAADeAAAUAAD8AAAMCMWBCMVFCL8dAABkCMIPCL_VAADcCMHXCMCZAABcCMEjAADMCMGlAABuAAAUAAASCMUlCMLVAAEOCMTXCMOZAAB6CMSbCMRjAADMAAA0AAB2AAASAAD8AACACMwPCMfdCMaVAAAyCMeXCMdlAABsAAAUAAASCMvlCMuXCMtFCMkZAAB6CMsbCMrpCMoVAAEOCMqjAADMAABEAAB4AAB2AACAAAEEAADqAAAMCOBFCNiBCNLTCM2PAAAQCNCdCM5VAADeCNBXCM8jAADGCM-ZAABCCNAlAAC0AAAUAAASCNKlCNFVAADeCNJXCNIjAADGAAA0AAASAAD8CNhlCNUdCNPVAAFkCNTXCNSjAAFSAAAqAAASCNgPCNXVAADcCNfXCNaZAABcCNebCNdjAAF4AAAqAAB2AAASAAAmAAEeCOAPCN5TCNwdCNnjAADKCNpZAABCCNrVAADeCNvXCNulAABsAAAUAAASCN4XCNzjAADGCN3lCN2VAADeAABEAADkAAEECN_dCN-lCN9XAABsAAEEAAEeAADEAAAMCOVTCOUlCOTXCOMPCOHdAABsCOJjAADGCOLVAADeAAByCOSBCOPjAADGCORVAADeAAByAAAMAAEEAAGaAACACPolCO_hCO-XCObTAAB-COtdCOePAABsCOmBCOhFAABkCOjZAAB6COljAADMAAGKCOsDCOpZAAB6COrjAADMAAGKAAAMCO9PCO2BCOxFAABuCOzZAAB6CO1jAADMAAGKCO8FCO5ZAAB6CO7jAADMAAGKAADgAAAcAAEECPnTCPSjCPHPCPEdAADKCPGXAADGAAEECPPBCPOdCPLFAAFSCPNXAADGAAEEAAAcCPRbAAG2AADiCPmXCPXPCPWZAABCAAGKCPfBCPedCPbFAAC0CPdZAABCAAGKAAAcCPlDCPkFCPjZAABCAAGKAACWAAAMAACSAAAeAADaCRVfCQYDCQDhCQCTCPvFAAAoCP5BCPyPAAFMCP0dAACqCP4lCP3XAAB-AAEEAAD8CQBPCP8dAAAmCQAXCP_lAAB-AABUAAEEAAAKAAAOCQXlCQWXCQVTCQOPCQJBAACCCQLdAABsCQNFAABwAABkCQUdCQRFAABwCQTBAACqAAAKAAAsAAAOAAEEAABeCRUFCQvhCQuTCQlBCQePAAAQCQgdAABkCQklCQjXAAB-AAEEAAD8CQtPCQodAAAmCQslCQrXAAB-AAEEAADqAAAMAAAOCRTTCREBCQ7VCQ0PAAAQCQ6dCQ5XCQ4lAAC0AABeAAEEAAAsCRDlCRCXCQ_PAAAQCRBdAAC0AAAsAAASAAAUCRSdCRRPCRMVCRLXCRKlAABsAABeAAEECRQlCRPXAABsAAASAAAUAAAMAADOAAAOAAAACRdhCRcTCRbXCRalAAB-AADaAAEEAAAOAABWCYoJCWpfCWoVCVfjCVeZCTdDCSSPCRvTCRoBAACyCRqhAAAqCRsdAAA0CRuFAACUAABkCSBhCRyBAACyCR0dAAA0CR2FAAAoCSAnCR_XCR-bCR9lCR8pAAA2AAEaAAD0AADiAAEEAADyCSDdAAA0CSFBAACyCSRFCSQnCSPXCSObCSNlCSMpAAA2AAEqAAEeAADiAAEEAAEcAABkCS6dCSlTCSWFAACUCSYhAAAqCSaBAACqCSknCSjXCSibCShlCSgpAAA2AAEoAAEgAADiAAEEAAEmCSrhCSoBAACqCSqFAAAoAAAQCStBAACqCS5FCS4nCS3XCS2bCS1lCS0pAAA2AAEqAAEeAADiAAEEAAEcAAAQCTMTCS9FAACUCS_hAAAqCTLBCTKnCTJXCTIbCTHlCTGpAAA2AAESAAD8AADiAAEEAAD6AABkCTchCTPFAAAoCTbBCTanCTZXCTYbCTXlCTWpAAA2AAESAAD8AADiAAEEAAD6AAAQAAAmCUfPCUATCThdAAA0CTxBCTkhAAAqCTmFAAAQCTwnCTvXCTubCTtlCTspAAA2AAE0AAGaAADiAAEEAAEyCTzhAAAqCT_FCT-nCT9XCT8bCT7lCT6pAAA2AAEWAADqAADiAAEEAADoAABkCUeFCUDdAAA0CURBCUGhAAC8CUQnCUPXCUObCUNlCUMpAAA2AAEqAAEeAADiAAEEAAEcCUdhCUcnCUbXCUabCUZlCUYpAAA2AAEWAADqAADiAAEEAADoAADEAACACVdBCU-TCUxdCUkFAAB8CUmhAAAqCUwnCUvXCUubCUtlCUspAAA2AAE0AAGaAADiAAEEAAEyCU9nCU8lCU7XCU2hAAAqCU6pCU5bAAA2AADiAAESAAEEAAD8AAD6CVOhCVNFCVCdAABkCVMnCVLXCVKbCVJlCVIpAAA2AAESAAD8AADiAAEEAAD6AACACVcFCVbdCVanCVZXCVYbCVXlCVWpAAA2AAEqAAEeAADiAAEEAAEcAAAmAACAAAAMAADmCWnXCWmlCWlZCWGhCV1dCVmPAABsCVuDCVpFAAAoCVrBAACqCVtTAAB-AAAQCV0BCVxFAABkCVzTAAB-AACAAAAMCWFPCV-BCV5DAACCCV7FAABuCV9TAAB-AACACWEDCWBFAAAoCWDTAAB-AAEYAAEUAAEQCWkTCWXDCWQPCWLBAACCCWNFAABwCWPdAABsAABkCWWdCWTBAACqCWVFAABwAAEiAAEQCWjFCWedCWbBAAC0CWdPAABsAAAMCWiBCWhPAAAQAAEQAAEUAAEwAAEkAADmAAAIAAAEAAAiCYnjCYmVCXnPCXETCXDZCWwdAAA0CWyhAAAqCW-DCW9nCW8XCW7bCW6lCW5pAAA2AAEKAADaAADiAAEEAADWCXCBCXBFAAAQAAAoAACqAADmCXmhCXlZCXIdAAA0CXWBCXLFAAC8CXVXCXUbCXTnCXSlCXRpAAA2AAEKAADaAADWAADiAAEECXkFCXjDCXinCXhXCXgbCXflCXepAAA2AAEKAADaAADiAAEEAADWAACqAADgAADmAAAeCYldCYChCYBZCYAXCXtTAAAqCX_bCX-nCX3BCXyFAABkCX2lCX1pAAA2AAEKAADaCX9DCX8lCX7pAAA2AAEKAADaAAAMAADWAADiAAEEAADmCYkTCYVBCYUZCYHFAAB8CYTDCYSnCYRXCYQbCYPlCYOpAAA2AAEKAADaAADiAAEEAADWAAAoAADmCYjFCYiZCYhXCYgbCYfnCYelCYdpAAA2AAEKAADaAADWAADiAAEEAADmAACWAAAeAAAcAAAiAAEICZefCY1hCY0TCYzVCYujAAAqCYyXCYxlAAB-AAAIAAAEAAAiAAAOCZdVCZcTCZbjCZMDCZDPCZCZCY9BAACyCY_dAAA0CZBFAACUAABkAADmCZLdCZKZCZHFAACUCZJBAACqAAAKAADmAAAsCZaFCZVdCZUZCZRPAAA0CZTBAAB8AAAMAADmCZZBCZYPAAAQAAAsAADOAAAAAADMAAAOAAAiCZmhCZlTCZkjCZjVAAAqAAAiAAEIAAAOAABW"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04218
