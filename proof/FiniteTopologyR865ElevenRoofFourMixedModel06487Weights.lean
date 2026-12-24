module

public import FiniteTopologyR865ElevenRoofFourMixedModel06487MaskWindow006
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007619 : MaskForcesClause (m := 23) fixedMasks 16 224 := by
  exact mask_tree_join 13 forces_007620 forces_008197
theorem forces_006761 : MaskForcesClause (m := 23) fixedMasks 16 160 := by
  exact mask_tree_join 6 forces_006762 forces_007619
theorem forces_005267 : MaskForcesClause (m := 23) fixedMasks 16 128 := by
  exact mask_tree_join 5 forces_005268 forces_006761
theorem forces_008402 : MaskForcesClause (m := 23) fixedMasks 66048 144 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 2 (.pivot 10 (.pivot 1 (.leaf 15) (.pivot 17 (.leaf 53) (.pivot 13 (.pivot 20 (.leaf 110) (.pivot 14 (.leaf 67) (.pivot 3 (.pivot 5 (.pivot 6 (.leaf 42) (.leaf 13)) (.leaf 157)) (.leaf 155)))) (.pivot 6 (.pivot 5 (.pivot 18 (.leaf 91) (.pivot 3 (.pivot 20 (.leaf 154) (.pivot 11 (.leaf 17) (.pivot 14 (.leaf 111) (.pivot 15 (.leaf 135) (.pivot 12 (.leaf 19) (.pivot 19 (.leaf 93) (.pivot 21 (.leaf 92) (.pivot 22 (.leaf 94) (.leaf 46))))))))) (.leaf 192))) (.pivot 18 (.leaf 91) (.leaf 101))) (.pivot 14 (.leaf 111) (.leaf 2)))))) (.pivot 13 (.pivot 20 (.leaf 110) (.pivot 5 (.pivot 1 (.pivot 6 (.leaf 11) (.pivot 17 (.leaf 35) (.pivot 14 (.leaf 67) (.leaf 13)))) (.pivot 3 (.pivot 18 (.leaf 91) (.pivot 6 (.pivot 14 (.leaf 67) (.pivot 21 (.leaf 66) (.pivot 22 (.leaf 94) (.pivot 11 (.leaf 17) (.pivot 17 (.leaf 281) (.leaf 294)))))) (.leaf 57))) (.pivot 14 (.leaf 67) (.pivot 6 (.pivot 17 (.leaf 281) (.leaf 155)) (.leaf 13))))) (.pivot 17 (.pivot 1 (.leaf 35) (.pivot 3 (.pivot 11 (.leaf 17) (.leaf 10)) (.leaf 86))) (.pivot 14 (.leaf 67) (.leaf 157))))) (.pivot 17 (.pivot 1 (.leaf 35) (.pivot 6 (.pivot 5 (.pivot 3 (.pivot 18 (.leaf 91) (.pivot 20 (.leaf 132) (.pivot 11 (.leaf 17) (.pivot 15 (.leaf 135) (.pivot 12 (.leaf 19) (.pivot 14 (.leaf 111) (.pivot 19 (.leaf 93) (.pivot 21 (.leaf 92) (.pivot 22 (.leaf 94) (.leaf 46)))))))))) (.pivot 14 (.leaf 111) (.leaf 134))) (.pivot 3 (.pivot 11 (.leaf 17) (.leaf 10)) (.leaf 86))) (.pivot 3 (.pivot 11 (.leaf 17) (.leaf 87)) (.pivot 5 (.pivot 14 (.leaf 111) (.leaf 2)) (.leaf 42))))) (.pivot 5 (.pivot 6 (.pivot 18 (.leaf 91) (.pivot 14 (.leaf 111) (.leaf 275))) (.pivot 18 (.leaf 91) (.leaf 208))) (.pivot 6 (.pivot 18 (.leaf 91) (.leaf 101)) (.leaf 42)))))) (.pivot 1 (.pivot 10 (.leaf 15) (.pivot 13 (.pivot 5 (.pivot 6 (.leaf 11) (.pivot 20 (.leaf 110) (.pivot 18 (.pivot 8 (.pivot 3 (.leaf 108) (.pivot 14 (.leaf 299) (.leaf 13))) (.pivot 14 (.leaf 299) (.leaf 13))) (.leaf 57)))) (.pivot 17 (.leaf 35) (.pivot 18 (.pivot 14 (.leaf 299) (.leaf 168)) (.leaf 101)))) (.pivot 6 (.pivot 5 (.pivot 17 (.leaf 35) (.pivot 18 (.pivot 20 (.leaf 124) (.leaf 56)) (.pivot 14 (.pivot 20 (.leaf 107) (.leaf 56)) (.leaf 275)))) (.pivot 17 (.leaf 35) (.pivot 18 (.pivot 11 (.leaf 280) (.leaf 10)) (.leaf 101)))) (.pivot 5 (.pivot 17 (.leaf 35) (.pivot 18 (.pivot 20 (.pivot 11 (.leaf 280) (.leaf 87)) (.leaf 56)) (.leaf 208))) (.leaf 42))))) (.pivot 5 (.pivot 10 (.pivot 17 (.leaf 53) (.pivot 20 (.pivot 13 (.leaf 110) (.pivot 6 (.leaf 154) (.pivot 18 (.pivot 11 (.leaf 280) (.leaf 87)) (.leaf 76)))) (.pivot 6 (.pivot 18 (.pivot 13 (.leaf 42) (.pivot 11 (.leaf 280) (.leaf 203))) (.leaf 76)) (.leaf 285)))) (.pivot 13 (.pivot 17 (.pivot 6 (.leaf 281) (.pivot 20 (.leaf 110) (.pivot 18 (.pivot 3 (.leaf 160) (.pivot 15 (.pivot 11 (.leaf 280) (.leaf 50)) (.leaf 14))) (.leaf 57)))) (.pivot 18 (.pivot 3 (.leaf 160) (.pivot 20 (.leaf 110) (.pivot 14 (.leaf 299) (.leaf 71)))) (.leaf 76))) (.pivot 6 (.pivot 17 (.pivot 3 (.pivot 18 (.leaf 160) (.pivot 20 (.leaf 132) (.leaf 218))) (.pivot 15 (.pivot 11 (.pivot 18 (.leaf 280) (.pivot 20 (.leaf 132) (.leaf 218))) (.leaf 50)) (.leaf 72))) (.pivot 18 (.pivot 3 (.leaf 160) (.pivot 14 (.leaf 299) (.leaf 71))) (.leaf 76))) (.leaf 215)))) (.leaf 47)))) (.pivot 1 (.pivot 2 (.pivot 10 (.pivot 17 (.leaf 53) (.pivot 5 (.pivot 6 (.pivot 13 (.leaf 42) (.pivot 20 (.leaf 154) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 11 (.leaf 50) (.pivot 15 (.leaf 72) (.pivot 14 (.leaf 71) (.pivot 12 (.leaf 20) (.pivot 18 (.leaf 153) (.pivot 19 (.leaf 151) (.pivot 21 (.leaf 152) (.pivot 22 (.leaf 150) (.leaf 46)))))))))) (.leaf 23)))) (.pivot 13 (.pivot 20 (.leaf 110) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 21 (.leaf 109) (.leaf 8))) (.leaf 23))) (.pivot 8 (.leaf 43) (.pivot 3 (.pivot 11 (.leaf 50) (.leaf 87)) (.leaf 23))))) (.pivot 13 (.pivot 20 (.leaf 110) (.pivot 3 (.pivot 21 (.leaf 109) (.leaf 102)) (.leaf 23))) (.pivot 6 (.pivot 18 (.leaf 153) (.leaf 101)) (.pivot 20 (.pivot 21 (.leaf 152) (.leaf 24)) (.leaf 132)))))) (.pivot 17 (.pivot 5 (.pivot 6 (.pivot 13 (.leaf 281) (.pivot 20 (.leaf 132) (.pivot 3 (.pivot 18 (.leaf 76) (.pivot 8 (.leaf 43) (.pivot 11 (.leaf 175) (.pivot 12 (.leaf 122) (.pivot 14 (.leaf 245) (.pivot 15 (.leaf 123) (.pivot 19 (.leaf 80) (.pivot 21 (.leaf 79) (.pivot 22 (.leaf 81) (.leaf 46)))))))))) (.leaf 23)))) (.pivot 13 (.pivot 20 (.leaf 110) (.pivot 18 (.leaf 76) (.leaf 57))) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 14 (.leaf 245) (.leaf 2))) (.leaf 23)))) (.pivot 13 (.pivot 20 (.leaf 110) (.pivot 11 (.leaf 175) (.leaf 10))) (.pivot 6 (.pivot 3 (.pivot 18 (.leaf 76) (.pivot 20 (.pivot 14 (.leaf 198) (.leaf 168)) (.leaf 230))) (.leaf 23)) (.leaf 42)))) (.pivot 5 (.pivot 6 (.pivot 13 (.pivot 20 (.leaf 110) (.pivot 18 (.leaf 129) (.pivot 3 (.pivot 11 (.leaf 174) (.leaf 294)) (.leaf 23)))) (.pivot 20 (.pivot 18 (.leaf 120) (.pivot 14 (.leaf 106) (.leaf 275))) (.leaf 56))) (.pivot 13 (.pivot 20 (.leaf 110) (.pivot 8 (.leaf 43) (.pivot 18 (.pivot 14 (.leaf 299) (.leaf 13)) (.leaf 57)))) (.pivot 18 (.pivot 8 (.leaf 43) (.pivot 20 (.pivot 11 (.leaf 280) (.leaf 87)) (.leaf 56))) (.leaf 208)))) (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 110) (.pivot 14 (.leaf 299) (.leaf 157))) (.leaf 101)) (.pivot 6 (.pivot 18 (.pivot 8 (.pivot 21 (.pivot 20 (.leaf 283) (.leaf 56)) (.leaf 102)) (.pivot 11 (.leaf 280) (.leaf 10))) (.leaf 101)) (.leaf 42)))))) (.leaf 3)) (.pivot 10 (.pivot 17 (.leaf 53) (.pivot 5 (.pivot 6 (.pivot 2 (.pivot 8 (.pivot 18 (.pivot 14 (.leaf 298) (.pivot 20 (.leaf 154) (.leaf 149))) (.leaf 206)) (.pivot 3 (.pivot 13 (.leaf 42) (.pivot 18 (.pivot 14 (.leaf 299) (.pivot 20 (.leaf 154) (.leaf 149))) (.leaf 206))) (.leaf 23))) (.leaf 3)) (.pivot 20 (.pivot 13 (.leaf 110) (.pivot 2 (.pivot 8 (.pivot 18 (.pivot 11 (.leaf 49) (.leaf 87)) (.leaf 206)) (.pivot 21 (.pivot 3 (.pivot 11 (.pivot 18 (.leaf 280) (.leaf 206)) (.leaf 87)) (.leaf 23)) (.leaf 24))) (.leaf 3))) (.leaf 200))) (.leaf 0))) (.pivot 5 (.pivot 13 (.pivot 17 (.pivot 6 (.leaf 281) (.pivot 20 (.leaf 110) (.pivot 2 (.pivot 3 (.pivot 14 (.pivot 18 (.leaf 299) (.leaf 57)) (.leaf 13)) (.leaf 23)) (.leaf 3)))) (.pivot 2 (.pivot 18 (.pivot 20 (.leaf 110) (.pivot 14 (.leaf 299) (.leaf 27))) (.leaf 206)) (.leaf 3))) (.pivot 6 (.pivot 17 (.pivot 2 (.pivot 3 (.pivot 8 (.pivot 18 (.leaf 130) (.pivot 20 (.leaf 132) (.leaf 222))) (.pivot 11 (.pivot 18 (.leaf 280) (.pivot 20 (.leaf 132) (.leaf 222))) (.leaf 26))) (.leaf 23)) (.leaf 3)) (.pivot 2 (.pivot 18 (.pivot 14 (.leaf 299) (.leaf 27)) (.leaf 206)) (.leaf 3))) (.leaf 204))) (.leaf 0))))) 66048 144 (by decide +kernel)
theorem forces_008969 : MaskForcesClause (m := 23) fixedMasks 512 65680 := by
  exact ColourTree.checkMasks_sound (.pivot 0 (.pivot 2 (.pivot 10 (.pivot 1 (.leaf 15) (.pivot 17 (.pivot 13 (.pivot 20 (.leaf 56) (.pivot 14 (.leaf 67) (.leaf 131))) (.pivot 6 (.pivot 8 (.pivot 20 (.pivot 21 (.leaf 269) (.leaf 38)) (.pivot 18 (.leaf 270) (.leaf 37))) (.pivot 18 (.leaf 270) (.leaf 37))) (.pivot 20 (.pivot 21 (.leaf 269) (.leaf 24)) (.leaf 45)))) (.pivot 5 (.pivot 13 (.pivot 20 (.pivot 8 (.pivot 14 (.leaf 67) (.pivot 21 (.leaf 66) (.leaf 38))) (.pivot 18 (.leaf 77) (.leaf 37))) (.pivot 14 (.leaf 67) (.leaf 131))) (.pivot 6 (.pivot 8 (.pivot 14 (.leaf 111) (.pivot 3 (.pivot 11 (.leaf 17) (.pivot 20 (.pivot 21 (.leaf 283) (.leaf 38)) (.leaf 131))) (.leaf 282))) (.pivot 3 (.pivot 11 (.leaf 17) (.pivot 18 (.pivot 20 (.pivot 21 (.leaf 284) (.leaf 38)) (.pivot 12 (.leaf 19) (.leaf 219))) (.leaf 37))) (.leaf 282))) (.pivot 20 (.pivot 8 (.pivot 11 (.leaf 17) (.leaf 87)) (.pivot 11 (.leaf 17) (.leaf 87))) (.leaf 45)))) (.leaf 75)))) (.pivot 13 (.pivot 17 (.pivot 1 (.pivot 20 (.leaf 133) (.pivot 6 (.pivot 5 (.leaf 11) (.pivot 14 (.leaf 67) (.leaf 131))) (.leaf 45))) (.pivot 20 (.pivot 8 (.pivot 11 (.leaf 17) (.pivot 5 (.pivot 15 (.leaf 68) (.pivot 18 (.leaf 77) (.leaf 37))) (.leaf 10))) (.pivot 5 (.pivot 18 (.leaf 77) (.leaf 37)) (.pivot 3 (.pivot 11 (.leaf 17) (.leaf 10)) (.leaf 86)))) (.pivot 14 (.leaf 67) (.leaf 131)))) (.pivot 5 (.pivot 14 (.leaf 67) (.leaf 29)) (.leaf 75))) (.pivot 17 (.pivot 6 (.pivot 5 (.pivot 1 (.pivot 20 (.leaf 132) (.pivot 18 (.leaf 76) (.leaf 37))) (.pivot 20 (.leaf 132) (.pivot 3 (.pivot 8 (.pivot 11 (.leaf 17) (.pivot 12 (.leaf 19) (.leaf 219))) (.pivot 11 (.leaf 17) (.pivot 12 (.leaf 19) (.leaf 219)))) (.pivot 14 (.leaf 111) (.leaf 131))))) (.pivot 20 (.pivot 1 (.pivot 21 (.leaf 79) (.leaf 38)) (.pivot 8 (.pivot 21 (.leaf 283) (.leaf 38)) (.pivot 3 (.pivot 11 (.leaf 17) (.leaf 10)) (.leaf 86)))) (.leaf 163))) (.pivot 20 (.pivot 5 (.pivot 1 (.pivot 8 (.leaf 43) (.pivot 21 (.leaf 79) (.leaf 24))) (.pivot 11 (.leaf 17) (.leaf 87))) (.leaf 42)) (.leaf 45))) (.pivot 5 (.pivot 6 (.pivot 14 (.leaf 111) (.leaf 29)) (.leaf 44)) (.leaf 75))))) (.pivot 1 (.pivot 10 (.leaf 15) (.pivot 17 (.pivot 5 (.pivot 6 (.pivot 20 (.leaf 132) (.pivot 18 (.pivot 8 (.leaf 130) (.pivot 14 (.leaf 191) (.leaf 131))) (.leaf 37))) (.pivot 20 (.pivot 13 (.leaf 133) (.pivot 21 (.pivot 8 (.pivot 18 (.leaf 130) (.leaf 37)) (.pivot 11 (.leaf 190) (.leaf 87))) (.leaf 24))) (.leaf 45))) (.pivot 13 (.pivot 20 (.leaf 133) (.pivot 14 (.pivot 6 (.pivot 11 (.pivot 18 (.leaf 191) (.leaf 37)) (.leaf 10)) (.leaf 45)) (.leaf 131))) (.pivot 6 (.pivot 20 (.pivot 21 (.pivot 11 (.leaf 190) (.leaf 10)) (.leaf 38)) (.leaf 163)) (.leaf 42)))) (.pivot 5 (.pivot 6 (.pivot 14 (.pivot 11 (.pivot 8 (.pivot 13 (.leaf 11) (.pivot 20 (.leaf 83) (.leaf 56))) (.pivot 13 (.leaf 11) (.pivot 20 (.leaf 107) (.leaf 56)))) (.leaf 28)) (.leaf 29)) (.pivot 13 (.pivot 20 (.pivot 11 (.pivot 14 (.pivot 8 (.leaf 85) (.pivot 18 (.pivot 3 (.leaf 84) (.pivot 12 (.pivot 15 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 41)) (.leaf 38)) (.leaf 40)) (.leaf 34)) (.leaf 32))) (.leaf 37))) (.leaf 29)) (.leaf 28)) (.leaf 45)) (.leaf 44))) (.leaf 75)))) (.pivot 5 (.pivot 17 (.pivot 10 (.pivot 6 (.pivot 18 (.pivot 13 (.leaf 42) (.pivot 20 (.leaf 132) (.pivot 8 (.leaf 130) (.pivot 14 (.leaf 295) (.leaf 131))))) (.leaf 37)) (.pivot 20 (.pivot 13 (.leaf 56) (.pivot 8 (.pivot 11 (.leaf 49) (.leaf 87)) (.pivot 18 (.pivot 11 (.leaf 294) (.leaf 87)) (.leaf 37)))) (.leaf 45))) (.pivot 6 (.pivot 3 (.pivot 20 (.leaf 132) (.pivot 13 (.pivot 11 (.leaf 138) (.leaf 50)) (.pivot 18 (.pivot 8 (.leaf 130) (.pivot 11 (.leaf 138) (.leaf 50))) (.leaf 37)))) (.pivot 15 (.pivot 13 (.pivot 11 (.pivot 14 (.pivot 8 (.leaf 82) (.pivot 18 (.pivot 21 (.leaf 185) (.leaf 38)) (.leaf 37))) (.leaf 71)) (.leaf 50)) (.pivot 20 (.leaf 132) (.pivot 14 (.pivot 18 (.pivot 11 (.pivot 12 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 216)) (.leaf 38)) (.leaf 40)) (.leaf 20)) (.leaf 50)) (.leaf 37)) (.leaf 71)))) (.leaf 72))) (.pivot 13 (.pivot 20 (.pivot 11 (.pivot 3 (.leaf 138) (.pivot 15 (.pivot 18 (.pivot 8 (.leaf 130) (.pivot 12 (.pivot 14 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 41)) (.leaf 38)) (.leaf 40)) (.leaf 71)) (.leaf 20))) (.leaf 37)) (.leaf 72))) (.leaf 50)) (.leaf 45)) (.leaf 215)))) (.leaf 211)) (.leaf 47)))) (.pivot 1 (.pivot 2 (.pivot 10 (.pivot 17 (.pivot 20 (.pivot 13 (.leaf 56) (.pivot 3 (.pivot 6 (.pivot 5 (.leaf 132) (.pivot 18 (.leaf 76) (.leaf 37))) (.pivot 18 (.leaf 76) (.leaf 37))) (.leaf 23))) (.pivot 6 (.pivot 3 (.pivot 18 (.leaf 76) (.leaf 37)) (.leaf 23)) (.leaf 45))) (.pivot 5 (.pivot 6 (.pivot 3 (.pivot 13 (.leaf 42) (.pivot 8 (.leaf 43) (.pivot 20 (.pivot 15 (.leaf 72) (.pivot 18 (.leaf 120) (.leaf 37))) (.pivot 15 (.leaf 72) (.leaf 223))))) (.leaf 23)) (.pivot 8 (.leaf 43) (.pivot 20 (.pivot 13 (.pivot 3 (.pivot 18 (.leaf 218) (.leaf 37)) (.leaf 23)) (.pivot 3 (.pivot 11 (.leaf 50) (.leaf 87)) (.leaf 23))) (.leaf 45)))) (.leaf 75))) (.pivot 17 (.pivot 5 (.pivot 6 (.pivot 20 (.leaf 132) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 18 (.leaf 76) (.leaf 37))) (.leaf 23))) (.pivot 20 (.pivot 13 (.pivot 18 (.leaf 76) (.leaf 37)) (.pivot 8 (.leaf 43) (.pivot 3 (.pivot 18 (.leaf 76) (.leaf 37)) (.leaf 23)))) (.leaf 45))) (.pivot 20 (.pivot 13 (.pivot 18 (.leaf 76) (.leaf 37)) (.pivot 21 (.leaf 79) (.leaf 38))) (.pivot 6 (.pivot 18 (.leaf 76) (.leaf 37)) (.leaf 45)))) (.pivot 5 (.pivot 6 (.pivot 8 (.leaf 43) (.pivot 20 (.pivot 18 (.leaf 120) (.leaf 37)) (.pivot 13 (.pivot 3 (.pivot 11 (.leaf 174) (.leaf 28)) (.leaf 23)) (.leaf 56)))) (.pivot 13 (.pivot 20 (.pivot 8 (.leaf 43) (.pivot 18 (.pivot 11 (.pivot 3 (.pivot 12 (.pivot 14 (.pivot 15 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 41)) (.leaf 38)) (.leaf 40)) (.leaf 34)) (.leaf 29)) (.leaf 32)) (.leaf 23)) (.leaf 28)) (.leaf 37))) (.leaf 45)) (.leaf 44))) (.leaf 75)))) (.leaf 3)) (.pivot 2 (.pivot 5 (.pivot 17 (.pivot 10 (.pivot 6 (.pivot 18 (.pivot 8 (.leaf 130) (.pivot 13 (.leaf 42) (.pivot 20 (.leaf 132) (.pivot 3 (.pivot 14 (.leaf 295) (.leaf 131)) (.leaf 23))))) (.leaf 37)) (.pivot 20 (.pivot 13 (.leaf 56) (.pivot 8 (.pivot 18 (.leaf 130) (.leaf 37)) (.pivot 18 (.pivot 21 (.pivot 11 (.leaf 294) (.leaf 87)) (.leaf 24)) (.leaf 37)))) (.leaf 45))) (.pivot 6 (.pivot 8 (.pivot 18 (.leaf 130) (.leaf 37)) (.pivot 3 (.pivot 18 (.pivot 20 (.leaf 132) (.pivot 13 (.pivot 15 (.pivot 14 (.pivot 21 (.leaf 185) (.leaf 38)) (.leaf 27)) (.leaf 33)) (.leaf 164))) (.leaf 37)) (.leaf 23))) (.pivot 13 (.pivot 20 (.pivot 18 (.pivot 8 (.leaf 130) (.pivot 3 (.pivot 15 (.pivot 11 (.pivot 12 (.pivot 14 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 41)) (.leaf 38)) (.leaf 40)) (.leaf 27)) (.leaf 31)) (.leaf 26)) (.leaf 33)) (.leaf 23))) (.leaf 37)) (.leaf 45)) (.leaf 204)))) (.leaf 35)) (.leaf 0)) (.leaf 3)))) 512 65680 (by decide +kernel)

#print axioms forces_007619
#print axioms forces_006761
#print axioms forces_005267
#print axioms forces_008402
#print axioms forces_008969

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008401 : MaskForcesClause (m := 23) fixedMasks 512 144 := by
  exact mask_tree_join 16 forces_008402 forces_008969
theorem forces_009563 : MaskForcesClause (m := 23) fixedMasks 8192 656 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 1 (.pivot 2 (.pivot 17 (.pivot 20 (.leaf 56) (.pivot 16 (.pivot 0 (.leaf 35) (.pivot 3 (.pivot 6 (.pivot 5 (.leaf 42) (.pivot 11 (.leaf 50) (.leaf 9))) (.pivot 14 (.leaf 71) (.leaf 13))) (.leaf 23))) (.pivot 18 (.leaf 76) (.leaf 37)))) (.pivot 5 (.pivot 6 (.leaf 42) (.pivot 20 (.pivot 16 (.pivot 0 (.leaf 164) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 11 (.leaf 50) (.leaf 9))) (.leaf 23))) (.pivot 8 (.leaf 43) (.pivot 18 (.leaf 218) (.leaf 37)))) (.pivot 8 (.leaf 43) (.pivot 16 (.pivot 14 (.leaf 71) (.leaf 13)) (.leaf 45))))) (.pivot 16 (.pivot 20 (.pivot 0 (.leaf 164) (.pivot 3 (.pivot 11 (.leaf 50) (.leaf 9)) (.leaf 23))) (.pivot 14 (.leaf 71) (.leaf 157))) (.leaf 75)))) (.pivot 0 (.pivot 16 (.pivot 17 (.leaf 35) (.pivot 5 (.pivot 6 (.leaf 42) (.pivot 20 (.leaf 164) (.pivot 14 (.pivot 8 (.pivot 3 (.leaf 108) (.pivot 11 (.leaf 49) (.leaf 9))) (.pivot 15 (.pivot 11 (.pivot 18 (.leaf 240) (.leaf 57)) (.leaf 9)) (.leaf 30))) (.leaf 13)))) (.pivot 20 (.leaf 164) (.pivot 6 (.pivot 11 (.pivot 18 (.leaf 240) (.leaf 101)) (.leaf 9)) (.leaf 132))))) (.pivot 17 (.pivot 18 (.pivot 20 (.leaf 56) (.pivot 14 (.leaf 275) (.leaf 131))) (.leaf 37)) (.pivot 5 (.pivot 8 (.pivot 11 (.leaf 49) (.leaf 9)) (.pivot 20 (.pivot 18 (.pivot 11 (.pivot 15 (.pivot 3 (.leaf 137) (.pivot 12 (.pivot 14 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 41)) (.leaf 38)) (.leaf 40)) (.leaf 167)) (.leaf 181))) (.leaf 236)) (.leaf 9)) (.leaf 37)) (.pivot 6 (.leaf 42) (.leaf 45)))) (.leaf 75)))) (.leaf 3))) (.pivot 17 (.pivot 5 (.pivot 16 (.pivot 0 (.pivot 2 (.pivot 14 (.leaf 88) (.leaf 167)) (.pivot 6 (.leaf 42) (.pivot 20 (.leaf 56) (.pivot 14 (.pivot 18 (.leaf 275) (.leaf 57)) (.leaf 13))))) (.pivot 6 (.leaf 42) (.pivot 20 (.leaf 56) (.pivot 14 (.pivot 8 (.pivot 18 (.leaf 130) (.leaf 57)) (.pivot 15 (.pivot 11 (.pivot 18 (.leaf 275) (.leaf 57)) (.leaf 9)) (.leaf 30))) (.leaf 13))))) (.pivot 18 (.pivot 14 (.leaf 275) (.leaf 167)) (.leaf 37))) (.pivot 2 (.pivot 0 (.pivot 16 (.pivot 14 (.leaf 88) (.leaf 167)) (.pivot 18 (.pivot 14 (.leaf 275) (.leaf 167)) (.leaf 37))) (.leaf 0)) (.leaf 47))) (.pivot 5 (.pivot 16 (.pivot 0 (.pivot 2 (.pivot 20 (.pivot 11 (.leaf 166) (.leaf 9)) (.pivot 6 (.leaf 42) (.pivot 14 (.pivot 8 (.leaf 298) (.pivot 15 (.pivot 18 (.leaf 91) (.leaf 57)) (.leaf 30))) (.leaf 13)))) (.pivot 6 (.leaf 42) (.pivot 20 (.pivot 11 (.pivot 18 (.pivot 3 (.leaf 160) (.pivot 15 (.pivot 12 (.pivot 14 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 81)) (.leaf 79)) (.leaf 80)) (.leaf 167)) (.leaf 181)) (.leaf 210))) (.leaf 76)) (.leaf 9)) (.leaf 285)))) (.pivot 2 (.pivot 8 (.pivot 14 (.leaf 298) (.leaf 167)) (.pivot 3 (.pivot 6 (.leaf 42) (.pivot 20 (.pivot 11 (.pivot 14 (.pivot 12 (.pivot 15 (.pivot 18 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 297)) (.leaf 268)) (.leaf 205)) (.leaf 206)) (.leaf 236)) (.leaf 181)) (.leaf 167)) (.leaf 9)) (.leaf 200))) (.leaf 23))) (.leaf 3))) (.pivot 2 (.pivot 0 (.pivot 8 (.pivot 14 (.leaf 298) (.leaf 167)) (.pivot 18 (.pivot 20 (.pivot 11 (.pivot 15 (.pivot 12 (.pivot 14 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 41)) (.leaf 38)) (.leaf 40)) (.leaf 167)) (.leaf 181)) (.leaf 236)) (.leaf 9)) (.pivot 6 (.leaf 42) (.leaf 45))) (.leaf 37))) (.leaf 35)) (.leaf 211))) (.pivot 2 (.pivot 0 (.pivot 16 (.pivot 20 (.pivot 3 (.pivot 18 (.leaf 91) (.leaf 101)) (.leaf 86)) (.pivot 6 (.pivot 3 (.pivot 18 (.leaf 91) (.leaf 101)) (.leaf 86)) (.leaf 132))) (.leaf 75)) (.leaf 0)) (.leaf 47))))) (.pivot 5 (.pivot 17 (.pivot 1 (.pivot 2 (.pivot 6 (.pivot 20 (.leaf 132) (.pivot 16 (.pivot 0 (.leaf 35) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 11 (.leaf 174) (.leaf 9))) (.leaf 23))) (.pivot 8 (.leaf 43) (.pivot 18 (.leaf 76) (.leaf 37))))) (.pivot 20 (.pivot 16 (.pivot 0 (.leaf 35) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 11 (.leaf 203) (.leaf 9))) (.leaf 23))) (.pivot 18 (.leaf 76) (.leaf 37))) (.pivot 16 (.pivot 8 (.leaf 43) (.pivot 0 (.leaf 35) (.pivot 3 (.pivot 14 (.pivot 18 (.leaf 76) (.leaf 57)) (.leaf 13)) (.leaf 23)))) (.leaf 45)))) (.pivot 0 (.pivot 16 (.leaf 35) (.pivot 8 (.pivot 18 (.leaf 130) (.leaf 37)) (.pivot 20 (.pivot 18 (.pivot 11 (.pivot 15 (.pivot 21 (.pivot 6 (.leaf 132) (.pivot 12 (.pivot 14 (.pivot 19 (.pivot 22 (.leaf 46) (.leaf 41)) (.leaf 40)) (.leaf 167)) (.leaf 181))) (.leaf 38)) (.leaf 236)) (.leaf 9)) (.leaf 37)) (.pivot 6 (.pivot 18 (.pivot 15 (.pivot 11 (.pivot 14 (.pivot 21 (.leaf 185) (.leaf 38)) (.leaf 131)) (.leaf 9)) (.leaf 223)) (.leaf 37)) (.leaf 45))))) (.leaf 3))) (.pivot 0 (.pivot 16 (.pivot 2 (.pivot 20 (.pivot 11 (.leaf 166) (.leaf 9)) (.pivot 6 (.pivot 3 (.pivot 18 (.leaf 91) (.pivot 14 (.leaf 274) (.leaf 167))) (.pivot 11 (.pivot 14 (.leaf 274) (.leaf 167)) (.leaf 9))) (.pivot 14 (.pivot 18 (.leaf 91) (.leaf 57)) (.leaf 13)))) (.leaf 5)) (.pivot 2 (.pivot 20 (.pivot 18 (.pivot 8 (.leaf 130) (.pivot 11 (.pivot 15 (.pivot 21 (.pivot 6 (.leaf 132) (.pivot 12 (.pivot 14 (.pivot 19 (.pivot 22 (.leaf 46) (.leaf 41)) (.leaf 40)) (.leaf 167)) (.leaf 181))) (.leaf 38)) (.leaf 236)) (.leaf 9))) (.leaf 37)) (.pivot 6 (.pivot 8 (.pivot 14 (.pivot 11 (.leaf 82) (.leaf 9)) (.leaf 131)) (.pivot 15 (.pivot 11 (.pivot 14 (.pivot 18 (.pivot 21 (.leaf 185) (.leaf 38)) (.leaf 37)) (.leaf 131)) (.leaf 9)) (.leaf 223))) (.leaf 45))) (.leaf 5))) (.leaf 15))) (.pivot 1 (.pivot 16 (.pivot 2 (.pivot 6 (.pivot 20 (.pivot 0 (.leaf 124) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 11 (.leaf 174) (.leaf 9))) (.leaf 23))) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 11 (.leaf 174) (.leaf 9))) (.pivot 11 (.leaf 174) (.leaf 9)))) (.pivot 20 (.pivot 0 (.pivot 18 (.leaf 91) (.leaf 265)) (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 11 (.pivot 14 (.pivot 12 (.pivot 15 (.pivot 18 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 289)) (.leaf 266)) (.leaf 287)) (.leaf 265)) (.leaf 236)) (.leaf 181)) (.leaf 167)) (.leaf 9))) (.leaf 23))) (.leaf 199))) (.pivot 0 (.pivot 20 (.pivot 18 (.pivot 3 (.leaf 160) (.pivot 11 (.pivot 14 (.pivot 6 (.leaf 124) (.pivot 15 (.pivot 22 (.pivot 12 (.pivot 19 (.pivot 21 (.leaf 46) (.leaf 266)) (.leaf 287)) (.leaf 181)) (.leaf 288)) (.leaf 210))) (.leaf 167)) (.leaf 9))) (.leaf 265)) (.pivot 6 (.pivot 18 (.pivot 3 (.leaf 160) (.pivot 22 (.pivot 21 (.pivot 11 (.pivot 14 (.pivot 15 (.pivot 12 (.pivot 19 (.leaf 46) (.leaf 287)) (.leaf 181)) (.leaf 210)) (.leaf 167)) (.leaf 9)) (.leaf 264)) (.leaf 286))) (.leaf 265)) (.leaf 199))) (.leaf 3))) (.leaf 53)) (.pivot 2 (.pivot 16 (.pivot 0 (.pivot 20 (.pivot 18 (.leaf 91) (.leaf 265)) (.pivot 3 (.pivot 18 (.leaf 91) (.leaf 265)) (.pivot 6 (.pivot 18 (.leaf 91) (.leaf 192)) (.leaf 199)))) (.leaf 15)) (.leaf 53)) (.leaf 5)))) (.leaf 4))) 8192 656 (by decide +kernel)
theorem forces_010142 : MaskForcesClause (m := 23) fixedMasks 0 8848 := by
  exact ColourTree.checkMasks_sound (.pivot 16 (.pivot 0 (.pivot 6 (.pivot 10 (.pivot 2 (.pivot 1 (.pivot 17 (.leaf 35) (.pivot 5 (.pivot 20 (.leaf 124) (.pivot 8 (.leaf 43) (.pivot 11 (.leaf 50) (.leaf 9)))) (.pivot 21 (.leaf 92) (.leaf 7)))) (.pivot 17 (.pivot 14 (.leaf 89) (.leaf 6)) (.pivot 5 (.pivot 14 (.pivot 8 (.leaf 298) (.pivot 15 (.pivot 18 (.leaf 91) (.pivot 20 (.leaf 112) (.leaf 226))) (.leaf 234))) (.leaf 6)) (.pivot 21 (.leaf 92) (.leaf 7))))) (.pivot 1 (.pivot 17 (.leaf 35) (.pivot 5 (.pivot 11 (.pivot 3 (.leaf 137) (.pivot 15 (.pivot 14 (.pivot 18 (.leaf 240) (.pivot 20 (.leaf 124) (.leaf 226))) (.leaf 6)) (.leaf 182))) (.leaf 9)) (.pivot 18 (.pivot 11 (.leaf 240) (.leaf 9)) (.leaf 101)))) (.pivot 5 (.pivot 17 (.pivot 8 (.pivot 18 (.leaf 130) (.pivot 20 (.leaf 132) (.leaf 226))) (.pivot 15 (.pivot 11 (.pivot 14 (.pivot 18 (.leaf 294) (.pivot 20 (.leaf 132) (.leaf 226))) (.leaf 6)) (.leaf 9)) (.leaf 234))) (.pivot 20 (.pivot 8 (.pivot 11 (.leaf 49) (.leaf 9)) (.pivot 15 (.pivot 11 (.pivot 14 (.pivot 18 (.pivot 21 (.pivot 22 (.pivot 12 (.pivot 19 (.leaf 46) (.leaf 80)) (.leaf 181)) (.leaf 224)) (.leaf 7)) (.leaf 76)) (.leaf 6)) (.leaf 9)) (.leaf 234))) (.pivot 14 (.pivot 11 (.pivot 18 (.pivot 3 (.leaf 160) (.pivot 15 (.pivot 12 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 46) (.leaf 81)) (.leaf 7)) (.leaf 80)) (.leaf 181)) (.leaf 182))) (.leaf 76)) (.leaf 9)) (.leaf 6)))) (.leaf 47)))) (.pivot 5 (.pivot 17 (.pivot 1 (.leaf 35) (.pivot 2 (.pivot 3 (.pivot 20 (.leaf 132) (.pivot 18 (.leaf 91) (.leaf 226))) (.pivot 15 (.pivot 14 (.pivot 20 (.leaf 112) (.pivot 11 (.pivot 18 (.leaf 91) (.leaf 226)) (.leaf 9))) (.leaf 6)) (.leaf 182))) (.leaf 5))) (.pivot 2 (.pivot 20 (.pivot 1 (.leaf 124) (.pivot 3 (.pivot 18 (.leaf 91) (.leaf 265)) (.pivot 14 (.leaf 112) (.leaf 6)))) (.leaf 56)) (.pivot 1 (.pivot 20 (.leaf 124) (.leaf 56)) (.leaf 5)))) (.leaf 4))) (.leaf 12)) (.pivot 2 (.pivot 1 (.pivot 10 (.pivot 3 (.pivot 6 (.pivot 17 (.pivot 14 (.leaf 71) (.leaf 6)) (.pivot 5 (.pivot 8 (.leaf 43) (.pivot 15 (.leaf 72) (.leaf 234))) (.pivot 11 (.leaf 50) (.leaf 9)))) (.leaf 12)) (.leaf 23)) (.pivot 17 (.pivot 6 (.pivot 5 (.pivot 3 (.pivot 20 (.leaf 132) (.pivot 8 (.leaf 43) (.pivot 18 (.leaf 76) (.leaf 226)))) (.leaf 23)) (.leaf 4)) (.leaf 12)) (.pivot 5 (.pivot 6 (.pivot 20 (.pivot 3 (.pivot 8 (.leaf 43) (.pivot 14 (.leaf 106) (.leaf 6))) (.leaf 23)) (.leaf 56)) (.leaf 12)) (.leaf 4)))) (.pivot 5 (.pivot 10 (.pivot 6 (.pivot 17 (.pivot 8 (.pivot 14 (.leaf 298) (.leaf 6)) (.pivot 3 (.pivot 11 (.pivot 14 (.pivot 18 (.leaf 294) (.pivot 20 (.leaf 132) (.leaf 226))) (.leaf 6)) (.leaf 9)) (.leaf 23))) (.pivot 14 (.pivot 8 (.leaf 298) (.pivot 3 (.pivot 11 (.pivot 15 (.pivot 21 (.pivot 22 (.pivot 20 (.pivot 12 (.pivot 18 (.pivot 19 (.leaf 46) (.leaf 205)) (.leaf 206)) (.leaf 181)) (.leaf 133)) (.leaf 224)) (.leaf 7)) (.leaf 234)) (.leaf 9)) (.leaf 23))) (.leaf 6))) (.leaf 12)) (.leaf 15)) (.leaf 0))) (.leaf 3))) (.pivot 5 (.pivot 6 (.pivot 2 (.pivot 1 (.pivot 20 (.pivot 8 (.leaf 43) (.pivot 17 (.leaf 132) (.pivot 10 (.pivot 3 (.pivot 15 (.leaf 72) (.leaf 234)) (.pivot 14 (.leaf 71) (.leaf 6))) (.leaf 53)))) (.leaf 110)) (.pivot 17 (.pivot 8 (.pivot 20 (.leaf 132) (.leaf 110)) (.pivot 20 (.leaf 132) (.leaf 110))) (.pivot 10 (.pivot 0 (.pivot 8 (.pivot 14 (.leaf 298) (.leaf 6)) (.pivot 18 (.pivot 15 (.pivot 21 (.pivot 22 (.pivot 14 (.pivot 11 (.pivot 12 (.pivot 19 (.leaf 46) (.leaf 40)) (.leaf 181)) (.leaf 9)) (.leaf 6)) (.leaf 41)) (.leaf 7)) (.leaf 234)) (.leaf 37))) (.leaf 35)) (.leaf 53)))) (.pivot 0 (.pivot 17 (.pivot 18 (.pivot 8 (.leaf 130) (.pivot 20 (.leaf 132) (.leaf 110))) (.leaf 37)) (.pivot 10 (.pivot 1 (.pivot 8 (.pivot 20 (.pivot 11 (.leaf 49) (.leaf 9)) (.leaf 110)) (.pivot 15 (.pivot 18 (.pivot 21 (.pivot 22 (.pivot 11 (.pivot 14 (.pivot 3 (.leaf 137) (.pivot 12 (.pivot 19 (.leaf 46) (.leaf 40)) (.leaf 181))) (.leaf 6)) (.leaf 9)) (.leaf 41)) (.leaf 7)) (.leaf 37)) (.leaf 234))) (.leaf 211)) (.leaf 53))) (.leaf 3))) (.leaf 12)) (.pivot 10 (.pivot 1 (.pivot 17 (.pivot 2 (.pivot 6 (.pivot 18 (.leaf 76) (.leaf 37)) (.leaf 12)) (.pivot 0 (.pivot 6 (.pivot 18 (.pivot 14 (.leaf 295) (.leaf 6)) (.leaf 37)) (.leaf 12)) (.leaf 3))) (.leaf 75)) (.pivot 2 (.pivot 0 (.pivot 6 (.pivot 17 (.pivot 8 (.pivot 14 (.pivot 20 (.pivot 21 (.leaf 283) (.leaf 7)) (.leaf 110)) (.leaf 6)) (.pivot 18 (.pivot 14 (.leaf 295) (.leaf 6)) (.leaf 37))) (.leaf 75)) (.leaf 12)) (.leaf 0)) (.leaf 47))) (.leaf 4)))) 0 8848 (by decide +kernel)
theorem forces_009562 : MaskForcesClause (m := 23) fixedMasks 0 656 := by
  exact mask_tree_join 13 forces_009563 forces_010142
theorem forces_008400 : MaskForcesClause (m := 23) fixedMasks 0 144 := by
  exact mask_tree_join 9 forces_008401 forces_009562

#print axioms forces_008401
#print axioms forces_009563
#print axioms forces_010142
#print axioms forces_009562
#print axioms forces_008400

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_005266 : MaskForcesClause (m := 23) fixedMasks 0 128 := by
  exact mask_tree_join 4 forces_005267 forces_008400
theorem forces_000000 : MaskForcesClause (m := 23) fixedMasks 0 0 := by
  exact mask_tree_join 7 forces_000001 forces_005266

#print axioms forces_005266
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1856, 2016, 2016, 1920, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 168, 176, 257, 258, 260, 296, 304, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [257], [130], [258], [513], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨24678, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨149, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1584, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1686, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨25232, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106000, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145920, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2704, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3232, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8803, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨8784, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1065152, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081544, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1539, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41160, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2565, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199685, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4613, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5126, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5280, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201733, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105536, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41408, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3219, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17555, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199824, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214160, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081792, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5267, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201872, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34195, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨230800, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196611, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨5243328, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327824, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162832, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202944, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589968, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260240, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9312, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨294, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨205904, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1114192, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7133184, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨281, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨3360, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3078, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4771, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2832, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198144, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1319587, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨222484, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1188864, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1310912, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2723, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1581731, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106019, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25251, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199952, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41891, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203427, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105861, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25093, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41733, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1581573, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203269, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17414, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33806, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25225, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196886, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨196656, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨393222, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319429, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8901, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2228230, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655366, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325390, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26944, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1067328, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27145, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27427, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨170, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10432, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨222213, ⟨[(2,6), (3,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214021, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨230413, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327685, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162693, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589829, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4259853, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065552, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨34208, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27194, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196773, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨25142, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196777, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨393376, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228384, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655520, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325792, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2614, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065062, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065571, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨298, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2171392, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1122816, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16901, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130501, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24661, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327734, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130550, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081454, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5242990, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572966, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1118822, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1310822, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3145830, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201222, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨229902, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114211, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4202606, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598630, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12390, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41070, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨336486, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393504, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130640, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179744, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1188355, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨25738, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33293, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4268544, ⟨[(2,6), (4,6), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨3082, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2569, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1146942, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5308478, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589878, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1126454, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (2,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3211318, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105446, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1126405, ⟨[(3,5), (4,5), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1146893, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12373, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41053, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1196179, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4261390, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591366, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2164230, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329222, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115744, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨1196170, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327952, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1196192, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4259902, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162742, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327689, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5173, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33853, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1123376, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1123331, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2106374, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1124357, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17040, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17568, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1124406, ⟨[(1,7), (3,7), (0,8), (1,8), (2,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1116774, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17059, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10325, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3125, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10342, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199174, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202589, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655413, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105429, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393269, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12480, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4752, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41624, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325437, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228277, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2236512, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2230832, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨3212960, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2236499, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2106528, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2230787, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410115, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨393226, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4662, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33342, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2236976, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨16950, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2237440, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1196038, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1181264, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1179731, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1191942, ⟨[(3,5), (4,5), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1212430, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1189894, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9299, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨655507, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393363, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664768, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨402624, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203923, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33432, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196758, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨589987, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327843, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260259, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9414, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨4203534, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1582086, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319942, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1126544, ⟨[(3,5), (4,5), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1147032, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1582227, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1320083, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1147280, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203408, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1581712, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319568, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1126563, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203936, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1582240, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1320096, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1147299, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598720, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨336576, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41872, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34054, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33680, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33802, ⟨[(1,7), (4,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨361216, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2196867, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨330755, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨3145813, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199328, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨213664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201376, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨213510, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27923, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨345091, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1188400, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨230304, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106421, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1067097, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27705, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (1,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1198355, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨402517, ⟨[(0,7), (3,7), (0,8), (2,8), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329376, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2164384, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1212477, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1189941, ⟨[(0,7), (3,7), (0,8), (1,8), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨591520, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4261792, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1198137, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319989, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4203021, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3278480, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨394896, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2229904, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17461, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228371, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3278341, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨394757, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2229765, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1701, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨221270, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨221285, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨418816, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1581622, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203070, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319478, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162851, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330240, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨205408, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨196762, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨3146052, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3147365, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179846, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨5375640, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657040, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4327064, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4327312, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5375749, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨656901, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33541, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4327173, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨396288, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410624, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1130659, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325779, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17700, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨344576, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨4326925, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2170960, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨33699, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1131568, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2171952, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨3147350, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BSSPAhVJAPMTAGJbACKhAAvLAAIVAAAIAAeDAALFAABeAANBAAAAAAPNAAAYAARjAACWAAXRAAUlAABKAAWdAAAMAAJOAAZdAAAMAAbpAADcAAdrAAAOAAI2AAgjAACWAAqFAAjBAAAGAAlNAAAYAAnlAABKAApdAAAMAAJOAAsNAAAYAAulAABKAACYAAxNAAAYABZFAA0BAAAGABSjAA3VAABqAA5DAAGmABNRAA8fAAHUAA-lAABKABArAAAOABCtAABSABEXAAASABGdAAAMABMHABJZAAFqABLnAABQAABcAAESABPpAADcABRXAAASAABiABUlAABKABYRABXpAADcAAEIAAEEAB7DAB0jABdVAABqABfBAABGABxRABilAABKABkfAAHUABmrAAAOABotAABSABqdAAAMABsXAAASABuZAAFqABwnAABQAABcABzdAAAMAAJUAB4RAB3pAADcAAEIAB6pAADcAAEIAB9pAADcACJRACIjACBVAABqACFHACEdAAAMAACOACHfAAHUAACQAAEIAABWADoBACNFAAAGAC7DACQLAAAAACSVAAAeACUNAAAYACsjACXdAAAMACrRACaHAAAuACcXAAASACefAAHUACgrAAAOACitAAHAACkpAAEKACmZAAFqAColAAGcACqnAAGaAABcAAJUAC4RACvHAAAuACxXAAASACzdAAAMAC3lAC2pAAHEAAEIAAJMAC6dAAAMAAJUADXVADKjAC_LAAAIADBNAAAYADDpAABwADFHAAAuADJRADIdAAAMAADUAABWADMNAAAYADOLAAAIADQHAAAuADWpADVRADUlAAHEAACYAABWAAEIADZHAAAuADbNAAAYADljADgLADfXAAASAABkADkRADjfAAHUAACQAABWADndAAAMAACOADqNAAAYAEUVADtLAAAIAD_jAD0FADxDAAAKADzpAABwAAD4AD2pAABwAD-DAD7HAD6dAAAMAADgAD9lAAISAAC2AAD4AETDAECFAAAKAEOHAEFfAAFsAEHdAAAMAENpAEKXAAASAEMlAAHEAAC2AADgAESpAERlAAHEAAC2AAEIAABGAFoFAFTDAEYLAABeAFCjAEtpAEcdAAAMAEeXAAASAEglAACYAEsHAEjfAAFsAElZAAFqAEnnAACgAEprAAAOAErtAACiAABcAAFAAE_RAEwfAAHUAEyXAAASAE0dAAAMAE2lAACYAE4rAAAOAE6tAAHAAE8ZAAFqAE-nAACgAABcAFBXAAASAABiAFORAFFfAAHUAFHXAAASAFJdAAAMAFNlAFMpAAHEAAEIAAJMAFSlAFRpAAHEAAEIAAEEAFnjAFaLAFXlAADKAFZXAAASAAHgAFcXAAASAFmHAFffAAFsAFhdAAAMAFllAFkpAAHEAAD4AAHgAAESAABGAF8DAF5jAFuLAFtrAAAOAAC4AFwdAAAMAF4RAFzfAAHUAF3lAF2pAAHEAADgAAC2AAJUAF7dAAAMAACyAGIjAGBLAGArAAAOAAC4AGHpAGGRAGFXAAASAABkAABWAAD4AABGAKdVAGMLAAAIAIAjAGhDAGQFAAAKAGShAABqAGUBAAAeAGepAGbHAGYNAAGOAGalAAGAAAC2AGdlAAISAAC2AGglAAISAAC2AGjhAABqAHRFAGmBAAAGAG8pAGpNAAGOAGrlAAISAG7HAGutAAI8AGwrAAIQAGyXAAASAG0dAAFOAG2fAAGkAG4ZAAFqAG6nAAI-AABcAAFAAG-lAAISAHQHAHBXAAASAHDdAAFOAHPNAHGfAAGkAHItAAJAAHKZAAFqAHMnAAI-AHOrAAIUAABcAAD4AAFAAHtNAHUpAAGOAHqBAHXHAAAuAHpRAHaXAAASAHcdAAFOAHeZAAFqAHgfAAHYAHilAAISAHknAAI-AHmrAAIUAHotAAJCAABcAABWAHslAAISAAC2AH3pAHyHAHxXAAASAAFcAH2RAH1XAAASAAFcAABWAH_BAH6HAAAuAH-RAH9XAAASAAFcAABWAAD4AJGDAIDBAAAeAIvhAIGFAAAKAIapAIJNAABaAIVRAIMfAAG-AIOXAAASAIQdAAEGAISlAABKAIUrAABMAAFyAIXdAAEGAIZXAAASAACkAIclAABKAIuRAIfXAAASAIhfAAHYAIjrAABMAItNAImZAAFqAIodAAFOAIqnAABQAIstAABSAABcAAEIAAEEAIxFAAAKAJDpAI4NAI1dAAAaAI3lAAByAAC2AI-HAI7XAAASAI9dAAFOAAIkAJClAJBdAAFOAAIkAAC2AJFXAAASAAFMAJwFAJJBAAAGAJvhAJsRAJZpAJONAABaAJQlAABKAJSfAAG-AJUXAAASAJWdAAEGAJYrAABMAAFyAJblAABKAJdXAAASAJffAAHYAJhrAABMAJrNAJkZAAFqAJmdAAFOAJonAABQAJqtAABSAABcAAEIAJulAABKAAEEAABGAKMNAJ_pAJ0hAABaAJ-RAJ9BAJ4HAAAuAJ6dAAAaAJ8lAAByAACYAABGAABWAKDhAKClAABKAACYAKLBAKGHAAAuAKKRAKJXAAASAAGWAABWAABGAKcpAKThAKSRAKRlAABKAACYAABWAKbBAKWHAAAuAKaRAKZXAAASAAFcAABWAABGAAEIANJDAMWjAKzLAKiFAABeAKkBAAAAAKmhAACWAKupAKpNAAEIAKrHAACsAKtlAADKAAC2AKwHAACsAKylAADKAAC2ALRhAK2FAAGmAK4BAABGALORAK7lAABKAK_pAK-NAABaAABUALBXAAASALDfAAHYALFZAAFqALHdAAFOALJnAABQALLrAABMALNtAABSAABcALQdAAFOAAJUALvBALUFAAAGALsRALXHAAAuALrNALapAAGQALcXAAASALedAAFOALgZAAFqALifAAHYALklAAGcALmnAAGaALorAAIYALqtAAJSAABcAABUALudAAFOAAJUAMHFAMGNALzpAAI6AL1XAAASAL3lAACYAMFHAL6fAAGkAL8ZAAFqAL-dAAFOAMAnAACgAMCrAACeAMEtAACiAABcAAFAAABUAMTpAMSNAMLdAAAaAMRRAMOfAAA8AMQlAAByAAC2AAJUAABUAMVXAAASAAFMAMkLAMZFAABeAMbBAAAAAMhhAMelAABKAMgdAAFOAAImAMjdAAFOAACwAMqhAMnlAABKAMpdAAFOAAImAM8BAM7NAM6pAMvdAAAaAM3RAMyfAAA8AM0XAAASAM2lAAByAAImAM5lAAByAAEEAABwAABUANGFANFNANEpANBdAAAaANDlAAByAAImAABwAABUANIdAAFOAACwAORFANMBAAAGANyhANrjANQLAACWANoRANVpANUNAABaAABUANXlAABKANZXAAASANbfAAHYANnHANeZAAFqANgdAAFOANinAABQANkrAABMANmtAABSAABcAAESANqXAAASAABiANtlAABKANxpANwdAAEGAAImAABwAOQjAN9LAN8pAN3NAAEIAN5XAAASAN7lAADKAAHgAAFIAOPNAOOpAOBdAAAaAOJRAOEfAAA8AOGXAAASAOIlAAByAAHgAONHAOMXAAASAABiAADYAAFIAABUAABGAO5jAOgLAOVhAACWAOZpAOYdAAE6AACOAOfBAOcHAAAuAOeXAAASAABkAAFIAO4NAOppAOoRAOlhAABaAOndAAAaAACOAABWAOvhAOuRAOtlAABKAAG0AABWAO3BAOyHAAAuAO2RAO1XAAASAABkAABWAAFIAABUAPLpAO-hAO9lAABKAACYAPKBAPBHAAAuAPFNAPEdAAAaAACOAPJLAPIXAAASAABkAABUAABGAABwAYehASpBAQgDAPRFAAAGAPTLAAAAAPVjAABGAQDVAPwNAPZbAAGYAPbpAABaAPdlAABKAPvRAPgHAAAuAPifAABCAPkXAAA0APmZAAA-APodAAA2APqnAABQAPsrAABMAPutAABSAABcAAEEAQARAPzHAAAuAP1lAABKAP_pAP4bAAFIAP6fAABCAP8dAAA2AP-rAABMAAFyAAEIAQClAABKAAEEAQTNAQGpAABaAQSbAQPRAQKlAABKAQMrAAAwAQOXAACuAAJMAQRlAABKAAEEAABwAQVlAABKAQfRAQebAQdpAQaHAAAuAQcdAAEGAAJOAAEIAABUAAEEAQiFAAAGARyVARNjAQmLAACWARANAQpbAABYAQrpAABaAQ_RAQulAABKAQwXAAA4AQyHAAAuAQ0ZAABAAQ2dAAA6AQ4fAABEAQ6nAABQAQ8rAABMAQ-tAABSAABcAABWARMRARJpAREbAABwARGHAAAuARIXAAA4AAFcARLlAABKAADwAABWARbLARUpARRNAABaARTlAABKAACYARYbARXrAABMAACeARalAABKAACYARpNARepAABaARmbARlRARiHAAAuARklAABKAACYAABWARolAABKAACYARxpARsHAAAuARwRARvlAABKAACYAABWAAEIASUjAR1LAACWASFNASERAR5pAABaAR_bAR8HAAAuAR-XAACuAABkASBHAAAuASDlAABKAAG0AABWASHHAAAuASTbASSRASNpASMfAAG-AACQASRfASQlAABKAADwAACQAABWAABUAScpASXNAABaASZHAAAuASblAABKAACYASobASfHAAAuASjNASilAABKAACYASnLASmlAABKAACYAAEIAABwAVrFAUQDAStLAABeASvjAAGmAT3VATKNASzbAAGuAS1pAABaAS3XAABkATJHAS6fAACQAS8lAABKATIRAS_ZAAAoATBdAACOATDnAABQATFrAABMATHtAABSAABcAAEEAAEUATqHATNfAACQATfbATepATRdAACOATTlAABKATVXAABkATXZAAAoATZnAABQATbrAABMATdtAAGwAABcAAEIAThXAABkATjdAACOATpRATmlAABKATorAABMAAFyAACkAT2pATzbATulAABKATyRATxXAABkAAEUAAEEAT1XAABkAAEUAAEIAUFNAT6pAABaAUEbAUBRAT-lAABKAUAXAACuAAJMAUDXAACuAABiAABwAUHlAABKAUPbAUOpAUNRAUMdAAEGAAJOAAEEAAEIAABUAVqVAU9jAUULAACWAUuNAUXbAABYAUZpAABaAUbXAAA4AUddAAA6AUtRAUglAABKAUsHAUjZAABAAUlfAABEAUnnAABQAUprAABMAUrtAABSAABcAACoAACqAUwdAAA6AUyXAAA4AU4RAU3bAU2pAABwAADWAAAWAU8bAU7pAABwAACmAAAWAVTLAVIbAVBNAABUAVDpAAFGAVFrAABMAVHXAAAUAAF8AVSpAVLdAAEGAVNNAABaAVPXAAAUAVRlAABKAAF-AAEKAVhNAVWpAABaAVgbAVZrAAAwAVdRAVcXAACuAAF8AVflAABKAAEEAAEKAVppAVklAABKAVoRAVndAAEGAAF-AAEEAAEIAAAeAXRVAWqbAV1jAVwLAACWAVyNAABYAV0dAAA6AADeAWDNAV4pAABaAV6LAABUAV-DAV9XAACuAAAiAWCRAWBrAAAwAACeAABWAWTLAWGpAAFGAWQDAWNRAWKHAACsAWMXAAAUAAAiAWPrAABMAAI2AWSrAABMAACeAWlDAWkpAWZHAWYdAAEGAADeAWfRAWeXAWdZAAG2AAAmAAAiAWjXAWiZAAG2AAAmAAAiAAEIAWppAWolAABKAACYAAEIAWwjAWtLAACWAWvdAAA6AACGAXIDAW1pAW0dAAEGAACGAW_RAW8LAW5HAACsAW7XAAAUAAAiAW-lAABKAACaAXHXAXCLAAAUAXGfAXFlAABKAACaAACIAAAiAXQpAXLNAABaAXPLAXOdAAEGAACGAAAWAAEKAYdDAYGjAXVLAACWAX5bAXgNAXZpAABaAXdRAXcXAACuAAAiAXfXAACuAAAiAXuRAXjHAAI0AXtXAXmlAABKAXqpAXpZAAG2AAAmAXsrAABMAAI4AAAiAX4dAXxHAAI0AX3XAX0pAAEGAX2rAABMAAI2AAAiAADeAX9pAX8dAAEGAACGAYBRAYAlAABKAACaAYFdAYErAABMAACEAACGAYYbAYNNAYKpAABaAYMrAAAwAAIaAYRRAYQlAABKAAIcAYVpAYUlAABKAAIcAYXrAABMAAIaAYcpAYbdAAEGAACGAABwAAAeAc8BAaFDAZWVAYjLAAAAAY_bAYmNAAGYAYujAYpFAAAGAYrlAAGcAYtdAAA2AAJWAYwFAAAGAYyHAAAuAY6RAY1XAAA0AY5lAY4pAAG8AAEIAAIwAY-lAY9pAAG8AAEIAAEEAZJjAZCFAAAGAZElAAGcAZIpAZHdAAA2AAJWAADcAZVNAZUpAZNFAAAGAZPHAAAuAZRdAAAaAZTlAAByAAJWAADcAAIyAaEjAZZLAAAAAZvNAZcpAAGQAZubAZfFAAAGAZpRAZirAAAwAZkHAAAuAZmXAACuAZolAAGcAAIwAZrlAAGcAZtXAACuAABiAADcAZxFAAAGAZ9RAZ0HAAAuAZ8bAZ3lAAGcAZ7dAZ6pAAEqAAE0AAJWAABUAZ_lAAGcAaDdAaCpAAEqAAE0AAJUAABqAaHFAAAGAb9VAbEjAafLAaYbAaNNAABUAaPlAADKAaTRAaSXAAAUAAIwAaVrAADMAaXpAABwAAI2AaalAADKAaepAaddAAE6AAJWAADcAazNAaqbAajlAAGgAapRAampAABwAaoXAACuAAIwAABWAaypAaxRAaulAAByAawdAAAaAAJWAABWAADcAa7bAa2pAABwAa6lAa5dAAImAADUAADwAbDpAbClAa_HAAAuAbBXAAJMAAFcAAECAADcAbWLAbRbAbINAABUAbKHAAAuAbQlAbNpAAHMAbPdAAFQAAGMAACYAbVpAbUXAAAUAAFeAADcAbkNAbfbAbaHAAAuAbeRAbddAAAEAAHqAABWAbjpAbilAAByAACYAADcAb8bAb7pAboHAAAuAb6lAb5RAb4XAb3ZAb2dAb1fAb0nAbzrAbytAABcAACiAACeAACgAAD2AAHqAAD0AAFeAABWAACYAAEIAAIyAc7jAcQLAcJbAcGNAcDpAAEIAcFrAAAwAAEwAcIlAADKAAEyAcPpAcMHAAAuAcOrAADMAADaAADcAciNAcZbAcYRAcVHAAAuAcXXAACuAABkAABWAchpAccHAAAuAcgRAcfrAAAQAADaAABWAADcAc6bAc5pAcmHAAAuAc4RAc3XAc2fAc1dAc0ZAczlAcynAcxrAcwtAABcAAEsAAEwAAEuAAEyAAAoAACOAACQAABkAABWAAE0AABUAABqAfAFAeHDAdALAABeAdyVAdbbAdENAAGuAdMjAdHlAACYAdLHAdKdAACOAAJWAAFAAdWHAdPfAACQAdRXAABkAdVlAdUpAAG0AAEIAAIwAdalAdZpAAG0AAEIAAFAAdljAdelAACYAdkHAdjpAdidAACOAAJWAADcAAFAAdxNAdwpAdplAAByAdvHAdsfAAAcAduXAABkAAIwAAFAAADcAAIyAeGjAd9pAd2NAAI6Ad4lAACYAd8bAd7XAAGWAAIwAABUAeFbAeENAeBlAACYAeDXAACuAAIwAAE0AADcAABqAe_VAeobAeVNAeMLAABUAeUjAePlAAGgAeRpAABwAeTXAACuAAIwAABGAedLAecjAeZlAADKAebXAAAUAAIwAABGAenjAeklAehdAAImAejpAABwAADWAempAABwAAD4AABGAewLAevjAeslAADKAeudAAFQAAJWAABGAe-NAe9pAe0lAAByAe4RAe3dAAAaAAJWAe8HAe7dAAAaAAJWAADYAADcAAAWAAAeAgoVAf7bAfSjAfJLAfGNAABUAfIlAADKAAC2AfNNAfMlAAGgAAC2AfRlAfQdAAImAADeAAC2Af6DAfdNAfaHAfXLAABUAfZdAAAEAADeAfcXAACuAAAiAfjLAfgHAACsAfiXAAAUAAAiAfnHAfmdAAEMAADeAf5lAf4pAf3XAf2fAf1ZAf0dAfznAfyrAfxtAABcAAC8AAC4AAC6AADeAAAmAAEOAAAiAAEIAAC2AABGAgnpAgILAgBjAgAdAAE6AACGAgHDAgEHAACsAgGXAAAUAAAiAABGAggDAgRHAgQdAgNNAAAaAgPjAAE2AAIyAACGAgflAgUNAAByAgedAgdrAgctAgbXAgajAAJMAAIyAAAiAAC8AACEAACGAAC2AgmNAgljAgkdAAAaAACGAABGAAAWAADcAhUDAhTjAhIbAgvNAgudAAAEAADeAgzLAgylAADKAAC2AhHlAg2HAAGAAhGpAhFXAhEdAhDfAhCZAhBnAhArAg_tAABcAAC8AAC4AAC6AAAmAAEOAADeAAAiAAE0AAC2AhSpAhRdAhMHAAE2AhOLAAE6AhQNAAAaAABUAACGAADcAABqAAAeA69LAtkNAkjbAhaVAABUAi0DAhdFAABeAh_BAhgTAAAWAhwjAhjpAAEIAhlhAABGAhtRAholAADKAhqrAAAwAhsXAACuAAIwAhvlAADKAAE4Ah-hAhzpAAD4Ah7RAh2HAACsAh4XAACuAh6lAAGqAAJMAh9XAACuAABoAABqAiVjAiOhAiDTAAIyAiLRAiGpAAEIAiIHAACsAiKXAACuAAAiAiNHAACsAABgAiQpAAEIAiSHAACsAiUlAADKAAC2AipTAighAiZpAADcAiblAAHSAidHAACsAifXAACuAAJMAiiHAACsAiolAilpAAByAindAAAEAACyAAC2AizhAiwRAitHAACsAivXAACuAAAiAiyHAACsAABgAABqAjujAjNTAi4hAAIyAjEFAi7BAACcAi9pAAEIAi_lAADKAjDRAjCXAACuAAHgAAE4AjGpAAEIAjKBAjJXAACuAABkAjMlAADKAAC2AjdFAjQpAAEIAjcBAjThAADEAjZRAjWlAADKAjYXAACuAAIwAjblAADKAAE4AAAeAjtBAjgpAAEIAjqRAjjrAAAwAjphAjmHAADIAjoXAACuAABkAAEwAjsXAACuAABkAAAeAkKFAj_BAjyTAACcAj-hAj5pAj2XAACuAj4lAAByAAJMAj7lAAC2Aj9XAACuAAJMAABqAkJhAkITAkDlAAHSAkFpAADcAkHXAACuAAJMAAAeAABGAkYhAkPTAkOlAAHSAACYAkXBAkUHAkTdAAAEAACOAkWXAACuAABkAAAeAkiBAkhTAkeHAkddAAAEAACOAkgXAACuAABkAABqAABGAnZpAlsDAknFAABeAlFBAkqhAAD4Ak0TAktjAAEIAkvVAAAeAkxdAAAaAkzlAAByAAImAk2jAAEIAlEVAlBRAk6XAAAUAk8fAAA8Ak-dAAAaAlAlAAByAAIwAlDlAAByAAE4AABqAlbTAlIjAAEIAlSVAlLhAAE0AlNHAACsAlRRAlQlAAByAAC2AABgAlYhAlVlAAByAlXdAAAaAAImAladAAAaAACwAldjAAEIAllVAlgHAACsAlkRAljXAAAUAAAiAABgAlrhAloHAACsAlqdAAAaAACGAABqAlujAAEIAm6VAmjFAl2TAlzhAAE0Al1BAAIgAABGAmSRAl5dAAAaAmPhAmKBAl9fAAA8Al_lAAByAmBrAAAQAmDXAAAUAmFnAAB0AmHtAABIAmJZAAAqAABcAmMXAAAUAmOrAAAQAAF8AmRlAAByAAJWAmghAmdBAmWdAAAaAmYlAAByAmcHAmbXAAAUAABoAAGAAmfXAAAUAABoAmilAAByAAE4AmrTAmmhAAE0AmqRAmplAAByAACYAACUAm1BAmwhAmvlAAByAACYAm0RAmzXAAAUAAFeAACUAm5hAm4dAAAaAACGAABGAnOFAnJBAnChAm_lAAByAnBdAAAaAAImAnITAnFlAAByAnHdAAAaAAImAABqAnLlAAByAnNdAAAaAAImAnShAnRlAAByAACYAnYTAnXBAnWlAAByAACYAABGAABqArXVApaTAoDDAneFAABeAn4hAnhBAAAeAnjjAABqAnlHAACsAn3RAnoXAAAUAnqlAAH-AnsZAAAqAnudAAFQAnwfAADAAnynAAIGAn0rAAIAAn2tAAIIAABcAABgAn6BAAAeAn8HAACsAoClAn_jAADKAoBXAAAUAAFMAAC2AoxjAoGhAABqAocBAoJFAAIgAoLlAADKAobRAoOXAAAUAoQZAAAqAoSdAAFQAoUfAADAAoWnAADOAoYrAADMAoatAADQAABcAAE4AoelAADKAowFAovRAoiXAAAUAokdAAFQAomZAAAqAoofAADAAoqnAADOAosrAADMAoutAADQAABcAAE4AAC2ApRFAo0BAAIgApQhApHRAo4lAAH-Ao6XAAAUAo8dAAFQAo-ZAAAqApAfAADAApCnAAIGApErAAIAApGtAAIIAABcApJlAAH-ApPHApMXAAAUApOdAAFQAAH6AABgAABGApVhApUlAAH-AACYApZBApYXAAAUAAGWAABGAqQFApdDAABeAqPhAp4jAphBAADEAp1RApkXAAAUApmdAAFQApolAADKAp0HAprZAAAqAptfAADAApvnAADOApxrAADMApztAADQAABcAACoAp3XAAAUAABoAqOBAp7XAAAUAp9lAAC2AqNRAqAdAAFQAqMHAqDZAAAqAqFfAADAAqHnAAC6AqJrAAC4AqLtAAC8AABcAAGAAABoAAEKAADcArGBAqpjAqohAqVDAABGAqXlAADKAqZXAAAUAqnRAqcZAAAqAqedAAFQAqgfAADAAqinAADOAqkrAADMAqmtAADQAABcAABoAADcArBDArAhAqtXAAAUAq_RAqwHAACsAqydAAFQAq0fAADAAq2ZAAAqAq4lAAGqAq6nAAGoAq8rAAIuAq-tAAGsAABcAABoAADcArFhArEXAAAUAAGWAADcArWhArPjArMRArLXAAAUAAAiArOXAAAUAAAiArVDArSHAACsArUXAAAUAAAiAAEKAADcAtjjAsYDArbFAABeAr1BArehAABGAr0TArhlAADKArzRArkHAACsArmXAAB2AroZAABmArqdAAFWArsfAAJcArunAADOArwrAADMArytAADQAABcAAE4AADcAsPTAsMhAr5lAADKAr7HAACsAsLRAr-XAAHkAsAZAAHoAsCdAAHmAsEfAAHyAsGnAADOAsIrAADMAsKtAADQAABcAABgAsOlAADKAAC2AsXhAsSHAACsAsWRAsVlAADKAACaAABgAADcAtMFAszhAscBAADEAsyTAsflAADKAshXAAHkAsxHAskdAAHmAswRAsnZAAHoAspfAAHyAsrnAADOAstrAADMAsvtAADQAABcAAHsAAESAAAeAtLTAtKBAs3XAAAiAs5lAADKAtJHAtIRAs9fAAEOAs_ZAAAmAtBdAADeAtDnAADOAtFrAADMAtHtAADQAABcAAE4AAESAAFIAADcAtWTAtRhAtQlAADKAAG0AtVBAtUlAADKAAG0AAFIAtiBAthhAtaHAADIAtgXAtffAtelAADKAAG0AACQAABkAADcAAAeAABwAywVAvHDAtoFAABeAuUBAtrTAAAeAt9hAtujAABGAt6RAtxHAACsAt5bAt0pAAFIAt2XAAAUAt4dAAFQAAC-AAAYAt8XAAAUAABoAuTbAuGjAuBlAADKAuFRAuEdAAFQAAJWAAE4AuQRAuJHAACsAuLXAAAUAuPpAuOlAAHMAAIwAABaAuSXAAAUAABoAAAYAuwbAuphAukTAuZjAABqAubrAADaAuhRAueHAACsAugpAADcAAHiAujpAADcAAHiAumHAACsAuoXAAAUAAAiAurHAACsAuvlAuupAAHMAABaAAC2AvGTAu5hAu0jAABqAu2HAACsAu4XAAAUAAFYAu7HAACsAvFpAvElAu_jAADKAvDrAvCXAAAUAAFYAAC4AAC2AABaAAAYAwnjAv6TAvLhAABqAvdBAvOFAAIgAvQlAADKAvcRAvXbAvUrAADMAvWpAABwAABaAvZXAAAUAvbrAADMAAJaAAE4AvpbAvglAADKAvoRAvjrAADMAvnFAvmpAABwAABaAAC2AAE4Av3FAv0RAvtlAADKAvvdAAFQAvxXAAAUAvzrAADMAAJaAv2lAADKAAE4Av5rAADMAAC4AwmbAv9lAADKAwhhAwOBAwBFAADEAwDrAADMAwLRAwGpAABwAwIXAAAUAwKdAAFQAAC-AwNpAABwAAI2AwYRAwRrAADMAwTXAAAUAwVdAAFQAwXpAABwAAC-AwarAADMAwcpAABwAwgFAwfXAAAUAABoAAHiAwlRAwkdAAFQAAJWAAE4AAAYAx3FAxWBAwrTAAIgAxHhAxGbAxDpAwwXAAAUAwylAAC2Aw0dAADgAw2ZAAAqAw4nAAC6Aw6rAAC4AxCHAxBRAw-fAADAAxAtAAC8AABcAABoAAGAAxFdAAFQAAC-AAAYAxVbAxQRAxLdAAFQAxPpAxOlAAHMAAJWAABaAxUlAxTpAAHMAABaAAE4AAAYAx2hAxrTAxiRAxdbAxcpAADcAAGQAxflAAH-AxhrAAIAAAF4AxmbAxlpAADcAAGQAxoXAAAUAxqdAAFQAACkAxtXAAAUAxvdAAFQAx1pAx0bAxzlAAHMAAF-AAAYAAC-AABGAyfBAyGhAx9TAx8lAAH-AACYAyFbAyCpAyBlAAHMAACYAyEdAAFQAAC-AAAYAyYTAyXRAyQbAyLXAAAUAyPpAyOlAAHMAACYAABaAySXAAAUAyWpAyVdAAFQAAIiAABaAACUAyebAydRAycXAAAUAAFeAACUAAAYAypbAyohAylTAykpAADcAAGQAynXAAAUAAAiAABGAyvTAyuhAytrAAIAAACeAABGAAAYA2ODA0RjAy0FAABeAzkBAzVTAy4hAABGAzMRAzFbAy8dAAB8Ay-lAADKAzArAAB6AzCHAACsAzEpAAEKAABaAzHHAACsAzJlAADKAzLrAADMAAJaAzOdAAFWAzQXAAB2AzUpAzTbAAEKAACkAABaAzXhAABGAzZlAADKAzjRAzibAzhdAzeHAACsAzgpAAE6AABaAAJWAAAYAAE4Az8TAzzhAzubAzplAADKAzrrAADMAztpAADcAAHiAzwHAACsAzydAAHmAADiAz1HAACsAz5bAz4lAADKAAC2Az7rAADMAAC4A0QbAz_HAACsA0NhA0MRA0LXA0KdA0FlAADKA0HpAAE6A0JrAADMAAHiAADeAAAiAABgA0PlAADKAAC2AAAYA0_BA00TA0hhA0WFAABeA0cbA0ZdAAB8A0blAAGqAAJOA0elAAGqA0gdAAFWAAImA0zbA0kFAABeA0mdAAB8A0wRA0pHAACsA0rfAACAA0vlA0upAABsAABaAAJOA0yXAAB2AAB-AABYA0-hA03FAABeA09pA06lAAGqA08dAAJQAAJOAAGOAABqA1BFAABeA1zTA1chA1TbA1MlA1HHAACsA1JpAADcA1LrAADaAAHiA1OHAACsA1QpAADcA1SrAADaAAHiA1blA1WHAACsA1arA1ZXAAIwAAFYAAFkAAH8A1ybA1fHAACsA1xlA1wpA1vXA1uZA1tdA1sfA1rnA1qrA1ptAABcAAC8AAC4AAC6AAC0AACyAAAsAAAkAABaAAC2AABYA2NbA2MhA13HAACsA2LXA2KpA2JRA2IdA2HZA2GfA2FlA2EnA2DrA2CtAABcAAJYAAIeAAJGAAIcAAEOAAAmAADeAABgAAGOAAAiAABqAAAYA4kjA3vFA3IBA2ThAADEA29TA2wbA2XdAACGA2pRA2afAACIA2clAADKA2etAACMA2gXAAAiA2irAACEA2oHA2lnAADOA2nZAAAmAABcAAESA2rXAAAiA2vpA2ulAACaAAE4AABaA2yXAAAiA26RA21fAAJIA23lAADKA25rAADMAAJaA28dAADeAACkA2_lAADKA3HbA3GRA3FdA3EpAAE6AABaAAJWAAE4AAAYA3uTA3jhA3MlAADKA3ibA3PrAADMA3RXAAHkA3hHA3UdAAHmA3WtAAEQA3YpAADcA3gRA3bZAAHoA3dfAAHyA3fnAADOAABcAACmAAESAAGYA3llAADKA3tHA3sbA3rdA3qpAAE6AABaAAHuAAGYAAFAAAAeA4XBA4GhA33TA30HAADIA32XAAHkAABkA35HAADIA4FXA4EfA4DbA4CdA3_rAADMA4BpAAE6AAJiAACOAAAYAACQAABkA4UTA4LHA4KXAAEUAABkA4TfA4SpA4RXA4QdAAE6AACOAABkAABaAACQA4WlAADKAAEyA4jTA4ehA4dbA4cXAAHkAABkAAGYA4ibA4hlAADKAAC2AAGYAAAeA5kFA5VBA5KTA5DbA4yhA4vHA4sdAACGA4ulAAC2AAJOA4xlAAC2AAGAA5AHA41dAACGA43XAAAiA4_RA46fAACIA4-lA49pAACaAABaAAJMAAB-A5CXAAAiAAESA5JhA5GlAAC2A5IdAADeAAImAABYA5UhA5TpA5OlAAC2A5SbA5RXAAFMAAJMAAAYAAGOAABqA5jbA5iTA5hhA5clA5bpAADcAAGQA5gHA5fpAADcAAGQAAGAAABGAAAeAAGYA60BA6ZhA6KbA5zTA5sHA5rlAAFAAACYA5ylA5xfA5wXAAIwAABkAACQAACYA53HA52lAAFAAACYA6JpA6IXA6HfA6GlA6FZA6EdA6DnA6CrA6BtAABcAACiAACeAACgAACOAAAoAACYAACQAABkAAGOA6YpA6XlA6OHAAFAA6WXA6VrA6UfA6TTAAIwAAAYAACQAACeAABkAACYAABwA6zTA6ybA6fHA6eXAAEUAABkA6xlA6wfA6vXA6upA6tZA6sdA6rnA6qrA6ptAABcAACiAACeAACgAACOAAAoAABaAABkAACQAACYAABYAABqA68TA67bA66hA65pAADcAAGQAABGAAGYAAAeBHfFBDSTA_DBA9ShA7xbA7MVA7FDAAAeA7HjAABqA7JNAACcA7LpAADcAAEIA7ONAACcA7QpAADcA7oHA7TdAACGA7njA7WDAABGA7YXAAAiA7mRA7btAACMA7dfAACIA7frAACEA7hlAAC2A7jZAAAmA7lnAAC6AABcAABiAAEIA7wjA7rDAABGA7vRA7ufAACIAAHaAADYAAEIA8bjA70VAABqA72DAABGA8YHA75lAAC2A77XAAAiA8XNA8KpA7_fAAAcA8BdAAAaA8DrAAAQA8FnAAB0A8HtAAC8A8JZAAAmAABcA8MfAAEOA8OZAAAmA8QdAADeA8SnAAC6A8UrAAC4A8WtAAC8AABcAABUA8aXAAAiAAESA9NVA8eDAAAeA8glAAC2A9MHA87pA8yNA8lfAAAcA8ndAAAaA8prAAAQA8rXAAAiA8tnAAB0A8vtAAC8A8xZAAAmAABcA80fAAEOA82XAAAiA84dAADeA86rAAC4AAFyA89XAAAiA9LNA9AfAAEOA9CZAAAmA9EdAADeA9GnAAC6A9IrAAC4A9KtAAC8AABcAAEIAAGAA9PlAAC2A9RdAADeAAImA9-bA9VNAACcA99jA9eVA9ZDAAAeA9bdAACGA9dpAABwAABaA9iDA9hpAAEKAABaA94HA9ldAACGA93pA9oXAAAiA92RA9rfAACIA9ttAACMA9vZAAAmA9xlAACaA9znAACKA91rAACEAABcAABiAABaA98RA97fAACIAAHaAADYAACWA-wVA-vjA-CDAAAeA-sRA-ZpA-WNA-HrAAAQA-JtAABIA-LdAAAaA-NfAAA8A-PlAAByA-RnAAB0A-TXAAAiA-VZAAAmAABcA-YrAAIaAAJaA-bXAAAiA-ddAADeA-ffAAJIA-hrAAIeA-rNA-ktAAJKA-mZAAAmA-olAAIcA-qnAAJGAABcAABaA-ulAAIcAAE4AACWA_CjA_BpA_ANA-1DAAI6A-7RA-4fAAA8A-6rAAAQAAJgA-_HA--XAAAiAABiAADYAABUAAFGAACWBDRDBBCVA_zjA_IhAABqA_ObA_LNAAGuA_NpAABwAABaA_wHA_dpA_SNAAI6A_UdAACOA_WfAACQA_YXAABkA_alAACYA_crAACeAAJaA_flAACYA_hfAACQA_jXAABkA_vNA_mZAAAoA_odAACOA_qnAACgA_srAACeA_utAACiAABcAABaA_ylAACYAAFABBBhBAEbA_3NAAGuBABHA_6lAAEyA_8rAADaA_-tAAEQBAApAADcAAEIBADpAADcAAEIBAGlAAEyBAmHBAJfAACQBALXAABkBAjNBAYpBAPrAAAQBARdAAAaBATnAAB0BAVtAAEsBAXZAAAoAABcBAaZAAAoBAcdAACOBAenAAEuBAgrAAEwBAitAAEsAABcBAlrAAEwAAFyBBARBA9NBA4pBArrAAAQBAtdAAAaBAvfAAA8BAxnAAB0BAzXAABkBA1ZAAAoBA3tAABIAABcBA6XAABkBA8dAACOAAIKBA_rAAEwAAFyAABgAACWBCwjBCJhBBwNBBHpAAI6BBbbBBKlAACYBBMrAAAwBBOXAACuBBaRBBRtAABOBBTZAAD0BBVdAAAEBBXfAAAyBBZnAACgAABcAABiBBdlAACYBBfXAAFeBBtHBBiZAAD0BBkdAAHqBBmfAAD2BBonAACgBBqrAACeBBstAACiAABcBBvdAAHqAAH4BCIbBBzpAADcBB1lAACYBB3XAAFeBB5dAAHqBCHHBB8rAACeBB-tAACiBCGRBCBZAAD0BCDfAAD2BCFnAACgAABcAABiAAH2AABUBClpBCMNAAI6BCkbBChHBCQlAACYBCSdAAE2BCUXAAGWBCgRBCXZAAGSBCZfAAGUBCbnAACgBCdrAACeBCftAACiAABcAABiBCjlAACYAAFAAABUBCvbBCuNBCrRBCqdAAAEAAJeBCtlAACYAAE4AABaAAFGBDGbBC9NBC8hBC1lAAHSBC7RBC4pAADcBC6XAACuAAJMAAEEAACWBDFhBDClBDBpAADcAAEIBDEpAADcAAEIAACWBDQNBDPpBDKlAAByBDORBDNdAAAaAAImAAEEAABwAABUAAAABGENBEVbBEUVBDXDAAGuBD1jBDapAABwBDclAAGgBDwhBDvBBDgdAAAEBDirAAAwBDkXAAAkBDuRBDnZAAAsBDpfAAAyBDrnAAC6BDttAABOAABcAABoAAAABD0RBDzXAACuAAIwAAE4BEJRBEApBD_BBD-hBD7rAAAQBD9XAACuAAF0AACWAAAABEIBBEHhBEErAAAwBEGXAACuAAF0AACWAAAABETBBEShBEPpBEOlAAByAAEEBERlAAC2AAEEAACWAAAAAAAIBFNpBE6jBEZDAAI6BE5BBEyhBExVBEedAAAaBEuHBEhfAAAcBEjlAAByBElrAAAQBEnnAAB0BEpXAAAkBErtAAC8BEtZAAAsAABcBEwXAAAkAADCAAAIBE2RBE1rAAAQAADaBE4lAAByAAE4AAAABFMhBE_BBE-rAAAQAAGGBFLVBFKDBFHRBFEfAAA8BFGrAAAQAAGGBFJXAABkAABoAAAAAAAIAACWBGDhBGCjBFpDBFoVBFTBAABGBFlHBFWXAABkBFYfAACQBFalAACYBFcZAAAoBFedAACOBFgnAACgBFirAACeBFktAACiAABcBFnXAABkAAEUAAAIBGBBBGAVBFtlAAC2BFvXAAAkBF9HBFyZAAAsBF0dAACyBF2fAAC0BF4nAAC6BF6rAAC4BF8tAAC8AABcBF_dAACyAADCAAAIAAAAAAHwAADcBHMhBGnBBGmVBGTjBGKDAABGBGMdAACyBGOXAAAkBGSbBGRpAABwAAC-AAAYBGZDBGYbBGXpAAFIAAEIAAAYBGlpBGkbBGdlAAC2BGjHBGgXAAFMBGirAAC4AAF0AAGAAAAYAAEIAAAIBHLDBHKVBG5jBGyHBGxbBGupAABwBGwdAACOAAC-AAAYBG4bBG1pAABwBG3XAABkAAEUAAAYBHJbBHGHBG9XAABkBG_dAACOBHFpBHCfAACQBHErAAFKAAF0AAC-BHIXAABkAAEUAAAYAAAIAAAABHebBHdVBHUDBHTjBHSpAABwAABaAACWBHcjBHZlBHYpAABwAABaBHbpAABwAABaAACWAAAIAAAYBOVDBKQBBJVNBIYbBIBVBHwjBHnpAABwBHplAAGgBHrTAAAeBHthAABGBHvXAACuAAIwBIAhBHzTAAAeBH1pAAFIBH3XAACuBH_RBH6fAAAyBH8dAAAEBH-rAAAwAAF0AABoAACWBIXTBIOhBIFlAAHSBIHpAADcBIJXAACuBINRBIMjAABGAAJMAABiBIQdAAAEBIWRBIVpBIUjAAEKAACWAAJeAAJUAAAIBJIpBIvVBIclAAByBIeTAAAeBIqhBInRBIifAAA8BIkjAABGBImrAAAQAAGGBIpjAABGAAEEBIuRBItdAAAaAAJWAAE4BJBjBI8RBI7TBI0lAAByBI2dAAAaBI4rAAAQBI6hAABGAAJgAAAIBJATBI_dAAAaAAJUAAAIBJDlAAByBJHRBJGdAAAaAAImAAEEBJQVBJLTAAAeBJPhBJOjAABGAAHwAADcBJUjBJThAABGAAFGAABwBJvVBJmjBJZTAAAeBJbhAABGBJlbBJilBJfdAAImBJhpAABwAABaBJkpAABwAABaAAAYBJoTAAAeBJuhBJtbBJspAAFIAAEIAAAYAACWBJ5jBJ4TBJzhAABGBJ3bBJ2pAAEKAABaAABUAAAIBKPbBKOTBKNhBKElBJ_XAAIwBKDRBKCpAADcAAEIAABiBKMXBKLdBKIHAACSBKKpAADcAAEIAAJOAAJMAACWAAAIAABUBMebBLpVBKuNBKhjBKWlAAGgBKghBKZTAABqBKdHBKcdAAAEAADeBKfXAACuAAAiAAC2BKthBKmTBKllAAHSAAFmBKqHBKpXAACuAAAiBKsXAACuAAAiAACWBLKjBLDhBKyTAABqBK2HBK1dAAEMAADeBLCXBLBdBK6lAAImBLARBK9pAABwBK_rAAGKAAHiAABgAADeAAAiBLJlBLGHAAGABLIpAABwAABaAAC2BLohBLPTBLOpAADcAAEIBLTHBLSXAAESAAAiBLnXBLmpBLlRBLkZBLjdBLifBLhlBLgnBLfrBLetAABcAAFuAAFwAAFiAAFmAAEOAADeAAAmAABgAAEIAAAiAACWBMdTBL-hBLvNBLudAAAEAAIWBL5jBL4dBLzlAAJWBL1pAADcBL3rAADaAAHiAAIWBL9lBL8pAADcAAEIAAFmBMcjBMDNBMCdAAAEAAIWBMbpBMIHBMHdAAE2AAIWBMalBMZRBMYXBMXZBMWdBMVfBMUnBMTrBMStAABcAAC8AAC4AAC6AAFEAAIWAAFCAAFaAABgAAC2AABaAACWAAAIBN0TBNZVBM6NBMthBMkjAABqBMopBMnlAAByAAFmBMslBMrXAAIwAAIEAAFmBMxpBMwlAAByAAC2BM5jBM4lBM1HAAGABM3XAAJMAAFMAAC2AACWBNIhBM9jAABqBNHrBNCHBNBXAAESAAFYBNGXBNFlAAIwAAFmAAFYAAFkBNYjBNPHBNOpBNNlAAGAAAC2AABaBNXpBNWlBNVrBNUXAAJMAAFYAAC4AAC2AABaAACWBNrhBNqNBNljBNgpBNfdAAAaAAIWBNklBNjXAAIwAAFaAAIMBNplBNopAAByAABwAAFmAABUBNzjBNyNBNxpBNwrAAAQAAC4AAFGAABUAACWBOUVBOTNBOEpBN_HBN8jBN7dAAAaAACGBN-rAAAQAACEBODRBOCdAAAaAACGAABgBOShBORjBOKHBOJXAAESAAAiBOQXBOPdBOOlAAJMAACaAACGAAAiAAHwAADcAAAYAAAIBSRBBQaNBPHbBO0hBOlTBOclAAHSBOkjBOfVAABqBOjRBOiXAACuAABkAABWAACYBOzVBOqjBOpdAAAEAAGIBOyRBOvpBOudAAAEAAGIBOxdAAAEAAGIAABWAAAIBPGjBO7VBO4pAABwBO6lAAGgAADkBPFTBPERBPBpBPAdAAAEAACOBPDdAAAEAACOAABWAAAIAACWBPrpBPeTBPRVBPMlAAByBPQjBPPhAABqAADkAACYBPdRBPUlAAByBPcjBPZHBPYrAAAQAAFKBPbfAAA8AACQAACYAABWBPkhBPjVBPidAAAaAADGAAAIBPqVBPpjBPolAAByAADkAACWAAAIBQPhBQAVBP5TBPwjAABqBP4lBPzHAAFABP3RBP2XAAIwAAGWAABWAACYBP_jBP-dBP9lAAJOAAIsAADGAAHwBQOjBQNTBQGHBQFlAAFAAAG0BQMRBQLXBQKlAAIwAAG0AABkAABWAAAIAABwBQZTBQYVBQXjBQWlBQVXAAJMAAFSAADkAACWAAFGAADcBRubBRPhBQuTBQfpAADcBQtjBQiVAABqBQmHBQldAACSAACOBQsRBQrfBQqlAAHcAADwAACQAABWAAEIBROVBQ3jBQypAABwBQ2dBQ1lAAImAADwAAC-BRNpBRMlBQ7HAAFABRLRBRKXBRJZBRIdBRHfBRGnBRFrBREtAABcAACiAACeAACgAAGEAAGIAAGCAADSAABWAACYAAEIAAAIBRtpBRsjBRTVAABwBRrTBRYHBRXXAAEUAABkBRqRBRpXBRofBRnZBRmdBRllBRknBRjrBRitAABcAAE8AAE-AAEaAADkAACOAAAoAACQAABkAABWAAAIAACWAABaBSChBSBTBSAVBRzjAABqBR_pBR-lBR3HAAFABR9rBR8RBR7XAAIwAAFcAABWAACeAACYAAEIAABUAAAYBSQTBSPpBSOVBSNjBSMrBSLlBSKXAAJMAAFcAADkAAEgAACWAABUAABaAAAYAAAACDQJBppLBdIFBWTDBSYBAAAABUQNBS9bBSqhBSdTAAAYBSfpAABaBShVAABUBSjjAACWBSlrAAEgBSnlAADkBSpXAAFcAAJMBSsTAAAYBSuVAABUBS8jBSxpAAEIBSzlAACYBS7HBS2rAACeBS4RAABWBS6XAAFcAAIwAAFAAABqBTdhBTApAABaBTCjAACWBTcVBTFTAAAIBTZHBTIRAABWBTKXAABkBTMfAACQBTOZAAAoBTQdAACOBTSlAADkBTUnAAEaBTWrAAE-BTYtAAE8AABcBTbXAABkAAEUAABwBT_TBTgVAAAIBT4jBTjpAAEIBTllAACYBT3HBToRAABWBTqXAADSBTsZAAGCBTudAAGIBTwfAAGEBTynAACgBT0rAACeBT2tAACiAABcAAFABT-pBT7dAAC-BT9lAADwAAImAABwBUPpBUCjAAEIBUOVBULHBUGRAABWBUIfAACQBUKlAADwAAHcBUNdAACOAACSAABqAADcBVkbBVBpBUehBUVTAADcBUXVAAFGBUZjAACWBUblAADkBUdXAAFSAAJMBUuVBUhjAABwBUjTAAAIBUrHBUmRAABWBUoXAABkBUqlAAG0AAIwBUtlAAG0AAFABU2TBUxjAAHwBUzdAADGBU1lAAIsAAJOBVAjBU5lAACYBU_HBU8RAABWBU-XAAGWAAIwAAFAAABqBVPTBVKhBVFVAAAIBVHjAACWBVJlAADkAAByBVMVAAAIBVOdAADGAAAaBVdVBVSRAABWBVclBVVjAACYBVZHBVYfAACQAAA8BVbrAAFKAAAQAAByBVjlBVgjAACYBVihAADkAABqAAByBV4hBVnjAACWBVzVBVqTAAAIBVsRAABWBVwpBVvdAACOAAAEBVydAACOAAAEBV3pBV2lAADkAAGgAABwBWITBV7VAAAIBWFjBV-RAABWBWCpBWBdAAGIAAAEBWEdAAGIAAAEBWHdAAGIAAAEBWSlBWLjAACYBWRVBWORAABWBWQXAABkAACuAABqAAHSBaZBBYMbBW3TBWYVAAAIBWaNAAAYBWqpBWdhAADcBWfjAAHwBWnHBWiXAAAiBWkdAACGBWmlAACaAAJMBWpXAAAiAAESBWwHBWtRAABgBWvdAACGAAAaBW0jBWzrAACEAAAQBW2dAACGAAAaBXTVBXChBW7jAACWBW9NAABUBW_pAAFGBXBrAAC4AAAQBXENAABUBXKjBXHlAAFmBXJpAABwAAByBXQpBXNlAAIMBXPXAAFaAAIwBXSdAAIWAAAaBXzNBXmhBXXjAACWBXhHBXapAABaBXclAAC2BXerAAC4BXgXAAFYAAJMBXjpAABaBXllAAC2AAGABXyjBXprAAFkBXvHBXsXAAFYBXulAAFmAAIwBXxXAAFYAAESAABqBYBhBX-pBX3jAACWBX5lAAC2BX9HBX8XAAFMAAJMAAGABYAlAAC2AAByBYLjBYIpBYFlAAFmBYHXAAIEAAIwBYKlAAFmAAByAABqBZCVBYPTAAAIBYvhBYSjAACWBYsNBYVpAABaBYpHBYYlAAC2BYaRAABgBYcXAAFaBYeZAAFCBYgdAAIWBYifAAFEBYknAAC6BYmrAAC4BYotAAC8AABcBYrdAAIWAAE2BYudAAIWAAAEBY_NBY2jBYzlAAFmBY1pAAEIAADcBY4dAAIWBY-lBY9pBY8rAAHiAADaAADcAAJWBZBdAAIWAAAEBZ-NBZjjBZGhAACWBZgTBZdHBZKXAAAiBZMpAAEIBZORAABgBZQZAAAmBZSdAADeBZUfAAEOBZWlAAFmBZYnAAFiBZarAAFwBZctAAFuAABcBZfXAAAiAAESBZipAAEIAADcBZrhBZmlAAC2BZqHBZppAABaAABwAAGABZ9TBZ6HBZvXAAAiBZxdAADeBZ5lBZ0RAABgBZ4pBZ3rAAHiAAGKAABwAAImBZ8dAADeAAEMAABqBaMjBaBhAACWBaJTBaGHBaFXAAAiAACuBaIXAAAiAACuBaLlAAFmAAHSBaYlBaPhAAC2BaXTBaUHBaTXAAAiAACuBaWdAADeAAAEAABqAAGgBbVNBa8VBazjBaebAABUBagTAAAIBaihAACWBaslBalXAAJMBandAAJOBarHBaqpAAEIAADcAACSBayXBavRAABiBaxpAAEIAADcAAIwBa1TAAAIBa7hBa4bAABUBa6pAABaAAEKAABGBbGjBbFTBbAhAACWBbCbAAAYBbEpAAEIAAFIAAAeBbUTBbThBbKbAAAYBbOlBbNpAABaAABwBbSdBbRpAABaAABwAAImAABGAAAeBcTbBbkpBbdVBbajAABwBbchAAFGAABGBbjTBbghAADcBbijAAHwAABGAAAeBb-VBbtjBbslBbpRAAEEBbrdAAImAAAaAAByBbzRBbwTAAAIBbydAAJUAAAaBb1TAAAIBb9lBb8dBb7rBb6hAAJgAABGAAAQAAAaAAByBcSlBcRTBcGhBcDRAAE4BcFdAAJWAAAaBcKRBcJjAAEEAABGBcQfBcPjBcOrAAGGAAAQAABGAAA8AAAeAAByBcrVBcWTAAAIBcghBcfdBcaRAAJUBccpAAJeBcejAACWAAEKAAAEBcqlBcppBcoXBclRAABiBcnjAAJMAABGAACuAADcAAHSBc9jBcuhAACWBc8TBc7pBc6XBczRAABoBc5fBc4dBc3rAAF0AAAwAAAEAAAyAACuAAFIAAAeBdHpBdGlBdFTBdEhBdDXAAIwAACuAABGAAAeAAGgAABwBhWTBelNBdehBdNbAAAYBdPVAAAIBdZDBdSjAACWBdWlBdVpAABaAABwBdYpAABaAABwBdbjAACWBddpAABaAABwBeEBBdhDAAAABdjVAAAIBd1jBdmbAAAYBdqHBdpXAAEUAABkBd0XBdzdBdupAAC-BdyfBdxrAAF0AAFKAACQAACOAABkBd9HBd4bAAAYBd8pBd7XAAEUAABkAABwBd_bAAAYBeDpBeCdAAC-AACOAABwBeGVAAAIBeajBeVDBeKpAAEIBeMbAAAYBeUlBePHAAGABeTXBeSrAAF0AAC4AAFMAAC2BeXbAAAYBeZpAAEIAAFIBekDBejdBeiXBefbAAAYBehpAAC-AABwAAAkAACyAABGBgVbBfepBephAADcBerjAAHwBfFDBeuBAAAABewVAAAIBfElBfDXBe2HBe1dAADCAACyBfCZBfBdBfAfBe_nBe-rBe9tAABcAAC8AAC4AAC6AAC0AACyAAAsAAAkAAC2BfHVAAAIBfdBBfMHBfLXAAEUAABkBfcXBfbfBfalBfZZBfYdBfXnBfWrBfVtAABcAACiAACeAACgAACOAAAoAACYAACQAABkAABGBfyjBfhhAACWBfvBBfkVAAAIBfmDAAAABfqRBfpXAABoAABkBfufBftrAAGGAAAQAAA8BfxrAAGGAAAQBgUDBf1BAAAABf9hBf6RBf5lAAE4AAByBf8rAADaAAAQBf_VAAAIBgTdBgEHBgDXAADCAAAkBgSfBgRlBgQrBgPnBgOXBgNtBgMZAABcAAAsAAC8AAAkAAB0AAAQAAByAAAcAAAaAAI6BgXVAAAIBhVDBg4jBglRBgcBAAAABgehAACWBgipBghlAAEEAAC2BgklAAEEAAByBgvpBgoBAAAABgqhAACWBgurBgtXAAF0AACuAAAwBgxBAAAABgzhAACWBg3rBg2XAAF0AACuAAAQBhUpBhTlBhAhBg9RAAE4Bg_XAAIwAACuBhCBAAAABhSdBhRrBhQXBhHRAABoBhPZBhOfBhNnBhMtAABcAABOAAC6AAAyAAAsAAAkAAAwAAAEAAGgAABwAAGuBlmBBhZDAAAABjpVBh8jBhnbBheNAABUBhgpAABwBhmlBhjRAAEEBhldAAImAAAaAAByBhxNBhqhAACWBhulBhtpAAEIAADcBhwpAAEIAADcBhzhAACWBh7lBh2RAAEEBh6pBh5XAAJMAACuAADcAAHSBikhBiJpBiAbAAFGBiCNAABaBiGRBiFlAAE4AACYBiIdAAJeAAAEBijNBiMbAABUBiQHBiPlAAFAAACYBiilBihdBigXBiVRAABiBifZBiefBidnBicrBibtAABcAACiAACeAACgAAGUAAGSAAGWAAE2AACYAAI6Bi-NBinbAABUBi9pBi8lBi7XBi6dBitHAAH2Bi5rBi4tBixRAABiBi3ZBi2fBi1nAABcAACgAAD2AAD0AACiAACeAAHqAAFeAACYAADcBjopBjVbBjUlBjTXBjGHBjFdAAH4AAHqBjSZBjRdBjQfBjPnBjOrBjNtAABcAACiAACeAACgAAD2AAHqAAD0AAFeAACYBjnlBjmrBjlXBjaRAABiBjktBjjZBjidBjhfBjgnAABcAACgAAAyAAAEAAD0AABOAACuAAAwAACYAAI6Bk5jBjshAACWBkqbBkplBkKHBjxRAABgBj1NBj0rAAFyAAEwBj7pBj6XBj5dAAIKAACOAABkBkJrBkIdBkHfBkGnBkFXBkEZBkDtAABcAABIAAAoAABkAAB0AAA8AAAaAAAQBkofBknXBkQNBkPrAAFyAAEwBkcpBkbZBkadBkZnBkYrBkXtAABcAAEsAAEwAAEuAACOAAAoBkmrBkldBkknBkjtBkiZAABcAAAoAAEsAAB0AAAaAAAQAABkAACQAAEyBk4NBkvHBkupAAEIAADcBk3lBk2rBk1tBk0pAAEIAADcAAEQAADaAAEyAAGuBllhBlgbBk_HBk-lAAFAAACYBlTpBlSlBlRfBlQXBlFNAABaBlPZBlOdBlNnBlMrBlLtAABcAACiAACeAACgAACOAAAoAABkAACQAACYBlfNBledBldfBlcXBlblBlarAAJaAACeAACYAABkAACQAACOAAI6BlkNBljpAABaAABwAAGuAABqBnYhBmtbBl8VBlrjAACWBltpAAFGBlvNAABUBl7DBl2RBlzHAADYBl1XAABiAAAiBl6fBl5rAAJgAAAQAAA8AAI6Bl-jAACWBmsDBmDRBmClAAE4AAIcBmXpBmWXBmVdBmUfBmTrBmKNAABaBmStBmRZBmQlBmPnAABcAAJGAAIcAAAmAAJKAAIeAAJIAADeAAAiBmbNBmarAAJaAAIaBmrrBmqtBmpdBmofBmnlBmmnBmlXBmkZAABcAAAmAAAiAAB0AAByAAA8AAAaAABIAAAQAAAeBnXNBmwjAACWBnQVBnNDBm4HBm1RAADYBm3fAAHaAACIBnMdBm7pAABaBnLXBm-RAABiBnKfBnJtBnIZBnHlBnGnBnFrAABcAACEAACKAACaAAAmAACMAACIAAAiAACGBnPpAABaAAEKBnWDBnVdBnUpAABaAABwAACGAAAeAACcBo6bBoRjBngVBnflBnedAAImAADeAAC2BoQDBoPlBnkHAAGABn2pBn1XBnoNAAEIBn0fBnzZBnydBnxnBnwrBnvtAABcAAC8AAC4AAC6AADeAAAmAAEOAAAiBoANBn_fBn-XBn9dBn8rAAFyAAC4AADeAAAiAAEOBoOfBoNdBoMrBoLXBoKnBoJtBoIZAABcAAAmAAC8AAB0AAAiAAAQAAAaAAAcAAC2AAAeBo5VBo4DBoXHBoWXAAESAAAiBo3lBo2XBobNAABUBoppBoofBonZBomdBolnBokrBojtAABcAAC8AAC4AAC6AADeAAAmAAEOBo1fBo0dBozrBoynBoxtBowZAABcAAAmAAC8AAB0AAAQAAAaAAAcAAAiAAC2AABGAABqBpgVBpfNBpepBpHHBpAjAAEIBpGDBpDRAADYBpFfAAHaAACIAABGBpddBpKjAAEIBpcDBpbXBpORAABiBpatBpZfBpYrBpXlBpWZBpVnAABcAAC6AAAmAAC2AACEAACIAACMAAAiAABGAACGAADcAACcBpoDBpnjBpmNBplpAAEIAADcAACcAABqAAAeB3DNBx4VBubDBsGjBrHFBp4BBpxTAAAeBpzbAAGYBp1hAABGBp3pAAGQAADcBqUhBp7TAABqBp9bAABYBqRHBqAlAACYBqCfAACQBqEXAABkBqGpAABaBqIZAAAoBqKdAACOBqMnAACgBqOrAACeBqQtAACiAABcBqTXAABkAAEUBqkbBqXpAABwBqZlAACYBqjHBqcXAABkBqerAACeBqgfAACQBqiTAAAYAAIwAAFABq8TBq5HBqopAAGOBqqXAABkBqsfAACQBqulAACYBqwZAAAoBqydAACOBq0nAACgBq2rAACeBq4tAACiAABcBq7lAACYAAFABrEHBq_lAACYBrBfAACQBrDXAABkAAIwBrGlAACYAAFABrXBBrKbAAGYBrMTAAAeBrOhAABGBrUlBrRHAAGABrTpAAGQAADcBrWpAAGQAADcBrjTBrahAABqBrcpAAGOBrilBrfbAAAYBrhXAAJMAAFMAAC2BrrbBrmhAABYBrqlBrpdAAImAADeAAC2Br9hBrwHBrvXAAESAAAiBr8dBr7XBr0RAAB-Br6fBr3lAAJMBr5pAABaAACaAACIAAAiAACGBsBHBsAlAAGAAAC2BsFdBsElAAJOAAC2AACGBs8FBsVBBsKTAAAeBsQhBsNbAAGYBsPlAAC2AADKBsSbAAGYBsUXAABkAAHkBsnhBsaTBsZlAAEyAADKBskHBsdfAACQBsfpAABaBshXAABkBsjdAACOAAE6BsmXAABkAAEUBs3TBs2HBsrXAABkBstfAACQBsvbAAAYBsxdAACOBs1rBs0pAAJiAAE6AADMAADIBs7HBs6XAABkAAHkAADIBtkBBs_TAAAeBtLhBtKlBtDHAAFABtFbAAGYBtHdAAHuBtJpAABaAAE6AADKBtjlBtObAAGYBtirBthXBtSHAAESBtgdBtftBtepBtXRAACmBtdZBtcfBtbnAABcAADOAAHyAAHoAADcAAEQAAHmAAHkAADMAADKBuahBtxTBtwlBtpbAAAYBtrRAAE4BttdAAJWBtvpAABaAAE6AADKBt_bBt-XBt3RBt2dAACkAADeBt9fBt8lBt7rAAJaAADMAADKAAJIAAAiBuZdBuIRBuHXBuEpAABaBuGlAAE4AACaAAAiBuYfBuXlBuWtBuVXBuUrBuPHAAESBuTnBuSZAABcAAAmAADOAACEAAAiAACMAADKAACIAACGAADEBwZjBvsBBvrFBu6TBuhbAAAYBujhAABqBu5HBumXAAAiBuopAAGOBuqRAABgBusdAADeBuuZAAAmBuwfAAEOBuylAAIcBu0nAAJGBu2rAAIeBu4tAAJYAABcAACsBvShBu9bAABYBvRHBvAlAAC2BvCpAABaBvEXAAAkBvGZAAAsBvIdAACyBvKfAAC0BvMnAAC6BvOrAAC4BvQtAAC8AABcAACsBvcbBvVlAAH8BvbHBvYrAAFkBvaXAAFYAAIwAACsBvklBvjHBvipBvhrAAHiAADaAADcAACsBvqHBvppBvorAAHiAADaAADcAACsAABeBv4TBvvhAABqBv3FBvypAAGOBv2lBv1dAAJOAAJQAAGqAABeBwMhBv7bAABYBwLFBwKdBwBRBwAXAAB-AAB2BwJHBwIfBwFlAAJOBwHpAABaAABsAACAAACsAAB8AABeBwYFBwTbBwSlBwRdAAImAAFWAAGqBwXdBwWlAAJOAAGqAAB8AABeBx3FBxIBBwxTBwebAAAYBwwHBwjhBwilAAC2AADKBwlRAABgBwnXAAAiBwpdAADeBwvlBwupBwtrAAHiAADMAAE6AADKAACsBw7hBw6HBw3bBw2rAAC4AADMBw5lAAC2AADKAACsBxBbBxAHBw_dAADiAAHmAACsBxHlBxGrBxFpAAHiAADcAADMAADKBxYTBxXhBxWlBxNRAAE4BxPbAAAYBxRdAAJWBxVHBxUpAABaAAE6AACsAADKAABGBx2hBxjRBxidBxhXBxepAABaBxgbAACkAAEKAAB2AAFWBxrbBxqHBxplBxorAAJaAADMAADKAACsBx1dBx0lBxzrBxyHBxxpAABaAAEKAACsAAB6AADKAAB8AABGAABeB1iDB0DjBy0FByNBByEbBx_TAAAYByBhAABGByDrAACeAAIAByGhAABGByKTByJXAAAiAAAUByMpAAGQAADcBynhByWTByRbAAAYByTRAACUByVXAAFeAAAUByYRAACUBygbByfXBycpAABaByedAAIiAAFQAAAUBymXByjpAABaByllAACYAAHMAAAUByxTByqbAAAYByupBytdAAC-AAFQBywlAACYAAHMByzlAACYAAH-BzWBBy3hAABGBzDTBzCXBzBdBy8pAAC-By-bAAAYBzAlAAF-AAHMAAFQAAAUBzNRBzKbBzJXBzIdAACkAAFQAAAUBzMpAAGQAADcBzTbBzSlBzRrAAF4AAIAAAH-BzVpAAGQAADcB0CTBznhBzabAAAYBzgRBzdlAAE4BzfpAABaAAHMBzmdBzjpAABaBzllAAJWAAHMAAFQBzpbAAAYBztpBzsdAAC-AAFQB0BXB0AlBz_dBz-ZBz9nBz8rBz1HAAGABz3RAABoBz7fBz6tAABcAAC8AADAAAC4AAC6AAAqAADgAAC2AAAUAAIgB0xTB0GbAAAYB0wlB0NhB0KRAAE4B0MdAAJWAAFQB0hBB0YRB0XrB0WpB0TFAAHiB0VXAABoAAAUAABwAADMB0grB0fXB0edB0dpAAC-AABwAAFQAAAUAADMB0vFB0urB0nRB0mpAAI2AABwB0tpB0sXB0rdAAC-AAFQAAAUAABwAADMAADEAADKB1hhB1QBB1FbB04FB03rAAC4AADMB08RB07lAAE4AADKB1ElB1DdB1CXB1BrAAJaAADMAAAUAAFQAADKB1PlB1IRAAE4B1OrB1LFAAC2B1NpAABaAABwAADMAADKB1gFB1flB1URAAE4B1abB1ZXB1YrAAJaAADMAAAUB1erB1dpAABaAABwAADMAADKAAIgAABqB3CFB2XBB18bB1nTAAAYB11hB10HB1rpAABaB1tlAAC2B1zjB1wrAAC4B1yXAAFYAAAUAADKAACsB17jB16HB15XAAFYAAAUAACsAABqB2EhB2DHB2AlAAC2B2CpAABaAAHMAACsB2KTB2JHB2IXAAAiAAAUAACsB2WjB2VrB2QRB2PpAAHiAADcB2UHB2TpAAHiAADcAACsAADaAABqB3BTB2whB2bbAAAYB2pjB2gRB2fXAABoAAAUB2oHB2nXB2kpAABaB2mlAAIwAAHMAAAUAACsB2vlB2sRAAE4B2udAAJWAAFQAADKB3AjB21RB20XAABoAAAUB2_HB24bAAAYB2-pB29XB28dAAC-AAFQAAAUAAFIAACsAABGAAAeAABeCAFbB9QpB5TVB3IjAABwB4UDB3hFB3YTB3NBAAAeB3PhAADcB3XHB3SXAABkB3UfAACQB3WlAAG0AADKAADIB3ehB3bBAAFIB3dlAAG0AADKB3glAAG0AADKB37hB3kTAADcB3mBAAFIB36XB35lB3qHAAESB3sRAAE4B34fB33ZB32dB31nB30rB3ztAABcAADQAADMAADOAADeAAAmAAEOAADKAAAiB4TBB3-TAAAeB4SlB4RXB4CHAAESB4QdB4FRAAHsB4PZB4OfB4NnB4MrB4LtAABcAADQAADMAADOAAHyAAHoAAHmAAHkAADKAADEB5SFB45BB4gTB4ZhAADcB4fHB4cRAABgB4elAACaAADKAACsB4khB4jlAAC2AADKB44lB43HB4oRAABgB42XB41ZB40dB4zfB4ynB4xrB4wtAABcAADQAADMAADOAAHyAAHmAAHoAAHkAACsAADKB5RhB48TAADcB5QlB4_RAAE4B5PHB5OXB5NZB5MdB5LfB5KnB5JrB5ItAABcAADQAADMAADOAAJcAAFWAABmAAB2AACsAADKAABGAABeB7RTB6cFB5nBB5YhAADcB5gjB5bDAAEKB5fHB5eXAAAiAAAUAACsB5kRB5jXAAAiAAAUB5mXAAAiAAAUB6FjB5uDB5rhAADcB5tXAAGWAAAUB5whAADcB6EXB5zRAABoB6DHB6CdB6BfB6AZB5_lB5-nB59rB58tAABcAAGsAAIuAAGoAAGqAAAqAADAAAFQAACsAAAUB6HhAADcB6bDB6alB6ZXB6MRAABoB6YZB6XdB6WfB6VnB6UrB6TtAABcAADQAADMAADOAADAAAFQAAAqAAAUAADKAABGB7QDB6fhAADcB63jB6iBAAEKB62XB61lB6mRAABoB60dB6pHAAGAB6zZB6yfB6xnB6wrB6vtAABcAAC8AAC4AAC6AADAAAAqAAFQAAC2AAAUB7PBB68RB67XAABoAAAUB7OXB7NdB7MlB7BHAACoB7LZB7KfB7JnB7IrB7HtAABcAADQAADMAADOAADAAAAqAADKAAFQAAAUAADEAABeB8pDB78jB7dFB7ahB7XBAABGB7ZXAAGWAAAUB7clAACYAAH-B77BB7ghAABGB7qRB7plB7kHAABgB7oXB7ndAAH6AAFQAAAUAAH-B76lB75XB74dB73ZB72fB71nB70rB7ztAABcAAIIAAIAAAIGAADAAAAqAAFQAAAUAAH-AAIgB8ohB8TBB8SlB8BFAAC2B8DRAAE4B8RXB8QdB8PZB8OfB8NnB8MrB8LtAABcAADQAADMAADOAADAAAAqAAFQAAAUAADKB8nFB8mlB8XRAAE4B8lXB8kZB8jdB8ifB8hnB8grB8ftAABcAADQAADMAADOAADAAAFQAAAqAAAUAADKAAIgAABqB9PFB82hB81BB80HB8vlAAC2B8zjB8yXAAFMAAAUAADKAACsAAAeB9OBB9NjB9MHB87RAABgB9LXB9KlB9JZB9IdB9HfB9GnB9FrB9EtAABcAAIIAAIAAAIGAADAAAFQAAAqAAH-AAAUAACsAABqAAAeAABeB--DB-9jB9yVB9fFB9chB9XTAABqB9ZBAABGB9blAACYAAByB9elAACYAAByB9lBB9klB9jdAAImAAAaAAByB9thB9oTAABqB9slB9rdAAImAAAaAAByB9xlB9wdAAImAAAaAAByB-KFB-DTB96BB93hAABGB95dAACGAAAaB-AhB99RAACUB9_XAAFeAAAUB-ClAACYAAByB-JhB-GRAACUB-IlAACYAAByAAE0B-4TB-dRB-QhB-PlAAE4AAByB-UBB-TXAABoAAAUB-cdB-blB-YHAAGAB-aXAABoAAAUAAByAAAaB-3dB-ihB-hlAAJWAAByB-oBB-nXB-mrAAF8AAAQAAAUB-2fB-1lB-0rB-zXB-ynB-xtB-wZAABcAAAqAABIAAB0AAAUAAAQAAByAAA8AAAaB-8hB-7BAABGAAIgAAE0AAEICAEFB_nBB_STB_RjB_KVB_FhAABqB_JHB_IdAACGAAAaAACsB_QHB_NRAABgB_PXAAAiAAAUAACsAAEIB_mjB_dVB_YhB_XdAACwAAAaB_clB_bdAAImAAAaAAByB_lhB_kHB_hRAABgB_jlAAC2AAByAACsAAE0AAEICADhB_6TB_5jB_sVAABqB_wRB_vlAAE4AAByB_4XB_3fB_2dB_1lAAIwAAByAAAaAAA8AAAUAAEICACjCABVCAAdB__lAAImAAByAAAaAAAeAAEIAAD4AABeCDPVCB2DCA9jCAiFCAVhCAMBAABGCAOTAABqCASHCARXAABkAACuCAUdAACOAAAECAfTCAYBAAAeCAcHCAbXAABkAACuCAedAACOAAAECAhlAACYAAHSCAuBCAlhAABGCAnTAAAeCAtlCAspCArXAAJMAACuAADcAAHSCA8TCAxhAABqCA3pCA2lCA1XAAJMAACuAAC2CA7XCA6lAAJMAAByAACuAACcCBfTCBQFCBBBAAAeCBPpCBGRCBFXAABkAACuCBOrCBJhAAEwCBNHCBMXAABkAACuAADIAAAwAAEICBepCBTBAAAeCBdhCBYRCBXlAAE4AADKCBclCBbXAAIwAACuAADKAADEAAEICB1hCBqFCBppCBmBCBllAAC2AADKCBoXAABkAACuAAEICB0BCBzpCBylCBvRAAE4CBxXAAHgAACuAADKAAEIAACcAAIyCDOFCCtBCCYjCCFTCB8hAABqCCARCB_HAABgAACsCCEHCCDXAAAiAACuAACsCCPhCCOHCCJlAAC2CCNpCCMdAACyAAAEAAByAACsCCXpCCWlCCVHCCUXAAJMAACuAACsAAHSAADcCCghCCfpCCeHCCdlAAC2AADKAACsAAEICCsTCClRCCkHAABgAACsCCrpCCqHCCpXAAAiAACuAACsAAEIAAIyCDNTCC-jCCxhAABqCC9pCC2RCC1XAABoAACuCC8HCC7XCC6lAAJMAAGqAACuAACsAAD4CDMpCDLhCDERCDDlAAE4AADKCDKlCDJrCDIXAAIwAACuAAAwAADKAABGAAEIAAAWAABeAABUCVaTCMJhCHsBCFpFCECVCDXDAAAeCDZjAABqCDlbCDcpAADcCDedAACGCDkHCDjLCDiNAABUAAAaAAE6AAE2CD_NCD8LCDplAAC2CD7HCDspAAE0CDuXAAAiCDwdAADeCDyfAAEOCD0ZAAAmCD2nAAC6CD4rAAC4CD6tAAC8AABcAAGACD-lAAC2AADKCEBdAADeAAAECEwbCEFpAADcCElLCEODCEJNAAAWCELjAABGCENdAACGAAAaCEeHCERlAAC2CEdNCEUdAACGCEWrAACECEYtAAC8CEaXAAAiCEcjAAIyAAJMAAByCEgdAACGCEkNCEjjAAIyAAE2AAAaCEtjCEoDAABGCEsHCErXAAAiAAAUAACsCEvdAACGAAE6CFajCEzDAABGCFRNCFMLCFJHCE4lAAC2CE6pAAEICE8XAAAiCE-fAAEOCFAZAAAmCFCdAADeCFEnAAC6CFGrAAC4CFItAAC8AABcCFLdAADeAAEMCFQHCFPXAAAiAAAUAACsCFVHCFUXAAAiAACuCFZLCFYdAADeAAAEAABUCFkLCFhNCFelAAC2CFgdAADeAAImCFjlAAC2AAGgCFoNCFnlAAC2AADKAABUCGjDCFsVAAAeCGEbCF9LCFwNAAAWCFypAADcCF8lCF5RCF2HAADYCF4dAAJWAAAaCF7dAAJWAAAaAAByCF_jAABGCGDlCGCdAAJWAAFQAADKCGYNCGRLCGIjAABGCGMlCGLpAAD4AABwCGQdCGPpAADWAABwAAImCGTjAABGCGXlCGWXAAIwAAAUAADKCGiLCGbjAABGCGhlCGgpCGfXAAIwAACuAABwAAGgAABUCHrLCG6VCGnjAABqCGxpCGqbAADcCGsNAAE0CGwlCGvXAAIwAACuAACYCG5NCG4lCG1bAABUCG3XAAIwAAGWAACYAAI6CHSbCHJjCG-NAAIyCHApAADcCHIlCHDHAAFACHHfCHGXAAIwAABkAAAcAAByCHRlCHMHAAFACHOpAADcCHQdAAJWAACOAACYCHqNCHjjCHaHCHXlAAFACHZpAAEIAAG0CHifCHhXCHelAAIwCHgpAAEIAAG0AABkAACQCHplCHmHAAFACHodAAJWAACOAACYAAGuAABeCKkDCKjFCIuVCHxjAABqCIdLCIMNCH1bAABUCH3pAAE0CILHCH6RAABWCH8XAABkCH-fAACQCIAdAACOCICZAAAoCIElAAEyCIGnAAEuCIIrAAEwCIKtAAEsAABcAAAuCIWbCIPpAADcCIVHCISRAABWCIUrAADaAAAQAAAuCIYRAABWCIcHCIbXAABkAACuAAAuCIlbCIgpAADcCIkHCIjrAADaAADMAAAuCIpNCIolAAEyAADKCItpCIsrAAEwAAAwAAEICJojCJXLCJKNCIzbAAIyCI1pAAEICJJHCI4lAACYCI6RAABWCI8XAAFeCI-ZAAD0CJAdAAHqCJCfAAD2CJEnAACgCJGrAACeCJItAACiAABcAAAuCJQbCJNpAADcCJPlAACYAAByCJWHCJTRAABWCJVdAAHqAAAEAAAuCJdbCJapAADcCJcXAAFeAAAUCJnNCJmHCJhlAACYCJlpCJkdAAGMAAFQAAHMAAAuAABUCKOLCJ7NCJ0bCJtpAADcCJvlAAECCJzHCJyXAAFcAAJMAAAuCJ6pCJ3lAADwCJ5dAADUAAImAABwCKFbCJ-pAADcCKARAABWCKElCKDdAAJWAAAaAAByCKNlCKIRAABWCKMpCKLXAAIwAACuAABwAAGgCKWbCKVlCKSpAADcCKUdAAJWAAE6AADKCKiNCKhlCKeRCKdrCKcpAAI2AABwAADMCKgXAAIwAAAUAADKAABUAAAGCLUVCKnjAABqCLTLCK-NCK9FCKyRCKxlCKudAAJUCKwpAAE0AAEqAAGcCK8HCK1bAABUCK7lCK4dAAJWCK6pAAE0AAEqAAGcAAAuAAAGCLSpCLBbAADcCLRFCLIRCLHlCLGXAABiAACuAAGcCLQrCLPHCLOXCLNlAAIwAAGcAACuAAAuAAAwAAAGAAGQAAAACMILCLtbCLkjCLZNAAIyCLbpAADcCLjFCLiHCLhdCLglAAJWAAByAAAaAAAuAAAGCLsFCLrlCLopAADcCLqdAAJWAAA2AAGcAAAGCMHNCMAjCL_FCL-HCL3RCL0lAAEECL2pAAEIAAG8CL9XCL6lAAIwCL8pAAEIAAG8AAA0AAAuAAAGCMGFCMFlCMEdAAJWAAA2AAGcAAAGAAGYAAAACR_BCO-FCNZVCMODAAAeCMmjCMVbCMSpAABwCMUdAACGAAEGCMhNCMeRCMbpCMarAAIaAABMCMdlAAIcAABKCMglAAIcAABKCMlpCMkrAAIaAAAwAABaCNYLCM1bCMypCMvRCMsdAACGCMurAACEAABMCMxlAACaAABKCM0dAACGAAEGCNPNCNCRCM5dAADeCNBHCM8XAAAiCNApCM_rAAI2AABMAAEGAAI0CNOHCNFXAAAiCNNlCNKpCNJrAAI4AABMCNMZAAAmAAG2AABKAAI0CNXpCNURCNTXAAAiAACuCNWXAAAiAACuAABaAACWCOBbCN8jCNlDCNepAAEKCNkNCNhLAAAWCNjdAACGAAEGAABaCN5pCNwRCNpXAAAiCNvLCNsfAACICNulAACaAABKAAAUCN0LCNzlAACaAABKCN4HCN3XAAAiAAAUAACsCN7dAACGAAEGCOALCN_dAACGAAA6AACWCO3jCOqNCObLCOKDCOHpAAEICOJlAACYAABKCOMpAAEICOYHCOTRCOQXAAAiCOSZAAAmAAG2COVXAAAiCOXZAAAmAAG2COadAADeAAEGCOppCOgDCOfrAACeAABMCOkRCOjrAAI2AABMCOoHCOnXAAAiAAAUAACsAAFGCO2pCO1LCOyDCOvRAABWCOxrAACeAAAwCO0XAAAiAACuAABUAABaCO9LCO8NCO7dAADeAAA6AABYAACWCQaDCPBVAAAeCPvjCPaLCPNNCPGpAAEICPMlCPJRAAEECPLdAAF-AAEGAABKCPZpCPQbAAEKCPYrCPVRCPUlAAEEAABKCPXXAAF8AACuAAAwAABaCPmbCPdpAAEKCPldCPkNCPjXCPilAAF-AABKAAAUAABaAAEGCPuNCPtpCPsrCPrXAAF8AAAUAABMAAFGAABUCQZLCQANCP_dCP-XCP5RCP2bAAAWCP4pAACmAABwCP7bAAAWCP9pAADWAABwAAA4AAA6CQYbCQXpCQWXCQVdCQGRAACqCQUlCQJHAACoCQTZCQSfCQRnCQQrCQPtAABcAABSAABMAABQAABEAABAAABKAAA6AAA4AABaAABYAACWCR-LCR9jCQ2VCQpNCQolCQhbAABUCQjpAAEICQlRAAEECQndAAJOAAEGAABKCQ1pCQsbAABwCQwRCQvXAABiAACuCQ0lCQzXAAJMAACuAABKAABaCRkNCRFHCQ6pAAEICQ-bCQ9XAAEUAABkCRElCRBRAAEECRDXAAEUAABkAABKCRjfCRSbCRRXCRQdCRLRAACkCRPlCROrAAFyAABMAABKAACOAABkCRUpAAEICRidCRhlCRgXCRfZCRenCRdrCRctAABcAAGwAABMAABQAAAoAABkAABKAACOAACQCR8bCR7pCR6XCRpHAAEUCR5fCR4lCRtRAAEECR3ZCR2dCR1nCR0rCRztAABcAABSAABMAABQAACOAAAoAABKAACQAABkAABaAAGuAAGmAABeCUJDCUIFCS5VCSYjCSRpCSGbAABwCSQHCSNNCSKLAAEICSMlAACYAABKCSPlAACYAABKAAAuCSXNCSWHCSVlAACYAABKAAAuAABaCS4LCSpNCSoHCSdbAABUCSfRAABWCSlpCSifAACQCSklAADwAABKCSnfAACQAAG-AAAuCSrRAABWCS3pCSybCSxHCSwlAAG0AABKAAAuCS2HCS1XAABkAACuAAAuAABaAACWCTfjCTSLCTFNCS-pAAEICTEHCTBRAABWCTDlAACYAABKAAAuCTRpCTKbCTJlAACYAABKCTMRAABWCTQHCTPlAACYAABKAAAuAABaCTapCTXbCTWlAACYAABKCTZrAACeAABMCTeNCTdlAACYAABKAABaCUHLCTuNCTjRAABWCTnpCTmlAADwAABKCTtbCTsHCTrXAAFcAAA4AAAuAABwCUGbCUFpCTyRAABWCUElCUDXCUCHCUBZCUAdCT_fCT-nCT9rCT8tAABcAABSAABMAABQAABEAAA6AABAAAAuAAA4AABKAABaAABYAACWAAAGCVZFCVYLCVXjCUqVCUbNCUalCURRAAEECUTbAABUCUVpAAEICUZHCUYdAAJOAAEGAAAuAABKCUppCUebAABwCUiRCUhlAAEEAABKCUolCUnrCUmXAAJMAACuAAAwAABKAABaCU-NCUvRCUulAAEEAABKCU9HCU8lCUzpAAEICU7bCU6fCU5dCU4rAAFyAABMAAA2AABCAAFIAABKAAAuCVWbCVVpCVUlCVDRAAEECVTHCVSfCVRXCVQZCVPdCVOnCVNrCVMtAABcAABSAABMAABQAAA2AAA-AAA0AABCAAAuAABKAABaAAGYAABGAAAAAAAGCeebCaLVCXgDCWZFCVyjCVhpAABwCVvhCVkBAABGCVuHCVrNCVoLAABUCVqXAABkAAASCVtdAACOAAAaAAAuCVxlAACYAABKCWMLCV1NAABUCWFpCWAhCV5BAAFICV_HCV8RAABWCV-XAABkAAASAAAuCWCRAABWCWElAAG0AABKCWHRAABWCWLhCWKdAACOAAAaAABaCWYhCWVpCWQBAAFICWUHCWTXAABkAAASAAAuCWXdAACOAAE6AACWCXfBCW6hCWdjAABGCWxLCWgNAABUCWipAAFICWwdCWpRCWmHAADYCWoXAABiAAASCWvfCWuXCWtlAAHgAAByAAASAAA8AAAaCWzpAAFICW5NCW4XCW3lAAHgAADKAAASAAEICXCjCXBlCW-pAABwCXAdAAImAAEGAABKCXeLCXHRCXGXAABiAAASCXbpCXalCXZXCXYfCXNHAAESCXXZCXWdCXVnCXUrCXTtAABcAABSAABMAABQAAFOAAFqAAHYAAASAABKCXdNAABUAABaAACWAAAGCYUjCYHLCYChCXxBCXoFCXndAACwAAFOCXqNAABUCXspAABwCXwdCXvlAAImAAByAAAaCXzNAABUCX1pAABwCYBdCX6RCX5lAAEEAAByCYAfCX_XCX-lAAImAAByAAASAAA8AAAaCYGlCYFdAAImAAFOAABKCYTFCYSBCYNhCYMdAACwAAFOCYRlCYQdAAImAAFOAABKAAAAAABeCZ4LCZbhCY-BCYnFCYcpCYbXAAFMAAASCYeNAABUCYmdCYhRAAJUCYlfCYklAAC2AAByAAA8AAAaCYpNAABUCY9pCY8XCY7lCYuHAAFACY6fCY5ZCY4dCY3nCY2rCY1tAABcAACiAACeAACgAAFOAAFqAAGkAACYAAASAAI6CZaFCZDRCZCdAAJUAAFOCZZHCZGNAABUCZYpCZXXCZWdCZVZCZUfCZTlCZSnCZRrCZQtAABcAAJSAAIYAAGaAAGcAAHYAAFqAAFOAAASAAGQAAAuAAAGCZ3FCZ2BCZhRCZgdAAJUAAFOCZ1lCZypCZxXCZwfCZvZCZudCZtnCZsrCZrtAABcAABSAABMAABQAAFOAAFqAAHYAAASCZ0NAABUAABaAABKAABGAAGmCaKFCaJBCaIhCaBpCaAHCZ_lAAC2AADKAACsCaHNCaGHCaFlAAC2AADKAACsAAEIAACWAAAAAABeCedLCcqjCblDCa8FCahNCaSpAAEICachCaVBAABGCabHCaYRAABWCaaXAAFcAAASAAAuCaeRAABWCaglAACYAABKCavpCashCalBAABGCarHCaoRAABWCaqXAAGWAAASAAAuCaulAACYAABKCa7hCayRAABWCa0BAABGCa6HCa5dCa4lAACYAAByAAAaAAAuAABaCbkBCa_hAABGCbDRCbClAAEEAABKCbXpCbWlCbVXCbUfCbTrCbKNAAEICbSZCbRdCbQnCbPtAABcAABSAABQAAFOAAFqAABMAAHYAAASAABKCbjNCbilCbhfCbgXCbfdCberAAFyAABMAAEGAAASAAG-AABKAABaAAAGCcpBCb-hCb9FCbspCbrXAAFMAAASCb4NCbzHCbwlAAC2CbydAAIkAAFOCb3XCb2dAAIkAAFOAAASCb8dCb7lAAC2AAByAAAaAAAKCcoFCcVpCcUlCcDRAAEECcTXCcSfCcRrCcINAAEICcQZCcPdCcOnCcNtAABcAABSAABQAAFOAAFqAABMAAHYAAASAABKCcnNCccRCcbdCcaXAACkAAASAAEGCcmfCclXCckdCcjlCcirAAFyAABMAABKAAEGAAASAAG-AABaAAAKAAAeCeKDCeJhCdcFCdBNCc4pCcxBAAD4Cc3HCc0RAABWCc2XAAFcAAASAAAuCc-HCc7RAABWCc9XAAFcAAASCdAXAAFcAAASCdbpCdGBCdFlAAC2AAISCdaHCdJRAABWCdZXCdYdCdXZCdWfCdVlCdUnCdTrCdStAABcAAJCAAIUAAI-AAISAAHYAAFqAAFOAAASAAAuAAGOCeIBCdzpCdylCdhHAAFACdxXCdwdCdlNAAD4CdvfCdutCdtZCdsnCdrrAABcAAIUAAI-AAFqAAJAAAGkAAFOAAASAAISCeHNCeGlCd3HAAFACeFtCeErCeDXCeCdCeBfCeAZCd_nAABcAAI-AAFqAAGkAAFOAAASAAIQAAI8AAISAAGOAAAGAABqCecFCebhCeaBCeRpCeQlAAC2AAISCeVHCeUlAAC2AAISCeZNCeYlAAC2AAGAAAGOAAAeAABqAAAKAAAICiehChBBChANCgXVCfEFCexDCemjAABGCeuLCeppAAD4CerRAABWCetXAABkAAASCewrAAC4AAAOCe1jCe0dAACyAAAMCfBLCfAdCe5RAAJUCe_fCe8lAAC2Ce-pAADgAAHEAAHUAAAMCfDrAAC4AAAOCfaDCfHjAABGCfVLCfUXCfLHAAESCfTfCfSdCfPlAAHgCfRpAAD4AAHEAAAMAAFsAAASCfZlCfYXAAHgAAASAADKCgWLCftjCfiRCfflAAEECfhpAAEIAAHECfsfCfrXCfqdCfnlAAJMCfppAAEIAAHEAAAMAAASAAHUCgDpCfyRCfxXAABiAAASCgCfCgBXCgAdCf_lCf-rCf9tCf8ZCf7nAABcAACgAAFqAAHAAAAOAACYAAAMAAASAAHUCgVdCgUXCgTlCgIHAAFACgSfCgRZCgQnCgPrCgOtAABcAACiAAAOAACgAAFqAAFsAACYAAASAAAMAABeCg_LCgujCgbDAABGCgtFCgiHCgfpAAEICghlAAC2AAHECgsfCgrdCgmpAADgCgqXCgplAAC2AAHEAAASAAAMAAFsAAAKCg6FCg5pCgyDAAD4Cg2HCg1lAAC2AAISCg4dAADgAAAMAABwCg-DCg9pAAD4AABwAAAKAAAIAAAYCidFChwDChVVChUHChTNChKjChJdAACOAAAMChQLChNRAABWChPfAACQAAHUChSXAABkAAASAAAYAAAuChjjChiNChhLChgHChbpAAEIChdRAABWChflAACYAAHEAAAuAAAIAAAYChvLChuNChtpChsHChpRAABWChrdAADUAAAMAAAuAABwAAAYAAAICicLCibVCiaNCiDjCh4RCh3dAAJUAAAMCiCHCiBXCiAdCh9lAAJMCh_pAAEIAAHEAAAMAAASAAAuCiZdCiGRAAJUCiYHCiXXCiWfCiVrCiUtCiTpCiSZCiRlCiQnAABcAAGaAAGcAAFqAAEKAAHAAAAOAAHUAAASAAAuAAAMAAAYAAAeAAAAAAAGCj6LCj5NCjSFCixDCiwpCilRAABWCinjAAEICivVCisHCirfAACQAAHUCiudAACOAAAMAABqAADcCi5jCi2RCi1pAAEIAADcCi4pAAEIAADcCjRVCjQBCi_RCi-dAAJUAAAMCjPlCjOfCjNrCjMtCjLdCjKXCjJZCjInAABcAABQAAFqAAASAAAMAABSAAAOAAHUAABKAABGAABqCj4BCjbjCjalCjXRAAEECjZpAAEIAADcAABKCj3VCj2DCjjRCjipCjhXAABiAAASAADcCj1fCj0lCjzrCjytCjxXCjwdCjrHAAESCjvZCjunAABcAABQAAFqAAAMAAASAABSAAAOAABKAAHUAAGmAABqAAAGAAAYCkiVCkNDCkMjCkDFCkCNCkBlAACYAABKAAAYCkLBCkKNCkJlCkIdAAJOAAAMAABKAAAYAAAGAACWCkhFCkgBCkfNCkejCkZRCkYdCkXpCkWrAAI2AAAOAADcAAAMCkdlCkcdAAJOAAAMAABKAACWAAAYAAAAAABeAAAI"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 6, 9), (2, 6, 10), (3, 5, 7), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 7), (4, 5, 8), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06487
