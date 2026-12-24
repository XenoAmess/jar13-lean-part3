module

public import FiniteTopologyR865ElevenRoofFourMixedModel01023MaskWindow006
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007521 : MaskForcesClause (m := 20) fixedMasks 1 17440 := by
  exact mask_tree_join 12 forces_007522 forces_007879
theorem forces_006695 : MaskForcesClause (m := 20) fixedMasks 1 16416 := by
  exact mask_tree_join 10 forces_006696 forces_007521
theorem forces_005075 : MaskForcesClause (m := 20) fixedMasks 1 16384 := by
  exact mask_tree_join 5 forces_005076 forces_006695
theorem forces_008211 : MaskForcesClause (m := 20) fixedMasks 5152 16385 := by
  exact ColourTree.checkMasks_sound (.pivot 18 (.pivot 15 (.pivot 11 (.leaf 53) (.pivot 6 (.leaf 31) (.pivot 7 (.pivot 16 (.leaf 153) (.pivot 2 (.pivot 4 (.leaf 115) (.pivot 17 (.pivot 8 (.leaf 29) (.pivot 3 (.leaf 216) (.pivot 1 (.leaf 136) (.leaf 28)))) (.pivot 3 (.pivot 1 (.leaf 136) (.pivot 8 (.leaf 2) (.leaf 173))) (.leaf 26)))) (.leaf 82))) (.pivot 8 (.pivot 17 (.leaf 29) (.pivot 3 (.pivot 1 (.leaf 35) (.pivot 2 (.pivot 16 (.leaf 217) (.leaf 33)) (.leaf 1))) (.leaf 26))) (.pivot 1 (.pivot 3 (.pivot 17 (.leaf 34) (.pivot 2 (.pivot 16 (.leaf 71) (.leaf 25)) (.leaf 112))) (.pivot 2 (.pivot 16 (.leaf 71) (.leaf 24)) (.leaf 2))) (.pivot 3 (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 66) (.leaf 173)) (.leaf 33)) (.leaf 1)) (.leaf 28))))))) (.pivot 1 (.pivot 6 (.pivot 11 (.leaf 8) (.pivot 4 (.leaf 182) (.pivot 17 (.pivot 8 (.leaf 29) (.pivot 3 (.leaf 30) (.pivot 7 (.pivot 16 (.leaf 153) (.pivot 2 (.leaf 1) (.leaf 82))) (.pivot 13 (.pivot 2 (.pivot 9 (.leaf 10) (.pivot 16 (.leaf 215) (.leaf 24))) (.leaf 2)) (.pivot 16 (.pivot 2 (.leaf 215) (.leaf 2)) (.leaf 24)))))) (.pivot 16 (.pivot 7 (.leaf 153) (.pivot 3 (.pivot 2 (.leaf 215) (.pivot 8 (.leaf 28) (.leaf 112))) (.leaf 26))) (.pivot 3 (.pivot 2 (.pivot 7 (.leaf 1) (.pivot 8 (.leaf 28) (.leaf 25))) (.leaf 82)) (.leaf 26)))))) (.pivot 7 (.pivot 8 (.pivot 17 (.leaf 29) (.pivot 3 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 153) (.leaf 82))) (.leaf 26))) (.pivot 2 (.pivot 4 (.leaf 115) (.pivot 3 (.pivot 17 (.leaf 216) (.leaf 37)) (.leaf 198))) (.pivot 16 (.leaf 153) (.leaf 82)))) (.pivot 8 (.pivot 17 (.leaf 29) (.pivot 3 (.pivot 11 (.leaf 151) (.pivot 9 (.pivot 13 (.leaf 10) (.pivot 2 (.pivot 16 (.leaf 217) (.leaf 27)) (.leaf 208))) (.pivot 16 (.pivot 2 (.leaf 217) (.leaf 208)) (.leaf 27)))) (.leaf 26))) (.pivot 3 (.pivot 17 (.pivot 11 (.leaf 68) (.pivot 16 (.pivot 2 (.leaf 66) (.leaf 208)) (.leaf 27))) (.leaf 37)) (.leaf 198))))) (.leaf 20))) (.pivot 4 (.pivot 6 (.pivot 11 (.leaf 8) (.pivot 1 (.leaf 182) (.pivot 15 (.pivot 17 (.pivot 8 (.leaf 37) (.pivot 2 (.pivot 7 (.leaf 115) (.pivot 3 (.leaf 120) (.pivot 9 (.pivot 13 (.leaf 10) (.pivot 16 (.leaf 117) (.leaf 24))) (.pivot 16 (.leaf 117) (.leaf 24))))) (.pivot 9 (.pivot 3 (.leaf 120) (.pivot 7 (.pivot 13 (.leaf 10) (.pivot 16 (.leaf 27) (.leaf 82))) (.leaf 2))) (.pivot 7 (.pivot 16 (.leaf 27) (.leaf 82)) (.pivot 3 (.leaf 120) (.leaf 2)))))) (.pivot 2 (.pivot 3 (.pivot 8 (.leaf 118) (.pivot 7 (.leaf 115) (.pivot 9 (.pivot 13 (.leaf 10) (.pivot 16 (.leaf 117) (.leaf 25))) (.pivot 16 (.leaf 117) (.leaf 25))))) (.leaf 26)) (.pivot 3 (.pivot 9 (.pivot 13 (.leaf 10) (.pivot 8 (.leaf 118) (.pivot 7 (.pivot 16 (.leaf 27) (.leaf 82)) (.leaf 112)))) (.pivot 7 (.pivot 16 (.leaf 27) (.leaf 82)) (.pivot 8 (.leaf 118) (.leaf 112)))) (.leaf 26)))) (.leaf 20)))) (.pivot 1 (.pivot 11 (.leaf 16) (.pivot 7 (.pivot 8 (.pivot 2 (.leaf 115) (.pivot 3 (.leaf 118) (.pivot 16 (.pivot 17 (.leaf 25) (.leaf 26)) (.leaf 82)))) (.pivot 13 (.pivot 9 (.leaf 10) (.pivot 15 (.pivot 16 (.leaf 179) (.pivot 2 (.leaf 115) (.leaf 82))) (.pivot 17 (.pivot 2 (.leaf 115) (.pivot 3 (.pivot 16 (.leaf 180) (.leaf 82)) (.leaf 198))) (.leaf 37)))) (.pivot 15 (.pivot 17 (.pivot 16 (.leaf 179) (.pivot 2 (.leaf 115) (.leaf 82))) (.leaf 168)) (.pivot 3 (.pivot 17 (.pivot 2 (.leaf 115) (.pivot 16 (.leaf 180) (.leaf 82))) (.leaf 37)) (.leaf 198))))) (.pivot 13 (.pivot 9 (.leaf 10) (.pivot 2 (.pivot 16 (.pivot 17 (.pivot 3 (.leaf 66) (.pivot 8 (.leaf 218) (.pivot 15 (.leaf 71) (.leaf 198)))) (.pivot 15 (.leaf 71) (.pivot 8 (.pivot 3 (.leaf 118) (.leaf 26)) (.leaf 37)))) (.pivot 8 (.pivot 19 (.pivot 3 (.leaf 118) (.pivot 17 (.leaf 102) (.leaf 26))) (.leaf 121)) (.pivot 15 (.pivot 17 (.pivot 3 (.leaf 34) (.leaf 24)) (.leaf 25)) (.leaf 27)))) (.pivot 3 (.pivot 15 (.pivot 8 (.leaf 118) (.pivot 17 (.leaf 34) (.leaf 112))) (.leaf 208)) (.pivot 17 (.pivot 8 (.pivot 19 (.leaf 102) (.leaf 159)) (.leaf 2)) (.leaf 26))))) (.pivot 2 (.pivot 16 (.pivot 17 (.pivot 3 (.leaf 66) (.pivot 8 (.leaf 218) (.pivot 15 (.leaf 71) (.leaf 198)))) (.pivot 8 (.pivot 3 (.leaf 118) (.leaf 26)) (.leaf 168))) (.leaf 163)) (.leaf 160))))) (.pivot 15 (.pivot 7 (.pivot 8 (.pivot 3 (.leaf 118) (.pivot 17 (.pivot 11 (.leaf 107) (.pivot 2 (.leaf 115) (.pivot 9 (.pivot 13 (.leaf 10) (.pivot 16 (.leaf 25) (.leaf 82))) (.pivot 16 (.leaf 25) (.leaf 82))))) (.leaf 26))) (.pivot 17 (.pivot 11 (.pivot 3 (.leaf 188) (.leaf 28)) (.pivot 9 (.pivot 13 (.leaf 10) (.pivot 3 (.pivot 2 (.leaf 115) (.pivot 16 (.leaf 180) (.leaf 82))) (.leaf 28))) (.pivot 3 (.pivot 2 (.leaf 115) (.pivot 16 (.leaf 180) (.leaf 82))) (.leaf 28)))) (.leaf 173))) (.pivot 8 (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 218) (.pivot 3 (.leaf 118) (.leaf 26))) (.leaf 33)) (.leaf 1)) (.pivot 17 (.pivot 2 (.pivot 16 (.pivot 3 (.leaf 66) (.leaf 28)) (.leaf 33)) (.leaf 1)) (.leaf 173)))) (.leaf 20)))) (.leaf 116))) 5152 16385 (by decide +kernel)
theorem forces_008634 : MaskForcesClause (m := 20) fixedMasks 1056 20481 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 6 (.leaf 8) (.pivot 15 (.pivot 1 (.pivot 2 (.pivot 7 (.leaf 133) (.pivot 3 (.pivot 17 (.leaf 34) (.pivot 8 (.leaf 151) (.pivot 16 (.leaf 71) (.leaf 25)))) (.pivot 4 (.pivot 16 (.leaf 71) (.pivot 8 (.pivot 17 (.leaf 107) (.leaf 26)) (.leaf 24))) (.pivot 17 (.pivot 8 (.leaf 107) (.pivot 16 (.leaf 71) (.leaf 24))) (.leaf 26))))) (.pivot 3 (.pivot 16 (.pivot 7 (.leaf 147) (.pivot 4 (.pivot 17 (.leaf 34) (.pivot 8 (.leaf 151) (.leaf 112))) (.pivot 8 (.leaf 151) (.pivot 17 (.leaf 34) (.leaf 112))))) (.leaf 82)) (.pivot 16 (.pivot 7 (.leaf 147) (.pivot 4 (.pivot 17 (.pivot 8 (.leaf 107) (.leaf 2)) (.leaf 26)) (.pivot 17 (.pivot 8 (.leaf 107) (.leaf 2)) (.leaf 26)))) (.leaf 82)))) (.pivot 7 (.pivot 16 (.leaf 147) (.pivot 17 (.pivot 2 (.pivot 4 (.pivot 8 (.leaf 107) (.pivot 3 (.leaf 134) (.leaf 28))) (.pivot 3 (.leaf 134) (.pivot 8 (.leaf 107) (.leaf 28)))) (.leaf 82)) (.pivot 2 (.pivot 3 (.pivot 8 (.leaf 2) (.leaf 173)) (.leaf 26)) (.leaf 82)))) (.pivot 8 (.pivot 2 (.pivot 16 (.pivot 17 (.leaf 107) (.pivot 3 (.leaf 211) (.leaf 26))) (.leaf 33)) (.leaf 1)) (.pivot 17 (.pivot 3 (.pivot 2 (.pivot 16 (.leaf 66) (.leaf 33)) (.leaf 1)) (.leaf 28)) (.leaf 173))))) (.pivot 1 (.pivot 3 (.pivot 7 (.pivot 2 (.leaf 133) (.pivot 16 (.pivot 8 (.leaf 151) (.pivot 17 (.leaf 210) (.leaf 37))) (.leaf 82))) (.pivot 2 (.pivot 8 (.leaf 151) (.pivot 17 (.pivot 16 (.leaf 66) (.leaf 27)) (.leaf 37))) (.leaf 208))) (.pivot 2 (.pivot 4 (.pivot 7 (.leaf 133) (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 207) (.leaf 26)) (.leaf 198)) (.leaf 27))) (.pivot 8 (.pivot 17 (.pivot 7 (.leaf 133) (.pivot 16 (.leaf 207) (.leaf 27))) (.leaf 26)) (.leaf 198))) (.pivot 7 (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 25) (.leaf 26)) (.leaf 198)) (.leaf 82)) (.leaf 208)))) (.leaf 20)))) (.pivot 1 (.pivot 15 (.pivot 6 (.pivot 3 (.pivot 17 (.leaf 34) (.pivot 8 (.leaf 28) (.pivot 7 (.pivot 16 (.leaf 27) (.pivot 2 (.leaf 1) (.leaf 82))) (.pivot 2 (.pivot 16 (.leaf 71) (.leaf 25)) (.leaf 112))))) (.pivot 4 (.pivot 2 (.pivot 18 (.leaf 44) (.pivot 7 (.leaf 1) (.pivot 16 (.leaf 71) (.pivot 8 (.pivot 17 (.leaf 37) (.leaf 26)) (.leaf 24))))) (.pivot 17 (.pivot 18 (.leaf 44) (.pivot 16 (.pivot 7 (.leaf 27) (.pivot 8 (.leaf 37) (.leaf 2))) (.leaf 82))) (.leaf 26))) (.pivot 2 (.pivot 17 (.pivot 8 (.leaf 37) (.pivot 7 (.leaf 1) (.pivot 16 (.leaf 71) (.leaf 24)))) (.leaf 26)) (.pivot 16 (.pivot 7 (.leaf 27) (.pivot 17 (.pivot 9 (.pivot 8 (.leaf 37) (.leaf 2)) (.pivot 8 (.leaf 37) (.leaf 2))) (.leaf 26))) (.leaf 82))))) (.pivot 18 (.pivot 4 (.leaf 44) (.pivot 16 (.pivot 3 (.pivot 2 (.leaf 71) (.pivot 7 (.pivot 8 (.leaf 154) (.pivot 13 (.leaf 123) (.pivot 17 (.leaf 34) (.leaf 221)))) (.leaf 14))) (.pivot 8 (.pivot 7 (.pivot 17 (.leaf 25) (.leaf 26)) (.pivot 2 (.leaf 71) (.leaf 14))) (.leaf 110))) (.pivot 17 (.pivot 7 (.pivot 3 (.leaf 34) (.pivot 8 (.pivot 2 (.leaf 130) (.leaf 82)) (.leaf 110))) (.leaf 162)) (.pivot 8 (.pivot 2 (.pivot 3 (.pivot 7 (.leaf 2) (.leaf 162)) (.leaf 26)) (.leaf 82)) (.leaf 221))))) (.pivot 4 (.pivot 2 (.pivot 16 (.leaf 71) (.pivot 7 (.pivot 8 (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 130) (.leaf 26))) (.pivot 17 (.pivot 3 (.leaf 34) (.leaf 143)) (.leaf 145))) (.leaf 69))) (.pivot 7 (.pivot 3 (.pivot 17 (.leaf 34) (.pivot 8 (.pivot 16 (.leaf 154) (.leaf 82)) (.leaf 145))) (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 25) (.leaf 26)) (.leaf 82)) (.leaf 143))) (.leaf 158))) (.leaf 116)))) (.pivot 4 (.pivot 6 (.pivot 18 (.pivot 13 (.leaf 91) (.pivot 19 (.pivot 9 (.leaf 92) (.pivot 8 (.pivot 17 (.leaf 170) (.pivot 3 (.leaf 28) (.leaf 26))) (.pivot 3 (.pivot 17 (.leaf 36) (.leaf 93)) (.leaf 22)))) (.leaf 64))) (.leaf 53)) (.pivot 18 (.pivot 7 (.pivot 13 (.pivot 2 (.leaf 84) (.pivot 16 (.leaf 123) (.leaf 82))) (.pivot 19 (.pivot 8 (.pivot 9 (.pivot 2 (.leaf 85) (.pivot 16 (.leaf 121) (.leaf 82))) (.leaf 32)) (.pivot 9 (.pivot 2 (.leaf 85) (.pivot 3 (.pivot 16 (.leaf 121) (.leaf 82)) (.leaf 198))) (.leaf 32))) (.leaf 64))) (.pivot 2 (.pivot 16 (.leaf 81) (.leaf 27)) (.leaf 208))) (.leaf 53))) (.leaf 21))) (.pivot 18 (.pivot 4 (.pivot 3 (.pivot 2 (.pivot 7 (.pivot 8 (.leaf 2) (.pivot 13 (.leaf 84) (.pivot 17 (.leaf 36) (.pivot 15 (.pivot 9 (.pivot 19 (.leaf 85) (.leaf 87)) (.leaf 86)) (.leaf 20))))) (.pivot 15 (.pivot 16 (.leaf 81) (.pivot 6 (.pivot 8 (.leaf 38) (.pivot 17 (.leaf 36) (.leaf 25))) (.leaf 33))) (.leaf 20))) (.pivot 15 (.pivot 6 (.pivot 8 (.leaf 38) (.pivot 16 (.pivot 7 (.leaf 27) (.pivot 17 (.leaf 36) (.leaf 112))) (.leaf 82))) (.pivot 7 (.pivot 16 (.pivot 8 (.leaf 203) (.pivot 13 (.leaf 123) (.pivot 17 (.leaf 36) (.leaf 173)))) (.leaf 82)) (.leaf 1))) (.leaf 20))) (.pivot 17 (.pivot 15 (.pivot 8 (.pivot 7 (.pivot 16 (.leaf 25) (.pivot 2 (.leaf 169) (.leaf 82))) (.pivot 6 (.leaf 37) (.pivot 2 (.pivot 16 (.leaf 81) (.leaf 33)) (.leaf 1)))) (.pivot 7 (.pivot 13 (.pivot 2 (.leaf 84) (.pivot 16 (.leaf 123) (.leaf 82))) (.pivot 9 (.pivot 19 (.pivot 6 (.leaf 230) (.leaf 28)) (.leaf 87)) (.leaf 124))) (.pivot 2 (.pivot 16 (.leaf 81) (.leaf 24)) (.leaf 2)))) (.leaf 20)) (.leaf 26))) (.leaf 16)) (.leaf 125)))) 1056 20481 (by decide +kernel)

#print axioms forces_007521
#print axioms forces_006695
#print axioms forces_005075
#print axioms forces_008211
#print axioms forces_008634

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008210 : MaskForcesClause (m := 20) fixedMasks 1056 16385 := by
  exact mask_tree_join 12 forces_008211 forces_008634
theorem forces_009081 : MaskForcesClause (m := 20) fixedMasks 32 17409 := by
  exact ColourTree.checkMasks_sound (.pivot 12 (.pivot 11 (.pivot 18 (.pivot 15 (.leaf 53) (.pivot 1 (.pivot 6 (.pivot 3 (.pivot 17 (.leaf 68) (.pivot 4 (.leaf 16) (.pivot 16 (.pivot 7 (.leaf 69) (.pivot 8 (.leaf 28) (.pivot 2 (.leaf 101) (.leaf 112)))) (.pivot 8 (.leaf 28) (.pivot 2 (.pivot 7 (.leaf 1) (.leaf 25)) (.leaf 82)))))) (.pivot 2 (.pivot 4 (.leaf 16) (.pivot 7 (.leaf 1) (.pivot 17 (.pivot 8 (.leaf 145) (.pivot 16 (.leaf 101) (.leaf 24))) (.leaf 26)))) (.pivot 16 (.pivot 7 (.leaf 69) (.pivot 8 (.pivot 17 (.leaf 145) (.leaf 26)) (.leaf 2))) (.leaf 82)))) (.pivot 3 (.pivot 17 (.leaf 68) (.pivot 8 (.pivot 7 (.pivot 4 (.leaf 16) (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 204) (.leaf 82)))) (.pivot 2 (.pivot 16 (.leaf 101) (.leaf 27)) (.leaf 208))) (.leaf 37))) (.pivot 2 (.pivot 16 (.leaf 101) (.pivot 7 (.pivot 4 (.leaf 16) (.pivot 8 (.pivot 17 (.leaf 201) (.leaf 26)) (.leaf 198))) (.leaf 27))) (.pivot 7 (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 25) (.leaf 26)) (.leaf 198)) (.leaf 82)) (.leaf 208))))) (.leaf 20))) (.pivot 4 (.pivot 1 (.leaf 16) (.pivot 15 (.pivot 6 (.pivot 13 (.pivot 9 (.leaf 32) (.pivot 19 (.leaf 64) (.pivot 2 (.pivot 16 (.leaf 94) (.pivot 7 (.leaf 14) (.leaf 121))) (.pivot 7 (.pivot 16 (.leaf 27) (.leaf 82)) (.leaf 159))))) (.leaf 122)) (.pivot 16 (.pivot 17 (.pivot 2 (.leaf 94) (.pivot 7 (.pivot 13 (.pivot 19 (.leaf 64) (.pivot 9 (.leaf 23) (.leaf 178))) (.leaf 122)) (.leaf 1))) (.pivot 19 (.leaf 64) (.pivot 9 (.pivot 2 (.leaf 94) (.pivot 8 (.pivot 13 (.pivot 3 (.leaf 4) (.leaf 26)) (.leaf 122)) (.leaf 173))) (.leaf 178)))) (.pivot 2 (.pivot 7 (.pivot 3 (.pivot 13 (.pivot 19 (.leaf 64) (.pivot 9 (.leaf 40) (.leaf 178))) (.leaf 122)) (.pivot 19 (.leaf 64) (.pivot 9 (.pivot 13 (.leaf 40) (.leaf 122)) (.leaf 178)))) (.leaf 33)) (.leaf 82)))) (.leaf 20))) (.leaf 116))) (.pivot 15 (.pivot 1 (.pivot 6 (.pivot 2 (.pivot 3 (.pivot 8 (.leaf 28) (.pivot 17 (.leaf 34) (.pivot 18 (.pivot 16 (.leaf 71) (.pivot 7 (.leaf 1) (.leaf 25))) (.pivot 7 (.leaf 1) (.pivot 16 (.leaf 71) (.leaf 25)))))) (.pivot 18 (.pivot 7 (.leaf 1) (.pivot 16 (.leaf 71) (.pivot 8 (.pivot 17 (.leaf 37) (.leaf 26)) (.leaf 24)))) (.pivot 17 (.pivot 7 (.leaf 1) (.pivot 16 (.leaf 71) (.pivot 8 (.leaf 37) (.leaf 24)))) (.leaf 26)))) (.pivot 18 (.pivot 3 (.pivot 8 (.leaf 28) (.pivot 17 (.leaf 34) (.pivot 16 (.pivot 7 (.leaf 27) (.leaf 112)) (.leaf 82)))) (.pivot 16 (.pivot 17 (.pivot 8 (.leaf 37) (.pivot 7 (.leaf 27) (.leaf 2))) (.leaf 26)) (.leaf 82))) (.pivot 16 (.pivot 7 (.leaf 27) (.pivot 4 (.pivot 3 (.pivot 8 (.leaf 28) (.pivot 17 (.leaf 34) (.leaf 112))) (.pivot 17 (.pivot 8 (.leaf 37) (.leaf 2)) (.leaf 26))) (.leaf 116))) (.leaf 82)))) (.pivot 2 (.pivot 3 (.pivot 16 (.leaf 71) (.pivot 7 (.pivot 18 (.pivot 17 (.leaf 34) (.pivot 8 (.leaf 2) (.leaf 171))) (.pivot 13 (.pivot 8 (.leaf 2) (.pivot 17 (.leaf 34) (.leaf 171))) (.leaf 122))) (.leaf 103))) (.pivot 18 (.pivot 16 (.leaf 71) (.pivot 7 (.pivot 8 (.pivot 17 (.leaf 130) (.leaf 26)) (.leaf 137)) (.leaf 103))) (.pivot 8 (.pivot 13 (.pivot 17 (.pivot 7 (.leaf 130) (.pivot 16 (.leaf 71) (.leaf 103))) (.leaf 26)) (.leaf 122)) (.leaf 137)))) (.pivot 7 (.pivot 16 (.pivot 8 (.pivot 3 (.leaf 154) (.pivot 17 (.leaf 25) (.leaf 26))) (.pivot 18 (.pivot 3 (.pivot 17 (.leaf 34) (.leaf 171)) (.leaf 137)) (.pivot 13 (.pivot 17 (.pivot 3 (.leaf 34) (.leaf 137)) (.leaf 171)) (.leaf 122)))) (.leaf 82)) (.leaf 161)))) (.leaf 42)) (.leaf 13))) (.pivot 18 (.pivot 4 (.pivot 1 (.pivot 3 (.pivot 15 (.leaf 44) (.pivot 11 (.pivot 6 (.pivot 13 (.leaf 17) (.pivot 2 (.pivot 17 (.leaf 36) (.pivot 7 (.leaf 1) (.pivot 16 (.leaf 81) (.pivot 9 (.pivot 8 (.leaf 28) (.leaf 25)) (.leaf 41))))) (.pivot 19 (.pivot 9 (.leaf 92) (.pivot 7 (.pivot 8 (.leaf 28) (.pivot 17 (.leaf 36) (.leaf 113))) (.leaf 225))) (.leaf 114)))) (.pivot 2 (.pivot 17 (.leaf 36) (.pivot 8 (.pivot 7 (.leaf 2) (.pivot 16 (.leaf 81) (.leaf 27))) (.leaf 37))) (.pivot 7 (.pivot 19 (.pivot 17 (.leaf 36) (.pivot 8 (.pivot 16 (.leaf 203) (.leaf 82)) (.leaf 37))) (.leaf 114)) (.leaf 208)))) (.leaf 13))) (.pivot 2 (.pivot 15 (.leaf 44) (.pivot 11 (.pivot 6 (.pivot 13 (.leaf 17) (.pivot 17 (.pivot 8 (.leaf 170) (.pivot 9 (.pivot 19 (.leaf 92) (.leaf 114)) (.leaf 129))) (.leaf 26))) (.pivot 8 (.pivot 19 (.pivot 7 (.pivot 9 (.leaf 85) (.pivot 17 (.leaf 169) (.leaf 26))) (.pivot 16 (.leaf 81) (.leaf 27))) (.leaf 114)) (.leaf 198))) (.leaf 13))) (.pivot 17 (.pivot 8 (.pivot 15 (.leaf 44) (.pivot 11 (.pivot 6 (.leaf 170) (.pivot 7 (.pivot 16 (.leaf 25) (.leaf 82)) (.leaf 208))) (.leaf 13))) (.pivot 15 (.leaf 44) (.pivot 11 (.pivot 7 (.pivot 6 (.pivot 13 (.leaf 17) (.pivot 19 (.pivot 9 (.leaf 92) (.leaf 129)) (.leaf 114))) (.leaf 198)) (.leaf 2)) (.leaf 13)))) (.leaf 26)))) (.pivot 11 (.pivot 15 (.pivot 6 (.pivot 3 (.pivot 8 (.leaf 38) (.pivot 7 (.pivot 16 (.leaf 27) (.pivot 2 (.pivot 13 (.leaf 15) (.pivot 17 (.leaf 36) (.pivot 9 (.pivot 19 (.leaf 85) (.leaf 114)) (.leaf 113)))) (.leaf 82))) (.pivot 17 (.leaf 36) (.pivot 2 (.pivot 16 (.leaf 81) (.leaf 25)) (.leaf 112))))) (.pivot 19 (.pivot 13 (.leaf 183) (.pivot 9 (.leaf 230) (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 37) (.leaf 26)) (.leaf 129)) (.pivot 7 (.pivot 17 (.pivot 8 (.leaf 37) (.leaf 129)) (.leaf 26)) (.leaf 41))))) (.leaf 114))) (.pivot 7 (.pivot 17 (.pivot 2 (.pivot 8 (.leaf 169) (.pivot 3 (.leaf 36) (.leaf 28))) (.pivot 16 (.pivot 8 (.leaf 25) (.pivot 3 (.leaf 36) (.leaf 28))) (.leaf 82))) (.pivot 3 (.pivot 8 (.pivot 2 (.leaf 2) (.pivot 16 (.leaf 203) (.leaf 82))) (.leaf 173)) (.leaf 26))) (.pivot 16 (.pivot 2 (.leaf 81) (.leaf 1)) (.leaf 33)))) (.leaf 20)) (.leaf 42))) (.leaf 56)) (.leaf 46))) 32 17409 (by decide +kernel)
theorem forces_008209 : MaskForcesClause (m := 20) fixedMasks 32 16385 := by
  exact mask_tree_join 10 forces_008210 forces_009081
theorem forces_009572 : MaskForcesClause (m := 20) fixedMasks 0 16417 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 18 (.pivot 8 (.pivot 7 (.pivot 17 (.pivot 11 (.pivot 12 (.leaf 145) (.pivot 4 (.pivot 2 (.leaf 169) (.pivot 1 (.leaf 170) (.pivot 16 (.leaf 25) (.leaf 82)))) (.pivot 16 (.leaf 25) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 15 (.leaf 37) (.leaf 20))) (.leaf 82))))) (.pivot 15 (.leaf 37) (.pivot 1 (.pivot 4 (.leaf 170) (.pivot 12 (.pivot 16 (.leaf 25) (.pivot 2 (.leaf 1) (.leaf 82))) (.leaf 21))) (.leaf 20)))) (.pivot 3 (.pivot 4 (.pivot 11 (.pivot 16 (.leaf 203) (.pivot 1 (.leaf 28) (.pivot 2 (.leaf 2) (.leaf 82)))) (.pivot 15 (.leaf 38) (.pivot 1 (.leaf 28) (.leaf 20)))) (.pivot 1 (.leaf 28) (.pivot 12 (.pivot 15 (.pivot 11 (.leaf 53) (.pivot 16 (.leaf 27) (.pivot 2 (.leaf 2) (.leaf 82)))) (.leaf 20)) (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 27) (.pivot 2 (.leaf 2) (.leaf 82))) (.leaf 20)) (.leaf 16))))) (.leaf 26))) (.pivot 15 (.pivot 17 (.leaf 37) (.pivot 3 (.pivot 4 (.leaf 38) (.pivot 12 (.pivot 11 (.leaf 53) (.pivot 2 (.pivot 16 (.leaf 111) (.leaf 19)) (.leaf 5))) (.pivot 2 (.pivot 1 (.leaf 28) (.pivot 10 (.pivot 11 (.pivot 16 (.leaf 111) (.leaf 19)) (.leaf 16)) (.leaf 56))) (.leaf 5)))) (.leaf 26))) (.pivot 1 (.pivot 11 (.pivot 3 (.leaf 28) (.pivot 17 (.pivot 4 (.leaf 170) (.pivot 12 (.leaf 145) (.pivot 2 (.pivot 13 (.leaf 168) (.pivot 9 (.pivot 19 (.leaf 167) (.leaf 135)) (.leaf 6))) (.leaf 5)))) (.leaf 26))) (.pivot 16 (.pivot 4 (.pivot 17 (.leaf 170) (.pivot 3 (.leaf 28) (.leaf 26))) (.pivot 12 (.pivot 3 (.leaf 28) (.pivot 17 (.pivot 2 (.leaf 206) (.leaf 5)) (.leaf 26))) (.leaf 21))) (.leaf 19))) (.leaf 20)))) (.pivot 3 (.pivot 17 (.pivot 1 (.pivot 4 (.leaf 36) (.pivot 12 (.pivot 11 (.leaf 68) (.pivot 15 (.leaf 34) (.pivot 16 (.pivot 7 (.leaf 39) (.pivot 2 (.leaf 66) (.leaf 5))) (.pivot 7 (.pivot 2 (.leaf 1) (.leaf 82)) (.leaf 19))))) (.pivot 2 (.pivot 7 (.leaf 1) (.pivot 15 (.leaf 34) (.pivot 11 (.pivot 19 (.pivot 9 (.leaf 199) (.pivot 13 (.leaf 227) (.leaf 6))) (.leaf 135)) (.leaf 21)))) (.pivot 7 (.pivot 16 (.leaf 39) (.leaf 82)) (.leaf 5))))) (.pivot 15 (.pivot 11 (.pivot 7 (.pivot 12 (.leaf 53) (.pivot 2 (.leaf 77) (.pivot 16 (.leaf 27) (.leaf 82)))) (.pivot 12 (.leaf 53) (.pivot 2 (.pivot 4 (.leaf 36) (.pivot 19 (.pivot 9 (.leaf 230) (.pivot 13 (.leaf 183) (.leaf 6))) (.leaf 135))) (.leaf 5)))) (.pivot 2 (.pivot 4 (.leaf 36) (.pivot 12 (.pivot 7 (.leaf 77) (.pivot 16 (.leaf 66) (.leaf 19))) (.leaf 16))) (.pivot 7 (.pivot 16 (.leaf 27) (.leaf 82)) (.leaf 5)))) (.leaf 20))) (.leaf 83)) (.leaf 3))) (.pivot 4 (.pivot 12 (.pivot 7 (.pivot 8 (.pivot 11 (.pivot 3 (.leaf 110) (.pivot 2 (.leaf 14) (.pivot 16 (.pivot 15 (.leaf 27) (.pivot 1 (.leaf 16) (.leaf 20))) (.leaf 82)))) (.pivot 15 (.pivot 16 (.leaf 27) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 37) (.leaf 26)))) (.leaf 82))) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 16 (.pivot 3 (.leaf 28) (.pivot 17 (.leaf 25) (.leaf 26))) (.leaf 82))) (.leaf 20)))) (.pivot 11 (.pivot 2 (.leaf 14) (.pivot 16 (.pivot 15 (.leaf 27) (.pivot 1 (.leaf 16) (.leaf 20))) (.leaf 82))) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 16 (.pivot 17 (.pivot 3 (.leaf 39) (.leaf 3)) (.leaf 83)) (.leaf 82))) (.pivot 15 (.pivot 17 (.pivot 3 (.pivot 2 (.leaf 77) (.pivot 16 (.leaf 27) (.leaf 82))) (.leaf 3)) (.leaf 83)) (.leaf 20))))) (.pivot 16 (.pivot 2 (.pivot 15 (.pivot 11 (.leaf 94) (.pivot 8 (.pivot 1 (.leaf 71) (.pivot 3 (.leaf 111) (.pivot 17 (.leaf 37) (.leaf 26)))) (.pivot 17 (.pivot 3 (.leaf 66) (.leaf 3)) (.leaf 83)))) (.pivot 1 (.pivot 11 (.leaf 16) (.pivot 8 (.pivot 3 (.leaf 28) (.pivot 17 (.leaf 206) (.leaf 26))) (.pivot 17 (.pivot 3 (.leaf 66) (.leaf 3)) (.leaf 83)))) (.leaf 20))) (.leaf 5)) (.leaf 19))) (.pivot 10 (.pivot 1 (.pivot 7 (.pivot 8 (.pivot 15 (.pivot 2 (.leaf 1) (.pivot 16 (.leaf 27) (.leaf 82))) (.pivot 2 (.leaf 1) (.pivot 11 (.pivot 3 (.leaf 28) (.pivot 16 (.pivot 17 (.leaf 25) (.leaf 26)) (.leaf 82))) (.leaf 53)))) (.pivot 17 (.pivot 3 (.pivot 15 (.leaf 34) (.pivot 11 (.pivot 2 (.leaf 1) (.pivot 16 (.leaf 39) (.leaf 82))) (.leaf 53))) (.leaf 3)) (.leaf 83))) (.pivot 2 (.pivot 16 (.pivot 15 (.leaf 71) (.pivot 11 (.pivot 3 (.pivot 8 (.leaf 28) (.pivot 17 (.leaf 66) (.leaf 83))) (.pivot 8 (.pivot 17 (.leaf 206) (.leaf 26)) (.leaf 3))) (.leaf 53))) (.leaf 19)) (.leaf 5))) (.pivot 11 (.pivot 15 (.pivot 7 (.pivot 16 (.leaf 27) (.pivot 2 (.pivot 8 (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 37) (.leaf 26))) (.pivot 17 (.pivot 3 (.leaf 77) (.leaf 3)) (.leaf 83))) (.leaf 82))) (.pivot 2 (.pivot 16 (.pivot 8 (.pivot 3 (.leaf 111) (.pivot 17 (.leaf 37) (.leaf 26))) (.pivot 17 (.pivot 3 (.leaf 66) (.leaf 3)) (.leaf 83))) (.leaf 19)) (.leaf 5))) (.leaf 20)) (.leaf 125))) (.leaf 46))) (.leaf 116))) (.pivot 1 (.pivot 15 (.pivot 18 (.pivot 11 (.pivot 12 (.leaf 53) (.pivot 4 (.leaf 44) (.pivot 10 (.pivot 3 (.pivot 2 (.pivot 17 (.leaf 34) (.pivot 8 (.pivot 7 (.leaf 2) (.pivot 16 (.leaf 71) (.leaf 19))) (.leaf 83))) (.pivot 7 (.pivot 16 (.pivot 8 (.leaf 154) (.pivot 17 (.leaf 34) (.leaf 83))) (.leaf 82)) (.leaf 5))) (.pivot 2 (.pivot 8 (.pivot 16 (.leaf 71) (.pivot 7 (.pivot 17 (.leaf 130) (.leaf 26)) (.leaf 19))) (.leaf 3)) (.pivot 7 (.pivot 16 (.pivot 8 (.pivot 17 (.leaf 25) (.leaf 26)) (.leaf 3)) (.leaf 82)) (.leaf 5)))) (.leaf 56)))) (.pivot 4 (.leaf 44) (.pivot 12 (.pivot 16 (.pivot 17 (.pivot 3 (.leaf 34) (.pivot 8 (.pivot 7 (.leaf 25) (.pivot 2 (.leaf 71) (.leaf 5))) (.leaf 3))) (.pivot 8 (.pivot 2 (.leaf 71) (.pivot 7 (.pivot 3 (.leaf 154) (.leaf 26)) (.leaf 5))) (.leaf 83))) (.pivot 7 (.pivot 8 (.pivot 2 (.pivot 17 (.leaf 130) (.pivot 3 (.leaf 2) (.leaf 26))) (.leaf 82)) (.pivot 3 (.pivot 17 (.leaf 34) (.leaf 83)) (.leaf 3))) (.leaf 19))) (.leaf 65)))) (.pivot 12 (.pivot 4 (.pivot 11 (.leaf 16) (.pivot 7 (.pivot 8 (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 17 (.leaf 130) (.leaf 26))) (.pivot 16 (.pivot 3 (.leaf 154) (.pivot 17 (.leaf 25) (.leaf 26))) (.leaf 82))) (.pivot 17 (.pivot 3 (.leaf 34) (.leaf 3)) (.leaf 83))) (.pivot 16 (.pivot 2 (.leaf 71) (.leaf 5)) (.leaf 19)))) (.leaf 116)) (.pivot 10 (.pivot 11 (.pivot 4 (.pivot 2 (.pivot 3 (.pivot 17 (.leaf 34) (.pivot 8 (.pivot 7 (.leaf 2) (.pivot 16 (.leaf 71) (.leaf 19))) (.leaf 83))) (.pivot 16 (.leaf 71) (.pivot 7 (.pivot 8 (.pivot 17 (.leaf 130) (.leaf 26)) (.leaf 3)) (.leaf 19)))) (.pivot 7 (.pivot 16 (.pivot 3 (.pivot 8 (.leaf 154) (.pivot 17 (.leaf 34) (.leaf 83))) (.pivot 8 (.pivot 17 (.leaf 25) (.leaf 26)) (.leaf 3))) (.leaf 82)) (.leaf 5))) (.leaf 116)) (.leaf 142)) (.leaf 46)))) (.leaf 48)) (.leaf 0))) 0 16417 (by decide +kernel)
theorem forces_008208 : MaskForcesClause (m := 20) fixedMasks 0 16385 := by
  exact mask_tree_join 5 forces_008209 forces_009572

#print axioms forces_008210
#print axioms forces_009081
#print axioms forces_008209
#print axioms forces_009572
#print axioms forces_008208

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_005074 : MaskForcesClause (m := 20) fixedMasks 0 16384 := by
  exact mask_tree_join 0 forces_005075 forces_008208
theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 14 forces_000001 forces_005074

#print axioms forces_005074
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1408, 1408, 1728, 1856, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 257, 258, 260, 264, 288, 513, 514, 592, 608, 1025, 1026, 1028, 1032, 1104, 1120]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [132], [80, 544, 576, 1056, 1088], [257], [513], [260], [258], [136], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨13080, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨12849, ⟨[(4,6), (5,6), (0,7), (4,7), (0,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨12882, ⟨[(4,6), (5,6), (1,7), (4,7), (1,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨15922, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (5,8), (0,9), (1,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨13856, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨270996, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9760, ⟨[(0,8), (5,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨52224, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨6356, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨272596, ⟨[(4,6), (5,6), (2,7), (4,7), (1,8), (2,8), (1,9), (5,9)], [132]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6162, ⟨[(1,7), (4,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨272402, ⟨[(4,6), (5,6), (1,7), (4,7), (1,9), (5,9)], [130]⟩⟩,
  .edge ⟨321553, ⟨[(4,6), (5,6), (0,7), (4,7), (1,9), (5,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨82080, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨55313, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨60169, ⟨[(0,7), (3,7), (3,8), (5,8), (1,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨109184, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82313, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨196992, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨147465, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨98496, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨330, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨398624, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨398442, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨300128, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10816, ⟨[(1,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨82115, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨163850, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨300330, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨393240, ⟨[(3,7), (4,7), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨164160, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨295256, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [136]⟩⟩,
  .edge ⟨196810, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12948, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨95872, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨3075, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨202968, ⟨[(3,7), (4,7), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨294930, ⟨[(1,7), (4,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨300035, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨283648, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨196777, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49248, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨295025, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨87060, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨152600, ⟨[(3,7), (4,7), (0,9), (4,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨10886, ⟨[(1,7), (2,7), (2,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨301056, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨91776, ⟨[(2,8), (5,8), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨150538, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5137, ⟨[(0,7), (4,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨163945, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨98405, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨152980, ⟨[(2,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨87448, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨85386, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨353688, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (3,8), (0,9), (5,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨787224, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨563200, ⟨[(4,6), (5,6), (1,9), (4,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨6257, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨196620, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨211594, ⟨[(4,6), (5,6), (1,7), (3,7), (2,8), (5,8), (1,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨399370, ⟨[(1,7), (3,7), (1,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨334016, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨101381, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨399564, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (4,9), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨852517, ⟨[(4,6), (5,6), (0,7), (2,7), (0,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨336901, ⟨[(4,6), (5,6), (0,7), (2,7), (0,9), (5,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨786993, ⟨[(4,6), (5,6), (0,7), (4,7), (0,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨271377, ⟨[(4,6), (5,6), (0,7), (4,7), (0,9), (5,9)], [129]⟩⟩,
  .edge ⟨164044, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨332805, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨398345, ⟨[(0,7), (3,7), (0,9), (4,9), (3,10), (4,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196901, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨327700, ⟨[(2,7), (4,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨81925, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨147744, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨271540, ⟨[(4,6), (5,6), (2,7), (4,7), (0,8), (2,8), (0,9), (5,9)], [132]⟩⟩,
  .edge ⟨787092, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨162563, ⟨[(4,6), (5,6), (0,7), (1,7), (3,8), (5,8), (1,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨546819, ⟨[(4,6), (5,6), (0,7), (1,7), (1,9), (4,9), (0,10), (5,10)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨320724, ⟨[(4,6), (5,6), (2,7), (4,7), (1,8), (2,8), (0,9), (5,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨14883, ⟨[(4,6), (5,6), (0,7), (1,7), (0,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨661795, ⟨[(4,6), (5,6), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9), (3,10), (5,10)], [129]⟩⟩,
  .edge ⟨271474, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (1,8), (0,9), (5,9)], [130]⟩⟩,
  .edge ⟨787026, ⟨[(4,6), (5,6), (1,7), (4,7), (1,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨178944, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨104468, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨164131, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403747, ⟨[(4,6), (5,6), (0,7), (1,7), (0,8), (3,8), (1,9), (5,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨54484, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨393521, ⟨[(0,7), (4,7), (0,8), (3,8), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨399651, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨54616, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨333830, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨660768, ⟨[(4,6), (5,6), (0,8), (3,8), (0,9), (4,9), (3,10), (5,10)], [257]⟩⟩,
  .edge ⟨85184, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353490, ⟨[(4,6), (5,6), (1,7), (4,7), (1,8), (2,8), (0,9), (5,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨170289, ⟨[(0,7), (4,7), (0,8), (3,8), (1,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨87250, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨167200, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨272728, ⟨[(4,6), (5,6), (3,7), (4,7), (1,8), (3,8), (1,9), (5,9)], [136]⟩⟩,
  .edge ⟨562179, ⟨[(4,6), (5,6), (0,7), (1,7), (0,9), (4,9), (1,10), (5,10)], [129]⟩⟩,
  .edge ⟨6488, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [136]⟩⟩,
  .edge ⟨98636, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147845, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨161536, ⟨[(4,6), (5,6), (3,8), (5,8), (0,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨545792, ⟨[(4,6), (5,6), (0,9), (4,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨5300, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨278545, ⟨[(0,7), (4,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨103540, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨5432, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [136]⟩⟩,
  .edge ⟨327857, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨169080, ⟨[(3,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨852608, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨287744, ⟨[(4,6), (5,6), (0,9), (5,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨337056, ⟨[(4,6), (5,6), (0,8), (2,8), (0,9), (5,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨15114, ⟨[(4,6), (5,6), (1,7), (3,7), (3,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨284675, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨661514, ⟨[(4,6), (5,6), (1,7), (3,7), (1,9), (4,9), (3,10), (5,10)], [130]⟩⟩,
  .edge ⟨333987, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨660489, ⟨[(4,6), (5,6), (0,7), (3,7), (0,9), (4,9), (3,10), (5,10)], [129]⟩⟩,
  .edge ⟨14089, ⟨[(4,6), (5,6), (0,7), (3,7), (3,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨164230, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨436628, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (3,8), (1,9), (5,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨13891, ⟨[(4,6), (5,6), (0,7), (1,7), (1,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨3238, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨167084, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨544785, ⟨[(4,6), (5,6), (0,7), (4,7), (0,10), (5,10)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨300198, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨3401, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨551241, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (5,9), (0,10), (5,10)], [129]⟩⟩,
  .edge ⟨98467, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨85324, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨334156, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨284768, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨285001, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49318, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨399680, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨147628, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨101536, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨11018, ⟨[(1,7), (3,7), (3,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨398725, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨49450, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨3370, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333193, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨332960, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨98698, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨333925, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨399465, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨82220, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨284869, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨803461, ⟨[(4,6), (5,6), (0,7), (2,7), (2,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨288965, ⟨[(4,6), (5,6), (0,7), (2,7), (1,8), (2,8), (1,9), (5,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨3269, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨88273, ⟨[(0,7), (4,7), (1,8), (2,8), (1,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨338112, ⟨[(4,6), (5,6), (1,8), (2,8), (1,9), (5,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨199881, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨918156, ⟨[(4,6), (5,6), (2,7), (3,7), (2,8), (5,8), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨403660, ⟨[(4,6), (5,6), (2,7), (3,7), (1,8), (2,8), (1,9), (5,9), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨918272, ⟨[(4,6), (5,6), (3,8), (5,8), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403776, ⟨[(4,6), (5,6), (1,8), (3,8), (1,9), (5,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨393620, ⟨[(2,7), (4,7), (2,8), (3,8), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨393554, ⟨[(1,7), (4,7), (1,8), (3,8), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨150848, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨150918, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨147779, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨278708, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨803360, ⟨[(4,6), (5,6), (0,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278642, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨278840, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [136]⟩⟩,
  .edge ⟨803395, ⟨[(4,6), (5,6), (0,7), (1,7), (1,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨103602, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨201912, ⟨[(3,7), (4,7), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨166921, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨5234, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨567296, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332995, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨147562, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨101769, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨64032, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨170008, ⟨[(3,7), (4,7), (1,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨55608, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨178729, ⟨[(4,6), (5,6), (0,7), (3,7), (0,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨153720, ⟨[(3,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [136]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨546912, ⟨[(4,6), (5,6), (0,8), (1,8), (1,9), (4,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨55476, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨398659, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨530185, ⟨[(4,6), (5,6), (0,7), (3,7), (3,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨551078, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (5,9), (0,10), (5,10)], [130]⟩⟩,
  .edge ⟨300361, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨49481, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨918090, ⟨[(4,6), (5,6), (1,7), (3,7), (1,8), (5,8), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨150732, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨399750, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨84998, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨328088, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [136]⟩⟩,
  .edge ⟨334218, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨54290, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨196934, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨199974, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49349, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨62033, ⟨[(4,6), (5,6), (0,7), (4,7), (1,8), (5,8), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨199850, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨101676, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨82022, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨544882, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (1,8), (0,10), (5,10)], [130]⟩⟩,
  .edge ⟨167301, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨332902, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨398508, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (4,9), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨333100, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨202036, ⟨[(2,7), (4,7), (0,8), (3,8), (0,9), (4,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨203092, ⟨[(2,7), (4,7), (1,8), (3,8), (1,9), (4,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨88180, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨153937, ⟨[(0,7), (4,7), (1,8), (3,8), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨200005, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨284838, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨162346, ⟨[(4,6), (5,6), (1,7), (3,7), (0,8), (5,8), (1,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨13957, ⟨[(4,6), (5,6), (0,7), (2,7), (2,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨530053, ⟨[(4,6), (5,6), (0,7), (2,7), (2,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨665610, ⟨[(1,7), (3,7), (1,9), (5,9), (3,10), (5,10)], [130]⟩⟩,
  .edge ⟨300229, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨547114, ⟨[(4,6), (5,6), (1,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (5,10)], [130]⟩⟩,
  .edge ⟨557632, ⟨[(1,8), (5,8), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨566469, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (5,9), (1,10), (5,10)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨599045, ⟨[(0,7), (2,7), (0,9), (5,9), (2,10), (5,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BPSdAeVBAJCLAClNAAGDAAAAAAIfAABgABQlAAzZAAMVAABcAAOXAAEcAAQJAADoAAgFAATPAAAKAAVhAACkAAbHAAYRAAAGAAajAAA0AAAyAAfRAAejAACmAABEAAE0AAqHAAphAAkPAAAmAAmRAAAGAAojAAA0AAEEAACOAAyjAAtRAACmAAxPAAwhAAAmAACOAAAEAABEAA1JAADoABPXAA8PAA5hAAAmAA7FAAAKAACOABCRAA_jAACmABBHAAAGAABEABKFABFhAACkABJHABIjAAA0AAAyAAE0ABOHABNjAAA0AAEEAAAEAAAgAB4XAB3JABUZAACCABkhABXPAAAmABdRABaHAAAGABcjAACmAABEABfFAACkABjjABiHAAA0AAAEAAEEABujABnRAACmABtFABqPAAAKABsHAAA0AAE0AACOAB2HABxRAAAGAB1PAB0FAAAKAACOAAAyAABEAABYACkZACjJAB8VAABwACQHACHFACAPAAAKACChAACkACERAAAGACGjAAA0AAAyACJRAAAGACPhACMPAAAmACOjAAA0AAEEAACOACaFACTPAAAKACVhAACkACZRACYjAACmAABEAAE0ACijACdRAACmAChPACghAAAmAACOAAAEAABEAABYAABqAFplACoJAADoAECZACrVAABcADPDACuXAAD6ACwfAAAoADAPACzFAAAKAC1hAAAmAC7RAC4jAACmAC6HAAAGAACEAC_HAC-jAAA0AABKAADeADOhADDFAACkADJRADGjAACmADIHAAAGAACaADNHADMjAAA0AABKAAAEAAA2ADjPADSFAAAKADUhAAAmADifADXXAABqADdHADaRAAAGADcjAAA0AAGcADhRADgjAACmAACEAAA4AACOADxRADmjAACmADoHAAAGADwfADrXAABqADvFADuhAACkAABOAAACAABEAD9fAD8FAD1XAABqAD7HAD4hAACkAD6jAAA0AAAyAAA4AAACAEBFAEAhAACkAAA2AAACAEmPAEFhAAAmAEHFAAAKAEXfAEKDAAAoAEWXAERRAEOjAACmAEQHAAAGAACEAEVHAEUjAAA0AAGcAAA4AAAgAElXAEeRAEbjAACmAEdHAAAGAACEAEkDAEjHAEijAAA0AABKAADeAACOAAC8AFGRAE9XAE0DAErfAAAoAEtjAACmAEvHAAAGAEzFAEyhAACkAAA2AACaAE8FAE3hAACkAE5jAACmAE7HAAAGAABOAAACAFFFAFAhAACkAFEfAFDDAAAoAAAgAAA2AAAcAFeXAFTfAFKDAAAoAFSFAFNhAACkAFRHAFQjAAA0AAAyAAA4AAACAFdhAFWFAACkAFcDAFbHAFajAAA0AABKAAAEAAACAAA2AFoHAFnFAFihAACkAFmfAFlDAAAoAAAgAAA2AAAcAADcAG7RAFsHAAAGAFujAACmAGWDAFxfAAAoAGBXAF4FAF1PAAAKAF3hAACkAAA2AGAJAF7ZAAAgAF_PAF-hAAAmAACEAACaAABIAGPPAGOZAGFFAAAKAGNJAGInAAEOAGMTAGLbAAAMAAFuAAHMAABIAABqAGVZAGUFAGThAACkAAA2AACaAABqAG6JAGrZAGeFAGbPAAAKAGdhAACkAABOAGqPAGpfAGiXAAAqAGknAAEOAGoTAGnbAAAMAAHGAAGOAABEAAACAG5XAG4fAGzhAGwPAAAmAGyFAACkAAACAG3PAG2FAAAKAACEAABOAABEAACIAABIAH7PAHifAG_DAAAoAHRXAHChAAAmAHMJAHFZAAAqAHLHAHIjAAA0AHKFAAAKAAGcAAA4AHQjAHPHAAA0AAA4AAFUAHhHAHUjAAA0AHgJAHfZAHYFAAAKAHebAHbTAAAMAHdnAAEOAAFOAAFQAAEiAAFUAAA4AH6jAHlHAAA0AH5JAHyZAHpFAAAKAHxDAHsVAABwAHuXAAAgAHwhAAAmAADeAAA4AH4XAH1FAAAKAH3hAAAmAADeAABqAABMAABKAIhjAH-HAAA0AIUJAITDAIKZAIDXAAAgAIFfAAAoAIJhAIIFAACkAAAEAAA2AIMfAAAoAISXAIRhAIQFAACkAAAEAAA2AABqAAA4AIaXAIZfAIYDAAAoAAA4AABMAIghAIfDAIeFAACkAAAEAAA4AAGWAIvXAIufAIlDAAAoAItJAIoZAAAqAIshAIrFAACkAAACAAAyAAFUAABKAJBZAI6JAI5hAI0FAACkAI4DAI3fAAAoAABKAAACAAAyAJAFAI_DAI-hAACkAAAyAAFUAAFSAAEiAQuVAMFZAJGlAABcAJIJAABwAKWDAJLXAABUAJNfAAAoAJrNAJUPAJRhAABCAJTFAAACAACiAJejAJXHAAA0AJZRAAFaAJdFAJchAACkAAGWAAAEAJmFAJhhAACkAJlRAJkHAAA4AABIAAAyAJqRAJpHAAA4AABIAAFSAJ_HAJunAADkAJ-bAJ9TAJ4hAJzPAABSAJ1jAAA0AJ3RAAECAABKAJ6RAAECAJ8jAAA0AABKAAHMAAFuAKVRAKIPAKHjAKEFAADgAKGhAAAyAACiAABIAKUhAKLFAACkAKTbAKSjAKPTAADiAKRnAADkAACqAABIAAAeAAA2AABMALSHAK1FAKajAAA0AKqRAKpfAKeXAAAaAKgPAAAEAKiNAAGMAKobAKlnAADkAKnTAAECAAC4AAAiAABYAK0fAKtXAAAaAKzNAKwPAAGgAKyhAACkAAAyAAFUAABYALRfAK4XAAAaALGNAK7RAAGMAK9nAADkALBPALAhAAA2AACiALFTALEjAAA0AAFSAACqALQbALJjAAA0ALPRALMTAAECALOnAADkAAC4AAFUAAAiAABYAMEfALVXAAAaALrNALiFALZPAAGgALbnAADkALhjALeRAABKALghAACkAAGWAABIALqjALlRAABKALpPALohAAA2AACiAAAEAABIAMDbAL4FALvnAADkAL3TALyPAAHCAL2RAL1jAADiAABIAAA4AAC4AMCjAMBPAMAhAL9TAABSAL_RAAAyAAA4AACiAAACAABIAAAiAABYAOTXAMIfAAAaAMKDAABUANKNAMjFAMOPAAFCAMQhAACkAMeRAMZlAMUbAAD0AMWjAAFWAMYHAAESAABEAMbHAAESAMdjAAFWAABEAMiHAMhjAAA0AAAyAAE0AM5HAMwlAMnRAAESAMpbAAD0AMrjAAA0AMvPAMuhAADOAACOAAEEAM4hAMzPAADOAM1RAAESAM3jAAA0AAEEAACOANJhAM8PAADOANElAM_bAAD0ANDRANCjAAFWAABEAAAEANIjANHRAAFWAAAEAABEAACOANwFANdlANOhAACkANcPANRJAADoANXHANUjAAA0ANWRAAAEAABKANbRANajAADgAABEAAA4AAA2ANnHANghAACkANijAAA0ANmRANlPAAAEAAA2AABKANvRANujANrhAACkANtPAADgAAA2AABEAAA4AOEHAN7lAN0jAAA0AN6PAN5hAN4RAAAwAABKAACOAAACAODPAOChAN_RAAAwAOBjAAA0AABKAACOAAACAOSRAORjAOMlAOLPAOKhAAAyAACOAAACAOQhAOPPAAAyAAACAACOAABEAAA4APZlAOWJAADoAPYDAOZfAAAoAPHNAOuhAOdFAACkAOfPAABCAOnHAOmnAOjTAAFkAOlbAAD0AABQAACAAOpbAAD0AOtnAOsTAAFkAABQAACAAO8jAO7nAOyTAAFkAO6FAO1RAAFaAO3bAAD0AO5HAAA0AAAIAAC8AACAAPGFAO_PAAACAPBbAAD0APFnAPETAAFkAAAuAACAAAC8APJbAAD0APXTAPWnAPRFAPOPAAE-APQhAACkAAA2APVhAPUPAADyAAAcAAC8AACAAABAAAAgAQtfAPcDAAAoAQENAPzHAPoFAPhPAAGgAPjhAACkAPlRAAGMAPnjAAA0AAAyAPyhAPrPAAA2APxJAPuRAAGMAPwjAAA0AAGSAAAgAADKAQDjAP2RAABKAP8PAP5FAAGgAP7hAAA2AADKAQCJAQBFAQAhAACkAAGYAAAEAAAgAACIAQaHAQPFAQIhAACkAQOPAQLRAAAEAQNjAAA0AAEiAACKAQZJAQYPAQTjAAA0AQXRAQWhAAAwAADKAAEiAAACAAAgAQsjAQrJAQkhAQjRAQgFAACkAQiPAAAyAAACAAA4AQqPAQpRAQoFAADgAADKAAA4AACKAAAgAACIAABqAXuZAVTXASMDAQzlAAD6AQ1JAAAgARbHAQ4jAAA0AQ6fAAAoARORARBPAQ-FAAAEARAhAAAwAACiARJbARETAAD4ARGnAACuARINAAA4AAHMARNFARMhAACkAAD2AACoARWPARVNARSFAAACARUhAABCAACiAABKARahARZFAACkAAFSAAAyARzFARefAAAoARqNARhPAAACARjhAACkARpRARobARnjAAFaAABIAAD2AAGWARyRARthAACkARxPARwjAADgAABIAAA2AABMAR_PAR2fAAAoAR-hAR5NAABCAR9RAR8jAAAyAABIAABMAACiASLRASKbASJjASEfAAAoASGTAACsASInAACuAACqAABIAACoAAAEATEfASPJAAAqASxNASSlAABqASYPASVFAAGgASXhAAA2AACiASsbASbnAACAASlRASeTAABAASkFAShHAAGMASjhAACkAADyAACqASnTAABAASrFASqhAACkAADyAACqASwFASvhAACkAAD2AACoASzlAABqATDbAS2nAACAATCTAS9RAS6HAAAsAS8jAAC6AABIATBjATAHAAA0AAA4AAFUAAC4AAC2AUUNATplATIJAADoATaFATLPAAE8ATTHATORAAEeATQhAACkATSjAAA0AAAyATZjATWRAAEiATYhAACkAAE0AABEATohATdPAACKATjRATgjAAEiATiHAAEeAABEATnHATmjAAA0AAEEAAAEAACOAUTJAT-hAT1jATuRAAG6ATwFAACkATyHAAA0AT0PAAFEAAAEAT3PAAFEAT9HAT6RAADcAT8FAACkAAEEAABEAUIHAUBRAADcAUFPAUEFAAAcAACOAUHjAAA0AAAyAUSFAULPAAAcAURRAUQbAUPjAAG6AABEAAD2AAE0AACOAABYAVEHAUtJAUkFAUZhAACkAUjPAUcjAAA0AUgTAUfRAAAEAABKAUiRAAAEAABKAAA2AUmjAAA0AUsRAUrPAUqhAAAwAACOAAACAABKAU5FAUwjAAA0AU4lAUzhAACkAU3PAU2RAAAEAABKAAA2AABYAVDlAVCPAVBhAU-RAAAwAVAjAAA0AABKAACOAAACAABYAVSjAVRRAVMPAVJFAADgAVLhAAAyAACOAVQhAVPFAACkAAACAAA2AAA4AABEAXtNAWIfAVXDAAAoAV1HAViFAVbPAAGgAVdhAACkAVfRAAGMAVhjAAA0AAAyAVsJAVlRAAGMAVnjAAA0AVrPAVqhAAA2AAGeAAEKAV0PAVvhAAA2AVxRAAGMAVzjAAA0AAGeAAEKAV_PAV4FAAGgAV-RAV7jAABKAV9hAAA2AACEAAEuAWHFAWChAACkAWGRAWFjAABKAAGkAAEuAAEKAW0DAWdPAWURAWNjAAFaAWPHAAA4AWRFAAACAWThAABCAACEAWWFAAACAWYhAABCAWcjAWbHAAA0AAGmAADWAWzhAWmjAWhFAACkAWjHAAA0AWlRAAFaAAAEAWoFAACkAWuJAWtHAWsRAAA4AADWAAEMAWyRAWxHAAA4AAEMAADWAAEmAXUFAXFHAW4hAACkAXEPAW_JAW8jAAA0AW-RAAAEAADWAXBjAAA0AXDRAAAEAADWAAEmAXHhAACkAXTPAXOJAXNRAXMjAADgAABEAAEuAXSjAXRRAADgAAEuAABEAAEmAXsPAXlHAXeJAXZjAAA0AXdRAXchAAAwAACOAADWAXkhAXhRAAAwAXjjAAA0AADWAACOAXrjAXqRAXphAAAyAACOAAEuAABEAAEKAAAQAbwlAXxJAADoAalNAYyDAX1fAAAoAYJPAYARAX5jAAFaAX7FAAACAX9hAABCAX_HAAA4AACEAYCFAAACAYEhAABCAYIjAYHHAAA0AADsAAG0AYhRAYMjAAFaAYeXAYVTAYQHAAA4AYUFAYThAACkAAFoAADmAYdbAYYHAAA4AYcFAYbhAACkAAFoAADmAAAUAYgHAAA4AAF4AYxHAYkjAAA0AYwXAYvFAYqTAYphAACkAAAyAYubAYthAACkAAAyAAAUAADmAADWAADsAakXAZ3PAZGbAY3FAAFAAY5hAAFGAY_jAY8RAAFQAY-HAAA0AADsAZFHAZERAZDfAAGMAACOAAG0AACEAZ2TAZXFAZQHAZLjAAA0AZNRAAAEAZPnAAE-AADMAZSfAAGgAZWRAZVjAADgAABEAADsAZnhAZgRAZbfAAA2AZdjAAAyAZfHAAAwAABEAZinAADyAZmHAZljAAA0AADMAADsAZvjAZufAZrRAABKAZtHAAA0AADsAACOAZ1HAZ0RAZzfAAGMAACOAAG0AACEAAAUAabRAaKbAaDfAZ8HAAGMAZ-jAABKAaCFAaBhAACkAAFoAADmAaFjAAFQAaJhAaIFAACkAADmAAFmAaaTAaVfAaOjAABKAaUFAaRHAAGMAaThAACkAAFoAADmAaZhAaYFAACkAADmAAFmAAAUAajFAaiHAafhAACkAahjAAA0AAAyAADsAADmAAAgAbvXAbuDAapfAAAoAbNjAa-FAatHAAA0Aa1TAayPAaxRAADgAADsAa0hAACkAAA2Aa9bAa8RAa5PAADgAa7hAACkAAA2AADsAAAUAbAHAAA0AbMRAbLPAbGTAbFhAAAyAADqAbKbAbJhAAAyAADqAAAUAADmAADsAbtRAbgFAbXTAbUPAbTHAAAEAADwAbWhAACkAAA2AbfHAbaPAAAEAbebAbdhAACkAAA2AAAUAADwAbsPAbrHAbmTAblhAAAwAADqAbqbAbphAAAwAADqAAAUAADwAADmAABKAAFsAAAQAdYfAbzDAAAoAcpNAcUPAcBRAb4HAAGMAb6jAABKAcAXAb9hAAA2Ab_FAAGgAACEAACIAcTjAcEHAAA0AcSXAcLTAcIhAAA2AcKFAAGgAAGyAcRbAcOFAAGgAcQhAAA2AAGyAAAUAAEuAAA6AcgRAcZFAcYhAACkAAEyAcfJAccHAAGMAcejAABKAAGwAADmAcojAcjHAAA0AcnFAcmhAACkAAEyAAAEAAA6AdXXAdWJAc_jAc2hAcvHAAA0AcxFAACkAc1PAc0RAAAyAAA4AAACAc-PAc5HAAA0Ac9FAc8RAADgAAA4AAGuAAEyAdVRAdUHAdPPAdIbAdFhAAAwAdHFAAAEAAGuAdKFAAAEAdOTAdNhAAAwAAGuAAAUAdThAdSFAACkAAACAAEyAAA8AAA6AAFsAAAQAeUXAeTNAd-PAdzRAdmDAdfHAAA4AdhFAAACAdjhAABCAdljAAFaAACEAdsHAdpFAAAEAdrhAAAwAACOAdyjAdvFAADgAdxhAAAyAACOAABEAd9jAd2HAAA0Ad8DAd5FAAACAd7hAABCAAGyAABGAAA6AeShAeBFAACkAeRJAeKjAeFHAAA0AeJDAeIRAAFaAAAEAAEQAeQRAePHAeODAAA4AAEQAAGwAAA6AADmAAEyAAA-AABqA1_LApGVAjhZAfGXAebNAAAQAedfAAAaAe1DAekHAehjAABuAejRAAEuAABKAemlAABcAesFAepPAAEKAerhAAGUAAA2AeyRAevjAACmAexJAAAgAABIAe0JAAAgAABMAe3lAABcAe_RAe6jAACmAe-HAe9JAADsAABYAABEAfFjAfEHAfDJAABmAABYAAA4AABKAfIlAABcAhaJAf5NAfMDAAFsAfOfAABgAfmjAfRRAACmAfXPAfUhAAAmAfWFAADmAACOAfZHAABmAfhbAfcTAAAUAfghAffFAABkAAAEAAE0AflhAfkFAABkAAAEAAE0AfwhAfpPAAAmAfvHAfsRAADsAfuFAABkAAEEAABEAf4HAfzRAADsAf3PAf2FAADmAACOAAAyAABEAgjPAgERAf9jAACmAf_HAADsAgBhAAAmAgDFAADmAACEAgYbAgHTAAAUAgJFAADmAgLhAAAmAgTjAgOHAABmAgSfAgRDAAGaAAA4AADeAgXfAgWDAAGaAAGcAABKAgijAgbHAABmAghDAgefAAGaAggnAADkAAFuAAA4AAFQAg3RAgmjAACmAgoHAADsAgybAgrTAAAUAgtnAADkAgxDAgwfAAGaAAHMAAGOAg2FAg1hAABkAAFGAAFMAhPbAg6TAAAUAhGjAg9HAABmAhFDAhAfAAGaAhEhAhDFAABkAAAEAAA2AAA4AhOfAhJDAAGaAhNhAhMFAABkAAACAAAyAABKAhZjAhYhAhTFAABkAhXDAhWHAABmAAAEAAACAAFGAAFQAicbAhdTAAAUAhfnAADkAh9RAhijAACmAh8HAhxDAhqFAhnfAAEsAhpNAAA4AAHMAhwPAhtfAAEsAhvNAAA4AAHMAACqAh3FAh2NAh1fAABgAABYAAC4Ah7NAh6fAABgAABYAAC4AABIAibHAiajAiNDAiGFAiDNAAFyAiFfAABEAAHMAiINAAFyAiMPAiLfAABEAAHMAACqAiVFAiUNAiRPAAEkAiTfAABgAABYAAC4AiZNAiYfAABgAABYAAC4AAFOAAB-Ai2NAiffAABgAi1DAioFAijhAAGoAilPAAACAinnAADkAAFuAisjAirnAADkAAFuAiwPAivhAAAmAACiAi0RAiznAADkAAFuAAEGAAAiAjORAjDPAi6jAACmAjCDAjBHAi-fAAEsAjAnAADkAAFuAABIAAAiAjNFAjMhAjLDAjIHAAE6AjKjAACmAABIAAAiAAFGAAAeAjgHAjZPAjYjAjXDAjUFAAEkAjWhAAAmAACiAAAiAAFQAjfFAjejAjdhAACEAAFGAAFQAAAeAADYAlPXAjkNAAAQAjmfAAAaAkKDAj3PAjqFAAEKAjshAAAmAjyHAjvRAAEuAjxjAABuAABKAj2RAj1jAACmAACEAADeAkBRAj6HAAEuAj8jAACmAkAFAj_hAAGUAAA2AACaAkJjAkEHAABuAkIhAkHFAAGUAAAEAAA2AABKAk8PAkplAkOhAAAmAkoFAkRJAAFcAkdTAkYjAkVHAAEkAkXRAACmAAA4AkcHAkbRAAAEAABKAABEAkjHAkgRAAAEAkibAAD0AAAOAknRAkmbAAD0AAAOAAA4AACOAkzRAkshAAAmAkyFAkvHAAAEAkxjAACmAABEAACOAk7HAk6jAk3hAAAmAk5FAAEkAACOAABKAAA4AlGRAlFFAlEhAlBHAAE6AlDjAACmAABEAAA2AAACAlOHAlNjAlMFAlLhAACEAAA2AAACAABKAAA4AnzlAmiJAlTbAAD0Al_fAlWDAABYAluHAlZRAAFiAllPAlcFAAFcAleNAABgAlkTAlhhAAAmAljjAABIAAGcAABAAlnNAABgAltFAlqhAACiAlsjAABIAAAyAAACAlwNAABgAl-RAlzjAACmAl5PAl4nAl3TAAFeAABAAAD8Al9FAl8hAACiAABOAAACAAA4AmhnAmCTAAFeAmYRAmNPAmGFAAFcAmIHAAFiAmKjAACmAmMhAAAmAACEAmXNAmQDAAFgAmSHAAFiAmWhAmVFAACiAABoAAAuAABAAmcDAmbNAAFgAABAAmgHAmfjAABIAAC6AAD4AACAAmkbAAD0AnSfAmnNAABgAnRDAm-PAmzRAmsFAAEgAmuhAAAmAmwjAACmAmyHAAEsAACEAm9HAm2FAAEgAm8TAm5hAAAmAm7jAABEAAG2AABAAADcAnQFAnHHAnCRAAEsAnEhAACOAnGjAABEAAAyAnPRAnOTAnLjAACmAnNhAACOAABWAABAAADcAAAcAAAgAnynAnVTAAFeAnxDAnwNAnlFAneHAnbhAAGoAndPAAACAAAuAnkRAnhhAAGoAnjPAAACAAAuAAAIAnrHAnqPAnphAAAmAAC8AABQAnvPAnuhAAAmAAC8AABQAABAAAAgAACAApFfAn2NAABgAogDAoLPAoCRAn7FAAEgAn9hAAAmAn_HAAEsAoBjAACmAACEAoKjAoFHAABEAoHhAAAmAoJFAAEgAAEaAAEiAoVRAoUhAoPFAACOAoRHAAEsAoTjAACmAACQAACKAofjAoYHAABEAoeJAodhAocFAACOAAAEAACKAADcAAEiApEJAo1jAosPAolRAACmAorHAoohAAAmAoqFAAEkAADKAAA4Ao0hAozFAowHAACEAoyRAACmAAA4AAACAACKApDHApCRAo9PAo6hAAAmAo8FAAAEAADKApBhApAFAAE6AAACAACKAAEiAACIAAAgAABqAtQNApJfAABgArzDAqiXApzZApOlAAEcApQJAAAgApgHApTjAAFyApVRAAA4ApbFApYPAAACApahAAGoAAAyApfhApePAAAmAAFSAACiApqFApjPAAACAplhAAGoAppRApojAACmAABIAAGWApyhAptPAAAmApxRApwjAACmAABIAAAEAACiAp3lAp2JAAFgAABwAqLFAqCHAp7PAAACAp9RAAA4Ap_jAAFyAqBhAAGoAAAyAqKjAqFRAACmAqHPAAACAqJhAAGoAAEwAACeAqhhAqUHAqPPAAAmAqRRAAA4AqTjAAFyAAEqAqgjAqXPAAAmAqbTAqaRAACmAAAEAqfJAqeRAACmAAAEAABwAACeAACcArGFAqtHAqmjAAFyAqoPAAACAqqRAAA4AqshAAGoAAAyAq7JAqwlAAFgAq6ZAqzPAAACAq1hAAGoAq5RAq4jAACmAAFqAAF0AABqArFZAq-hAAGoArAPAAACArERArDjAACmAAFqAAF0AABwAryhArZjArKHAAFyArMRAACmArQZArPPAAAmAAAEArYnArXlArUTAAFeArWJAAFgAABwAABqAACAArrZArkJArjHAreRAAA4ArgnAAGqAriPAAAmAAGsAAFqArmPAAAmArqRArpHAAA4AAFqAAGsArxHArwlArvJAAFgAABwAABqAAFqAACMAtPXAseZAr3lAAEcAsdJAsMFAsDHAr8PAAAcAr-RAADcAsAhAAG4AsCjAAF-AAAyAsFPAAAcAsHhAAG4AsLRAsKjAACmAABEAAE0AschAsVjAsQHAAF-AsSPAAAmAsURAACmAAAEAsbHAsYRAADcAsaPAAAmAAEEAABEAACOAABYAtOlAtNJAs2FAsjPAAFcAsrHAsmRAAFiAsohAACiAsqjAABIAAAyAs1jAsuRAACmAsyTAsxhAACiAAE0As0hAACiAAE0AABEAtEHAs5RAAFiAtDhAs8PAAAmAtATAs_jAABIAAEEAtCjAABIAAEEAACOAtMjAtHRAACmAtLPAtKhAAAmAACOAAAEAABEAABwAABaAABUA0KXAxnZAu-fAuJDAtWlAABqAtsHAtZRAAEsAtbjAABEAthFAtePAAEgAtghAACOAAAyAtjJAAAgAtrbAtmnAACAAtqPAtpTAAF2AAFOAAFSAACYAt8FAtvJAAAgAtxPAAEgAt7bAt0nAACAAt2TAAF2At6RAt5hAACOAADyAAB-AACYAt-JAAAgAuIhAuBPAAAmAuHbAuEnAACAAuGTAAF2AACqAACYAACiAuLlAABqAu3JAuiFAuXHAuQPAAGCAuSRAAF6AuUhAAC8AuWjAAF4AAAyAuZPAAGCAubnAACAAudhAAC8AuhjAugRAACmAAA4AABOAusRAuljAACmAunHAAF6AurhAuqPAAAmAAACAACEAu2PAuvhAAAmAu1bAu0jAuzHAAF4AAA4AAGcAACUAAACAu5nAACAAu9TAu8bAAF2AACYAAC4AwsDAv5PAvalAvDFAAG-AvTHAvGjAACIAvSRAvJJAAAgAvLhAAAmAvNnAAHKAvRTAvQbAAD4AAHQAAHMAABKAvVhAAAmAvZRAvYjAACmAACEAADeAvsRAvnHAveFAAAEAvkbAvhTAAD4AvjnAAHKAAHMAvmhAAAmAACUAvpJAAAgAvrjAACmAABIAvuJAAAgAv4HAv3jAv2bAvzFAAEkAv1hAAAmAACiAACYAABKAABMAwRRAwGHAv9nAAHKAwFTAwAbAAD4AwEFAwDhAAE6AAA2AAHOAAHMAwIjAACmAwQFAwLJAAAgAwPlAwOhAADKAAA2AABIAACaAwrjAwiHAwVlAACIAwXnAAD8AwhhAwaFAACEAwcJAAAgAwgTAwfbAAHAAACYAACqAAA2AwkJAAAgAwqlAwpFAwohAADKAAA2AAAEAABMAABKAxIRAw_PAwwhAAAmAw-FAw5lAw0JAAFcAw2jAACmAw4HAAAEAABEAw7HAAAEAw9jAACmAABEAACOAxHFAxGhAxDHAAE6AxFjAACmAABEAAA2AAACAxePAxTlAxMhAAAmAxSFAxRHAxQjAAEkAABKAAA4AACOAxdJAxWhAAAmAxcFAxbjAxaHAAEkAAA4AABKAACOAABYAxmFAxlHAxkjAxjhAACEAAA2AABKAAA4AAACAyvlAyuJAyHPAxsFAAFcAx0RAxvHAAFiAxxjAACmAxzhAAAmAACEAx-DAx3fAABYAx5hAAAmAx9HAx8jAABIAABKAADeAyAhAAAmAyGHAyFfAyEjAABIAAGcAACOAAA4AyXHAyKRAAFiAyUfAyNDAABYAyTFAyQhAACiAySjAABIAAAyAAACAyWjAABIAABKAyjDAyafAABYAyeFAydhAACiAAA2AyiRAyhjAACmAACaAAAEAytFAysRAynjAACmAyrfAyqhAACiAABOAABEAAA4AAACAABwAzlDAzUFAzJHAy6PAy1RAAAEAy3fAAEgAy5jAAEkAABKAzCfAy9RAAEsAy_jAABEAzBhAACOAAAyAzIhAzFRAAE6AzHjAACEAABKAAA2AzTjAzMRAACmAzSfAzPPAAEgAzRhAACOAAEwAAGKAACeAzkhAzXPAAAmAzfHAzefAzbRAAEsAzdjAABEAAEqAAHIAzjjAziRAACmAAAEAACeAACcA0JfAz6jAzxhAzqPAAAmAzwFAztHAACEAzvRAACmAAA4AAACAz5FAz0RAACmAz4HAz3PAAEkAAFwAAA4AACcA0IHA0DFA0CRAz_PAAAEA0BhAAE6AAFwAAGEA0HhA0GPAAAmAAACAACcAACeAABaA1IPA0hRA0OjAACmA0YHA0XDA0SfAAEsA0UFAAAEA0WhAAAmAACMAABUA0gDA0ffA0cFAAEgA0ehAAAmAACEAAFqAABUA1HHA02lA0tFA0mJAAFcA0sDA0pfAAEgA0rjAAEkAABKAABUA0vhAAAmA01fA00DA0zjAABEAAG8AABUAACMA1GDA0_fA06FAAEgA08hAAAmA0-jAABEAAG8A1FjA1CFAAEkA1EhAAAmAACMAABKAABUAAESA1-FA1zHA1ilA1XfA1WDA1PJAABYA1RRAAEsA1ThAACOA1VjAABEAAAyAABUA1hhA1aJAACiA1gZA1dRAAE6A1fjAACEAABKAABwAAA2A1yDA1rfA1mhAACOA1oRAAEsA1qjAABEAAAyA1xhA1uRAAE6A1wjAACEAABKAAA2AABUA19RA12jAACmA18DA17fA16hAACOAAFIAAFqAABUAAESAAFCBC5VA6UZA2DlAABcA4lJA3WDA2HXAAAgA2JfAAGaA2zNA2gPA2NhAADUA2PFAAACA2XHA2SnAADkA2URAAA4A2WjAABmAACgA2ZnAADkA2fRA2eTA2dbAAAOAAFuAACSAAAGA2yFA2jhAABkA2rHA2mnAADkA2qTA2pbAAAOAAFuAADyA2tnAADkA2xTA2wbAAAOAAFuAADyAAAKA3HhA2-jA23FAABkA29PA26RAAAyA28HAABmAAAGAAAKA3GRA3FHA3CPAAB4A3EFAABkAAAKAAByAABKA3VPA3UFA3PRA3MHAAAEA3OjAAB2AAByA3TjA3SHAABmAAAGAABKAAB0AAA2A4kNA4BfA3aXAAAaA3uRA3lPA3eFAADCA3ghAAA2A3iHAADIA3kjAABKAACEA3nHAADIA3pjAABKA3tFA3shAABkAABeAAAKA34PA3xFAADCA3zhAAA2A33jA32HAABmAAAGAACgA4AFA3_HA38jAABmA3-hAABkAAAyAAAGAAAKA4VhA4MjA4JPA4GRAAAyA4IHAABmAAAGA4LFAABkAAAKA4URA4THA4QPAAB4A4SFAABkAAAKAABEAAC-A4jPA4iFA4dRA4aHAAAEA4cjAAB2AABEA4hjA4gHAABmAAAGAAC-AACOAAEWAAAAA5lfA4onAADkA5QPA5DRA40hA4tNAAA2A4zDA4wHAAE0A4yjAAAyAABIAAAAA5CFA47DA44jAAEEA46HAAAEAABIA5BNA4-jAABKA5AHAAAEAABIAAAAAACiA5PjA5OHA5HDAABEA5NNA5KhAAA2A5MFAACaAACiAAAAAAAGAADEA5kFA5jhA5UDAACOA5eRA5dNA5YXAAAaA5ajAABKA5cHAADeAABIAAAAA5ijA5hHAACEAAAGAADEAADuAAAKA6TNA6SDA59PA5yRA5rHAAA4A5xjA5uhAAAyA5wFAAACAACiAABIA58jA57HA52XAABuA54hAABOA56FAAACAACiAAAGAADEA6HRA6GhA6FFA6CHAAA4A6EjAAGcAABIAAAKAADuA6RjA6QHA6LnAADkA6PFA6OhAACEAADuAAAKAAAGAADEAABYAABiA8mXA7zNA7IPA6ZhAADOA6ljA6cRAAFWA6kHA6fFAAGQA6hDAABuA6jfAAAaAACOAAAGA6_FA6ybA6plAAD0A6rDAAACA6tfAAAaA6xRA6wHAAAEAABEAAC-A66RA61HAAAEA63fAAAaA65DAAACAABEA68fAAAaA6-DAAACAAC-A7BfAAAaA7HRA7GDA7FHAAA4AACEAACOAACgA7eRA7LjAAFWA7VHA7UFA7PhAAEYA7RfAAAaA7TDAAA4AAEWAAAKA7dhA7cFA7ZfAAAaA7bDAAGUAABEAAAKAABeA7yFA7phA7iDAAGUA7kfAAAaA7ojA7nHAACEAAAGAAC-A7xHA7wjA7tDAABuA7vfAAAaAAEWAAAyAAAGAAAKA71fAAAaA8lDA8GHA75jAABuA8FRA8APA79hAAB6A7_FAAAEAAB0A8EhA8DFAAGUAAAKAAA2AABKA8cFA8RlA8KhAAGUA8QjA8PPA8ORAAFYAAAGAAA2AAByA8bJA8ajA8VhAAGUA8ZPA8YRAAFYAAAGAAA2AAByAABiA8khA8jPA8iRA8hjAAAyAAByAAAGAAAKAAB0AAAABAilA_XJA-CDA8rfAABYA9hNA9GPA87RA8wHAAA4A8yFAAACA80bAAD0A86nA83jAAFUA85TAAC4AAF8AACAA89bAAD0A9FnA9ATAAC4A9EjA9DHAABIAAAGAAC6AACAA9URA9JjAAFUA9LHAAA4A9NbAAD0A9ThA9SnA9RFAACiAAAKAACAAABeA9gHA9XjAABIA9ZbAAD0A9fhA9enA9dFAACiAAAKAACAAAAyAAAGA9jbAAD0A-BnA92jA9vhA9oFAACiA9uPA9rRAAAyA9tHAABIAAAGAAAKA91PA90FA9zTAACqAABAAAB0AAA2A-AHA9_RA98PA97TAAB-AABAA9-TAAB-AABAAABKAAByAACAA-yHA-bFA-GjAABIA-QRA-JPAAAEA-NfA-MNAABMAAAAA-PhAACiAAEWA-afA-TbAAD0A-ZTA-YnA-XNAAHMAAAAAAC0AACyAAC-A-xPA-ohA-fRAAGWA-hbAAD0A-lfA-kNAAA2AAAAA-njAABIAAC-A-wfA-vNA-sRAABMA-ujAABIAACgAAAAAACOAAAKA_WRA_LjA_APA-3bAAD0A-_TA-6nAAFOA--fA-9NAABKAAAAAACAAACyA_KNA_DfAABKA_FbAAD0A_JFA_IhAACiAAEWAAAKAAAAA_VfA_ObAAD0A_UNA_TnA_STAAHMAACyAAD8AAAAAABEAAAGBAhNBAAfA__DA_sPA_dhAAA2A_lHA_gjAABEA_iFAAACA_kRAAA4AACgA_rRA_ojAABKA_qFAAACAACEAAAGA_2RA_vjAABKA_1FA_yHAAA4A_0hAACOAABeAAAKA_-HA_9FA_6jAABEA_8hAACOAAAyAAAKAAAGAAAgBAgDBADbAAD0BAXHBAOFBAHRAAA4BANjBAMnBALTAAGOAAAMAACAAADSBAWTBAVnBASjAAGOBAURAAA4AADSAACAAAAMBAfjBAeRBAdnBAcTAAFOAAAMAACAAAAGAAF4AAAgAACCBCiJBBvDBBufBBJNBA2PBAphAAA2BArFAAACBAxRBAuHAAA4BAwjAABKAACEBA1jBA0HAABEAAAGAACgBBARBA_FBA6hAACOBA8HAAA4BA-jAABKAABeAAAKBBIFBBDhAACOBBHjBBGHAABEAAAGAAAyAAAKBBdhBBUjBBNFAACOBBTPBBQHAABEBBSRAAAyAAAGAAAKBBcRBBXFAACOBBbPBBaHAAE0AAE4AAAKAAEiBBtPBBmjBBlFBBiHAABEBBkRAAEEAAAGAAE2BBsRBBrFBBqHAAAEAAE4AAE2AAEiAACKAABqBCLjBB-hBB9NBB8fBB1PAAA2BB7FBB4HAACEBB6RAABKAAAGAAAKAABqAAAABCKPBCJFBCIfBCHNBCEHAACaBCGRAABKAAAGAAAAAABqAADKAAD-BChRBCgHBCXPBCWfBCVNBCShAAA2BCUFAAAEAADKAAAAAABqBCfhBCeNBCdfBCcFAADeAAAKAABqAAAAAAD-AACIAADGBC4NBC3DBC2fBCxPBCsRBCphAAA2BCrFAAACAACiBCwHBCvjAABEAADEAAAGBC1FBC0hAACOAADuAAAKAABqAAAgAACCBJbZBHmXBFFlBC-fAABqBEQNBDpDBDUHBDDjAACIBDFJAAAgBDNPBDIhAACKBDKFAAACBDMRAAA4AACgBDPRAAA4BDTFBDShAADKAAAyAAAKBDgFBDXJAAAgBDZPAAACBDfRBDcjAAEiBDehAADKAABeAAAGBDoRBDjjAAEiBDnhBDmPAACKAAAKAACEAAAGBD7PBDshAACKBD6FBDvJAAAcBD1jBDyHAACQBD0RAAEiAAAGBD5HBD4RAAAEAAC-AABEAACOBEHRBD-jAAEiBEGHBEFFBECJAADcBEEhAAEaAAEWAAAKAABEBEPhBEOFBENHBEMjAACEAAC-AAAGAAAKAAEWBFEDBEvHBEUjAACIBEuRBEjTBEYbAAD4BEehBEbPAAGYBEdFAADKAAAKBEiFBEhPAAAEAAA2AAB0BEphBEmFAADKBEoPAAGYAAAKBEtFBEsPAAAEAAA2AAB0AABKBE7FBEyJAAAgBE6jBE5RBE2PAAGSBE4hAADKAAA2AAAGAAByBFDhBFCPBFBRBFAjAAAyAAByAAAGAAAKAAB0AAAABGTJBFIDAAAgBGSNBFxfBFaFBFNPAAAcBFPhAAC8BFZbBFSnAACABFWRBFVTAABAAADyBFYTAABAAADyAAD2BFsbBFdnAACABFlRBFgTAABABFkPBFjhAAA2AACSAAAKBFrPBFohAAA2BFqTAABAAACSAAAKBFwhBFvPAAA2AAAKAACUBGBFBF0PAAAcBGAhBF7RBF4HAADcBF6jAAG2AABEBF_jBF-HAACEAAAGAAC-AAEWBGRhBGKRBGFHAADcBGJPBGIjAAAyAABEAAAKBGQjBGPHBGOPAABWAAAKAAAGAAC-AACOAAAABHlbBHCfBGXnAACABHBTBGuRBGjPBGgDBGdHAAD4BGfjAAC6AABIBGiNAABAAAAABGlNAABABGtDBGoHAAD4BGshBGrFAACOAAAKAADuAAAABG4PBGxNAABABG3DBG0hAAAuBG2FAABoAACiAAAABHAjBG_HBG-FBG9hAACEAADuAAAKAAAGAADEAACWBHkNBHjDBHOHBHHRAAA4BHNjBHKnAAD8BHMTAABAAACWAADEBHaPBHRFAAACBHZjBHUTAABABHYRBHXhAAAyAACiAAAGAABIBHiRBHhhBHgFBHfjAAGcAABIAAAKAADuAAAGAABYAABiAACYBJaNBJZDBI6fBITFBHsPAAACBHuhAACOBH6lBH1HBHyRAAA4BH0jAABEAAAyBH5RBH4jAABKAABeAAAGBISJBIHRBH-HAAA4BICTBIBbAAAOAAD2BIGbBIFjAABKAABeAAAYBINTBIMHBILbAAAOAAD2AAAGBIRjBIQHAABEAAAGAAAyAADuBInlBIeHBIXRAAA4BIZjAABEBIdhBIcPAAA2AAAKAACgBImRBIhjAABKBIlhBIkPAAA2AAAKAACEAAAGBIrhBIqPAAA2AAAKBI5JBI4bBIzRBIwHAAA4BIyjAABKAACEBI3jBI2HAABEAAAGAACgAACUAACiBJKPBI9FAAACBJJhBJERBJBHAAA4BJDjAAAyAAFqBJIjBJHHAABOAAAGAADWAACMBJYhBJXFBJSjBJPHAACEBJRRAAGcAAAGBJWRBJVHAAA4AAFqAADWAAAKAAEmAABUAAAQBNJlBNIJBLjDBKkHBKFFBJijAABIBJ4RBJlNAAA4BJxTBJoPAAAEBJwXBJrbAAAiBJtfAABYBJvhAACiAAA2AAAQBJ3bBJ0fAABYBJ2XAAAiAAAQAAAUBJ6fAABYBKEXBJ9bAAAiBKDTBKCNBKBnAAC4AADMAABKAAAUAADWBKHfAABYBKdXBKKbAAAiBKcTBKTNBKOnAAC4BKQRAAA4BKSjAABIAADMBKbhBKaPBKXRAAGWBKZjAABIAABKAAAKAAB0AAAUBKjNBKgRAAA4BKijAABIAADWAAAQBLEFBLDRBK2jBKpNAAFUBKrPAAFSBKtfAABYBK1XBKyTBKxhAACiAAA2BK0bAAAiAAAUAAAQBK4fAABYBLCXBK7bAAAiBLBTBLANBK_nAAC4AAEAAAByAAAUAAFqAAAGBLiRBLVjBLINAAFUBLUPBLTXBLMbAAAiBLSTBLPhAAAyBLRfAABYAAB0AAAUAAAQAAAKBLXfAABYBLhXBLgNBLbbAAAiBLfTBLenAAC4AAEAAAAUAAByAAFqAAAGBNHXBNGNBMZbBMCPBLzRBLqjAAFQBLsHAADYBLyfBLvhAAA2BLxFAAAeAACEAABEBL1FAAAeBL9fBL4hAAA2BL8jBL7HAABIAAAGAACgBMBjBMAHAABIAAAGAAC-BMQRBMLfBMGHAABMBMIjAABKBMKnAAFuAAEABMNHAADYBMPjAAFQAABEBMYHBMTjAABIBMXfBMWnAAFuAADMAAC-AAAGBNFTBMqfBMjRBMeHAABMBMgjAABKBMinAAHMAAEABMlnAAHMBMpjBMoHAABIAAAGAADMBM-jBM1FBMuHAABIBM0RBMxPAAFSBMzhAACiAAEWAAAGBM9hBM8PBM5RAAAyBM7HAABIAAAGAAAKAACOBNERBNDHBNCnAAB-AADaAABEAAC-AAAUAAAAAABUAABwBPRJBO6XBOLhBN0fBNjjBNYNBNRPAAA2BNXFBNUHAACEBNWRAABKAAAGAAAKBNiDBNbHAABEBNhRBNePAAAyBNgFAACOAAAKAAAGAAAABNzRBNyHBNrNBNoPAAA2BNqFAADeAAAKBNxDBNuPAAE0BNwFAACOAAAKAAAAAACeAAA6BOKDBOJNBOAHBN5RAAA4BN_jBN8FAACEBN-PAABOAAAKAAA6BOIjBOHRBOEFAAGcBOGPAAAyAAAKAAAGAACeAAA-AABaBO5FBO4PBOpDBOgHBORRAAAEBOfjBOYbBOVNAAACBOXfAABEAAA-BOaNAAACBOeTBOdfAABEAAA-AAAUAAA6BOoRBOnjBOkNAAACBOmfAAEEAAA-AACeAAAGBO3fBO2NBOxRBOuHAAAEBOwjAABKAACeBO1jBO0HAACaAAAGAAA6AAAAAABaAAEyAACcBPQDBPPNBPOfBPJhBPEjBPBFAACOBPDPAAA2AAAKBPIRBPHHAAA4AACeAAA6BPNFBPMPAAACAAEyAACcAABqAAAQAABUAABwCAQBBonLBbuVBVNZBRglBPZJAABwBPxXBPcDAABUBPeNAAAQBPgfAABqBPmhBPjFAACcBPlPAAEyAAACBPsjBPpRAAA6BPrHAACeAAA4BPwFBPvPAAAKAAA2AACOBQhhBP0FAACcBP2PAAEyBQGDBP5fAABaBP7NAAAABQBRBP-jAAA6BQAHAAAGAACaBQFHBQEjAACeAABKAAAEBQQHBQJRAAAGBQLjAACeBQPNBQOfAAA-AAEEAAACBQgRBQTjAAA6BQbbBQaNBQXTAAAUBQZfAAA-AABEAAACBQfNBQefAAA-AABEAAACAAAEBQ5fBQkDAABaBQmNAAA-BQwHBQpjAACeBQrRAAAGBQvFBQuPAAAKAAAyAAGcBQ4RBQzjAAA6BQ3FBQ2PAAAKAABOAACEAAA4BRLjBQ8RAAA6BQ-HAACeBRGNBRBDAAAABRFPBREFAAAKAACOAAE0BRKPBRJFAAAKAADeAAA2BRXNBRODAAAABRWHBRRRAAAGBRVPBRUFAAAKAACOAAAyAABEBRfPBRaFAAAKBReHBRdRAAAGAABKAACEAAA2BRiJAABwBTIDBRlXAABUBRnNAAAABSVbBRqTAAAUBSGfBRzjBRuRAAC-BRwHAABEBRynAADaAAB-BR9FBR2hAACOBR4PAAAKBR8RBR7HAAAGAABIAAAyBSFHBSARAAAGBSEPBSDhAAEWAACiAAFSAABIBSORBSNnBSKjAADMBSMHAAAGAABIAAHMBSUHBSTjBSSnAAEAAAHMAABKAABMBStPBSgRBSZHAAAGBSfjBScfAAC-BSenAADMAAFuAABIBSmfBSlHBSkjAABEAAFQAADYBSsHBSrjBSqnAAEAAAFuAABKAABMBS9RBS8FBS1fBSyjAAC-BS0HAAAGAABIBS7hBS4jAACgBS6HAAAGAABIAAA2AAAeBTHjBTGHBTBfAABEBTFhBTEFAACEAAAeAAA2AADYAAFQBUIHBTpFBTMRAAAGBTajBTZfBTQXAAFqBTSNAAByBTYbBTVTAAAUBTXnAAEAAAC4AAAiAABYBToNBTdPAAAKBTfXAAAQBTnbBTiTAAAUBTmhBTlfAAB0AABYAAAyAAAiAAFUBTrRAAAGBT5jBT4fBTvXAAFqBT3bBTyTAAAUBT0NAAByBT2nAAEAAAC4AAAiAABYBUHNBUGPBUFfBT-XAAAQBUCTBUBbAAAUAAAiBUEhAAA2AACiAABYAAFSAAFUBUoFBUnfBUSXBUNNAAAQBURRBUQjAADWAABIAAA4BUmbBUVTAAAUBUfNBUYhAAB0BUaPAAAKBUeRBUdjAABKAABIAAGWBUlnBUkRBUjjAADMAABIAAA4AAC4AAAiAABYBVMjBU3RBU2fBUtXAADWBU1bBUwTAAAUBUyNAABKBU0nAADMAAC4AAAiAABYBVLNBVATBU7bAAAUBU_fBU-XAAAQAAAiAABYBVKPBVDXAAAQBVJbBVIfBVHhAAA2AACiAABYAAAiAAAEAAA4AABIBXDXBVQNAAAQBVSDAABUBVyfBVjPBVWhAAEmBVYFAAAKBVejBVbRAADWBVdHAAFqAAA4BViHBVhRAAAGAAGcAACEBVxFBVmhAACMBVsRBVpjAADWBVrHAAAGAABOBVwHBVvjAAFqAAAyAAA4AAACBWaFBWHlBWEhBV3JAACiBV5bAACUBV_RBV8jAACgBV-HAAAGAABEBWDHBWCjAACEAABKAAA4BWGPAAAKAAA2BWRHBWKRAAAGBWQjBWNhAACEBWPPAAAKAAA2AABKBWZRBWYjBWVhAACgBWXPAAAKAAA2AABEAAA4BXCPBXBhBW2lBWfJAADuBWrRBWmTBWjjAAAyBWlHAAAGAABEBWoHAAAGBWqbAAD2AAAOBW1HBWyTBWvbAAAYBWxjAABeAABKBW0bAAD2AAAOAAA4BW8HBW5RAAAGBW7jAABeAABKBXARBW_jAAAyAABEAAA4AACOAAACBZllBYYJBXHbAACYBXrfBXKNAABiBXMDAABYBXiHBXXPBXQRAAAGBXShAADuBXUFAAAKBXWjAABIAAGcBXhFBXajAABIBXgTBXdRAAAGBXfhAACiAAAyAABAAAACBXqRBXljAADEBXpnBXoTAACWAABAAAD8AAA4BYXnBXuTAACWBYCRBX5PBXyjAADEBX0HAAAGBX2FAAAKBX4hAADuAACEBYBNBX8DAAAABYAhBX_FAACiAABoAAAuAABABYOPBYNNBYGDAAAABYMHBYJhAADuBYLFAAAKAACOAAD4AABABYSDBYRNAAAAAABABYWHBYVjAABIAAC6AAD4AACABZkDBYbNAAAABY9fBYuFBYfhAACOBYnRBYijAAC-BYkHAAAGBYmPAAAKAABWBYtHBYqPAAAKBYsjAABEAAAyAADcBY8PBYxhAAEWBY3RBY0jAAC-BY2HAAAGAACEBY7HBY6jAABEAAG2AADcAAAcBZVFBZEbBZBhAACUBZDPAAAKAAA2BZUnBZNRBZIPAAAKBZMhBZLTAACSAABAAAA2BZTTBZQPAAAKBZShAACSAAA2AABAAACABZjPBZihBZZbAAD2BZhnBZeRBZdTAADyAABABZgTAADyAABAAACAAAC8AAAcAAAgBbtfBacNBZpDAAAABZ_HBZ0FBZthAAB0BZvPAAAKBZxRAAAGBZzjAAByAAAyBZ-JBZ3jAAByBZ5RAAAGBZ9PBZ8hAAA2AADKAAGSAAAgBabjBaCRAABKBaOTBaJhBaGFAAB0BaIPAAA2AAAEBaNFBaMPAAAKAAGYAADKBaabBaVhBaSFAAB0BaUPAAA2AAAEBaZPBaYFAAAKAADKAAGYAAD4AACIBbEDBazPBaoRBahhAAEWBajFAAAKBalHAAAGBanjAAC-AACEBayjBarHAABEBatFAAAKBaxJBawhAAEWAAEaAADcAAEiBbDhBa2FAACOBbCJBa9jBa6HAABEBa8RAAC-AAAEBbBHBbARAAAGAAEiAACQAAAcAACKBbaHBbPFBbIRAAAGBbOjBbLhAACEBbNPAAAKAACKAAEiBbZJBbYPBbTRAAAGBbXjBbWhAABeAADKAAEiAAACAAAgBbsjBbrJBbkPBbjRBbgFAAAKBbihAAAyAADKAAA4BbqhBbpFBboRAACgAAA4AAACAACKAAAgAACIAABqBkUZBiDXBeIlBcJJBb0NAACCBb2DAAAgBb4fAABqBb-PBb7FAAAKBb9hAADuAACOBcERBcBHAAAGBcDjAADEAABEBcIhBcHFAACiAAACAAA2Bc9DBcijBcNRAADGBcPHAACIBcZPBcShAAD-BcUNAAAABcWfAABqBcYFAAAKAADeBcbfAABqBcdNAAAABchhBcgFAADKAAAEAAA2BcwhBclPAAD-BcnFAADKBcpfAABqBcrNAAAABcvHBcuRAAAGAABKAACaBcyNAAAABc0fAABqBc8PBc3FAAAKBc7HBc6RAAAGAABKAACEAAA2Bc_fAABqBdlNBdShBdDPAACKBdLjBdGRAAEiBdIFAAE2BdKHAAE4AAAEBdNFAAE2BdRHBdQRAAAGAAEEAABEBdcjBdVRAAEiBdbFBdYPAAAKBdaHAAE4AAE0AACOBdkFBdfPAAAKBdjHBdiRAAAGAAAyAABEAACOBd5PBdwRBdpFAAAKBdvhBdsjAAAyBduHAAAGAABEAACOBdyFAAAKBd4hBd3HBd2jAABeAABKAAA4AACOBeHhBeGFBeBRBd-jAACgBeAHAAAGAABEBeFHBeEjAACEAABKAAA4AAACAAA2BfUJBeLNAACCBetfBeODAAAgBesbBeZHBeSjAAF4BeURAAAGBeWnAACABeYTAAAMAAFOBejFBecTAAAMBeenAACABeijBehRAADSAAA4AAGOBerRBemjAADSBeonAACABeqTAAAMAAGOAAA4AAD0BevDAAAgBfDPBe6RBezHAAAGBe1FAAAKBe5jBe4hAAAyAACOAABEBfCjBe9FAAAKBfBHBfAhAABeAACOAAA4AABKBfThBfMHBfHRAAAGBfLjBfKFAACEAAACAABKBfSjBfRFBfQRAACgAAA4AAACAABEAAA2BgqDBf7HBfYRAAAGBfkjBfbfAABEBfjbBfeNAAAABfgnAAD8BfiTAACyAAHMAAD0BfwPBfnNAAAABfvfBfubBfrFAAAKBfthAAEWAACiAAD0AABKBf6bBfzTAACyBf5nBf2fAACABf4NAAAAAABKAAFOAAD0BgTFBf-PAAAKBgIhBgBfAACOBgDNAAAABgHRBgGjAACgAABIAABMBgSRBgRbBgOfBgNjAAC-AABIBgQNAAAAAAA2AAD0AAGWBgpjBggRBgXfAAC-BgfbBgaTAACyBgcnAAC0BgeNAAAAAAHMAAD0BgoPBglfBgkhAAEWAACiBgnNAAAAAABMAAAEAABIBiCfBhNNBhMbBgvnAACABg7jBgyHAAByBg0RAABKBg4PBg3TAABAAAB-Bg6TAABAAAB-BhDhBg-PAAA2BhAFAAB0BhCTAABAAACqBhLFBhGPAAAKBhKRBhJHAAAGAABIAAAyAACiAAD0BhpPBhcRBhRHAAAGBhbjBhabBhVhAAAyBhXnAACABhZFAAAKAACiAAD0AABIBhojBhnHBhmbBhhhAABeBhjnAACABhlFAAAKAACiAAD0AAA4AAFUBh1RBh0bBhtnAACABhzTBhwjAAC6BhyHAAAGAABIAAC4AAD0BiBHBiAFBh_bBh6nAACABh-jBh9TAAF8AAC4AAFUAAD0AAACAAA4AABYBi3NBi2fBiHDAAAABinHBiSFBiLhAAB0BiNPAAAKBiPRAAAGBiRjAAByAAAyBielBiVJAABiBiXjAAByBidhBiaPAAA2BicRAAAGAAFYAAGUBimhBihjAAByBijPAAA2BilRAAAGAAFYAAGUBi1jBiqRAABKBiwPBithAAA2BivFAAAKAAGUBi0hBizFAAB0AAAEAAB6AABuAAAaBjjPBjORBi7FAAAKBjFhBi-HAAAGBjAjAAAyBjEDBjDfAAEWAAAaAABuBjNDBjMfBjJjAAC-BjLHAAAGAACEAAAaAAGUBjijBjZHBjShAABeBjUFAAAKBjYfBjXDAABEAAGUAAAaBjbFAAAKBjhhBjgfBjfDAAEWAAA4AAAaAAEYAAFWBkThBkIjBjvFBjufBjpRAACgBjrDAACOBjtHAACEAAA4AAAaBj9bBj2RBj1fBj0DAAC-AAACAAAaBj8HBj7fBj6DAABEAAACAAAaAAAEBkHlBkGDBkFfBkCRAAC-BkEHAABEAAAEAAAaAAACAAD0BkSRBkLHAAAGBkRFBkQDBkPfAACOAAAaAABuAAGQAAFWAADOBomlBmFJBlGfBkZNAABiBkbDAABYBkxPBkoRBkfjAADEBkhHAAAGBknnBkkFAAAKBkmhAADuAACEAADkBkqhAADuBksFAAAKBkwHBkvjAABIAAGcAAA4Bk9RBk0jAADEBk2HAAAGBk8XBk7hBk6FAACiAAACAABOAABuBlFHBlAjAABIBlEhBlDFAACiAAACAAAyAAA4BmEnBldPBlKFAAAKBlMhAADuBlcDBlTRBlQjAADEBlSHAAAGAACEBlVNAAAABlbXBlajBlZHAABIAADeAABKAAAaAACOBlrRBlgjAADEBliHAAAGBlqDBllNAAAABlphBloFAACiAACaAAA2AABEBl7hBluFAACiBl2DBlxNAAAABl1jBl0HAABIAAAEAABKBl6jBl5HAABIAAAEAAEEBmDNBl-DAAAABmCHBmBjAABIAAAyAAE0AAA2AADkBnVDBmINAAAABmsfBmZhBmMPAAEWBmOFAACOBmURBmRjAAC-BmTHAAAGAABmBmYHBmXjAABEAAB2AAAEBmjjBmcRAAC-BmeHAABEBmiPBmhFAAAKAABkAAB4BmnPBmmFAAAKAABkBmrRBmqHAAAGAABmAAAyBnUXBnBRBm4PBmxFAAAKBmzHAAAGBm3jBm2hAAAyAABkAABmBnAFBm_hBm8jAACgBm-HAAAGAABmAAA2AADCBnLPBnKHBnJjBnGFAAAKBnIhAABeAABkAABKAADIBnTFBnShBnRHBnQjAACEAABKAADIAAA2AADCAAAaBolXBokfBn7NBnohBnbPAAA2BndFAAB0BnjRBngjAABKBniHAAAGAABmBnnHBnmjAAByAAB2AAAEBnyjBnrRAABKBntHAAByBnxPBnwFAAAKAABkAAB4Bn6FBn1PAAAKBn5RBn4HAAAGAABmAAAyAABkBoPPBn-FAAAKBoOhBoHHBoGnBoDTAADyBoFbAAFuAAAOAADkBoNnBoKTAADyBoMbAAFuAAAOAADkAABkBojhBoiFBobHBoanBoVRAAAGBoXTAACSBoZbAAFuAAAOAADkBohnBogRBofjAACgAABmAAA4AADkAAACAADUAAGaAAAgAABcB1hVBxYNBqfXBpiPBotFAAFCBo5HBowRAAESBo4jBozDAABUBo1fAAFqBo3hAAFIAACOAACmBpLlBo8DAABUBpEfBo_hAAA2BpDRBpCjAABKAACEAAE6BpKhBpJRBpIjAAAyAABEAAEsAACOBpXfBpOhAAA2BpWJBpRZAABwBpVRBpUjAABKAACEAAE6AACiBpZDAABUBphJBpgRBpfhBpejAAAyAABEAACOAAEsAABYBqKRBplHAAESBp3lBpoDAABUBpwfBprjAABKBpvFBpuhAACMAAAmAAEkBp2FBp1hBp0jAAG8AABEAAAmAAEgBqBFBqAhBp7fAACMBp9DAABUBp_jAAG8AABEAAAmBqJJBqEDAABUBqIfBqHjAABKAAEkAAEgAAFcBqejBqVHBqODAABUBqQfAAFqBqUFBqThAACEAAAmAAEgBqXDAABUBqdfBqcFBqbhAACMAAAmAAAEAAEsAACmBtDZBr8lBrHDBqkfAABaBq0jBqnHAACeBqtFBqqhAACcBqsPAAACAAAmBqvRAAGEBqzPBqyhAAFwAAE6AAAEBq-hBq3FAACcBq9RBq6HAAA4Bq8PAAFwAAEkAACmBrGPBrBFAAACBrFHBrERAAA4AACmAACEAAAmBrZFBrKhAACcBrYPBrRHBrOjAACeBrQRAAAEAACmBrTfAAHIBrXRBrWjAAEqAABEAAEsAAAmBrlHBrcjAACeBrkRBrffAAGKBrjPBrihAAEwAACOAAEgAACmBr1PBrufBrphAAA2BrtRBrsjAABKAACEAAE6Br0RBrzjBryhAAAyAACOAABEAAEsBr7RBr6fBr5jAABKAAEkAAEgAAAEBr-JAABwBsmPBsXHBsMDBsDFAAACBsFRAAA4BsLjBsIfAABEBsKhAABOAACiAACmBsWfBsTFBsQRAAAEBsSjAACaAACmBsVhAAA2AACiAABYBslRBscfBsbjAABKAABIBskDBsfFAAACBsjhBsijAAAyAABIAACiAABYAAFiBtCFBs7RBsyDBsxhBssHAAA4BsufAACOBswjAAGcAABIAAAmBs6fBs5hBs2HAADeBs4jAABKAABIAAAmAABYBtBHBtAjBs_hAACEAAAmAACmAAFiAAFcBvtfBuADBtlRBtQPBtJFAAACBtLHAAA4BtNjAABKBtPhAAA2AACEBtclBtTJAABYBtbhBtWFAACOBtYjAABKBtaHAAA4AAEkAAAmBtkhBtfFAACOBthHAAA4BtjjAABKAAEkAAAmBtvPBtoFAAACBtqhAAA2BtuHBttjAABEAACmAAE6Bt_hBtyFAACOBt4lBt3HBt2jAABEAACmAAAEBt-JBt9jBt8HAABEAAAEAACmAAFcAAAmBu0PBudRBuEjAABKBuOHBuNJBuIlAABMBuKFAAAEBuMhAAA2AADKAAAgBuclBubnBuShAAA2BuaFBuZJBuWTAACqBuYbAACYAAHAAAAgAACEAAD8AACIBupHBuojBuhFAACaBunJBuklAABIBumhAAA2AADKAAAgAACmBuznBusTAAHMBuybBuvFAAHOBuxhAAA2AAE6AAD4AAHKBvUlBvDRBvCJBu5HAABMBu7jAABKBu9bAACYBvBFBvAhAACiAAAmAAEkAAAgBvJHBvIJBvHjAABIAACmAAAgBvTFBvObBvNhAACUAAAmBvSTBvRnAAHMAAHKAAD4AAAEBvsFBvdHBvchBvZRAADeBvbjAACEAACmAAAmBvrjBvgRAABKBvqJBvphBvonBvlTAAHMBvnbAAHQAAD4AAHKAAAmAAAgAACIAAG-BwjDBwilBv3JBv2nBvzTAAC4Bv1bAACYAAF2AACABwNFBwERBv7PAAACBwDhBv-bAACUBwAjAAGcBwCHAAA4AAF4AAAmBwMjBwLHBwIhAACEBwKPAAACAAAmAAF6AACmBwZHBwYPBwXnBwWhBwTjAABOBwVRAAA4AACmAAC8AACAAAGCBwhPBwgRBwfhBwejAAAyAAF4AAC8AAF6AAGCAABqBxXlBxCHBwzFBwyJBwphAACiBwxPBwsbAACYBwwnBwvTAACqAAF2AACAAAAmAAAgBxBJBxAPBw3bAACYBw_nBw-TBw7RAAB-Bw9hAADyAACOAAF2AACAAAEgAAAgBxWRBxVjBxQFBxPJBxIbAACYBxOnBxLPAAFSBxNTAAFOAAF2AACAAAAgBxUPBxThAAAyAACOAAEgAABEAAEsAABqB1gfBy3DBxcXAABUByOZBxflAABaBxhJAABwBx5FBxsHBxljAABEBxrRBxoPAAAEBxqhAACOAAAmAACmBx4RBxvhAACOBx3PBx0TBxzjAAEEAABIBx2jAAEEAABIAAAmAAFiByNPByGHBx9jAABEByFRByCTByBhAAE0AACiByEhAAE0AACiAACmByMRByLhByKjAAAyAABIAACiAAFiAAFcBy2lByRJAABYByjFByUhAACOBycjByXHAABEBybRByaPAAEEAAAmAADcByiHByhPBygRAAAEAACmAAAmAAF-BytHBysPByrhByoRAAE0ByqjAABEAACmAAG4AAAcBy1PBy0RByzhByyjAAAyAAF-AAG4AADcAAAcAAEcB0JXBzmFBy7hAACMBzVjBzEZBy_HAAFqBzBlAABqBzDJAABwAAFgBzMJBzLPBzIRAAGsBzKHAAFqAAA4AAAmBzOHAAFqBzURBzTnBzSPAAGsAAAmAAGqAAA4BzlHBzkRBzhZBzanAACABzclAABqBzgTBzfJAABwAAFgAAFeBzjPAAAEAAAmAACmAAFyB0AHBzzJBzqZAABwBzyhBzxPBzuRAAF0BzwjAAFqAACmAAACAAGoBz_lBz2ZAABqBz-PBz9hBz6RAAF0Bz8jAAFqAACmAAGoAAACAAFgB0IjB0HPB0GRB0FhAAAyAAGoAAA4AAACAAFyB05ZB02lB0jFB0OhAACcB0cHB0RjAACeB0bPB0YTB0VJAABwB0XRAAAEAACmB0aRAAAEAACmAAAmB0iPB0hRB0gjAAEqAAFyAAA4AAAmB0tHB0mjAACeB0sRB0rPB0qhAAEwAAGoAAACAACmB01PB00RB0zjB0yhAAAyAAGoAAFyAAA4AAACB04JAABwAAFgB1flB1eJB1PHB1GFB0_hAACiB1FPB1CRAAAEB1EjAABIAACmAAAmB1OPB1NhB1KRAAGWB1MjAABIAACmAAGoAAACB1djB1cRB1XFB1UhAACiB1WPAAFSAAAmB1bPB1ahAAAyAAGoAAACAAA4AAFyAAAgAAEcAABgB7HZB5aXB23lB1mfAABqB22NB2NDB1qJAAAgB16jB1tHAACIB1vRAAEiB11PB1yhAACKB10FAAACAAE6B15hB14FAADKAAAEAAAmB2EPB19hAACKB1_FAAACB2DHB2CRAAA4AACmAACEB2MRB2HHAAA4B2LhB2KFAADKAAEkAAAmAACmB2jPB2aRB2RjAAEiB2ZHB2UJAADcB2WhAACKB2YFAAAEAACOAABEB2chAACKB2iFB2hHB2gjAACQAACmAAEsAACOB2tRB2mjAAEiB2sHB2rhB2qFAAEaAAEgAAAmAABEB21FB20hB2zHB2yjAACEAACmAAEsAAAmAAEgAABgB4JJB4IbB3bfB28nAACAB3aTB2_DAAAgB3BNAABAB3NFB3IHB3FPAABQB3HhAAC8AAAmB3KPAABQB3MhAAC8AAAmB3VHB3QRAAAIB3UhB3TPAAAuAAACAAGoB3ZhB3YPAAAuAAACAAGoAAFeB4HNB3eDAAAgB3yPB3hFAAAcB3rHB3kRAADcB3mTAABAB3qjB3phAABWAACOAACmB3xRB3whB3vjAAAyAABEAACOAAEsB3-RB31HAADcB39FB34TAABAB38hB37jAAG2AABEAAAmAAEgB4GFB4FhB4EjB4DHAACEAAEsAACmAAAmAAEgAABgAAD0B5ZbB4ufB4NnAACAB4tTB4YRB4VDB4SHAAD4B4UjAAC6AABIB4XNAABAAAFgB4kPB4bNAABAB4jDB4iHB4fhAAAuB4hFAABoAACiAAFiAAFgB4sFB4rHB4qjB4phAACEAAAmAACmAAFiAAFcAAFeB5YDB5BHB5ANB4zRAAA4B4_jB46PB43FAAACB45hAABOAACiB48nAAD8B4-TAABAAAFeAACmAABgB5XRB5MPB5LNB5GFAAACB5KhB5JjAAAyAABIAACiAABgB5WFB5VNB5QTAABAB5UhB5TjAAGcAABIAAAmAABgAAFcAAFiAABYAAD0B7GNB7FfB6iDB5xPB5oRB5hHAAA4B5jjAABKB5lFAAACB5nhAAA2AACEB5qFAAACB5shAAA2B5wHB5vjAABEAACmAAE6B6FlB58RB51HAAA4B53jAABKB57hB56FAACOAAEkAAAmB6EhB5_FAACOB6DHB6CjAABEAACmAAAEAAAmB6hhB6IFAACOB6gJB6VTB6QHB6NRAAA4B6PbAAAOAAD0B6URB6TbAAAOAAD0AAAEB6bjB6YHAABEB6aRAABKAAAEB6fHB6eRAAA4AACmAAEkAAFcAAAmB62PB6tRB6mjAABKB6sHB6phAAA2B6rFAAAEAAGUAABuB61HB60jB6xFAACaB6zhAAA2AAGUAACmAAEuB7EFB7DhB6-HB67RAADeB69jAACEAACmB7CRB7BjAABKAABuAAEuAAAmAAEKAAAaAAAQB_jXB_ilB9RJB8QbB73NB7gRB7PHAADYB7XPB7SFAAAeB7UjAAFQB7WhAAFGAACEB7ZjAAFQB7bDAAAiB7fFB7ehAACiAAAmAAEkB7sPB7jFAAAeB7lhAAFGB7nDAAAiB7rHB7qjAABIAACmAAE6B72jB7vDAAAiB7xHAABIB71fB70nAAFuAADkAAEsAACmB8PfB76DAAAiB8IFB8FjB8CPB7_RAAEGB8BnAAFuAADkB8EhAACiAAAmB8HnAAFuAADkB8OhB8NPB8MnAAFuAADkAAACAAGoAABgB9QTB9PnB8yRB8VHAAB-B8XjAAFOB8lDB8eFB8bNAAC4B8dfAABYAABgB8gNAAC4B8kPB8jfAABYAABgAAEkB8tFB8sNB8pPAACqB8rfAAHMAABEAAFyB8xNB8wfAAHMAABEAAFyB9OjB81HAABIB9BDB88FB85NAAC4B87fAABYAABgB8-NAAC4B9AfAABYAABgB9JFB9EPAACqB9IfB9HNAAHMAAA4AAEsB9NfB9MNAAHMAAA4AAEsAACmAADkAAAUB-zNB-KPB93RB9gbB9XjAAFQB9ZhAAFGB9fFB9cDAAACB9eHAAAEAABmAABkB92TB9rjB9kfAABKB9qDB9nhAAAyB9pFAAACAABkAAGaB91HB9uDAAA4B90fB9xhAAA2B9zFAAAEAABkAAGaAABmAAAUB-JjB-IHB9_bB98FAAFMB9-hAAFGAABkB-HTB-GnB-DDAAGOB-FfAAHMAAGaAADkAAAUAADsAACmB-qRB-XbB-OjAAFQB-WHB-RDAAA4B-VfB-UnAAFuAADkAAGaAABmB-pTB-oFB-nhB-gjB-dfAABKB-fDAAGcAAGaB-mHB-jfAADeB-lDAAA4AAGaAABmAAAmAADmAAAUB-yjB-xHB-whB-vFAACEAADmAAAmAADsAACmB_hDB_gfB_JjB_AhB-5HAABEB-_RB-8PAAAyB--FAACOAADmAADsB_IPB_DHAABEB_HRB_GFAAEEAABkAADsAAAmB_fRB_aPB_ZHB_SbB_PhAAE0B_RFAAAEAABkB_YTB_VhAAE0B_XFAAAEAABkAAAUAABmB_ehB_dFAACOAADmAAAmAACmAABgAAFsAABcCAPNCAOfB_3DB_2lB_vRB_qjAABKB_sHAAA4B_uJAABYAABmB_1jB_yHAABEB_0JAABYAADsAACmAABcCAJHCAIlCADFB_-RB_9JAABMAAAgCACjCABJAABIAAAgAACmCAHPCAGhAAA2AAGUAAEKAABcCANjCAMRAABKAAEuAABuAAAaAAAQCVkLCN5VCG6ZCC5lCBSfCAXXAABqCAZNAAA-CAvPCAchAAEyCAuFCAfJAADmCAnjCAiRAAA6CAkHAAGwCAmDAAEQAAA4CAtHCAqDAAEQCAsRAAAEAAFaAAA0AACkCA7RCAyjAAA6CA6HCA1DAABGCA5FCA4hAAGyAABCAAACAAA0CBJDCBEHCA_jAABECBDFCBChAACOAAAyAADgCBIFCBHhAACOAAAwAAAECBRHCBQFCBPhCBOjAACEAAFaAABCAAACAAA4CC4DCCDNCBWXAAAQCBYJAAFsCBwjCBbRAAA6CBdHAAA8CBjPCBghAAEyCBiFAAACAACkCBrbCBqFCBnTAAAUCBphAAGuAAAwAAAECBvhCBuFAAGuAAAEAAAwCB6hCBzPAAEyCB5HCB2FAAGuCB4RAAA4AADgAAA0CCCHCCBFCB-PAAACCCARAAA4AAAyAACkAAA0CCZPCCORCCHjAAA6CCNHCCKFAAAECCMhAAEyAACkAAA0CCWFCCRJAADmCCVHCCUjAAGwAABKAAGMCCYhAAEyAACkCCtRCCcjAAA6CCsHCCfXAAEuCCnTCCibAAAUCCmFCClhAAGyAAA2AAGgCCrhCCqFAAGyAAGgAAA2AAA0CC3HCC2jCCxXAACICC1hCC0FAACEAAGgAAA2AABKAAGMAAAoCG5JCEGNCC9XAAAQCC_DAAFsCEFfCDijCDDRAABKCDRFCDGPAADmCDIHAADwCDOTCDLbAAAUCDNhAADqAAAwCDQhAADqAAAwCDbTCDUHAADwCDaPCDXbAAAUCDZhAAA2AACkAAAECDfPCDehAAA2AACkCDhHAADwAAAECDyFCDxHCDmRAADsCDoPAADmCDuTCDrbAAAUCDthAADqAAAyCDwhAADqAAAyAAA0CEEHCD9TCD2bAAAUCD4RAADsCD8PCD7hAAA2AACkAADgCEBPCEAhAAA2AACkCEDRAADsAADgAAA0AAAoCF6DCEJXAAAgCE3PCEURCENFAADmCEPHAADsCEThCESjAAAyAAA0AACkCEmbCEXTAAAUCEdfCEahAAFmCEcFAADmAACkCEljCEgFAADmCEkHCEjhAAFoAACkAAGMAABKCEufCEtjCEqhAAFmCEsFAADmAACkAAFQCE2HCE1jCEyFAADmCE0hAAFoAACkAABKAAGMCFpbCE6TAAAUCFaFCFLhCFEjCE_HAACECFBRAAG0CFDfAACOAAGMCFGfAACOCFKRCFJHAADsAAA0AABKCFTRCFSnCFPHAADsCFRjAADMAAA0AADyCFZfCFYjCFXHAABEAAAwAAAyAAA2CFiHCFhfCFeRAADsCFgjAABEAADgAAGgCFojCFnRCFmnAADMAAE-AAAEAAA0CF5FCF4hCFzjCFuHAACECFwRAAG0CFyfAACOAAGMCF3RCF2HAADsAAA0AAFQAAFGAAFACG4fCGlPCGORCF_HAADsCGNjCGCXAADWCGEFAADmCGKTCGHbAAAUCGJhAAAyAACkCGMhAAAyAACkAAA0CGkjCGTXCGSHAAF4AAA4CGdTCGWbAAAUCGcHCGZFAADmCGbhAAFoAACkAAA4CGjHCGgFAADmCGihAAFoAACkAAA4AAFaCGvRCGuFCGthCGqjAAG0CGsHAADsAAA0AABCAAACCG3jCG2FCG1hCG0HAACEAAA4AABCAAACAAFaAAAoAADoCJWXCG9NAAAQCIjfCH4DCHZFCHCPAAEKCHKHCHFjAABECHHRAAEuCHJhAACOAAAyCHSJCHNhAACOCHRRCHQjAADWAAA0AAAwCHYjCHVRAADWCHXhAACOAAAwAAA0CHpHCHohCHdPAAEmCHjJCHgjAABECHiRAAEuAADgCHlRAAEuCHnjAABEAADgAACkCH3hCHsPAAEmCHyJCHxjCHwRAADWAAAEAAA0CH2jCH1RAADWAAAEAAA0AACkCIQPCH7hAAEmCIJjCIIFCIDJCIARAADWCICHAAEMAAA4CIFHAAEMCIHRAADWAAA4AACkCIPFCIOHCINRAAAEAAFaAAA0AACkCIaRCIZFCIYhCIVjAADWCIXHAAGmAAA0AABCAAACCIijCIhHCIgFCIfhAACEAABCAAACAAA4AAFaCJVDCI4HCIvPCIoFAAEKCIuhCIrRAAEuCItjAAGkAABKAACkCI3FCIyRAAEuCI2jCI1hAACEAAA2AABKAAGgCJMFCJDJCI8PAAEKCJChCJBRCJAjAAGeAAA0AAGMAAA2CJLRCJKjCJHPAAEKCJJhAAGeAAA2AAA0AAGMCJUPCJThCJSRCJRjAAAyAAA0AAGMAACkAAGgAAAoCMeDCLnfCKYNCJpHCJcjAABECJeRAAA4CJkPCJhhAAA2CJjFAAACAACkCJoFCJnhAACOAAAyAADgCKBJCJ2FCJtlAABYCJvPAAACCJxhAACOCJ1RCJ0jAABKAAA0AAAwCKAjCJ5lAABYCJ_hCJ8PAAA2CJ-RAABKAAAEAACkAAA0CKLFCKKjCKFRAABKCKHPAAACCKJhAACOAAAwAAA0CKXhCKOPAAA2CKWjCKTTCKSRAABKAAAECKVRAABKAAAEAAA0AACkCLElCKbJAABYCKxhCKoHCKfFAACOCKnPCKiRAAE0CKkbAAD2CKmjAABEAAG6AAAcCKwRCKtPCKsjAAAyAAA0CKvFAACOAAAcAADcCK7jCK6PCK1HAABECK5RCK4FAAEEAACkAADcAAFECLDRCLCFCLBHCLAPAAAEAAFEAAA0AACkAAG6CLmJCLVFCLIhAACOCLUPCLPRCLMHAAAECLOjAAEEAAA0CLTjCLSHAABEAAEeAAEiAACKCLlPCLeHCLZjAABECLdRCLchAAE0AACkAAEiCLkRCLjhCLijAAAyAAA0AACkAAEeAAE8AADoCMdJCL8NCL7lCLsbAAC2CL6nCLvTAAC4CL1RCLyjAAFUCL0HAAA4AAA0CL5HCL4jAABIAAC6AAAsAACAAABqCMclCMXPCMEbCMBFAACoCMDhAAD2AACkCMWnCMNRCMMTCMJFAACqCMLhAADyAACkAABACMVTCMQFAACqCMUHCMThAADyAACkAAGMAABAAACACMbFCMahAACiAAA2AAGgAABqAAAqCN4lCN3JCNSHCM7FCMwPCMlRAAAECMnbAACoCMpjAABICMvfCMuTCMtnAACqAACuAACsAAAoCM6fCMzhAACiCM5NCM2RAABMCM4jAABIAAAyAABCAAAoCNRfCNGNCM_RAABMCNFhCNCPAAA2CNEjAABIAADgAACkCNQPCNPhCNKRAAGWCNMbAAD2CNOjAABIAAFaAACkAAACAAAoCN2jCN1fCNiRCNbPCNYhAAAyCNaFAAFSAACkCNdNAABKCNhFCNghAACiAABCAAACCNwPCNpbCNmFAACoCNohAAD2AACkCNvTCNunCNtNAAHMAAA4AACuAAD4CN0FCNzhAACiAAAwAAAEAAAoAAA0AAAgAAD6CSjZCQWXCPRlCN-fAABqCPQDCOpNCOUHCODjAACICOFJAAAgCONhCOIPAACKCOKRAAA4COMFAADKAADgCOPRAAA4COTFCOSPAAACAAAyAACkCOgFCOXJAAAgCOZPAAACCOfjCOcRAAEiCOehAADKAAAwAAA0COohCOjPAACKCOnRCOmjAAEiAAA0AAAEAACkCO7HCOsjAACICO6RCO1PCOwJAAAgCOyFAAAECO0hAAGYAACkCO5FCO4hAADKAAA2AAGgAABKCPHFCO-hAADKCPGPCPBJAAAgCPFRCPEjAAGSAAA0AAGMAAA2CPPPCPOhCPNRCPMjAAAyAAA0AAGMAACkAAGgAAAoCQVJCPUDAAAgCQUfCPnNCPmbCPZTAABACPbnAACACPhFCPehAAC8CPgPAAAcAADyCPlPCPkhAAA2AACkAAE-AAD0CQBhCP0jCPrFAAC8CPzPCPybCPvnAACACPxTAAAuAAFkAAD0AAACCP2nAACACQATCP5FAAC8CP_RCP-bCP9HAAAIAAA0AAD0AAFaAAFkCQTFCQSPCQLHCQKbCQHnAACACQJTAABQAAFkAAD0CQNnAACACQRTCQQbAABQAAD0AAFkAABCAACkAAAoAADoCSifCShDCRiNCQ9FCQqHCQdRAAA4CQfjAABECQllCQihAACOCQkPAAACAAAyCQnPAAACCQphAACOAAAyCQ0lCQtPAAACCQvhAACOCQzRCQyjAABKAAA0AAAwCQ8jCQ3PAAACCQ5hAACOCQ7RAABKAAAwAAA0CRRlCRIHCRBRAAA4CRDjAABECRHhCRGPAAA2AADgAACkCRQhCRPjCRMRAABKCROPAAA2AAAEAAA0AACkCRhhCRUPAAA2CRgJCRbHCRYRAAA4CRajAABEAADgCRfjCReRAABKAAAEAAA0AADoAACkCSKFCR1HCRmhAACOCR0PCRtlCRqjAABECRsRAAAEAAFWCRzbCRwRAAAECRyjAABEAAFWAAD0AADOCR_lCR4hAACOCR-PCR9RCR8jAAEEAAA0AAESAADOCSJRCSIbCSHjCSEPAAEECSGhAACOAADOAAA0AAD0AAESCSgPCSfhCSSRCSPHAAE0CSRjAAAyAAA0CSYlCSXHCSWjAABEAAFWAAESCSebCSdjCScHAABEAAESAAFWAAD0AACkAAFCAABUAAAaCVjlCViJCUVDCTaHCSpfAABYCTZXCTENCStbAAAiCS5FCSwjAABICSyPAAACCS0hAACiCS4TCS3RAAA4AAAyAABSCTDnCS8TAAC4CTCPCS_RAAA4CTBjAABIAADiAAHCAADkCTOFCTHjAABICTNRCTKPAAAECTMhAACiAAA2AABKCTYPCTXnCTSjAABICTWRCTVhAAGWAACkAABKAADkAAGgAAAaCT4FCTdfAABYCT3XCTqNCThbAAAiCTpjCTkRAAFUCToTCTnnAAC4AADkAAECAAA0CT2RCT1nCTyPCTvTAACqCTxjAAFSAAA0CT0hAACiAAA2AADkAAGMAAAaCUUjCUFRCT8fAABYCUEXCT_NAAFUCUDPCUChAAAyAACkAAGgAAAaCUHfAABYCUTXCUSPCURNCUMbAAAiCUQnCUPTAAC4AAECAADkAAGMAAAEAAAaAAA0CVhXCVgfCVDNCUwHCUbRAABMCUpPCUehAAA2CUoFCUhbAAAeCUjjAABICUnTCUmnAACqAADkAADiAACkCUrjAABICUvFCUuhAACiAAAyAADgCVCnCUzbAAFuCU1TAAHMCU7hCU6RCU5jAABKAAA0AAECCVBPCVAjCU_RAABKAAECAAA0AABSAADkCVbPCVSjCVLFCVIRAAFSCVKHAABIAAA4CVRhCVORAAAyCVQHAABIAAA4AACkCVaHCVZRCVWFAAAECVYhAAGWAACkAAFaAAA0CVfhCVeFAACiAAACAABCAAAoAABUAABwAABcCcCNCY_lCXuRCWvPCWKjCV9XCVsZAAEiCV0JCVvFAAFSCVxDAAFUCVzhAAAyAACkCV2hAAAyCV8FCV5DAAACCV7fAABKAAAoAACkCV_fAABKCWJDCWCJAAFUCWIZCWFhAAAyCWHFAAACAACkAAAqAAAoCWuHCWZJCWUXCWPhAAGWCWRDAAA4CWTFAAAEAACkCWWfAABMCWYDAAA4AAAoCWbDAAA4CWlZCWkfCWfXAABqCWhhAAA2CWjFAAAEAACkAAAoCWtXCWsfCWphAAA2CWrFAAAEAACkAAAoAAAgAAA0CXJfCWyjAABKCXIHCW1JAABMCW9ZCW4XAABqCW8FCW7hAADeAAAmAAAKCXHFCXADAAA4CXGVCXFXCXEhAADeAAAmAAAgAABwAAAKAAA0CXtDCXcXCXNHAAA4CXbjCXQJAAFUCXSZAAEiCXaFCXVbAAFQCXZTCXYnAAFOAAEOAAAMAAAKAAA0CXshCXjJCXgjAAFUCXiHAAA4AAA0CXrZCXmHAAA4CXqjCXpFAAGcAAAKAAA0AAAqAAAmAAAoCY-HCY9jCYWDCXzJAABICYDZCX2XAACICX4fAABECX-hCX7PAABOCX9FAACEAAAKCYCPCYBFAAACAACkAAAmCYRFCYGPAAACCYIfAABECYQXCYPnCYMTAAGOCYObAAHGAAAMAAEOAAAqCYVPCYUhAABOAACkAAAKCY8fCYtXCYgPCYbZAABqCYdFAACaCYfhAAA2AACkCYiZAABqCYsFCYlJAABICYrnCYoTAAHMCYqbAAFuAAAMAAEOAAAKCY3FCYwJAABICY2ZCYzPAACaCY1hAACEAAAmAAAgCY7PCY6hAAA2AACkAAAKAAAoAACmAAAGCcBJCaoZCaFPCZmRCZPXCZGHAADcCZIFAAAcCZOhCZLfAAA2CZNDAAAgAAAoAACkCZbfCZShAAA2CZaFCZVDAAACCZXHAAAECZZjAABKAAA0AACkCZlDCZeFAAACCZkhCZhHAAA4CZjjAAAyAAA0AACkAAAoCZwXCZpFAAAcCZvhCZsfAAA2CZuDAAAgAAAoAACkCZ6DCZzFAAACCZ5hCZ4jCZ3HAABOAAAGAACmAACkCaEfCaDjCaCHCZ_FAACaCaBhAAA2AACkAAAGAACmAAAoCanhCamFCaXfCaKXAAC8CaSRCaNDAACOCaPHAADeCaRjAABKAAA0CaWjCaVHAACEAAAGAACmCalDCaaXAAAgCagRCadHAAA4CafjAAGcAAA0CakjCajHAACEAAAGAACmAAAoAAAKAAAmCcAVCbdDCbKPCa9RCayfCavFAAACCaxhAAA2AACkCa0FAAACCa8XCa3HAAA4Ca7hCa6jAAAyAAA0AACkAABqCbJjCbIHCbBfAABECbHXCbEFAAACCbGhAABOAACkAABqAAAGAACmCbcFCbbhCbOfAACOCbaXCbVHCbSRAAA4CbUjAACEAACmCbZRCbYjAAGcAAA0AAAGAABqAAAmAAAKCb_XCb-fCbvPCbihAAA2CbuFCbpRCbmHAAAECbojAABKAAA0CbtjCbsHAACaAAAGAACmAACkCb9FCb8hCb3RCb0HAADeCb2jAABKAAA0Cb7jCb6HAACEAAAGAACmAAAmAAAKAAAoAAD6AABcAADoCeiDCehfCdalCczXCcIZAABqCcKJAABYCcyVCcfHCcWFCcPjAABECcVRCcSPAAAECcUhAACOAAAmAACmCcePCcdhCcaRAAE0CccjAABEAACmAACkAAAKCcpFCcoRCcjhAACOCcnPCcmjAAEEAAA0AAAmAAAGCcxPCcwhCcvRCcujAAAyAAA0AAAGAACkAAAKAABwCc1JAABYCdZZCdKhCdBjCc6HAABECdARCc9PAAAyCc_FAACOAAAKAAAGCdJRCdEFAACOCdIPCdHHAAE0AAA0AAAKAACmCdYPCdTRCdSFCdPjAAEECdRHAAAEAAA0AACkCdXHCdWjAABEAACmAAAGAAAmAACCCd4ZCd3JCdeXAAAgCdyPCdtRCdmFCdjHAAAECdljAAEEAAA0CdshCdpHAAE0CdrjAAAyAAA0AACkCdxjCdwHAABEAAAGAACmCd2hCd1FAACOAAAKAAAmAADoCegVCefXCeeJCePFCeGHCd_jAABECeFRCeCPAAAECeEhAACOAAAmAACmCeIhAACOCeOPCeNRCeMjAAEEAAA0AAAGAAAmCedPCechCeXHCeURAAE0CeWjAABEAACmCebRCeajAAAyAAA0AAAGAACkAAAKAADoAAEcAABcAABgAAAA"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01023
