module

public import FiniteTopologyR865ElevenRoofFourMixedModel18598MaskWindow007
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_006293 : MaskForcesClause (m := 24) fixedMasks 1 10 := by
  exact mask_tree_join 2 forces_006294 forces_007105
theorem forces_004861 : MaskForcesClause (m := 24) fixedMasks 1 8 := by
  exact mask_tree_join 1 forces_004862 forces_006293
theorem forces_007753 : MaskForcesClause (m := 24) fixedMasks 4384 9 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 14 (.leaf 10) (.pivot 2 (.pivot 1 (.pivot 13 (.leaf 137) (.pivot 6 (.leaf 41) (.pivot 15 (.leaf 29) (.pivot 9 (.pivot 19 (.pivot 4 (.leaf 82) (.pivot 20 (.leaf 146) (.pivot 21 (.leaf 74) (.pivot 10 (.leaf 125) (.pivot 11 (.leaf 97) (.pivot 16 (.leaf 98) (.pivot 17 (.leaf 127) (.pivot 18 (.leaf 129) (.pivot 22 (.leaf 123) (.pivot 23 (.leaf 147) (.leaf 30))))))))))) (.leaf 121)) (.leaf 61))))) (.pivot 13 (.pivot 6 (.leaf 4) (.pivot 15 (.leaf 29) (.pivot 9 (.pivot 19 (.pivot 4 (.leaf 82) (.pivot 17 (.leaf 127) (.pivot 20 (.pivot 18 (.leaf 129) (.pivot 10 (.leaf 125) (.pivot 11 (.leaf 97) (.pivot 16 (.leaf 98) (.pivot 22 (.leaf 123) (.pivot 23 (.leaf 147) (.leaf 30))))))) (.leaf 5)))) (.leaf 121)) (.leaf 117)))) (.pivot 15 (.leaf 29) (.leaf 106)))) (.pivot 15 (.leaf 29) (.leaf 2)))) (.pivot 6 (.pivot 13 (.leaf 4) (.pivot 1 (.pivot 2 (.pivot 14 (.leaf 110) (.pivot 15 (.leaf 29) (.pivot 9 (.pivot 19 (.pivot 4 (.leaf 48) (.pivot 20 (.leaf 6) (.pivot 17 (.leaf 127) (.pivot 18 (.leaf 129) (.pivot 10 (.leaf 125) (.pivot 11 (.leaf 97) (.pivot 16 (.leaf 98) (.pivot 22 (.leaf 123) (.pivot 23 (.leaf 147) (.leaf 30)))))))))) (.leaf 121)) (.leaf 45)))) (.pivot 9 (.pivot 15 (.leaf 29) (.pivot 4 (.leaf 48) (.pivot 14 (.pivot 19 (.pivot 21 (.pivot 20 (.leaf 6) (.pivot 10 (.leaf 125) (.pivot 11 (.leaf 97) (.pivot 16 (.leaf 98) (.pivot 17 (.leaf 127) (.pivot 18 (.leaf 129) (.pivot 22 (.leaf 123) (.pivot 23 (.leaf 147) (.leaf 30))))))))) (.leaf 11)) (.leaf 121)) (.leaf 2)))) (.leaf 56))) (.pivot 15 (.leaf 29) (.leaf 106)))) (.pivot 1 (.pivot 2 (.pivot 15 (.leaf 29) (.pivot 9 (.pivot 19 (.pivot 14 (.pivot 4 (.leaf 223) (.pivot 13 (.leaf 1) (.pivot 20 (.leaf 108) (.pivot 10 (.leaf 125) (.pivot 11 (.leaf 97) (.pivot 16 (.leaf 98) (.pivot 17 (.leaf 127) (.pivot 18 (.leaf 129) (.pivot 22 (.leaf 123) (.pivot 23 (.leaf 147) (.leaf 30))))))))))) (.pivot 13 (.pivot 23 (.leaf 147) (.pivot 20 (.pivot 21 (.leaf 15) (.pivot 10 (.leaf 125) (.pivot 11 (.leaf 97) (.pivot 16 (.leaf 98) (.pivot 17 (.leaf 127) (.pivot 18 (.leaf 129) (.pivot 22 (.leaf 123) (.leaf 30)))))))) (.leaf 8))) (.leaf 7))) (.leaf 121)) (.pivot 13 (.pivot 14 (.leaf 1) (.leaf 45)) (.leaf 61)))) (.pivot 15 (.leaf 29) (.pivot 13 (.pivot 14 (.pivot 9 (.pivot 19 (.pivot 21 (.pivot 20 (.pivot 23 (.leaf 147) (.pivot 10 (.leaf 125) (.pivot 11 (.leaf 97) (.pivot 16 (.leaf 98) (.pivot 17 (.leaf 127) (.pivot 18 (.leaf 129) (.pivot 22 (.leaf 123) (.leaf 30)))))))) (.leaf 161)) (.leaf 11)) (.leaf 121)) (.leaf 56)) (.leaf 2)) (.leaf 177)))) (.pivot 2 (.pivot 14 (.pivot 9 (.pivot 15 (.leaf 29) (.pivot 19 (.pivot 13 (.pivot 4 (.leaf 223) (.pivot 17 (.leaf 127) (.pivot 20 (.pivot 18 (.leaf 129) (.pivot 21 (.pivot 10 (.leaf 125) (.pivot 11 (.leaf 97) (.pivot 16 (.leaf 98) (.pivot 22 (.leaf 123) (.pivot 23 (.leaf 147) (.leaf 30)))))) (.leaf 260))) (.leaf 5)))) (.leaf 106)) (.leaf 121))) (.leaf 117)) (.pivot 13 (.pivot 19 (.pivot 15 (.leaf 29) (.leaf 178)) (.pivot 15 (.leaf 29) (.leaf 121))) (.leaf 7))) (.leaf 41))))) 4384 9 (by decide +kernel)
theorem forces_008012 : MaskForcesClause (m := 24) fixedMasks 4128 265 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 1 (.pivot 2 (.pivot 6 (.leaf 41) (.pivot 13 (.leaf 137) (.pivot 9 (.pivot 14 (.leaf 10) (.pivot 15 (.pivot 20 (.leaf 146) (.pivot 17 (.leaf 94) (.leaf 104))) (.leaf 28))) (.pivot 15 (.pivot 20 (.leaf 146) (.pivot 14 (.leaf 10) (.pivot 10 (.pivot 17 (.pivot 18 (.pivot 4 (.leaf 162) (.pivot 11 (.pivot 16 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 101)) (.leaf 100)) (.leaf 71)) (.leaf 103))) (.leaf 105)) (.leaf 104)) (.leaf 102)))) (.leaf 28))))) (.pivot 14 (.leaf 10) (.pivot 15 (.pivot 6 (.pivot 9 (.pivot 4 (.leaf 72) (.pivot 13 (.leaf 4) (.pivot 21 (.leaf 74) (.pivot 17 (.leaf 94) (.leaf 218))))) (.pivot 21 (.leaf 74) (.pivot 19 (.pivot 4 (.pivot 10 (.leaf 246) (.leaf 172)) (.pivot 23 (.pivot 13 (.leaf 4) (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 22 (.leaf 30) (.leaf 16)) (.leaf 216)) (.leaf 218)) (.leaf 73)) (.leaf 217)) (.leaf 172))) (.leaf 170))) (.leaf 128)))) (.pivot 9 (.pivot 11 (.leaf 97) (.leaf 217)) (.pivot 13 (.pivot 21 (.leaf 74) (.pivot 17 (.pivot 18 (.pivot 23 (.pivot 10 (.pivot 4 (.leaf 90) (.pivot 11 (.pivot 16 (.pivot 22 (.leaf 30) (.leaf 16)) (.leaf 73)) (.leaf 217))) (.leaf 172)) (.leaf 221)) (.leaf 216)) (.leaf 218))) (.pivot 23 (.pivot 21 (.leaf 74) (.pivot 10 (.pivot 11 (.pivot 17 (.pivot 18 (.pivot 22 (.pivot 16 (.leaf 30) (.leaf 71)) (.leaf 16)) (.leaf 216)) (.leaf 218)) (.leaf 103)) (.leaf 102))) (.leaf 101))))) (.leaf 2)))) (.pivot 13 (.pivot 6 (.leaf 4) (.pivot 2 (.pivot 9 (.pivot 4 (.leaf 166) (.leaf 48)) (.leaf 117)) (.pivot 14 (.leaf 10) (.pivot 15 (.pivot 9 (.pivot 17 (.leaf 94) (.pivot 19 (.pivot 21 (.leaf 74) (.leaf 218)) (.leaf 51))) (.leaf 117)) (.leaf 2))))) (.pivot 6 (.pivot 2 (.pivot 15 (.pivot 9 (.pivot 4 (.leaf 166) (.pivot 20 (.leaf 6) (.pivot 19 (.pivot 14 (.leaf 10) (.pivot 11 (.leaf 97) (.leaf 35))) (.leaf 139)))) (.pivot 19 (.pivot 14 (.leaf 10) (.pivot 20 (.leaf 6) (.pivot 10 (.pivot 4 (.leaf 162) (.pivot 16 (.pivot 23 (.pivot 11 (.pivot 17 (.pivot 18 (.pivot 22 (.leaf 30) (.leaf 33)) (.leaf 37)) (.leaf 36)) (.leaf 35)) (.leaf 34)) (.leaf 32))) (.leaf 38)))) (.leaf 139))) (.leaf 106)) (.pivot 14 (.leaf 10) (.leaf 1))) (.pivot 2 (.pivot 9 (.pivot 4 (.leaf 166) (.leaf 48)) (.leaf 117)) (.pivot 14 (.leaf 10) (.leaf 1)))))) (.pivot 14 (.pivot 2 (.pivot 1 (.pivot 6 (.leaf 110) (.pivot 13 (.leaf 1) (.pivot 15 (.pivot 9 (.pivot 4 (.leaf 223) (.pivot 17 (.leaf 94) (.pivot 20 (.leaf 108) (.leaf 104)))) (.pivot 21 (.pivot 20 (.leaf 108) (.pivot 10 (.pivot 4 (.leaf 89) (.pivot 17 (.pivot 18 (.pivot 11 (.pivot 16 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 101)) (.leaf 100)) (.leaf 71)) (.leaf 103)) (.leaf 105)) (.leaf 104))) (.leaf 102))) (.leaf 9))) (.leaf 28)))) (.pivot 13 (.pivot 6 (.leaf 4) (.pivot 19 (.pivot 4 (.pivot 9 (.leaf 223) (.leaf 117)) (.leaf 48)) (.pivot 17 (.pivot 18 (.pivot 4 (.pivot 9 (.leaf 223) (.leaf 117)) (.leaf 48)) (.leaf 53)) (.leaf 51)))) (.pivot 6 (.pivot 15 (.pivot 4 (.pivot 9 (.leaf 223) (.pivot 10 (.leaf 109) (.leaf 38))) (.pivot 9 (.pivot 20 (.leaf 6) (.pivot 17 (.leaf 94) (.leaf 36))) (.pivot 19 (.pivot 16 (.pivot 23 (.pivot 20 (.leaf 6) (.pivot 17 (.pivot 18 (.pivot 10 (.pivot 11 (.pivot 22 (.leaf 30) (.leaf 33)) (.leaf 35)) (.leaf 38)) (.leaf 37)) (.leaf 36))) (.leaf 34)) (.leaf 32)) (.leaf 139)))) (.leaf 106)) (.pivot 9 (.pivot 15 (.pivot 4 (.leaf 223) (.leaf 48)) (.leaf 28)) (.leaf 117))))) (.pivot 6 (.pivot 1 (.pivot 9 (.pivot 15 (.pivot 4 (.leaf 72) (.leaf 82)) (.pivot 19 (.pivot 21 (.pivot 13 (.leaf 4) (.pivot 4 (.leaf 72) (.leaf 82))) (.leaf 11)) (.leaf 121))) (.leaf 56)) (.pivot 13 (.leaf 4) (.pivot 15 (.pivot 9 (.pivot 17 (.leaf 94) (.pivot 19 (.pivot 20 (.leaf 6) (.leaf 36)) (.leaf 79))) (.leaf 56)) (.leaf 106)))) (.pivot 13 (.pivot 1 (.pivot 21 (.pivot 9 (.pivot 19 (.pivot 20 (.pivot 4 (.leaf 107) (.leaf 82)) (.pivot 17 (.pivot 15 (.leaf 94) (.leaf 161)) (.leaf 104))) (.pivot 15 (.pivot 17 (.leaf 94) (.leaf 79)) (.leaf 121))) (.leaf 56)) (.pivot 15 (.pivot 17 (.pivot 18 (.pivot 9 (.leaf 94) (.leaf 56)) (.leaf 151)) (.leaf 150)) (.leaf 11))) (.leaf 41)) (.pivot 1 (.pivot 15 (.pivot 17 (.pivot 9 (.leaf 94) (.leaf 56)) (.pivot 19 (.pivot 21 (.pivot 9 (.pivot 11 (.leaf 97) (.leaf 103)) (.leaf 56)) (.leaf 9)) (.leaf 79))) (.leaf 28)) (.leaf 41))))) (.pivot 2 (.pivot 1 (.pivot 6 (.pivot 9 (.pivot 13 (.leaf 4) (.pivot 19 (.pivot 11 (.leaf 97) (.leaf 113)) (.leaf 111))) (.pivot 15 (.pivot 19 (.pivot 13 (.leaf 4) (.pivot 10 (.pivot 20 (.leaf 6) (.pivot 11 (.pivot 17 (.pivot 18 (.pivot 4 (.leaf 246) (.pivot 16 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 62)) (.leaf 59)) (.leaf 60))) (.leaf 115)) (.leaf 114)) (.leaf 113))) (.leaf 112))) (.leaf 111)) (.leaf 25))) (.pivot 13 (.pivot 15 (.pivot 20 (.pivot 21 (.leaf 15) (.pivot 9 (.pivot 17 (.leaf 94) (.leaf 150)) (.pivot 19 (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 62)) (.leaf 59)) (.leaf 151)) (.leaf 150)) (.leaf 60)) (.leaf 149)) (.leaf 169)) (.leaf 111)))) (.leaf 8)) (.leaf 25)) (.leaf 7))) (.pivot 6 (.pivot 13 (.leaf 4) (.leaf 118)) (.pivot 13 (.pivot 19 (.pivot 20 (.pivot 9 (.pivot 15 (.pivot 11 (.leaf 97) (.leaf 149)) (.leaf 25)) (.leaf 117)) (.leaf 8)) (.leaf 111)) (.leaf 7)))) (.pivot 1 (.pivot 6 (.pivot 15 (.pivot 9 (.pivot 19 (.pivot 4 (.leaf 72) (.leaf 82)) (.leaf 111)) (.leaf 56)) (.leaf 2)) (.pivot 13 (.pivot 15 (.pivot 9 (.pivot 17 (.leaf 94) (.pivot 19 (.pivot 20 (.pivot 4 (.leaf 107) (.leaf 82)) (.leaf 8)) (.leaf 66))) (.leaf 56)) (.leaf 2)) (.leaf 7))) (.pivot 6 (.pivot 13 (.leaf 4) (.leaf 1)) (.leaf 41)))))) 4128 265 (by decide +kernel)
theorem forces_007752 : MaskForcesClause (m := 24) fixedMasks 4128 9 := by
  exact mask_tree_join 8 forces_007753 forces_008012

#print axioms forces_006293
#print axioms forces_004861
#print axioms forces_007753
#print axioms forces_008012
#print axioms forces_007752

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008493 : MaskForcesClause (m := 24) fixedMasks 4096 41 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 8 (.pivot 14 (.pivot 6 (.pivot 13 (.leaf 7) (.pivot 1 (.pivot 2 (.leaf 41) (.pivot 9 (.pivot 20 (.leaf 8) (.pivot 21 (.pivot 15 (.leaf 25) (.pivot 19 (.pivot 10 (.leaf 64) (.pivot 11 (.leaf 65) (.pivot 17 (.leaf 66) (.pivot 18 (.leaf 68) (.pivot 4 (.leaf 48) (.pivot 16 (.leaf 60) (.pivot 22 (.leaf 59) (.pivot 23 (.leaf 62) (.leaf 30))))))))) (.leaf 121))) (.pivot 15 (.leaf 25) (.leaf 11)))) (.leaf 122))) (.pivot 15 (.leaf 25) (.leaf 106)))) (.pivot 13 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 15 (.leaf 25) (.pivot 10 (.leaf 64) (.pivot 19 (.pivot 21 (.pivot 9 (.pivot 11 (.leaf 65) (.pivot 17 (.leaf 66) (.pivot 18 (.leaf 68) (.pivot 20 (.pivot 16 (.leaf 60) (.pivot 22 (.leaf 59) (.pivot 23 (.leaf 62) (.leaf 30)))) (.leaf 203))))) (.leaf 122)) (.leaf 11)) (.leaf 121))))) (.leaf 12)) (.pivot 1 (.pivot 15 (.leaf 25) (.leaf 144)) (.leaf 12)))) (.pivot 2 (.pivot 1 (.pivot 13 (.pivot 6 (.leaf 41) (.pivot 15 (.leaf 268) (.pivot 9 (.pivot 19 (.pivot 17 (.leaf 135) (.pivot 18 (.leaf 136) (.pivot 20 (.pivot 11 (.leaf 134) (.pivot 4 (.leaf 82) (.pivot 21 (.leaf 15) (.pivot 10 (.leaf 167) (.pivot 16 (.leaf 132) (.pivot 22 (.leaf 131) (.pivot 23 (.leaf 133) (.leaf 30)))))))) (.leaf 203)))) (.leaf 121)) (.leaf 122)))) (.pivot 6 (.leaf 41) (.pivot 15 (.pivot 4 (.leaf 82) (.pivot 21 (.leaf 219) (.pivot 17 (.pivot 9 (.pivot 20 (.leaf 141) (.pivot 18 (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 201)) (.leaf 205)) (.leaf 202)) (.leaf 206)) (.leaf 265)) (.leaf 204))) (.leaf 122)) (.leaf 215)))) (.leaf 144)))) (.pivot 13 (.pivot 6 (.pivot 9 (.pivot 15 (.leaf 28) (.pivot 20 (.pivot 4 (.leaf 82) (.pivot 19 (.pivot 21 (.leaf 9) (.pivot 10 (.leaf 102) (.pivot 11 (.leaf 103) (.pivot 16 (.leaf 71) (.pivot 17 (.leaf 104) (.pivot 18 (.leaf 105) (.pivot 22 (.leaf 100) (.pivot 23 (.leaf 101) (.leaf 30))))))))) (.leaf 121))) (.leaf 5))) (.leaf 122)) (.leaf 12)) (.pivot 6 (.pivot 15 (.pivot 4 (.leaf 82) (.pivot 9 (.pivot 20 (.pivot 10 (.leaf 120) (.leaf 38)) (.pivot 19 (.pivot 21 (.leaf 219) (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 34)) (.leaf 33)) (.leaf 37)) (.leaf 36)) (.leaf 32)) (.leaf 35)) (.leaf 38))) (.leaf 139))) (.leaf 122))) (.leaf 106)) (.leaf 12)))) (.pivot 6 (.pivot 13 (.pivot 15 (.leaf 28) (.leaf 2)) (.pivot 1 (.pivot 4 (.leaf 48) (.pivot 15 (.pivot 21 (.leaf 219) (.pivot 9 (.pivot 17 (.pivot 18 (.pivot 20 (.leaf 104) (.pivot 23 (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 22 (.leaf 30) (.leaf 16)) (.leaf 73)) (.leaf 217)) (.leaf 172)) (.leaf 170))) (.leaf 216)) (.leaf 218)) (.leaf 122))) (.leaf 2))) (.leaf 1))) (.pivot 13 (.pivot 1 (.pivot 15 (.pivot 4 (.leaf 266) (.pivot 21 (.leaf 219) (.pivot 23 (.pivot 17 (.pivot 18 (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 22 (.leaf 30) (.leaf 16)) (.leaf 73)) (.leaf 217)) (.leaf 172)) (.leaf 122)) (.leaf 216)) (.leaf 218)) (.leaf 170)))) (.leaf 2)) (.leaf 12)) (.leaf 145))))) (.leaf 75)) (.pivot 14 (.pivot 2 (.pivot 1 (.pivot 6 (.pivot 8 (.pivot 13 (.leaf 1) (.pivot 4 (.leaf 48) (.pivot 9 (.pivot 19 (.pivot 20 (.leaf 108) (.pivot 11 (.leaf 263) (.pivot 17 (.leaf 271) (.pivot 18 (.leaf 270) (.pivot 21 (.pivot 10 (.leaf 182) (.pivot 15 (.leaf 272) (.pivot 16 (.leaf 180) (.pivot 22 (.leaf 179) (.pivot 23 (.leaf 181) (.leaf 30)))))) (.leaf 207)))))) (.pivot 15 (.leaf 272) (.leaf 121))) (.leaf 122)))) (.leaf 75)) (.pivot 13 (.leaf 1) (.pivot 8 (.pivot 15 (.pivot 4 (.leaf 264) (.pivot 21 (.pivot 20 (.leaf 108) (.pivot 9 (.pivot 19 (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 201)) (.leaf 205)) (.leaf 204)) (.leaf 203)) (.leaf 202)) (.leaf 206)) (.leaf 265)) (.leaf 67)) (.leaf 122))) (.leaf 9))) (.leaf 144)) (.leaf 75)))) (.pivot 13 (.pivot 6 (.pivot 8 (.pivot 15 (.leaf 28) (.pivot 20 (.pivot 9 (.pivot 19 (.pivot 16 (.leaf 71) (.pivot 17 (.leaf 104) (.pivot 18 (.leaf 105) (.pivot 21 (.pivot 23 (.leaf 101) (.pivot 10 (.leaf 102) (.pivot 11 (.leaf 103) (.pivot 22 (.leaf 100) (.leaf 30))))) (.leaf 207))))) (.leaf 121)) (.leaf 122)) (.leaf 5))) (.leaf 75)) (.leaf 12)) (.pivot 6 (.pivot 8 (.pivot 15 (.pivot 4 (.leaf 264) (.pivot 9 (.pivot 20 (.pivot 10 (.leaf 120) (.leaf 38)) (.pivot 19 (.pivot 21 (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 34)) (.leaf 33)) (.leaf 37)) (.leaf 36)) (.leaf 32)) (.leaf 35)) (.leaf 38)) (.leaf 247)) (.leaf 139))) (.leaf 122))) (.leaf 106)) (.leaf 75)) (.leaf 12)))) (.leaf 14)) (.pivot 2 (.pivot 1 (.pivot 8 (.pivot 6 (.pivot 15 (.pivot 13 (.leaf 28) (.pivot 4 (.leaf 48) (.pivot 20 (.pivot 21 (.leaf 213) (.pivot 17 (.leaf 104) (.leaf 207))) (.pivot 17 (.pivot 18 (.pivot 11 (.pivot 9 (.pivot 21 (.leaf 278) (.pivot 10 (.pivot 16 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 195)) (.leaf 199)) (.leaf 196)) (.leaf 267))) (.leaf 122)) (.leaf 200)) (.leaf 198)) (.leaf 197))))) (.leaf 153)) (.pivot 13 (.pivot 15 (.pivot 20 (.pivot 4 (.leaf 266) (.pivot 21 (.leaf 15) (.pivot 9 (.pivot 19 (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 195)) (.leaf 199)) (.leaf 208)) (.leaf 207)) (.leaf 196)) (.leaf 209)) (.leaf 267)) (.leaf 52)) (.leaf 122)))) (.leaf 8)) (.leaf 153)) (.leaf 7))) (.leaf 75)) (.pivot 13 (.pivot 6 (.pivot 8 (.pivot 20 (.pivot 15 (.leaf 28) (.leaf 153)) (.leaf 17)) (.leaf 75)) (.leaf 12)) (.leaf 119))) (.leaf 14)))) 4096 41 (by decide +kernel)
theorem forces_007751 : MaskForcesClause (m := 24) fixedMasks 4096 9 := by
  exact mask_tree_join 5 forces_007752 forces_008493
theorem forces_008960 : MaskForcesClause (m := 24) fixedMasks 34 4105 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 8 (.pivot 7 (.pivot 14 (.pivot 6 (.leaf 41) (.pivot 13 (.leaf 1) (.pivot 4 (.leaf 82) (.pivot 15 (.leaf 25) (.leaf 3))))) (.pivot 13 (.pivot 6 (.leaf 41) (.pivot 15 (.leaf 268) (.leaf 3))) (.pivot 4 (.leaf 82) (.pivot 15 (.pivot 21 (.leaf 219) (.pivot 16 (.pivot 17 (.pivot 19 (.leaf 127) (.pivot 18 (.pivot 20 (.leaf 141) (.pivot 23 (.pivot 6 (.leaf 41) (.pivot 10 (.pivot 11 (.pivot 22 (.leaf 30) (.leaf 19)) (.leaf 78)) (.leaf 77))) (.leaf 23))) (.leaf 80))) (.leaf 210)) (.leaf 20))) (.leaf 3))))) (.pivot 6 (.pivot 14 (.pivot 4 (.leaf 48) (.pivot 19 (.leaf 88) (.pivot 15 (.leaf 272) (.leaf 3)))) (.pivot 4 (.leaf 48) (.pivot 15 (.pivot 13 (.leaf 28) (.pivot 16 (.pivot 17 (.pivot 19 (.leaf 127) (.pivot 18 (.pivot 20 (.leaf 104) (.pivot 23 (.pivot 21 (.leaf 278) (.pivot 10 (.pivot 11 (.pivot 22 (.leaf 30) (.leaf 19)) (.leaf 78)) (.leaf 77))) (.leaf 23))) (.leaf 80))) (.pivot 19 (.leaf 220) (.leaf 79))) (.leaf 20))) (.leaf 3)))) (.pivot 4 (.pivot 15 (.pivot 14 (.leaf 264) (.pivot 13 (.leaf 266) (.leaf 7))) (.leaf 3)) (.pivot 15 (.pivot 16 (.pivot 19 (.leaf 220) (.pivot 23 (.pivot 13 (.pivot 14 (.leaf 1) (.pivot 21 (.leaf 15) (.pivot 17 (.pivot 18 (.pivot 10 (.pivot 11 (.pivot 22 (.leaf 30) (.leaf 19)) (.leaf 78)) (.leaf 77)) (.leaf 80)) (.leaf 79)))) (.pivot 14 (.pivot 21 (.pivot 20 (.leaf 108) (.pivot 17 (.pivot 10 (.pivot 11 (.pivot 18 (.pivot 22 (.leaf 30) (.leaf 19)) (.leaf 80)) (.leaf 78)) (.leaf 77)) (.leaf 79))) (.leaf 9)) (.leaf 7))) (.leaf 23))) (.leaf 20)) (.leaf 3))))) (.pivot 7 (.pivot 4 (.pivot 6 (.leaf 41) (.pivot 13 (.pivot 14 (.leaf 1) (.pivot 21 (.leaf 15) (.pivot 17 (.pivot 15 (.pivot 10 (.leaf 90) (.leaf 77)) (.leaf 3)) (.leaf 210)))) (.leaf 24))) (.pivot 6 (.leaf 41) (.pivot 13 (.pivot 15 (.pivot 16 (.pivot 23 (.pivot 20 (.pivot 21 (.leaf 15) (.pivot 14 (.leaf 1) (.pivot 22 (.pivot 10 (.pivot 17 (.pivot 18 (.pivot 11 (.leaf 30) (.leaf 78)) (.leaf 230)) (.leaf 210)) (.leaf 77)) (.leaf 19)))) (.pivot 17 (.pivot 18 (.pivot 22 (.pivot 10 (.pivot 11 (.leaf 30) (.leaf 78)) (.leaf 77)) (.leaf 19)) (.leaf 105)) (.leaf 104))) (.leaf 23)) (.leaf 20)) (.leaf 3)) (.leaf 24)))) (.pivot 14 (.pivot 4 (.pivot 21 (.pivot 13 (.leaf 1) (.pivot 6 (.pivot 15 (.pivot 10 (.leaf 89) (.leaf 77)) (.leaf 3)) (.leaf 24))) (.leaf 76)) (.pivot 21 (.pivot 13 (.leaf 1) (.pivot 6 (.pivot 15 (.pivot 16 (.pivot 20 (.leaf 108) (.pivot 23 (.pivot 22 (.pivot 19 (.leaf 88) (.pivot 17 (.pivot 10 (.pivot 11 (.pivot 18 (.leaf 30) (.leaf 80)) (.leaf 78)) (.leaf 77)) (.leaf 79))) (.leaf 19)) (.leaf 23))) (.leaf 20)) (.leaf 3)) (.leaf 24))) (.leaf 76))) (.pivot 4 (.pivot 21 (.pivot 13 (.leaf 15) (.pivot 6 (.pivot 10 (.pivot 11 (.pivot 15 (.leaf 89) (.leaf 3)) (.leaf 65)) (.leaf 64)) (.leaf 7))) (.leaf 76)) (.leaf 63))))) (.pivot 7 (.pivot 14 (.pivot 8 (.pivot 21 (.pivot 15 (.leaf 25) (.leaf 3)) (.leaf 18)) (.pivot 6 (.pivot 21 (.pivot 4 (.pivot 9 (.leaf 72) (.pivot 19 (.leaf 52) (.pivot 15 (.pivot 13 (.leaf 7) (.pivot 11 (.pivot 17 (.pivot 10 (.pivot 16 (.pivot 18 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 229)) (.leaf 19)) (.leaf 80)) (.leaf 21)) (.leaf 77)) (.leaf 79)) (.leaf 78))) (.leaf 3)))) (.pivot 15 (.pivot 16 (.pivot 13 (.leaf 7) (.pivot 23 (.pivot 22 (.pivot 19 (.leaf 52) (.pivot 10 (.pivot 20 (.leaf 8) (.pivot 17 (.pivot 11 (.pivot 18 (.leaf 30) (.leaf 80)) (.leaf 78)) (.leaf 79))) (.leaf 77))) (.leaf 19)) (.leaf 23))) (.leaf 20)) (.leaf 3))) (.leaf 18)) (.pivot 15 (.pivot 13 (.pivot 21 (.pivot 4 (.pivot 10 (.leaf 90) (.leaf 77)) (.pivot 16 (.pivot 23 (.pivot 22 (.pivot 19 (.leaf 52) (.pivot 17 (.pivot 10 (.pivot 18 (.pivot 11 (.leaf 30) (.leaf 78)) (.leaf 80)) (.leaf 77)) (.leaf 79))) (.leaf 19)) (.leaf 23)) (.leaf 20))) (.leaf 18)) (.leaf 24)) (.leaf 3)))) (.leaf 40)) (.pivot 8 (.pivot 6 (.pivot 4 (.leaf 48) (.pivot 14 (.pivot 15 (.pivot 9 (.pivot 13 (.leaf 28) (.pivot 21 (.pivot 19 (.leaf 220) (.pivot 16 (.pivot 17 (.pivot 23 (.pivot 20 (.leaf 104) (.pivot 10 (.pivot 11 (.pivot 18 (.pivot 22 (.leaf 30) (.leaf 19)) (.leaf 80)) (.leaf 78)) (.leaf 77))) (.leaf 23)) (.leaf 79)) (.leaf 20))) (.leaf 18))) (.leaf 56)) (.leaf 3)) (.leaf 40))) (.pivot 13 (.pivot 15 (.pivot 4 (.leaf 266) (.pivot 14 (.pivot 21 (.pivot 16 (.pivot 19 (.leaf 220) (.pivot 23 (.pivot 20 (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 17 (.pivot 18 (.pivot 22 (.leaf 30) (.leaf 19)) (.leaf 80)) (.leaf 79)) (.leaf 78)) (.leaf 77)) (.leaf 56)) (.leaf 164)) (.leaf 23))) (.leaf 20)) (.leaf 18)) (.leaf 40))) (.leaf 3)) (.leaf 91))) (.pivot 14 (.pivot 6 (.pivot 21 (.pivot 4 (.pivot 9 (.leaf 72) (.leaf 56)) (.leaf 82)) (.leaf 18)) (.pivot 13 (.pivot 21 (.pivot 4 (.pivot 15 (.pivot 20 (.pivot 10 (.leaf 90) (.leaf 77)) (.leaf 164)) (.leaf 3)) (.leaf 82)) (.leaf 18)) (.leaf 24))) (.leaf 40))))) 34 4105 (by decide +kernel)
theorem forces_009375 : MaskForcesClause (m := 24) fixedMasks 32 4107 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 13 (.pivot 6 (.pivot 14 (.pivot 7 (.leaf 7) (.pivot 15 (.leaf 28) (.leaf 3))) (.pivot 2 (.pivot 15 (.leaf 28) (.leaf 3)) (.leaf 40))) (.pivot 7 (.pivot 14 (.pivot 15 (.leaf 25) (.leaf 3)) (.pivot 2 (.pivot 4 (.leaf 82) (.pivot 15 (.pivot 19 (.leaf 220) (.pivot 20 (.pivot 16 (.pivot 21 (.leaf 219) (.pivot 23 (.pivot 17 (.pivot 18 (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 22 (.leaf 30) (.leaf 19)) (.leaf 78)) (.leaf 77)) (.leaf 72)) (.leaf 80)) (.leaf 79)) (.leaf 23))) (.leaf 20)) (.leaf 58))) (.leaf 3))) (.leaf 40))) (.pivot 14 (.pivot 2 (.pivot 4 (.pivot 15 (.leaf 264) (.leaf 3)) (.pivot 19 (.pivot 15 (.leaf 220) (.leaf 3)) (.pivot 20 (.pivot 15 (.pivot 16 (.pivot 21 (.pivot 23 (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 17 (.pivot 18 (.pivot 22 (.leaf 30) (.leaf 19)) (.leaf 80)) (.leaf 79)) (.leaf 78)) (.leaf 77)) (.leaf 72)) (.leaf 23)) (.leaf 234)) (.leaf 20)) (.leaf 3)) (.leaf 58)))) (.leaf 41)) (.leaf 55)))) (.leaf 0)) (.pivot 7 (.pivot 6 (.pivot 13 (.pivot 20 (.pivot 14 (.leaf 7) (.pivot 2 (.pivot 4 (.pivot 9 (.leaf 166) (.pivot 19 (.leaf 67) (.pivot 15 (.pivot 21 (.leaf 9) (.pivot 17 (.pivot 18 (.pivot 11 (.pivot 10 (.pivot 16 (.pivot 22 (.pivot 23 (.leaf 30) (.leaf 229)) (.leaf 19)) (.leaf 21)) (.leaf 77)) (.leaf 78)) (.leaf 80)) (.leaf 79))) (.leaf 3)))) (.pivot 15 (.pivot 16 (.pivot 23 (.pivot 10 (.pivot 9 (.leaf 71) (.pivot 22 (.pivot 19 (.leaf 67) (.pivot 21 (.leaf 9) (.pivot 17 (.pivot 18 (.pivot 11 (.leaf 30) (.leaf 78)) (.leaf 80)) (.leaf 79)))) (.leaf 19))) (.leaf 77)) (.leaf 23)) (.leaf 20)) (.leaf 3))) (.leaf 40))) (.leaf 58)) (.leaf 0)) (.pivot 13 (.pivot 2 (.pivot 4 (.pivot 20 (.pivot 9 (.leaf 166) (.leaf 117)) (.leaf 58)) (.leaf 48)) (.pivot 14 (.pivot 21 (.pivot 4 (.pivot 20 (.pivot 9 (.pivot 19 (.leaf 52) (.pivot 15 (.pivot 10 (.leaf 165) (.leaf 49)) (.leaf 3))) (.leaf 117)) (.leaf 58)) (.leaf 48)) (.leaf 18)) (.leaf 40))) (.leaf 0))) (.pivot 2 (.pivot 14 (.pivot 6 (.pivot 13 (.pivot 4 (.pivot 21 (.pivot 20 (.pivot 15 (.pivot 10 (.leaf 89) (.leaf 77)) (.leaf 3)) (.leaf 58)) (.leaf 76)) (.pivot 15 (.pivot 16 (.pivot 20 (.pivot 21 (.pivot 23 (.pivot 10 (.pivot 9 (.leaf 71) (.pivot 22 (.pivot 19 (.leaf 67) (.pivot 11 (.pivot 17 (.pivot 18 (.leaf 30) (.leaf 80)) (.leaf 79)) (.leaf 78))) (.leaf 19))) (.leaf 77)) (.leaf 23)) (.leaf 76)) (.leaf 58)) (.leaf 20)) (.leaf 3))) (.leaf 0)) (.pivot 13 (.pivot 4 (.pivot 21 (.pivot 20 (.pivot 15 (.pivot 10 (.leaf 89) (.leaf 49)) (.leaf 3)) (.leaf 58)) (.leaf 76)) (.leaf 48)) (.leaf 0))) (.pivot 6 (.pivot 13 (.pivot 20 (.pivot 15 (.pivot 10 (.pivot 9 (.leaf 93) (.pivot 4 (.pivot 19 (.leaf 67) (.leaf 111)) (.leaf 63))) (.leaf 64)) (.leaf 3)) (.leaf 26)) (.leaf 0)) (.leaf 55))) (.pivot 14 (.pivot 13 (.pivot 6 (.pivot 21 (.pivot 15 (.pivot 9 (.pivot 20 (.pivot 10 (.leaf 93) (.leaf 77)) (.leaf 58)) (.leaf 56)) (.leaf 3)) (.leaf 18)) (.leaf 41)) (.leaf 0)) (.leaf 40))))) 32 4107 (by decide +kernel)
theorem forces_008959 : MaskForcesClause (m := 24) fixedMasks 32 4105 := by
  exact mask_tree_join 1 forces_008960 forces_009375

#print axioms forces_008493
#print axioms forces_007751
#print axioms forces_008960
#print axioms forces_009375
#print axioms forces_008959

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009630 : MaskForcesClause (m := 24) fixedMasks 0 4137 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 8 (.pivot 6 (.pivot 14 (.pivot 1 (.pivot 2 (.leaf 41) (.pivot 9 (.pivot 13 (.leaf 7) (.pivot 21 (.pivot 4 (.leaf 48) (.pivot 15 (.leaf 25) (.leaf 3))) (.leaf 18))) (.leaf 122))) (.pivot 13 (.leaf 7) (.leaf 0))) (.pivot 2 (.pivot 1 (.leaf 41) (.pivot 13 (.pivot 9 (.pivot 15 (.leaf 28) (.leaf 3)) (.leaf 122)) (.leaf 0))) (.leaf 40))) (.pivot 1 (.pivot 13 (.pivot 2 (.pivot 14 (.leaf 1) (.pivot 9 (.pivot 4 (.leaf 82) (.pivot 15 (.leaf 268) (.leaf 3))) (.leaf 122))) (.pivot 14 (.pivot 15 (.leaf 25) (.leaf 3)) (.leaf 40))) (.leaf 4)) (.leaf 12))) (.leaf 75)) (.pivot 2 (.pivot 1 (.pivot 14 (.pivot 8 (.pivot 6 (.pivot 4 (.leaf 48) (.pivot 9 (.pivot 21 (.pivot 13 (.leaf 1) (.pivot 15 (.leaf 272) (.leaf 3))) (.leaf 74)) (.leaf 122))) (.pivot 13 (.leaf 1) (.leaf 4))) (.leaf 75)) (.leaf 10)) (.pivot 6 (.pivot 8 (.pivot 13 (.pivot 14 (.pivot 9 (.pivot 20 (.pivot 15 (.leaf 28) (.leaf 3)) (.leaf 58)) (.leaf 122)) (.leaf 10)) (.leaf 0)) (.leaf 75)) (.leaf 12))) (.leaf 14))) 0 4137 (by decide +kernel)
theorem forces_008958 : MaskForcesClause (m := 24) fixedMasks 0 4105 := by
  exact mask_tree_join 5 forces_008959 forces_009630
theorem forces_007750 : MaskForcesClause (m := 24) fixedMasks 0 9 := by
  exact mask_tree_join 12 forces_007751 forces_008958
theorem forces_004860 : MaskForcesClause (m := 24) fixedMasks 0 8 := by
  exact mask_tree_join 0 forces_004861 forces_007750
theorem forces_000000 : MaskForcesClause (m := 24) fixedMasks 0 0 := by
  exact mask_tree_join 3 forces_000001 forces_004860

#print axioms forces_009630
#print axioms forces_008958
#print axioms forces_007750
#print axioms forces_004860
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1984, 1984, 1984, 2016, 2016, 1920, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 168, 176, 257, 258, 260, 296, 304, 552, 560, 577, 578, 580, 584, 592, 1064, 1072, 1089, 1090, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088], [66, 514, 1026], [68, 516, 1028], [129], [130], [132]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,7), (1,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24582, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨49164, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (3,6), (0,7), (3,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12384, ⟨[(0,6), (1,6), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081354, ⟨[(1,6), (3,6), (1,7), (3,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨1052768, ⟨[(0,6), (1,6), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24768, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 514, 1026]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065152, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨2105536, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨20640, ⟨[(0,6), (2,6), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2129932, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1065061, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨2105350, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 514, 1026]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6291468, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨1065123, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨2101253, ⟨[(0,6), (2,6), (0,7), (2,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4198409, ⟨[(0,6), (3,6), (0,7), (3,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨69657, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨70153, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065618, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨8392729, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12617, ⟨[(0,6), (1,6), (0,7), (3,7), (1,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49536, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨1065354, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨37137, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41280, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨37152, ⟨[(0,6), (3,6), (0,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨13077504, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37187, ⟨[(0,6), (3,6), (0,7), (1,7), (1,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨73754, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨4202506, ⟨[(1,6), (3,6), (1,7), (3,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨8396826, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨10250, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [66, 514, 1026]⟩⟩,
  .edge ⟨1179658, ⟨[(1,7), (3,7), (1,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨1310730, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨9226, ⟨[(1,7), (3,7), (1,9), (3,9)], [66, 514, 1026]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4198673, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20485, ⟨[(0,6), (2,6), (0,7), (2,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨4198723, ⟨[(0,6), (3,6), (0,7), (1,7), (1,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨69649, ⟨[(0,6), (4,6), (0,7), (4,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨70467, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49800, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨8392721, ⟨[(0,6), (4,6), (0,7), (4,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8393539, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨338, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨5443, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6467, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655683, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540832, ⟨[(0,6), (2,6), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786755, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557608, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20675, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨652, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨557228, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052675, ⟨[(0,6), (1,6), (0,7), (1,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4211072, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨82816, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨41544, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨8405888, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20881, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21888, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨22912, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨672128, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨532576, ⟨[(0,6), (1,6), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨803200, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨4198789, ⟨[(0,6), (3,6), (0,7), (2,7), (2,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨71689, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74304, ⟨[(1,6), (4,6), (1,8), (4,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨594, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨81940, ⟨[(2,6), (4,6), (2,7), (4,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨2101408, ⟨[(0,6), (2,6), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨2101641, ⟨[(0,6), (2,6), (0,7), (3,7), (2,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5129, ⟨[(0,7), (3,7), (0,9), (3,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6153, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655369, ⟨[(0,7), (3,7), (0,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786441, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8393605, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨404, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨5509, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6533, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655749, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786821, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557162, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540774, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130964, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨42002, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨12485, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨70533, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨42560, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨168480, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4202700, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨75980, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨6688, ⟨[(0,8), (4,8), (0,9), (4,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨70176, ⟨[(0,6), (4,6), (0,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532677, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202816, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨8397632, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨9536, ⟨[(1,8), (3,8), (1,9), (3,9)], [66, 514, 1026]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10560, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [66, 514, 1026]⟩⟩,
  .edge ⟨1179968, ⟨[(1,8), (3,8), (1,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨1311040, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨40970, ⟨[(1,6), (3,6), (1,7), (3,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨12850, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1064966, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨50196, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨20582, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541065, ⟨[(0,6), (2,6), (0,7), (3,7), (2,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25984, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨27008, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨1196416, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨1327488, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨38467, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨586, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨24970, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66, 514, 1026]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24739, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨1082944, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨557065, ⟨[(0,6), (3,6), (0,7), (3,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨553, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨4198688, ⟨[(0,6), (3,6), (0,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8393008, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5408, ⟨[(0,8), (3,8), (0,9), (3,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50725, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [68, 516, 1028]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655648, ⟨[(0,8), (3,8), (0,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540677, ⟨[(0,6), (2,6), (0,7), (2,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786720, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50758, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4202886, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨74630, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨8397702, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨14726, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [66, 514, 1026]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨663942, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨795014, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨12454, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨532483, ⟨[(0,6), (1,6), (0,7), (1,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10630, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [66, 514, 1026]⟩⟩,
  .edge ⟨1180038, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨1311110, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [66, 514, 1026]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37905, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41065, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨24677, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨1052838, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8393504, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨42531, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,8), (4,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨18816, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2228608, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 516, 1028]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359680, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨36970, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49321, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨50353, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4202787, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨74531, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨8397603, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨10531, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [66, 514, 1026]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179939, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨1311011, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨1081548, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨38068, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨558097, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052869, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50816, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨660, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9606, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [66, 514, 1026]⟩⟩,
  .edge ⟨9507, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [66, 514, 1026]⟩⟩,
  .edge ⟨17792, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨8405020, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨540972, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17420, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨4210981, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨82725, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8405797, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨17701, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨41164, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨49354, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4211014, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨82758, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨8405830, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨17734, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37036, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6316, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4198572, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1183916, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786604, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8392892, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨69820, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8397020, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [66, 514, 1026]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨73948, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨1179852, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨1310924, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨10444, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [66, 514, 1026]⟩⟩,
  .edge ⟨8405177, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨82105, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨1196201, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨1327273, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (4,10)], [68, 516, 1028]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4210857, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨26793, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨8396921, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨73849, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨1179753, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨1310825, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨4202601, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨10345, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [66, 514, 1026]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2228393, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨2359465, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨18601, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2232329, ⟨[(0,6), (2,6), (0,7), (3,7), (2,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21137, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12881, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3145734, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨1183753, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2236521, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (1,8), (2,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨2359308, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨18444, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2228236, ⟨[(2,7), (3,7), (2,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨2130304, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨557344, ⟨[(0,6), (3,6), (0,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8405516, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨8405012, ⟨[(2,6), (4,6), (2,7), (4,7)], [68, 516, 1028]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21044, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨663756, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [66, 514, 1026]⟩⟩,
  .edge ⟨655532, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8397322, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨74250, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨25226, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨8393225, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2363401, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,10), (4,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572867, ⟨[(0,6), (1,6), (0,7), (1,7)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5292, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9420, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [66, 514, 1026]⟩⟩,
  .edge ⟨2621635, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26917, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨49445, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨1196325, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨1327397, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (4,10)], [68, 516, 1028]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8405210, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨21706, ⟨[(0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨82138, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨22730, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨4210890, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨803018, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨671946, ⟨[(0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨38002, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105507, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨3145891, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨42097, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨4198506, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨37253, ⟨[(0,6), (3,6), (0,7), (2,7), (2,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨69754, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8392826, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5226, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17610, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨6250, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18634, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨655466, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786538, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228426, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨2359498, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨557445, ⟨[(0,6), (3,6), (0,7), (2,7), (2,8), (3,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22854, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨49428, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨9321, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [66, 514, 1026]⟩⟩,
  .edge ⟨41234, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [66, 514, 1026]⟩⟩,
  .edge ⟨17577, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨41350, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨38533, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (2,7), (2,8), (4,8)], [65, 514, 516, 520, 528, 544, 576, 1026, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨803142, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (4,10)], [68, 516, 1028]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨672070, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨49478, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨41251, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66, 514, 1026]⟩⟩,
  .edge ⟨18725, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2228517, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨2359589, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨18758, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2228550, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [68, 516, 1028]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359622, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨42630, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [66, 514, 1026]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BL8HAezBAL8ZABdLAAqPAAHFAAAcAAXDAAKNAAAYAAMRAACWAAObAAAAAAQdAAAUAASTAAD0AAUpAAB0AAWfAAAGAAA4AAZdAAAUAAbRAACWAAfNAAebAAAIAAACAApJAAiTAAD0AAkrAACUAAobAAnfAAAGAAIgAAACAABgAAsRAACWABANAAvDAAAYAAxbAAAIAA3FAA0dAABQAA2fAAAGAAAyAA_dAA6TAAD0AA-JAA9fAAAGAAIYAACkAAACABMdABDFAABQABLDABGbAAAAABITAAD0ABKfAAAGAAA4AABSABQDABPbAAAAAAAOABcFABTTAAD0ABbbABWrAAAkABaJABZfAAAGAAAyAABgAAAOAABSAFdDAEKRAC3PAByFABjdAABQABlbAAAAABnNAABSABprAAAkABrfAAAGABtTAABwABvpAAB0ABxVAACaAAC6ACEdAB1NAABuAB3bAAAAAB5pAAA0AB7fAAAGAB9VAACAACDTACAJAAB-ACCnAADeAACGAAC6ACSNACHbAAAAACJJAABgACLrAACYACNpAAB0ACPfAAAGACRVAABiAACyACUbAAAAACuJACXfAAAGACZhAAAoACbpAAB0ACdrAACYACfvAAAuAChVAACaACtTACktAAAmACsnACnXAACcACpjAACeACrlAACgAAA8AACGAACOACwrAACYACypAAB0AC0fAAAGAC2VAACaAACyADTNAC6bAAAAADMFAC9dAABQAC_rAAAkADBJAABgADDpAAB0ADFTAADqADLnADIfAAAGADKVAABiAAFKAABoADOJAABgADQpAAB0ADSTAADqAAFMADVbAAAAADXpAAB0AEJdADaFAABQADyJADdfAAAGADfhAAAoADhvAAAuADjVAACaADxTADmtAAAmADwnADvrADqjAACeADslAACgADuXAACcAAA8AAASAACGAACOAEITAEHnAD2fAAAGAEGrAD5jAACeAD7lAACgAD9XAACcAD_VAACaAEBhAAAqAEDtAAAmAEFvAAHKAAA8AAASAACGAAFMAAAOAEMbAAAAAFSNAExPAEQdAABuAESFAABSAEuJAErnAEWpAAB0AEYfAAAGAEahAAAoAEcrAAHUAEevAAAuAEgTAACQAEiVAACaAEkXAACcAEmjAACeAEolAACgAEqtAAAmAAA8AEtfAAAGAAG4AEwfAAAGAAIQAFPdAE0FAABQAFOJAE3fAAAGAFNnAE6pAAB0AE8hAAAoAFMrAE_vAAAuAFBjAACeAFDlAACgAFFTAACQAFHVAACaAFJXAACcAFLtAAAmAAA8AAG2AAG4AACkAFRfAAAGAAAyAFYdAFVFAABQAFXfAAAGAAA4AFcPAFbfAAAGAAA4AAAOAILFAG2PAF3RAFidAABQAFwNAFlbAAAwAFnrAAAkAFpJAACkAFrfAAAGAFtpAAFIAFvVAACaAAC0AFyrAAAkAF0JAACkAF2TAABwAACQAGXNAF6bAAC2AF8fAAAGAGWJAF_dAABQAGBrAAAkAGDhAAAoAGVnAGGvAAAuAGIpAAFIAGKTAABwAGMVAACaAGOXAACcAGQjAACeAGSlAACgAGUtAAAmAAA8AAG4AAIUAG1JAGadAABQAGcfAAAGAGeTAABwAG0bAGhrAAAkAGznAGkhAAAoAGmjAACeAGovAAAuAGypAGrVAACaAGtXAACcAGvlAACgAGxtAAAmAAA8AADQAAG4AAA4AABgAG4dAABQAIGRAHVNAG8fAAAGAG-bAAAwAHArAAAkAHSJAHDhAAAoAHFvAAAuAHHtAAAmAHRnAHKjAACeAHMVAACaAHOlAACgAHQXAACcAAA8AABoAHUVAACaAAC0AHXrAAAkAHvJAHafAAAGAHchAAAoAHubAHfvAAAuAHhtAAAmAHtnAHkVAACaAHspAHnjAACeAHpXAACcAHrlAACgAAA8AAAQAABoAAAOAIFTAIEnAHzfAAAGAIDbAH2XAACcAH4jAACeAH6VAACaAH8hAAAqAH-lAACgAIAtAAAmAICvAAHKAAA8AAAOAABoAACQAIIrAAAkAIKfAAAGAAAyAJ5RAJEPAIddAIQJAAB-AISrAACYAIcbAIVNAAAOAIXVAACAAIZXAACCAIbfAAAGAACyAAAeAI5JAIgrAACYAI4bAIjNAAAwAIlfAAAGAInhAAAoAI3pAIqvAAAuAIstAAAmAI2nAIvjAACeAIxVAACaAIzXAACcAI1lAACgAAA8AACwAADYAAACAI7rAACYAJDbAI-NAAAwAJAfAAAGAJCVAACaAACyAAACAJqJAJpNAJIbAAAwAJKfAAAGAJMhAAAoAJOvAAAuAJapAJRjAADQAJTlAADSAJVtAAAmAJXVAACaAJZXAACcAAA8AJorAJndAJetAAAmAJgVAACaAJijAAGkAJklAAHMAJmXAACcAAA8AAACAAAeAABSAJ4NAJtbAAAwAJ3dAJ2rAJxjAAGkAJzfAAAGAJ1VAACaAAC0AAAeAAACAABSALRPAKsNAKlJAJ-fAAAGAKAhAAAoAKknAKDvAAAuAKVbAKGdAAAOAKIrAAASAKUpAKLjAACeAKNVAACaAKPXAACcAKRlAACgAKTtAAAmAAA8AADYAKjdAKirAKZjAACeAKblAACgAKdVAACaAKfXAACcAKhtAAAmAAA8AAAeAAACAAG4AKnfAAAGAKrdAKqbAAAOAAIUAAIQALKdALJJAKwfAAAGALIbAKzhAAAoAK3jAK2nAACeAAG4ALHnAK6lAACgALGpAK9vAAAuALFrALAVAACaALCXAACcALEtAAAmAAA8AAIsAADQAAD-AAA4AABgALQJALPnALOfAAAGAAIgAACwAABgALzdALubALtJALWfAAAGALsrALZhAAAoALbjAAGkALrnALelAACgALqpALhvAAAuALpNALkVAACaALmXAACcALotAAAmAAA8AABSAAEaAAD-AAG2AACkALyNALxfAAAGAAIYAABSAL7NAL6bAL5JAL4fAAAGAAAyAACkAAACAABSATOLAPPPANMdAMBFAAAcAMNDAMEbAADuAMGNAAAYAMIRAACWAMKpAAAiAMMfAAEyAAA4AMPRAACWAMtNAMSbAAAOAMUfAAEyAMWpAAAQAMsJAMrrAMaTAAD0AMcnAABoAMeVAAIWAMgXAAGiAMihAAGIAMkjAAGeAMmlAAGgAMotAAGOAMqvAAGGAAA8AAAeAAIUAMvfAAEyANLbANKJANFpAM0jAAGKAM2lAAGMAM4XAAGQAM6TAAD0ANErAM9VAAIWAM_hAAGIANBtAAGOANDvAAGGAAA8AAIsANJrANIjAAGeAADQAAGqAABgAAA4ANOFAAAcAOODANxbANSNAAAYANURAACWANWfAADUANwJANZTAAD0ANtpANcnAAEWANerAAHuANgVAABMANiXAABGANkhAABAANmjAABIANolAABKANqtAABCANsvAABEAAA8ANvVAABMAADwAAIQANzNAAAYAN1RAACWAONfAN4pAAAKAN6TAAD0AN8nAADyAOMhAOLjAOKlAOBrAAGeAOJvAOIVAOHXAOGtAAA8AADIAADOAADMAADKAADSAADQAACOAAA4AOuNAOtbAOSRAACWAOUfAAEgAOsJAOXrAAASAOrpAOaTAAD0AOcnAACGAOeVAAISAOgXAAGcAOihAAGUAOkjAAGWAOmlAAGYAOotAAGaAOqvAAGSAAA8AADYAAIQAAACAOwRAACWAPObAPNJAO0TAAD0AO4nAO3fAADyAAIgAPMpAPLXAPKjAPJlAO-rAAGeAPIVAPHfAPGhAPFtAPEvAAA8AAFqAAFmAAFoAAIgAAFsAAIcAAIeAAIOAADYAABgAAACAPRRAACWASFdAQOFAPvNAPWbAAEiAPYDAAAYAPafAAAEAPuJAPtrAPevAAFUAPgjAAG0APilAAGwAPkTAAD0APmVAAFYAPoXAAGyAPqhAACSAPstAAAgAAA8AAG2AAIUAQLbAPyDAAACAQKJAP1fAAAEAQJrAP4TAAD0AP6jAAG0AP8lAAGwAQIpAP_vAAFUAQBVAAFYAQDXAAGyAQFhAACSAQHtAAAgAAA8AADQAAG2AABgAQNfAAAEAAA4ARMDAQvbAQSNAAAYAQUfAADUAQuJAQXTAAD0AQrpAQanAAEWAQqrAQdVAABMAQfXAABGAQhhAABAAQjjAABIAQllAABKAQntAABCAQpvAABEAAA8AAG2AQtVAABMAADwAACkAQxNAAAYAQzTAAD0ARLfAQ2pAAAKARKJAQ5nAADyARJrARIVARHXARGhARFjARElARDtARCvAAA8AADKAADIAADSAADQAACOAADOAADMAAASAACkAAA4ARobARnNARQfAAEgARmJARlrARUjAAGuARWTAAD0ARkpARZlAAGYARbVAAISARdXAAGcARfhAAGUARhtAAGaARjvAAGSAAA8AAEaAAG2AACkAABSASENASDfARsTAAD0ARunAADyASCjASBlARypAAGWASAXAR_JAR-rAR9VAR8hAR7tAR6vAAA8AAEKAAEGAAEIAAFOAAAeAACkAAEMAAEQAAEOAAIYAABSASpNASMbASJDAAAYASLfAAEgAAAyASODAAAYASoFASnfASmVASTnAADyASVrAAAWASXTAAD0ASlXASkjASjlAScpAAGWASihAShtASgvAAA8AAB8AAB2AAB4AACIAACEAACCAACAAAAyAAACATNbASuDAStfAADUAAAyATMFASxTAAD0ATLpAS2rAS1fAAAWAAAyATKfAS5nAADyATJVATIXATHjATGlATFJATEhATDtATCvAAA8AAB8AAB2AAB4AABgAACIAACEAACCAACAAAAyAAAQAABSAAAOAawRAXvPAVCdATxFATYDATVNAABSATXbAAACAAAIAToNATbbAAAOATdfAAAEATfTAABwATnjATinAACEATkpAAAQATmJAACkAADWAAC8ATqfAAAEATsTAABwATunAADeATwJAACkAACQAUDDAUANAT1bAAAOAT3nAADeAT5pAAAQAT7TAADqAT9fAAAyAT_XAAEqAADCAUCbAADsAAAIAUhNAUGbAAAOAUIfAAAyAUKpAAAQAUgrAUdTAUOnAADeAUQVAAFSAUSXAAEqAUUhAAB4AUWjAAEsAUYlAAEuAUatAAB2AUcvAAB8AAA8AUfjAAEsAAC8AAAeAU7TAUkfAAAyAUmnAADeAU6bAUpVAADgAU5pAUsXAADiAUujAADkAUwlAADmAU4JAUzhAAB4AU1tAAB2AU3vAAB8AAA8AAHsAAAMAAAIAVBbAU-nAADeAVAXAADiAADCAAAIAWQFAVzNAVWbAVHDAABSAVJfAAA4AVTjAVMnAACeAVOrAAASAVQTAABwAVSXAADOAADCAVVTAABwAAC8AVYDAABSAVirAVbfAAAWAVdjAAEsAVflAAEuAVhTAABwAAC8AVkTAABwAVqnAVnfAADyAVpjAACeAAC8AVwpAVtjAADQAVvfAAFCAAC8AVyJAACkAADWAWBDAWAbAV3fAADUAV5TAABwAV_jAV8nAACeAV-pAABIAAAMAAC8AAAIAWDTAABwAWNfAWGnAADyAWIrAAAWAWMbAWLJAACkAACQAAAIAWPJAACkAACQAXMDAW7bAWaNAWVTAADqAWXfAAA4AWZJAABgAAG-AWcfAADUAW2JAWxTAWgnAAEWAWihAABAAWkvAABEAWwpAWnjAABIAWplAABKAWrVAABMAWtXAABGAWvtAABCAAA8AAAMAW1pAW0jAABIAAC8AAAMAW6TAW5VAABMAADaAAG-AXLNAXGnAW_jAABmAXBlAABqAXDJAABgAXFTAADqAAG-AXIJAABgAXKTAADqAAG-AAAIAXuNAXtbAXQfAAA4AXmTAXTrAAASAXlpAXWVAADMAXkJAXZjAADQAXblAADSAXdXAADOAXfhAACOAXhtAADIAXjvAADKAAA8AACyAADYAXsJAXrjAXqpAADQAADYAAC8AAG-AAACAADcAY5DAYkbAX7NAX2FAX1dAAACAAAUAX4TAADqAX6JAABgAAFMAX_FAX-dAAACAAAUAYBfAADUAYZTAYEnAAEWAYYdAYXpAYIVAABMAYWJAYLhAABAAYNvAABEAYPXAABGAYRjAABIAYTlAABKAYVtAABCAAA8AAFEAAAMAAAUAYjJAYipAYdnAAEWAYhdAYgXAABGAADCAAAUAAAMAAFMAY4NAYzFAYydAYpfAAAEAYrTAADqAYxjAYunAABmAYwrAAG0AACUAAC8AAAUAY1TAADqAY3JAABgAAFMAAAIAaLFAaKdAY9fAAAEAZnNAZkTAZRbAZCvAADKAZQrAZFVAADMAZHXAADOAZJjAAG0AZLlAAGwAZNtAAAgAZPhAACOAAA8AACUAZjrAZUjAAG0AZWlAAGwAZYvAAG6AZaVAAFYAZiJAZdXAAGyAZfhAACSAZhtAAAgAAA8AAC0AACUAZmXAAGyAADCAaBTAaArAZrnAAEAAZ9JAZuvAAFUAZ8bAZxVAAFYAZzXAAGyAZ1hAACSAZ3jAAG0AZ5lAAGwAZ7tAAAgAAA8AAAIAZ_VAAFYAAHsAACUAaJJAaIbAaHrAaGjAAG0AAC8AACUAAAIAACQAAAUAavNAaubAalTAaQfAAA4AakpAajdAaUVAADMAaWjAADQAaYlAADSAaiJAabXAADOAadhAACOAaftAADIAahvAADKAAA8AAFEAAAUAAEkAatdAaofAAA4AaspAarjAADQAAC8AAEkAAAUAAESAABSAduPAcvNAbcDAa1FAABSAa_dAa4bAAAOAa8nAa7fAADyAAA6Aa-fAAFkAAA6AbBTAADqAbbfAbEnAADyAbGbAADUAbaJAbZjAbKpAAAKAbYlAbNrAAIIAbXVAbWXAbVhAbUtAbTvAAA8AAEmAAD2AADEAADCAAD6AAECAAD-AAG-AAA6Ab6FAb5fAbgbAAFiAbidAAAEAbkTAABwAbmnAADyAborAAAWAbqpAAFCAb4vAb3VAb2XAb1hAb0jAbzlAbytAAA8AAD2AAECAAD-AADEAADCAAD6AAEmAAA6AcufAcBTAb-bAAB6AcAdAABaAAACAcDnAADyAcZdAcGbAAAOAcYvAcJpAAAQAcXrAcWVAcVXAcUhAcTjAcSlAcRtAAA8AAD2AAECAAD-AADEAADCAAD6AAAeAAEmActJAcsbAcrpAcqVAcpXAcohAcnjAcmlAcltAckvAAA8AAEmAAD2AAECAAD-AADEAADCAAD6AADYAAACAAG-AAA6AdtbAc0DAczfAADUAAA6AdSFAc3TAABwAdRfAdQJAc7dAAAEAc9nAADyAc_rAAAWAdPpAdOVAdNXAdMhAdLjAdKlAdJtAdIvAAA8AAEmAAD2AAECAAD-AADEAADCAAD6AAAMAABgAAA6AdsdAdrfAdWTAABaAdYnAADyAdqJAdppAdojAdnlAdmVAdlXAdkhAdjtAdivAAA8AAEmAAD2AADEAADCAAD6AAECAAD-AAAMAABgAAA6AADcAAAIAeydAdzFAdyfAAAEAAA6AeTDAd4bAd3fAADUAAA6AeSNAeRfAd8TAADqAd-nAADyAeQJAePjAeCpAAAKAeOlAeNVAeMXAeLhAeKtAeJvAAA8AAEmAAD2AADEAADCAAD6AAECAAD-AACkAAA6AAAIAexbAewNAevfAeYTAAB6AeanAADyAeuJAetpAesrAerVAeqXAephAeojAenlAemtAelvAAA8AAEmAAD2AAECAAD-AADEAADCAAD6AACUAAEkAACkAAA6AABSAAESAAAUA1lDAo6FAipPAe4NAABSAgeRAfRdAe8bAAACAfKLAe_ZAAAUAfBfAAAEAfDpAAA0AfFJAACkAfHnAABoAfJVAAFSAAEeAfMpAAA0AfOTAABwAfQJAACkAAEUAfjbAfUfAADUAfeLAfXZAAESAfZJAACkAfbrAAAeAfdVAABMAAEeAfgTAABwAfiJAACkAAEUAgFLAfuZAfnfAAA6AfpTAABwAfrpAAEkAftVAAD6AAC6Af6rAfxfAAAWAfzjAAEsAf1lAAEuAf3JAACkAf5TAABwAAGoAf8JAACkAgCnAf_fAAByAgBTAABwAAGoAgETAABwAAGoAgTrAgIpAAGqAgKTAABwAgSZAgNfAAAWAgRVAgQJAACkAAEUAAC6AAAIAgVTAABwAgdZAgapAgZJAACkAAEUAgcJAACkAAEUAAAIAhqbAhBLAgiZAAESAgkdAAACAgmfAADUAhAJAgpTAABwAg7pAgsrAAAeAgujAABIAgwlAABKAgyVAABMAg0XAABGAg2hAABAAg4tAABCAg6vAABEAAA8Ag9rAAAeAg_VAABMAADwAAA2AhDTAABwAhnZAhGfAADUAhepAhJdAAACAhLrAAAeAhdJAhcnAhPVAABMAhRXAABGAhThAABAAhVjAABIAhXlAABKAhZtAABCAhbvAABEAAA8AAG4AAEUAhmJAhhdAAACAhjrAAAeAhlVAABMAADwAAEUAhpfAADUAAA6AiMLAhvZAhufAAFuAAA4AiLfAhydAAAEAh0TAABwAh2pAAAKAiKJAh5rAAAWAh7nAAByAiJVAiIXAiHhAiGjAiFlAiEtAiDvAAA8AADKAADIAADSAADQAACOAADOAADMAAGoAAA4AioZAinfAiQdAAAEAiSpAAAKAiUTAABwAiWrAAAWAimnAilVAikXAijhAiijAihlAigtAifvAAA8AADKAADIAADSAADQAACOAADOAADMAACGAAA4AAAIAlVdAkANAi_RAiubAAACAi6LAixZAADcAiznAACwAi1JAABgAi3fAAAEAi5VAAFYAAEeAi8JAABgAi-TAADqAAEUAjfLAjCZAADcAjEfAAAEAjeJAjHbAAACAjdrAjKpAADYAjMvAAFUAjOTAACQAjQnAACwAjSVAAFYAjUXAAGyAjWhAACSAjYjAAG0AjalAAGwAjctAAAgAAA8AAG2AAA2AjhfAAAEAj_ZAj-rAjlbAAACAjnpAADYAj7JAjqvAAFUAjsTAACQAj6nAjvVAAFYAjxXAAGyAjzhAACSAj1jAAG0Aj3lAAGwAj5tAAAgAAA8AAG4Aj9TAADqAAEUAAG2AAA6AkCbAAACAlSRAkrLAkGfAAAEAkgJAkJvAAFUAkfrAkMpAADYAkOVAAFYAkeTAkRZAAG-AkTnAAFWAkVXAAGyAkXhAACSAkZjAAG0AkblAAGwAkdtAAAgAAA8AAC6AAASAkoZAkjVAAD6AknTAkmnAAFWAAFGAAC6AkqVAAFYAAEeAlJJAkufAAAEAlIrAkxpAADYAlDTAk0vAAFUAlCZAk3VAAFYAk5XAAGyAk7hAACSAk9jAAG0Ak_lAAGwAlBtAAAgAAA8AAAIAlHZAlGVAAFYAAC6AAAIAAASAlRZAlQrAlNfAAAEAlPVAAFYAAHyAAASAAAIAlUfAAAEAAA4An5RAmqNAlnbAliLAlbZAAAIAldfAAA4AlfJAABgAlhTAADqAAGmAlkTAADqAlmJAABgAAEUAmVLAlyZAlrfAAA6AltTAADqAlvpAAAMAlxVAAD6AAFKAl-rAl1jAAG0Al3lAAGwAl5fAAAWAl7JAABgAl9TAADqAAGmAmAJAABgAmKnAmDfAACuAmFjAAD-AmHlAAECAmJTAADqAAGmAmSpAmNfAAAKAmRVAmQTAADqAAGmAAEeAmUTAADqAAGmAmdrAmYpAAGqAmaJAABgAmcTAADqAAEUAmpZAmkpAmhTAADqAmjJAABgAAEUAmmJAABgAmoTAADqAAEUAAAUAn4bAmtfAADUAnfLAnGZAnDTAmyvAAEmAm0rAAAeAm2hAADEAm4VAABMAm6XAABGAm8tAABCAnCpAm_jAABIAnBlAABKAAA8AAAQAnFVAABMAAFKAncJAnJrAAAeAnbpAnMVAABMAnaTAnPhAABAAnRvAABEAnTjAABIAnVlAABKAnXXAABGAnZtAABCAAA8AAFKAAAQAneVAABMAAEeAn3ZAnirAAAeAnkVAABMAn2JAn1TAnohAABAAnqvAABEAn0pAntXAABGAnvjAABIAnxlAABKAnztAABCAAA8AAAQAAFKAAE0AAAUAAAOAn9bAn8fAADUAAAyAo5NAocZAoDLAoCfAAEwAAAyAoHrAoGfAAAWAAAyAobfAoKTAADqAoajAoZlAoOpAAAKAoYVAoXXAoWhAoVtAoUvAAA8AAB8AAB2AAB4AADiAADgAAEuAAEsAAAyAo4LAo3fAogrAAAWAoiTAADqAo2JAo1VAo0XAozjAoylAopnAACuAorpAAAKAoxhAowtAovvAAA8AAB8AAB2AAB4AAEuAAEsAACCAACAAAB-AAAyAAAUAAAOAxGPAtXdAqoNApZRApAbAAAOApQZApDLAAAUApFpAAAQApHVAACAApJXAACCApLfAAAyApNJAABgApPTAADqAAEUApSpAAAQApUfAAAyApWJAABgApYVAAFSAAEeAp7LApcZAAAUApebAAAOAp4JAphnAABoApjTAACQAplpAAAQAp3rApoVAAH-ApqXAAICApsfAAFkApuhAAHiApwjAAIIApylAAIKAp0tAAHmAp2vAAHeAAA8AAAkAp6fAAFkAAA2Ap9bAAAOAqfZAqAfAAFkAqenAqDjAAHqAqFlAAHoAqVJAqITAACQAqKVAAHgAqMXAAHkAqUrAqPhAAHiAqRtAAHmAqTvAAHeAAA8AAImAqXVAAHgAqdrAqaXAAHkAqcTAADqAAEUAACyAAG4AqlJAqiTAACQAqkfAAFkAAA6AqnfAAFkAAA2ArkRAqrbAADsArHZAquLAAAUAqwpAAA0AqyVAACAAq0fAAAyArGTArFnAq4XAACCAq6jAACEAq8lAACIArEJAq_hAAB4ArBtAAB2ArDvAAB8AAA8AAHyAACGAAC6ArjLArKfAAAyArMpAAA0ArOnAABoArQVAAFSAriJArhTArgrArVXAAEqArXhAAB4ArZjAAEsArblAAEuArdtAAB2ArfvAAB8AAA8AAAkAAC6AAEeAAAIAsmbAsFLAroTAAHIArqZAAAUAsCJAr9pArufAAAKArwVAABMAryXAABGAr0hAABAAr2jAABIAr4lAABKAr6tAABCAr8vAABEAAA8Ar_VAABMAsBfAADUAADwAsEfAADUAAA2AsjZAsITAAHIAsKfAADUAsiJAsfpAsOjAABIAsenAsRlAABKAsdrAsUVAABMAsWXAABGAsYhAABAAsatAABCAscvAABEAAA8AAImAAD-AshVAABMAADwAAEUAslfAADUAAA6AtALAspZAAAUAs_fAssTAABaAsupAAAKAs-JAs9VAs8XAs7hAs6jAs5lAs4tAs3vAAA8AADKAADIAADSAADQAACOAADOAADMAAGoAAA4AtWZAtVfAtETAABaAtGpAAAKAtUjAtTlAtSVAtRXAtQhAtPtAtOvAAA8AADKAADIAACOAADOAADMAADSAADQAAA4AAAIAvjLAviZAt7NAtcbAAAIAtkRAtffAAA6AthJAABgAtjVAAD6AADaAtmfAAEwAt6JAtpTAACQAt5nAtsjAAIEAtulAAIGAtwVAAH8AtyXAAIAAt0hAAH4At2tAAH0At4vAAH6AAA8AAEAAAIQAurRAt-fAAA6AuoJAuTbAuCTAADWAuEVAABMAuGtAABCAuIvAABEAuSnAuLjAAD-AuNlAAECAuPXAABGAuRhAABAAAA8AAEAAulTAuWvAAD4AuknAuZjAAD-AublAAECAudVAAD6AufXAADCAuhhAADEAujtAAD2AAA8AAEAAunVAAD6AAC6AuqVAAD6AADaAvJbAvGJAuvTAADWAvBpAuyfAAAKAu0VAABMAu2XAABGAu4hAABAAu6jAABIAu8lAABKAu-tAABCAvAvAABEAAA8AvDVAABMAvFfAADUAADwAvIfAADUAAIQAvhfAvQTAvNpAAAKAvPXAADCAADOAvSpAAAKAvghAvfvAveVAvdXAvcjAvblAvatAAA8AADIAADSAADQAADOAADMAADKAACOAAA4AABQAwlRAwKbAvrNAvoJAABgAvqTAADqAAEUAwDJAvufAADUAwCZAwBpAvyVAABMAwATAv1hAABAAv3vAABEAv5jAABIAv7lAABKAv9XAABGAv_tAABCAAA8AAD8AAAaAABQAwJZAwGfAADUAwIVAABMAADaAABQAwkNAwNJAABgAwjZAwYrAwRjAAEsAwTlAAEuAwVfAAG2AwXTAADqAAEUAwgpAwbfAAAKAwfVAweTAADqAAEUAACyAwiTAADqAAEUAABQAAEiAwpbAwofAADUAAHYAxFNAxEZAxDfAwuTAADqAwwpAAAKAxCjAxBlAxAXAw_JAw2rAAIIAw-VAw9hAw8tAw7vAAA8AAFeAAFaAAFcAAFgAAEUAAHWAAHcAAHaAAHYAABQAAEiAzeRAxzNAxyLAxVZAxMbAAAIAxOfAAA6AxQJAABgAxSVAAD6AxUTAADqAAFMAxdbAxYfAAA4AxaJAABgAxcVAABMAAEeAxfJAABgAxlnAxifAACuAxkTAADqAAFMAxxdAxupAxpfAAAKAxtVAxsTAADqAAFMAAEeAxwTAADqAAFMAABQAAAcAy9bAy8LAyhZAx4fAAA6AyOTAx7JAADWAx9VAABMAyNdAyAXAABGAyChAADEAyEtAABCAyGvAAEmAyMnAyJjAAD-AyLlAAECAAA8AAFGAADaAyQVAABMAygJAyfpAyUtAABCAyWvAABEAyYjAABIAyalAABKAycXAABGAyehAABAAAA8AADwAAFMAy3JAykfAADUAy2pAynVAABMAy1TAyqhAABAAysvAABEAyujAABIAywlAABKAyyXAABGAy0tAABCAAA8AAIaAAFIAy5fAADUAy7VAABMAAEeAAAcAzdLAzcZAzXTAzWnAzDfAAA6AzVdAzGjAAD-AzIlAAECAzKvAAEmAzMVAAD6AzUrAzPXAADCAzRhAADEAzTtAAD2AAA8AAASAAAOAADGAzZfAAA6AzbVAAD6AAC6AAC2AAAcA1YdA03ZA02LAz9NAzkbAAAIAzmfAAEwAz8JAzpTAACQAz7nAzsjAAIEAz6rAzvlAAIGAzxVAAH8AzzXAAIAAz1hAAH4Az3tAAH0Az5vAAH6AAA8AAEsAAIMAACkA0bbA0AfAADUA0aJA0DTAADWA0XpA0GjAABIA0WnA0VrA0KVAABMA0MXAABGA0OhAABAA0QlAABKA0StAABCA0UvAABEAAA8AAEsAACqA0ZVAABMAADwAACkA01fA0iTA0fjAAC8A0hnAABsAACqA0kpAAAKA00jA0zlA0yJA0xVA0wXA0vhA0utA0tvAAA8AADKAADIAACOAADOAADMAACkAADSAADQAAA4AAAcA1XLA08bA07fAADUAAH2A1WNA1VfA1ATAADqA1UJA1DnAACuA1TjA1GpAAAKA1SlA1RVA1QXA1PhA1OtA1NvAAA8AACiAACKAAC4AACoAACmAACsAACqAACkAAH2AAC2AAAcA1kLA1jZA1eNA1dfAAEwAAAyA1ibA1hfAADUAAAyAAAOAABQAAAcBFPFA6qPA3nRA2EdA15LA1sZAAAUA1unAABoA14bA1xNAAAOA1zJAACkA11fAAAEA13VAADgAAEeAAAAA2DNA18bAAAOA1-fAAAEA2AJAACkA2CTAABwAAEUAAAYA26LA2bZA2IfAAA6A2WNA2LbAAAIA2NpAAAMA2VnA2QJAACkA2SrAACUA2UVAAD6AAC0AAEWA2YTAABwA2aJAACkAACQA2nNA2mbA2ffAAA4A2hJAACkA2jnAACGA2lVAADMAAEeAAAAA2vnA2qfAAByA2sJAACkA2uTAABwAACQA2xJAACkA23rA20fAAAWA22TAABwAACQA25TAABwAACQA3mNA3DbA2-fAAA4A3AJAACkA3CTAABwAAEUA3VpA3QrA3HfAAAWA3JjAADQA3LlAADSA3NJAACkA3PTAABwAAEUA3STAABwA3UJAACkAAEUA3frA3YJAACkA3eZA3bfAAAWA3dTAABwAAEUAAAAA3lZA3iJAACkA3kTAABwAAEUAAAAAAAYA5lNA4oLA4JZA3sbAAAIA3ufAAFuA4IJA3xdAAAUA3zTAABwA31pAAAMA4HnA34rAACUA36VAAHQA38XAAFwA3-hAAF6A4AjAAHCA4ClAAF2A4EtAAFyA4GvAAF4AAA8AAEWAAIUA4nbA4MfAAFiA4mJA4PdAAAOA4RnAACGA4lpA4UTAABwA4WrAAASA4YXAAGEA4aVAAHSA4chAAF-A4ejAAGAA4glAAGCA4itAAC-A4kvAAF8AAA8AAB0AAA2AAAAA5IbA4rfAAFiA5HZA4udAAAOA5GnA4xjAAHAA4zTAABwA5FJA5EpA43rAAASA45XAAGEA47VAAHSA49hAAF-A4_lAAGCA5BtAAC-A5DvAAF8AAA8AAE-AAEUAAG4AAA6A5kfA5LTAABwA5jZA5OpAAFCA5QdAAAEA5inA5TrAAAWA5hVA5gXA5fhA5ejA5dlA5ctA5bvAAA8AAE6AAE2AAFAAAE-AAE4AAE8AAFQAAEWAAAAAAIiA6pLA6KZA5pfAAFuA6JJA5sTAABwA6IbA5vdAAAUA53jA5yrAACUA50nAAHCA52pAAF0AAHOA6HnA56lAAF2A6GpA59tAAFyA5_VAAHQA6BXAAFwA6DhAAF6A6FvAAF4AAA8AADQAABmAAA4AABgA6oJA6NTAABwA6nbA6mfA6RdAAAEA6TnAAByA6lpA6WrAAAWA6kVA6jXA6ihA6hjA6glA6ftA6evAAA8AABeAABUAABqAABmAABYAABkAABiAAB0AAA-AAAAAABgAAAYBAmdA-HRA8SLA7XZA6wfAAAEA62NA6zbAAAIA61nAAFWAAEWA6-TA65nAAFWA67JAAG-A69VAAD6AAFGA7AnAAFWA7CVAAD6A7WJA7FvAAD4A7VbA7UrA7JtAAAgA7TpA7MXAAGyA7OhAACSA7QjAAG0A7SlAAGwAAA8AADwAAHUAAC6AACQA7ZnAAFWA8DJA7cfAAAEA8CbA7vNA7gvAAFUA7upA7jVAADMA7lXAADOA7nhAACSA7pjAADQA7rlAADSA7ttAADIAAA8AAB0A7xvAAFUA8BrA8ApA71VAAFYA73XAAGyA75hAACSA77jAAG0A79lAAGwA7_tAAAgAAA8AAB0AAHUAAAAA8RbA8KNA8HfAAAEA8JVAADMAAEeA8QrA8NfAAAEA8PVAAFYAAEeAAHUAAAAA-GNA9lbA8WfAAAEA9EJA8ZvAAFUA8zpA8cXAADOA8eVAADMA8orA8hjAADQA8jlAADSA8ltAAAgA8nhAACSAAA8A8yZA8rhAACSA8tjAADQA8vlAADSA8xtAADIAAA8AACUA9DrA82XAADOA84VAADMA86tAAAgA9CZA89hAACSA8_jAAG0A9BlAAGwAAA8AAB0AAHwA9kTA9HVAADMA9jZA9KXAADOA9MvAADKA9WpA9PjAADQA9RlAADSA9TtAADIA9VhAACOAAA8A9irA9ZtAAAgA9hnA9chAACOA9ejAAG0A9glAAGwAAA8AAFGAAHwAAEeAAEUA99JA98rA9pfAAAEA9rvAAFUA97ZA9uVAAFYA9wjAAG0A9ylAAGwA96nA91XAAGyA93hAACSA95tAAAgAAA8AAEWAAAAAAHuA-FZA-ErA-BfAAAEA-DVAAFYAAC0AAHuAAAAAAAYA_nLA--NA-LfAAAEA-5JA-4rA-jZA-QTAAG-A-SvAAFUA-UbAAAIA-inA-XVAAFYA-ZXAAGyA-bhAACSA-djAAG0A-flAAGwA-htAAAgAAA8AAEWA-lvAAFUA-3bA-ohAACSA-qnAACGA-2pA-tVAAFYA-vXAAGyA-xjAAG0A-zlAAGwA-1tAAAgAAA8AAB0AAAAAAG2A-9ZA-8bAAAIAAIUAAA2A_iZA_brA_aJA_DfAAAEA_ZbA_GTAAG-A_IjAAG0A_YpA_LvAAFUA_NlAAGwA_XnA_QVAAFYA_SXAAGyA_UhAACSA_WtAAAgAAA8AABmAADQAAA4AABgA_hbA_gJA_ffAAAEAAG2AABgAAASA_mJA_lfAAAEAAA-AABgBAhZBAcbBAXrA_sfAAAEBAWnBABJA_wvAAFUBAANA_zhAACSA_1jAAG0A_3lAAGwA__pA_6VAAFYA_8XAAGyA_-tAAAgAAA8AAE-AAAYBAVNBAUTBAFjAAG0BAHlAAGwBATpBAKVAAFYBAMXAAGyBAOhAACOBAQtAAAgBASvAAG6AAA8AAE-AAEUAAAYAAG4BAbNBAafAAAEAAG2AAAYBAgNBAffAAAEAAIiAAAYBAlNBAkfAAAEAAA6AAAYBDERBChLBCEZBBDNBAsbAAAIBAufAAA6BBCnBA_TBAyjAAD-BA0lAAECBA2VAAD6BA4tAAD2BA6vAAEmBA8XAADCBA-hAADEAAA8BBBVAAD6AAFKAAEWBB_TBBonBBHfAAA6BBXrBBKjAAD-BBMlAAECBBOtAAAgBBQvAAEmBBSVAAD6BBUXAADCBBWhAADEAAA8BBnbBBavAAEmBBcVAAD6BBeXAADCBBghAADEBBijAAD-BBklAAECBBmtAAD2AAA8AAAOBB-rBBrfAAAWBB9bBButAAAgBB8pBBxVAAD6BBzvAAEmBB1XAADCBB3hAADEBB5jAAG0BB7lAAGwAAA8AAAQAAAOAAHUBCBfAAA6BCDVAAD6AAFKBCgNBCfbBCIfAAA4BCKnAACGBCepBCNVAADMBCdJBCcTBCRjAADQBCTlAADSBCVtAADIBCXXAADOBCZhAACOBCbvAADKAAA8AAFKAAEeAAB0AAAAAABuBDDNBDCbBDBpBC6TBCnfAAA4BC5ZBCqVAADMBCsjAADQBCulAADSBCwtAADIBC4JBCzXAADOBC1hAACOBC3vAADKAAA8AAE0AAAUBDAZBC9fAAA4BC_VAADMAAFKAAAUAAAiAADuAAAYBEqZBELLBDkNBDJbAAAIBDjfBDMrAAAWBDQTBDPnAABsAAEWBDSpAAAMBDinBDhVBDgXBDfjBDelBDdhBDctBDbvAAA8AAB8AAB2AAB4AADmAADkAADiAADgAAEWAAAyBEKbBDvrBDupBDrTBDqfAAAWAAAyBDtfAAAWAAAyAAAQBEJnBD0TBDzfAABsAAAyBEIpBEHfBEGJBEFVBEEXBEDhBECjBEBlBEAtBD_vAAA8AAB8AAB2AAEuAAEsAAB4AAEqAAFSAABgAAAyAAAQAAHUAAAOBEpbBEopBEnnBESrBERfAAAWAAAyBEmfBElNBEWTAAB6BEkVBEjXBEihBEhjBEglBEftBEevAAA8AAB8AAB2AAEuAAEsAAB4AAEqAAFSAAAYAAAyAABoAAAiAADuBFOLBFNNBFMJBEzrBEybBExfAAAWAAAyAAAABFLbBFKfBE3TAAB6BE5nAACGBFJpBFIVBFHXBFGjBFFlBFEhBFDtBFCvAAA8AAB8AAB2AAB4AACIAACEAACCAACAAAB0AAAyAAAAAAB-AABuAAAUBIbRBHWPBGTdBFyZBFVLAAAUBFxNBFYbAAAOBFapAAAQBFwrBFdfAAAyBFfVAACABFvnBFuTBFjXAACCBFljAACEBFnlAACIBFphAAB4BFrtAAB2BFtvAAB8AAA8AAEoAAEWAAAeAAAYBGSbBF1NAAAOBGRLBF4nAABoBGQpBF7VAADgBF9fAAAyBGPJBGAXAADiBGOTBGNrBGEjAADkBGGlAADmBGIhAAB4BGKtAAB2BGMvAAB8AAA8AAAkAADoAAEeAAB0AAAYAAAABHVZBG4LBG3bBGYNAAAIBGafAAA6BG0JBGznBGerAACUBGwTBGhvAAD4BGvpBGkVAAD6BGmXAADCBGohAADEBGqjAAD-BGslAAECBGutAAD2AAA8AADYBGyVAAD6AAEEAAEABG2VAAD6AADaAAACBHUNBHTbBG8fAAA4BHSpBG_VAADMBHRJBHQTBHDrAAASBHFXAADOBHHhAACOBHJjAADQBHLlAADSBHNtAADIBHPvAADKAAA8AAD8AADaAADYAAACAAAYAABQBIaLBH5ZBH4NBHbbAAAIBH3nBHefAAA6BHgpAAAMBH2dBHzTBHyrBHlVAAD6BHnvAAEmBHpXAADCBHrhAADEBHtjAAD-BHvlAAECBHxtAAD2AAA8AAAeBH1VAAD6AAIwAAACAAEWAABSBIZNBIYbBH9nAACGBIXpBIAfAAA4BIUJBITdBIEVAADMBISTBIHXAADOBIJhAACOBILjAADQBINlAADSBIPtAADIBIRvAADKAAA8AAIaAABQBIWVAADMAAEeAAB0AAAAAABSAAAcBKpPBJmNBIpLBIkZBIhdAAAUBIjbAAAIAAACBIodBInbAAAOAAAAAABQBJHdBIsbAAAOBJGZBJFfBIwTAABaBIypAAAQBJEnBJDrBJCVBJBXBJAhBI_jBI-lBI9tBI8vAAA8AAE6AAE2AAFAAAE-AAE4AAE8AAFQAAAeAAEWAAIiAAAABJlbBJkZBJjpBJifBJNTAAB6BJhJBJgnBJRrAAASBJfVBJeXBJdhBJcjBJblBJatBJZvAAA8AAFeAAFaAAIoAAImAAFcAAIkAAFgAAEAAAEUAAHYAADYAABQAAACBKoLBKJZBJqdAAAUBKIbBKHnBJwTBJvfAABsAAIgBKGJBKFpBJ0rAACUBKEVBKDXBKCfBKBhBKAjBJ_lBJ-tBJ9vAAA8AAFqAAFmAAIuAAIsAAFoAAIgAAIqAAFsAADYAABgAAEAAAACBKndBKmbBKlJBKkpBKjfBKQTAABaBKSnAABoBKirBKhVBKgXBKfhBKejBKdlBKctBKbvAAA8AABeAABUAABqAABmAABYAABkAABiAAAkAAA-AAB0AABgAAAAAABQAAAYBLzdBLSZBKxbBKwNBKvLAAAIAAAcAABSBLRNBLQLBLPnBK4TBK3fAABsAAIYBLOrBLNJBK8pAAAMBLMVBLLXBLKfBLJhBLIjBLHlBLGtBLFvAAA8AAEKAAEGAAEcAAEaAAEIAAIYAAEYAAFOAACkAAAeAAEWAAAcAABSBLybBLxNBLwLBLvfBLYTAAB6BLuJBLtpBLcnAACGBLsrBLrVBLqXBLphBLojBLnlBLmtBLlvAAA8AACiAACKAACsAACqAAC4AACoAACmAAAkAAB0AACkAAH2AAAcAABSAAAABL7LBL6NBL5ZBL4bAAAIAAACAABQAABSAAAcB5GBBiVDBSsFBPhRBNUPBMLdBMELAAAcBMGNAABSBMIZAABQBMKbAAACAAAIBMtZBMObAAAABMQNAABSBMSLAAAcBMUfAAH2BMsTBMXJAACkBMZpAAB0BMrnBMcrAAAkBMeVAACmBMgXAACoBMihAAC4BMkjAACqBMmlAACsBMotAACKBMqvAACiAAA8AACGAAB6BNPbBMwNAABSBMyLAAAcBM0nAAEWBNMTBM3rAAAeBM5JAACkBNLpBM8VAAFOBM-XAAEYBNAfAAIYBNChAAEIBNEjAAEaBNGlAAEcBNItAAEGBNKvAAEKAAA8AAAMBNOfAAIYAABsBNRNAABSBNTLAAAcAAAIBOYNBNXLAAAYBN3ZBNadAABQBNcbAAAABNeJAABgBNgpAAB0BNifAAA-BN2TBN1nBNmrAAAkBNoVAABiBNqXAABkBNshAABYBNujAABmBNwlAABqBNytAABUBN0vAABeAAA8AABoAABaBOXdBN6bAAACBN8nAAEABOUTBN_JAABgBOBpAADYBOTrBOEVAAFsBOGXAAIqBOIfAAIgBOKhAAFoBOMjAAIsBOOlAAIuBOQtAAFmBOSvAAFqAAA8AACUBOWfAAIgAABsAAAUBPWLBO5dBOcbAAACBOeZAABQBOgpAADYBOifAAHYBO4TBOlJAAEUBOnnAAEABO3rBOqVAAFgBOsXAAIkBOuhAAFcBOwjAAImBOylAAIoBO0tAAFaBO2vAAFeAAA8AAASAAB6BPVbBO8ZAAAABO-fAAIiBPUTBPTpBPCnAAEWBPErAAAeBPGVAAFQBPIXAAE8BPKhAAE4BPMjAAE-BPOlAAFABPQtAAE2BPSvAAE6AAA8AAAQAABaAAAOBPcZBPZdAABQBPbbAAAAAAAOBPgdBPfbAAACAAAIAAAUBQnPBPkLAAAcBQGZBPnNAABSBPpbAAAABQFnBPspAAB0BQEfBPxJBPwVAAEeAADMBPzdAABQBQDVBP2TAAIaBQCXBQBhBQAjBP_lBP-tBP9vAAA8AADKAADIAADSAADQAACOAADOAADMAAA4AACGBQINAABSBQmbBQLnAAEWBQlfBQkpBQPdAAACBQTTBQSVAAIwAAD6BQVrAAAeBQjVBQivBQhXBQghBQfjBQelBQdtAAA8AAD2AAECAAD-AADEAADCAAEmAAD6AAAMAAA6AAAIBRrdBQqZAABQBRILBQtNAAAYBQvbAAACBRHfBQypAADYBRGVBQ1JAADaBQ3TAAD8BRFrBREXBRDhBRCjBRBlBRAtBQ_vAAA8AADKAADIAADSAADQAACOAADOAAASAADMAAA4BRKbAAACBRqNBRpfBRQJBRPVAADaAAD6BRSnAAEABRorBRXTBRWVAAEEAAD6BRnvBRapAADYBRmVBRlXBRkhBRjjBRilBRhtAAA8AAD2AAECAAD-AADEAADCAAD6AAD4AACUAAA6AAAIBSNZBRubAAAABSMNBRxLAAAYBSLnBR0pAAB0BSKVBSJfBR4JAAEeBSIXBR7TAADoBR9rAAAkBSHjBSGlBSFhBSEtBSDvAAA8AAB8AAB2AAB4AADmAADkAADiAAAyAADgAABoAAAOBSrLBSQNAAAYBSqbBSppBSUrAAAeBSofBSnVBSYnAAEWBSaTAAEoBSmXBSljBSklBSjhBSitBShvAAA8AAB8AAB2AAB4AACIAACEAACCAACAAAAyAAAQAAAOAAAUBdSPBXXdBU6RBTVZBSyLAAAUBS0NAABuBS2JAAB-BTQrBS5bAAAABS7fAAAyBTPTBTOnBS_pAAB0BTBVAACABTDXAACCBTFjAACEBTHlAACIBTJhAAB4BTLtAAB2BTNvAAB8AAA8AACGAAB6BTSbAAAABTUfAAAyAAAWBT1LBTYbAADuBTapAAAiBTcnAABoBTyrBTffAAAyBThNAAAYBTxTBTkVAAFSBTmXAAEqBTohAAB4BTqjAAEsBTslAAEuBTutAAB2BTwvAAB8AAA8AAB6BT0fAAAyAAAWBUdNBT4bAAAOBUUrBT7nAAHUBURTBT-pAAAQBUAfAAAyBUCJAABgBUEVAAFSBUGXAAEqBUIhAAB4BUKjAAEsBUMlAAEuBUOtAAB2BUQvAAB8AAA8BUTfAAAyAABsBUWpAAAQBUaTBUZfAAAyAAAWBUcfAAAyAAAWBU5bBUgfAAAyBU4rBU1TBU0pBUlnAAEWBUnVAADgBUpXAADiBUrjAADkBUtlAADmBUvhAAB4BUxtAAB2BUzvAAB8AAA8AAAMBU3nAAEWAABsAAAWAAAIBVeLBU9NAAAYBU_bAADuBVBpAAAiBVJTBVEZAAAUBVIfBVHVAAFKAADMAAA4BVdfBVMZAAAUBVcVBVbjBValBVZtBVSJAAE0BVYXBVXhBVWvAAA8AADKAACOAADOAADIAADSAADQAADMAAA4BV8ZBVhNAABuBVjbAAAABV7fBV6nBVnpAAB0BV5VBVqJAAEeBVsTAAFKBV4jBV3lBV2tBV1XBV0hBVzvAAA8AADKAACOAADOAADIAADSAADQAADMAACGAAA4BW-NBWDTBWCfBWBVAAFKAAD6AAA6BWbnBWGrAAHUBWafBWJbAAAOBWZtBWMpAAAQBWYVBWXvBWWXBWVhBWUjBWTlAAA8AAGwAAG0AADEAADCAAEmAAD6AAAgAAAWBW9fBWurBWfbAAAOBWtvBWsVBWrXBWqhBWpjBWolBWntAAA8AAD2AAECAAD-AADEAADCAAD6AAEmBW8jBW7lBW6tBW5vBW4VBW3XBW2hAAA8AADEAADCAAD6AAEmAAAgAAECAAD-AAA6BXWbBXVfBXCnAAEWBXGTBXFVAAFKAAD6BXUjBXTlBXSVBXRtBXQvBXPXBXOhAAA8AADEAADCAAEmAAD2AAD6AAECAAD-AAA6AAAIBZ3RBYYLBXfZBXcNAAAYBXefAAA6AAAEBXlbBXiNAAAYBXkfAAIiAAAEBXrrBXoNAAAYBXqfAAG2AAAEBYXfBXunAAG4BYEJBXxNAAAYBXzTAAEUBYDjBYClBX3pAAE-BYBVBYAXBX_hBX-tBX9vAAA8AAG6AAAgAACOAAGyAAFYAAGwAAG0BYWvBYHNAAAYBYVhBYUjBYTlBYMpAAE-BYSVBYRXBYQtAAA8AAAgAAGyAAFYAAGwAAG0AACSAAFUAAAEBZCNBYfZBYcJAABgBYefAAA-AAAEBYnrBYibAAASBYkJAABgBYmfAAG2AAAEBYpJAABgBZBfBYsbAAA4BZATBY_jBYwpAADQBY-vBY9lBY0nAABmBY8VBY7XBY6hBY5tAAA8AAAgAACSAAGyAAFYAAGwAAFUAAG0AAG-AAAEBZ2fBZJJBZGZAAA2BZIbAAIUAAAIBZLrAAG2BZhZBZgvBZPbAAAABZfhBZenBZTpAAB0BZdVBZcXBZbjBZalBZZtAAA8AAAgAAGwAAG0AAGyAAFYAACGAACSAAFUBZ1TBZ0vBZzbBZmnAAEWBZyVBZxXBZwhBZvjBZulBZttAAA8AAAgAAGwAAG0AACSAAGyAAFYAAAIAAFUAAG-AAAEBbtLBZ6NAAAYBacbBaFJBZ-ZAAAABaArAAHuBaEfBaDVAAC0AAFYAAAEBaHrAAHuBabfBaavBaLZAAAABaZVBaYjBaXlBaQnAAEWBaWXBaVhBaUtAAA8AAAgAACSAAGyAAGwAAG0AAFYAAFUAAAEBbsfBa_JBagTAAEUBa-VBajZAAEeBa9XBa8vBazpBaorAAHwBaytBarnAAFGBaxhBawjBavlAAA8AAGwAAG0AACOAAAgBa7jBa6lBa5tBa4hAAA8AACOAADIAADSAADQAADKAADOAADMBbrvBbSpBbDrAAHwBbRXBbQVBbPtBbIZAAB0BbOhBbNjBbMlAAA8AAGwAAG0AACSAAAgAADMAADOBbqXBbpVBbgrBbXZAACUBbfhBbejBbdlBbctAAA8AADIAADSAADQAACSBbojBbnlBbmtBblhAAA8AACSAAAgAADSAADQAADMAADOAAFUAAAEBcpZBconBb_JBbybAAAABb6NBb1rAAHUBb5fBb4VAAEeAAFYAAAEBb-fBb9VAAEeAADMAAAEBcnfBcCbAAAABcWNBcVvBcGrAAHUBcIpAAB0BcUVBcTXBcShBcRjBcQlBcPtAAA8AAAgAAGwAAG0AACSAAGyAAFYAAFUBcmvBcZpAAB0BclVBckXBcjhBcijBchlBcgtAAA8AADIAADSAADQAACSAADOAADMAAFUAAAEAAFWBdRfBdMNBdFTBdEnBdDVBcwJAACQBdCvBczbAAC6Bc1rAAHUBdBtBc4pAADwBdAXBc_hBc-jBc9lAAA8AAGwAAG0AACSAAGyAAAgAAD4AAD6AAFWBdLnBdKJBdJVAAFGAAD6AAG-AAFWBdQbBdPnAAEWAAFWAAAIAAAEBgWRBeZNBdWLAAAYBd2ZBdZJAABgBd1TBdcbAAAABdefAAA-Bd0dBdznBdipAAB0BdyrBdlVAABiBdnXAABkBdphAABYBdrjAABmBdtlAABqBdvtAABUBdxvAABeAAA8AAAWAAByAAAEAABwBeYfBd5JAABgBeXTBd8bAAA4BeWdBePjBeAnAABmBeOlBeDpAADQBeNtBeMVBeLXBeKhBeJvAAA8AAF4AAF6AAFwAAHQAAFyAAF2BeVrBeUnBeTpAAHOAAF0AAHCAACUAAAUAABwAAFuBfXLBe4bBedfAAIiBe3TBegZAAAABe2pBe1dBeknAAEWBe0rBenVAAFQBepXAAE8BerhAAE4BetjAAE-BevlAAFABextAAE2BezvAAE6AAA8AAAWAAAEAAFCAABwBfWfBe7ZAAA6BfVdBe-nAAG4BfUjBfTTBfCJAAEUBfEpAAE-BfSrBfRXBfQVBfPhBfOlBfNtBfMvAAA8AAF8AAC-AAGCAAF-AAHSAAGEAAASAABwAAHAAAAOAAFiBf3ZBfabAAAABf2fBfdJAAA2Bf1dBf0nBfhpAAB0BfzTBfyrBfxXBfwVBfvhBfujBftlBfstBfrvAAA8AAF8AAC-AAGCAAGAAAF-AAHSAAGEAAASAABwAACGAAAOAAFiBgVbBgUfBf7JAAIUBgTdBgSTBgRpBgAnAAEWBgQrBgPVBgOXBgNhBgMjBgLlBgKtBgJvAAA8AAF4AAFyAAF2AAHCAAF6AAFwAAHQAACUAAAMAABwAAAUAAFuAAAIBh6dBhFLBgaNAAAYBg-bBgtpBgkrBgfZAAAABgjJBgiTAAEUAABwAACkBgsJBgnZAAAABgrfBgqTAAEUAABwAAAWAACkBgzrBgyTBgxJAAEUAACkAABwBg9fBg8jBg7lBg6JBg5TAAEUAABwAACkAADSAADQAAAWBhEfBhDJBhCTAAEUAABwAACkAAA4BhlZBhaNBhTnBhSJBhNrBhMTAACQAABwBhRfBhQTAACQAABwAAAWAACkBhZfBhYJBhXTAACQAABwAACkAAByBhcbAAAABhkfBhjJBhinBhhVAAEeAADMAACGAACkAAA4Bh5fBhsNBhrTBhqJAACQAACkAABwBh4bBh3pBhwnAAEWBh2JBh1rBh0VAAC0AAD6AACUAACkAAAMAAAIAAA6BiGLBh9NAAAYBiFbBiEfBiDJBiCTAAEUAABwAACkAAAEAAAOBiUZBiTnBiKbAAAABiSNBiRJBiQfBiPVAAEeAADgAAAEAACkAAAOAABoAAAUBvBFBm2PBkfRBimdBibLAAAcBidZAABQBijNBigbAAAOBiifAAAyAADUBilfAAAyAAEwBjIZBipLAAAcBjFbBisNAAC2BiufAAH2BjETBixJAACkBjDnBi0jAACqBjCpBi3lAACsBi5VAACmBi7XAACoBi9hAAC4Bi_tAACKBjBvAACiAAA8AAAKAACuAADqBjHfAAH2AADUBjKLAAAcBkENBjnbBjOfAAA4BjiTBjhpBjSjAADQBjUlAADSBjWJAACkBjYVAADMBjaXAADOBjchAACOBjetAADIBjgvAADKAAA8AAAKBjmjBjlnAACqAABsAAC8BkDfBjqJAACkBkCTBjvpBjuVAADwAABMBkBjBjynAACqBj0rAAEsBkAVBj_XBj-hBj9lBj8tBj7vAAA8AABEAABCAABKAABAAABGAABMAABIAADWAADUBkebBkdfBkIJAACkBkcTBkLnAAIMBkbjBkOrAAEsBkalBkZVBkYXBkXhBkWtBkVvAAA8AAH6AAH0AAH4AAIAAAH8AAIGAAIEAACQAAEwAAAIBmLNBlCbBkjLAAAcBklZAAC2BkrTBkqfBkpVAAC6AAD6AAA6BktnAADGBlBfBkwdAAAOBlAjBk_lBk-vBk9VBk2rAAASBk8XBk7hBk6tAAA8AAD2AADEAADCAAD6AAEmAAECAAD-AAA6BlELAAAcBlgZBlLJBlKfBlJVAAEeAABMAADUBlffBlOpAAFIBleVBlRTAAIaBldhBlcvBlbjBlalBlZXBlYtAAA8AABCAABGAABKAABIAABEAABAAABMAADUBmKfBl1TBl0VBllJAAFMBlnpAADwBlztBlyvBlxjBlwlBlvXBluhAAA8AABAAABGAABKAABIAABEAABCAABMBmJJBmIVBl5dAADaBmHXBmGhBmFtBmEvBl_nAAFGBmDjBmClAAA8AAECAAD-AAEmAABCAADEAABGAABMAADWAAA6BmNLAAAcBmrZBmkbBmjJBmenBmTdAABQBmXpBmWTAAFMAADqBmdfBmaVAAEeBmcTAAFMAADqAAAKBmifBmhTAAFMAADqAACuAABgBmqfBmpJBmoVAAEeAABMAABgAAA4Bm1bBm0fBmzJBmyVBmxTAAFMAADqAAD6AABgAAA6AAAIBqmdBobLBnaRBnXbBm8NAAEiBm-ZAABQBnAfAAHYBnWTBnVpBnEjAAHaBnGlAAHcBnIXAAHWBnKJAAEUBnUrBnNVAAFgBnPhAAFcBnRtAAFaBnTvAAFeAAA8AAIIAAAKAADqBnZfAAHYAADUBn2bBndNAAEiBn1JBngZAABQBnsrBnlpBnkTAAEUAADqBnrfBnoVAACyBnqTAAEUAADqAAAKBn0jBnzlBnyfBnxTAAEUAADqAAG2AAEuAAEsAABgBoWNBn_JBn6ZAABQBn-fBn9VAADaAABMAADUBoVfBoCZAABQBoEpAAAaBoUVBoHTAAD8BoThBoSvBoRjBoQlBoPXBoOtAAA8AABCAABGAABKAABIAABEAABAAABMAADUBoaJBoZTAAEUAADqAABgBodZAABQBqFNBpWRBo5bBoifAAA4Bo0TBozpBomhAACOBoovAADKBoqVAADMBosXAADOBoujAADQBowlAADSBoytAADIAAA8AAAKBo4pBo3XAADOAADCAAAKBo9JBo8fAAIQAADUBpVTBpEpBpDVBpCfAADwAADUAABMBpUfBpTVBpSXBpRhBpQjBpPlBpOtBpNvAAA8AABEAABCAABKAABIAABAAABGAABMAAAKAADWBqEfBpbJBpaVAADaAAD6BpxbBpgTBpfVAAC6AAD6BpwvBpjnAAEABpvjBpulBptVBpsXBprhBpqtAAA8AAD2AADEAADCAAD6AAECAAD-AAD4BqDTBqCVBqBtBqAvBp3nAAEABp_jBp-lBp9XBp8hAAA8AABAAABGAAECAAD-AABEAABCAABMAADWAAA6BqlbBqeRBqdfBqKJAAIQBqcTBqNnAAEABqbjBqalBqZVBqYXBqXhBqWtBqVvAAA8AAH6AAH0AAH4AAIAAAH8AAIGAAIEAACQAAEwBqkfBqjJBqiVAADaAAD6AABgAAA6AAAIBtWNBsbRBrabBrBLBqsZAAAIBqufAAA4BrATBq_pBqyjAADQBq0lAADSBq2VAADMBq4XAADOBq6hAACOBq8tAADIBq-vAADKAAA8AAAKAABaBrZZBrEfAAA4BrYTBrXpBrIJAAGoBrKVAADMBrMXAADOBrOhAACOBrQjAADQBrSlAADSBrUtAADIBrWvAADKAAA8AAAKAABaAAAUBr8LBrfZBrefAAA6AADUBr7TBr6fBrjJAAEUBrnpBrmVAADwAABMBr5jBrqnAAD-Br4lBrtrAAImBr3VBr2XBr1hBr0tBrzvAAA8AABEAABCAABAAABGAABMAABKAABIAADUAAHIBsaTBsZZBsCJBsBfAAA2AADUBsIpBsHVBsGfAADwAADUAABMBsYfBsXVBsWXBsVhBsUjBsTlBsStBsRvAAA8AABEAABCAABKAABIAABAAABGAABMAAAKAAAUAAHIBtVbBs6ZBsfLAAAIBs5fBs4pBs3nBs2VBslJAAEeBsnTAAC6BsprAAAkBs1XBs0hBszjBsylBsxtBswvAAA8AAB8AAB2AAEuAAEsAAB4AAEqAAFSAABoAAA0AAAyBtULBtTpBtSVBtRfBtATAAC6BtCnAACGBtQXBtPjBtOlBtHJAAHyBtNhBtMtBtLvAAA8AAB8AAB2AAB4AACIAACEAACCAAAyAACAAAA0AAAUAADsBumRBuFLBuEbBtjZBteJBtdfAAA2AAFkBtiTBthfAAA6AAFkAACQBuDfBtmnAAG4BuCjBuBlBtyJBtxVBtsrAACyBtwXBtvTAAEUAADqAAHkAAHgBuATBt_VBt-XBt3rAAImBt9hBt8tBt7vAAA8AAHeAAHmAAHiAAHkAAHgAACQAAHoAAHqAAFkAAAOBulZBukbBuLJBuKfAAA2AAFkBujnBuiTBuhpBuQrAAAkBugVBufXBuefBudhBucjBublBuatBuZvAAA8AAHeAAHmAAIKAAIIAAHiAAFkAAICAAH-AAAQAACQAABoAAAOAAAUBvAbBuxZBuwpBuvfBuuJButVAAEeAAFSAABgAAAyAAAQBu_LBu-pBu9VBu8XBu7fBu6JBu5TAAEUAADqAABgAAAyAACCAACAAAAQAAAUAAAOB1TPByodBwFRBwCbBvHNAAAOBvlZBvKLAAAUBvMfAAAyBvkrBvjTBvQJAAB-BvSVAACABvUXAACCBvWjAAEsBvYlAAEuBvinBvhpBvchAAB4BvetAAB2BvgvAAB8AAA8AAAKAACuAADqAAAWBv_LBv8rBvpfAAAyBv7TBvsjAAEsBvulAAEuBv6pBvxVAADgBvzXAADiBv1hAAB4Bv3tAAB2Bv5vAAB8AAA8AAAKAADqBv-fAAAyAAAWBwBfAAAyAAEwBwEfAAAyAADUBxVNBwIbAAAOBxUfBwjLBwMZAAAUBwirBwhVBwQJAAE0BwSTAAFKBwghBwfvBwWpAAAQBweXBwdjBwclBwbtAAA8AABCAABKAABIAABGAABEAABAAABMAAAeBw9ZBwoJBwnVAAEeAABMBw8rBwrpAAAQBw7VBwuTAAFKBw6hBw5vBw4jBw3lBw2XBw1tAAA8AABCAABGAABKAABIAABEAABAAABMAAAeBxBTBxAVAAFKAABMBxTvBxSrBxRhBxQVBxPXBxOtBxJpAAAQBxNjBxMlAAA8AABKAABIAABCAABGAABMAADEAAAeAAEmAADUByZbBxsLBxlrBxaZAAAUBxgpBxfJBxeTAAEUAADqAABgBxkTBxjJAAEUAABgAADqBxrpBxqJBxpTAAEUAADqAABgAAGqByQZByFrByEJBx7nBx0pBxzTAAGmAADqBx6fBx3VAAEeBx5TAAGmAADqAAAKByDfByCjByBlByATAAGmAADqAAECAAD-AACuAABgByPjByOlByNfByMJByLTAAGmAADqAABgAAAWAAGwAAG0ByYfByXTByWpByVVAAFKAAD6AAAMAADqAAA6ByfLByeTBydJAAEUAABgAADqBynZBymfBylJBykTAAGmAADqAABgAAA4AAAIBz-NBz9bByuRBytfAAA4AAAEBzWLBy5JByyZAAAIBy0rAAASBy4fBy3VAAHyAAFYAAAEBzVfBy8rAAASBzUpBzDTBzAZAAAIBzCVAAC6AAFYBzTvBzGZAAAIBzSVBzRXBzQhBzPjBzOlBzNtAAA8AAAgAAGwAAG0AACSAAGyAAFYAAFUAADYAAAEBz8fBzjJBzcZBzbVAAEeAAFYBziVBzfTAAC6BzhnAAFGAAFWAAD6Bz7vBzmrAAASBz6pBz5VBzqTAAC6Bz4ZBz3nBz2XBz1hBz0jBzzlBzytAAA8AAAgAAGwAAG0AACSAAGyAAFWAAG-AAFYAADYAAFUAAAEAAACB1ARB0hLB0gfB0DZAAA6B0FrAAG2B0fbB0epB0LJB0KTAAEUAADqB0dvB0cTB0PnAAG4B0bVB0aXB0ZhB0YjB0XlB0WtAAA8AAAgAAGwAAG0AACSAAGyAAFYAACQAAFUAADYAAACAAAEB0_ZB0-fB0lJAAA2B09bB0orAAG2B08pB07vB06TB05nB04VB03XB02hB01jB00lB0ztAAA8AAAgAAGwAAG0AACSAAGyAAFYAACwAACQAAFUAADYAAACAAAEAADcB1SbB1HLB1GJB1FTAAEUAADqAABgB1RZB1QnB1PJB1OfB1NVAAEeAAFYAAAEAABgAACwAADcAAACB5FNB3gRB2VbB10LB1ZZAAAIB1bfAAA4B1zdB1ypB1xTB1wrB1hnAACGB1jVAADMB1lXAADOB1nhAACOB1pjAADQB1rlAADSB1ttAADIB1vvAADKAAA8AAAWAABwAAAKAAAEB2SZB13fAAA4B2RdB2QTB2PpB18JAAGoB2OrB2NnB2AVAADMB2CXAADOB2EhAACOB2GjAADQB2IlAADSB2KtAADIB2MvAADKAAA8AAByAAAWAAAKAABwAAAEB2UfAAA4AAFuB2_LB2-TB2bZB2afAAA6AADUB29fB2mpB2fJAAEUB2ldB2krB2jVAADwAABMAAAeAAACB28dB27rB2qJAAEUB2snAAG4B26VB25XB24hB23jB22lB21tB20vAAA8AABEAABCAABKAABIAABAAABGAABMAAAeAAACAADUAABwB3fZB3edB3dfB3EJAAA2B3cTB3LpB3KrB3JVAADwAABMAAAeB3brB3ajB3ZlB3YVB3XXB3WhB3VtB3UvAAA8AABEAABCAABAAABGAABMAABKAABIAAAeAABwAADUAAACAAESB4udB4dbB38LB3vrB3uTB3nZAAAIB3rpB3qJAAEUAACkB3tJAAEUAACkAABwB37pB36TB3zZAAAIB35fB32VAAC6B34JAAEUAACkAAAWAABwAAGqB4UZB4JrB4IJB4DnB4CTAAGoAABwB4HfB4GTAAGoAABwAAByAACkB4TfB4SjB4RlB4QJB4PTAAGoAABwAACkAAEuAAEsAAAWB4cfB4bTB4apB4ZVAAC6AAD6AAEkAABwAAA6B4tfB4kLB4jTB4iJAAEUAACkAABwB4sZB4rJB4qrB4pVAAEeAABMAAAeAACkAAESAADUB5EbB43LB42pB41TB40JAAEUAACkAABwAAA0B5DZB5CfB5BpB5AJB4_nB4-VAAEeAAFSAABoAACkAAA0AAAEAAAUAAACAABSCL-ZCEtLB9MRB6PPB5MdAAAUB6MFB5tDB5QbAAESB5SNAABSB5UfAAA6B5sTB5rnB5YJAACkB5apAAEkB5crAACUB5eVAAD6B5gXAADCB5ihAADEB5kjAAD-B5mlAAECB5otAAD2B5qvAAEmAAA8AADyAAB6B6JbB5wNAAAIB5yfAAA6B6ITB6HnB52JAACkB54jAAD-B6GpB57lAAECB59VAAD6B5_XAADCB6BhAADEB6DtAAD2B6FvAAEmAAA8AAAKAADyAADqB6LfAAA6AADUB6OfAAA6AAAEB7PNB6SbAAAIB7MDB6vFB6WdAADcB6YfAAA6B6uTB6tnB6cJAABgB6epAAAMB6gjAAD-B6ilAAECB6kVAAD6B6mXAADCB6ohAADEB6qtAAD2B6svAAEmAAA8AADyAABaB7LTB6yfAAA6B60JAABgB7KdB7JnB7IrB65pAAAMB67VAAD6B69XAADCB6_hAADEB7BjAAD-B7DlAAECB7FtAAD2B7HvAAEmAAA8AAAWAADyAAAEAABwB7OfAAA6AADUB8jDB8GFB7TfAAA6B8BTB8AnB7rdB7YJAAG-B7abAAACB7cpAADYB7eVAAD6B7gXAADCB7ihAADEB7kjAAD-B7mlAAECB7otAAD2B7qvAAEmAAA8B7_bB7uvAAEmB7-pB7xrAAAeB7zVAAD6B71XAADCB73hAADEB75jAAD-B77lAAECB79tAAD2AAA8AAAQAAAOAADyB8FbB8EdAAACAABaAAB6B8IfAAA6B8ibB8hdB8gTB8fnB8erB8dpB8QvAAEmB8SVAAD6B8UXAADCB8WhAADEB8YjAAD-B8alAAECB8ctAAD2AAA8AAFCAAAWAADyAABwAAAEAAFiB9LFB9CdB9BTB8ofAAA6B9AnB8_bB8sJAAG-B8ujAAD-B8-pB8xlAAECB89rB80VAAD6B82XAADCB84hAADEB86tAAD2B88vAAEmAAA8AAIIAAAKAADUAADyAADqB9KbB9HnB9GfAAA6AAFkB9JfAAA6AADyAAAOAABSCAOPB_FDB90FB9RNAABSB9TbAAESB9dTB9WdAAAUB9cfB9ZpAAEkB9bjAAC8AADQAAA4B9zfB9gpAAEkB9idAAAUB9yVB9xjB9wlB9nJAAFEB9vXB9uhB9ttB9svAAA8AADKAADIAACOAADOAADSAADQAADMAAA4B92dAAAUB_EfB-bNB-CTB97JAACQB99bAAAIB9_rAACUB-BjAAC8AAG0B-ErAACUB-anB-JJB-IVAAHsAAFYB-ZvB-MbAAAIB-YVB-XXB-WhB-VjB-UlB-TtAAA8AAAgAAGwAAG0AACSAAGyAAFYAAFUAAEAB-fTB-eXAADCAAGyB-zbB-irAACUB-yjB-xlB-wvB-vVB-oJAAC0B-uXB-thB-stAAA8AAAgAACSAAGyAAFYAAG6AAGwAAG0B_DvB-2rAACUB_CVB_BXB_AjB-_lB--tB-9hAAA8AACOAAAgAAGwAAG0AADOAADMAADKAAAEB_bbB_INAAAIB_OFB_NTB_MJAAFMAABgAADqB_QdAAAUB_afB_ZTB_UjAAC8B_YnB_XrAACUAAG0AABmAADqAAAECAFNCACFCABfB_qTB_hJAAFMB_jpAAAMB_pnB_mdAAAUB_oXAADCAABGAAEWCAAnB_tdAAAUB_vpAAAMB__VB_yJAAFEB_-hB_9vB_8XB_7jB_6lB_5tAAA8AABCAABKAABIAABGAABEAABAAABMAAEWAADUCAEdAAAUAAACCALFCAKTCAJJAAFMAABgAADqCANdAAAUAAACCC8dCBvFCA0DCATNAADcCAVbAAACCAzfCAeTCAZJAAG-CAbjAAC8CAdpAADYAADQCAyrCAhpAADYCAxVCAkJAACyCAwjCAvlCAuXCAthCAstCArvAAA8AADKAADIAACOAADOAADSAADQAADMAAASAAA4CBGbCA3NAAAICA9nCA8JCA7TAAG-AADqAABgCBFjCBElCBDJCBCTAAG-AADqAABgAABqAABmCBoNCBnfCBOJCBLTAAG-CBNVAADaAABMCBUTCBRpAAAMCBTjAAC8AABICBmnCBlhCBkvCBZpAAAMCBjjCBilCBhVCBgXCBftAAA8AABCAABGAABMAABKAABIAABEAABAAAEWAADUCBuTCBtfCBsJAAG-AABgAAA4AADqCCNNCCADCB_TCB2fCB1JAACQAACkCB-nCB9rCB6bAAAICB8JAACQAACkAAAWAADyAABwCCCbAAAICCMfCCLTCCGjAAC8CCKnCCJpAAAMAABIAACeAABwAADUCCrbCCqDCChrCCgTCCbnCCWpCCVJAADWAACkCCajCCZfAAC8AAFCAADQCCffCCejAAC8AACeAADyAABwCCpfCCojCCnlCCmTAAC8AABwAAEuAAEsAAAWAABSCC7DCC6fCCxjCCwTAAC8AABwCC5nCC4rCC3TCC2XAADCAADOAABwAAASAACeAAA4AABSCEOFCD9DCDgNCDHTCDCbAAAICDGnCDFXAADCAADiAADeCDffCDenCDLbAAAICDdVCDOpAAAMCDcXCDbjCDalCDTJAAHsCDZhCDYtCDXvAAA8AAB8AAB2AAB4AADmAADkAADiAADgAADeAAAyCD8bCD7fCD6pCDlrAAAeCDpTCDojAAC8AAEsCD5nCD4VCD3XCD2hCD1jCD0lCDztCDyvAAA8AAB8AAB2AAEuAAEsAAB4AAEqAAFSAADeAAAQAAAyAAAOCEBNCEAbAAAIAADsCENbCEMnCELpCEKTCEJfCEIXAADCAAEqAAAyAADqAAAQAADeAAAOCEoDCEZNCEYfCEXTCEWnCEVJAACQAACkAADeAABwAAAECEnbCEmfCElTCEejAAC8CEknCEjpCEiJAADWAACkAAAQAACEAABwAAAEAAAOCEsNCErbAAAIAAACAABSCItPCIsRCF5dCFWNCEzbAAAOCFTDCE2FAABSCFSTCE5pAAAQCFPrCE8fAAAyCFOnCE_VAACACFBXAACCCFDjAACECFFlAACICFHJAABgCFJhAAB4CFLtAAB2CFNvAAB8AAA8AADyCFRfAAAyAAAWAAD0CFVfAAAyAADUCF0bCFzDCFaFAAACCFcfAAAyCFeVAACACFynCFxrCFwTCFjXAACCCFljAACECFnlAACICFvpCFqhAAB4CFstAAB2CFuvAAB8AAA8AAGWAAD0AAAWAADyAAAYCF4DCF3fAAAyAAEgAAAYCHxFCG0DCGZbCF-NAABSCGAfAAIYCGYTCGXnCGEjAAEOCGGlAAEQCGWpCGJXAAEMCGLJAACkCGNrAAAeCGPVAAFOCGRhAAEICGTtAAEGCGVvAAEKAAA8AAGWAADyAAD0CGbNAABSCGzfCGeJAACkCGgrAAG2CGyjCGxTCGkpAAEaCGwlCGvVCGuXCGthCGstCGrvAAA8AAGSAAGaAAGUAAGcAAISAAGYAAD0AAGuAAEgCHSbCHRNCHQTCG5fAAA4CHPpCG8JAACkCHOnCG_rAAASCHBVAADMCHDXAADOCHFhAACOCHHjAADQCHJlAADSCHLtAADICHNvAADKAAA8AADyAAAKAAD0AAAYCHwNCHvfCHWJAACkCHuTCHbpCHaVAADwAABMCHtnCHerAAG2CHsVCHrXCHqhCHpjCHolCHntCHmvAAA8AABEAABCAABKAABIAABAAABGAABMAAEWAAD0AADUAAAYCIRNCH2bCH1fAAA4AAAECIQDCH5JAABgCIPfCH8rAAG2CIOTCINjCIMlCIBpAADQCILvCIKVCIJXCIIhCIHtAAA8AAAgAACSAAGyAAFYAAFUAAGwAAG0AAD0AAAEAAACCIrbCIqDCIpfCIWJAAIUCIYrAAG2CIovCInjCImlCIlTCIkVCIjXCIihCIhtAAA8AAAgAACSAAGyAAFYAAD0AAGwAAG0AAFUAAAEAAAYAAEiAACWCKxdCKwFCJxDCJSNCJRRCI0bAAACCI2JAABgCJQTCJNnCI6pAADYCI8XAAIOCI-jAAIeCJAlAAIcCJMrCJDVAAFsCJFfAAIgCJHhAAFoCJJtAAFmCJLvAAFqAAA8AAGeCJPfAAIgAADyAAD0AACWCJUbAAACCJwRCJvfCJYJAAIQCJurCJbpAADYCJtTCJsnCJrVCJqXCJphCJojCJnlCJmtCJlvAAA8AAGSAAGaAAGYAAGWAAGUAAGcAAISAACGAAD0AAASAAEgAACWCKPbCKONCKNRCJ2fAAA4CKMpCKLTCKKnCJ7hAACOCJ9jAADQCJ_lAADSCKJrCKCvAADKCKEVAADMCKGXAADOCKItAADIAAA8AAGeAADyAAD0AAAKAACWAAAYCKvNCKuRCKtfCKUJAAIQCKsTCKZpCKYVAADwAABMCKrnCKqrCKpVCKoXCKnhCKmjCKllCKktCKjvAAA8AABEAABCAABKAABIAABAAABGAABMAAHuAAEWAAD0AADUAACWAAAYAAAcCL9FCLyDCLxRCLUNCLTfCK4bAAA4CK6JAABgCLApCK9rAAGqCK_jAADQAAGeCLSjCLRlCLQXCLPTCLGrAAIsCLOVCLNhCLMtCLLvAAA8AAGGAAGOAAGIAAIWAAD0AAGQAAGMAAGKAAEyCLwbCLvfCLupCLZJAAIUCLbrAAAeCLtTCLsnCLrVCLqXCLphCLojCLnlCLmtCLlvAAA8AAGGAAGOAAGgAAGeAAGIAAGiAAIWAABoAAD0AAAQAAEyAAAOAACWCL8bCL7NCL6RCL5pCL4fAAA4AAEyAAAiAACWAAAYAADuAAAcCWeLCSfDCPyFCOFRCMuPCMNdCMGNAABSCMIbAAACCMKJAACkCMMfAAAyAAAGCMTbCMQNAABSCMSfAAIYAAAGCMVJAACkCMtfCMYrAAG2CMshCMrjCMcnAAD-CMqlCMfpAAEaCMpvCMiNAABSCMoVCMnXCMmtAAA8AAAmAACcAACaAAAuAACgAAGkAAAoAAAGCNUNCM3dCMyJAABgCM0nAACwCM2fAAIgAAAGCM5JAABgCNTfCM8bAAA4CNShCNPjCNAnAAD-CNOlCNDpAADQCNNvCNGrAAIsCNMVCNLXCNKtAAA8AAAmAACcAACaAAAuAACgCNRnAAG4AACeAAAoAAAGCNcJCNbfCNYdAAIQCNabAAIUAAAOAAAGCOEfCODhCNgnAAG4COCvCNxbCNkdAAACCNmrAAAeCNwjCNvlCNuVCNtXCNstAAA8AAAmAACcAACaAACgAACeCOBdCOArCN1pAADYCN_jCN-VCN9XCN8lCN7tAAA8AAAmAACgAACcAACaAACeAAASAAAOAAAuAAAoAAAGCO7PCOWJCOJNAABSCOVbCOMdAAACCOOrAAAeCOUjCOTfCOSVAAC0AACaAAAGAAGkAAAwCOYNAABSCO6bCO5fCO4hCO3vCOspCOfrAAAeCOhdAAACCOrtCOqVCOpjCOolCOnXAAA8AACcAAHMAAGkAACaAAAmCO2jCO1lCO0tCOzVCOyXAAA8AACcAACaAAAmAADSAADQAAAuAAAoAAAGAAAwCPjdCPIJCPHrCPAbAAACCPGNCPFfCPEVAACyAACaAAAGAAAwAACYCPirCPLbAAACCPhNCPgfCPfhCPQpAADYCPevCPdtCPUnAACwCPcjCPbVCPaXCPZlAAA8AACgAACcAACaAACeAAAmAAAuAAAoAAAGAAAwAACYCPxJCPwrCPnbAAAeCPvNCPuVCPtXCPsfAACyAAAGAACCAACAAAAOAACYAAB-CRIPCRHdCP6RCP5rCP4fAAAyAAAGAAAkCQsNCQrrCQUJCP_TAACQCQBnAABoCQTfCQEbAAAOCQSXCQRjCQQVCQPhCQOlCQNtCQMvAAA8AAHKAAAmAACgAAAqAACaAACeAACcAAAGCQqfCQphCQYbAAAOCQovCQntCQcnAABoCQmVCQfpAAAQCQljCQkXCQjlAAA8AACgAACcAACeAACaAAAmAAAuAAAoAAAGAAAkCRGfCRFbCRErCQzJCQyVAAC0AACaCRDhCRCvCRBtCQ4nAABoCRAjCQ_VCQ-lCQ9XAAA8AACcAACgAACaAACeAAAmAAAuAAAoAAAkAAAwAAAGAABQCSIRCRpNCRMJAABgCRodCRnfCRmTCRRbAAA4CRlrCRUnAAG4CRkhCRjjCRivCRZpAADQCRhVCRgXCRflCRetAAA8AAAmAACgAACcAACaAAAuAACeAAAoAAAkAABwAAAGAABQCSHbCSGfCRtJAAIUCSFdCSErCSDhCRynAAG4CSCvCSBpCSATCR_VCR-XCR9jCR8lCR7tAAA8AAAmAACgAACeAACcAACaAABwAAFIAAAuAAAoAAAkAABQAAAGAAC2CSedCSRNCSQrCSPJCSOTAACQAABwAACkAAAkCSdbCScrCSbJCSafCSZpCSYVAAC0AACaAAFIAAAGAACkAAAkAAAwAABQCTzRCTybCStNCSodCSlPAAAOCSnfAAA4AAAGCSsFCSrfAAA4AAAGAABQCTPPCSydCSxfAAAyAAAGCTOFCS1JAACkCTNfCS4nAAG4CTMpCTLhCS8rAAG2CTKvCTJjCTIlCTHTCTGVCTFXCTEtAAA8AAAmAACcAACaAACQAACgAACeAAAuAAAoAAB0AAAGAABQCTxdCTwFCTVJCTUfAAIQAAAGCTZnCTYfAAG4AAAGCTvpCTufCTthCTsrCTrvCTqTCTpVCToXCTnjCTmlCTltAAA8AAAmAACgAACeAACcAACaAACQAAAuAAHUAAAoAAAGAAB0AABSAABuAAAACVHPCUsNCUrbCUqpCT5dAAAOCUpFCUSJCT9TAAFMCT_nAACGCURfCUCrAAASCUQjCUPlCUOXCUNVCUMhCULtCUKvAAA8AAHKAAAmAAAqAACaAACcAACgAACeAAAGCUofCUnhCUmvCUlVCUYTAACOCUktCUbnAACGCUdrAAASCUjjCUilCUhXAAA8AACcAACgAACeAAAmAACaAAAuAAAoAAAGAABQAAB0AAAACVGbCU1FCU0JCUzpCUyTAAFMAADqAAB0AABgCVFdCVErCVDJCVCpCVBTCU8nAABoCVAfCU_VAAFKAABiAAAGAADqAAB0AABgAAAkAABQAAAACWNFCV8dCVvNCVubCVVJCVUrCVTpCVSfCVRVAACyAACaAAAGAAB0AACYCVtfCVshCVrpCVqrCVpvCVoVCVdTAACOCVntCVgnAACGCVmXCVljCVklAAA8AACgAACeAACcAAAmAACaAAAuAACYAAB0AAAoAAAGAAAACV7bCV6JCV5rCV4pCV3fCV2VAACyAABiAAAGAAB0AACYAABgAAAACWMNCWLbCWKpCWJfCWIVCWDTAAC6CWHJCWGnAACGAADeAAB-AACAAAAGAAA0AAAAAABuCWddCWcbCWbNCWarCWZfCWYTCWXpCWWVAAC6AACaAAB0AABwAAAGAAAkAABSAAAAAABQCXSPCXRRCW-NCWzdCWwDCWlFAABSCWvTCWobAAAOCWurCWrJAABgCWtfAAAyAAAGAAAkAAD0CWybAAAOAAAACW9FCW2DAABSCW8bCW7TCW6fAAA4AAAGAAD0AAAAAABQCXQDCXPbCXKFCXDdAAACCXJTCXGJAACkCXIfAAIYAAAGAAD0CXOdCXNfAAAyAAAGAABQAAAIAAAYAACWCX2FCXnDCXmdCXlRCXiNCXZJAABgCXhTCXgrCXdbAAACCXffAAIgAAAGAACUAAD0CXkbAAACAAAIAACWAAAUCX1NCX0RCXzbCXydCXxTCXwpCXvfAAA4AAAGAAB0AAD0AAAUAAAAAACWAAAYAAAc"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(0, 6, 9), (0, 6, 10), (1, 6, 9), (1, 6, 10), (2, 6, 9), (2, 6, 10), (3, 5, 7), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 7), (4, 5, 8), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model18598
