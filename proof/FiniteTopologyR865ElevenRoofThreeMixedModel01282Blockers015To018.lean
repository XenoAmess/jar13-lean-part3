module

public import FiniteTopologyR865ElevenRoofThreeMixedModel01282MaskWindow005
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_006998 : MaskForcesClause (m := 27) fixedMasks 17 12 := by
  exact mask_tree_join 1 forces_006999 forces_007284
theorem forces_007639 : MaskForcesClause (m := 27) fixedMasks 16 13 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 16 (.pivot 1 (.pivot 6 (.pivot 17 (.leaf 5) (.pivot 8 (.pivot 7 (.pivot 20 (.leaf 82) (.pivot 22 (.leaf 24) (.pivot 18 (.leaf 10) (.leaf 39)))) (.pivot 11 (.pivot 23 (.leaf 93) (.pivot 20 (.leaf 92) (.pivot 22 (.leaf 111) (.pivot 18 (.leaf 33) (.leaf 39))))) (.leaf 211))) (.pivot 7 (.pivot 18 (.leaf 10) (.leaf 17)) (.leaf 0)))) (.pivot 17 (.pivot 8 (.pivot 22 (.leaf 111) (.pivot 21 (.pivot 7 (.leaf 57) (.pivot 11 (.leaf 140) (.leaf 211))) (.leaf 90))) (.pivot 7 (.pivot 21 (.leaf 57) (.pivot 18 (.leaf 10) (.leaf 17))) (.leaf 0))) (.pivot 7 (.pivot 8 (.pivot 18 (.leaf 10) (.pivot 19 (.leaf 58) (.leaf 38))) (.pivot 18 (.leaf 10) (.leaf 17))) (.pivot 8 (.pivot 18 (.leaf 33) (.leaf 8)) (.leaf 0))))) (.pivot 6 (.pivot 17 (.leaf 5) (.pivot 8 (.pivot 22 (.leaf 111) (.leaf 147)) (.pivot 7 (.pivot 18 (.leaf 10) (.leaf 11)) (.leaf 0)))) (.pivot 17 (.pivot 8 (.pivot 7 (.pivot 22 (.leaf 24) (.pivot 21 (.leaf 57) (.leaf 90))) (.leaf 6)) (.leaf 32)) (.pivot 8 (.pivot 7 (.pivot 18 (.leaf 10) (.leaf 27)) (.leaf 6)) (.leaf 32))))) (.pivot 1 (.pivot 6 (.pivot 7 (.pivot 17 (.pivot 18 (.leaf 8) (.leaf 19)) (.pivot 22 (.pivot 19 (.pivot 11 (.pivot 8 (.pivot 23 (.leaf 136) (.pivot 9 (.leaf 4) (.pivot 13 (.pivot 20 (.leaf 82) (.pivot 24 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 12) (.leaf 20)) (.leaf 19)) (.leaf 250)) (.leaf 21))) (.pivot 25 (.pivot 20 (.leaf 82) (.pivot 14 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 12) (.leaf 20)) (.leaf 19)) (.leaf 250)) (.leaf 265))) (.leaf 169))))) (.pivot 9 (.leaf 4) (.pivot 10 (.pivot 13 (.pivot 18 (.pivot 20 (.leaf 82) (.leaf 170)) (.leaf 17)) (.pivot 25 (.pivot 18 (.pivot 20 (.leaf 82) (.leaf 170)) (.leaf 17)) (.leaf 169))) (.leaf 204)))) (.pivot 21 (.pivot 10 (.pivot 23 (.leaf 81) (.leaf 251)) (.leaf 31)) (.leaf 20))) (.leaf 56)) (.leaf 168))) (.pivot 8 (.pivot 22 (.pivot 17 (.leaf 112) (.pivot 19 (.pivot 11 (.pivot 23 (.leaf 136) (.pivot 20 (.leaf 137) (.leaf 36))) (.leaf 211)) (.leaf 35))) (.leaf 168)) (.leaf 0))) (.pivot 17 (.pivot 21 (.pivot 18 (.pivot 7 (.pivot 9 (.leaf 227) (.pivot 22 (.pivot 24 (.pivot 12 (.leaf 240) (.pivot 23 (.leaf 103) (.pivot 10 (.pivot 11 (.pivot 19 (.pivot 8 (.leaf 12) (.pivot 20 (.leaf 104) (.leaf 170))) (.leaf 56)) (.leaf 251)) (.leaf 250)))) (.leaf 21)) (.leaf 168))) (.pivot 8 (.pivot 22 (.pivot 19 (.pivot 11 (.pivot 9 (.leaf 227) (.pivot 12 (.leaf 240) (.pivot 20 (.leaf 104) (.leaf 36)))) (.leaf 211)) (.leaf 35)) (.leaf 168)) (.leaf 0))) (.leaf 19)) (.leaf 20)) (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 21 (.pivot 8 (.pivot 24 (.pivot 11 (.pivot 19 (.pivot 22 (.leaf 12) (.leaf 168)) (.leaf 56)) (.leaf 186)) (.leaf 21)) (.leaf 201)) (.leaf 20)) (.leaf 19)) (.leaf 107)) (.leaf 120)))) (.pivot 6 (.pivot 17 (.pivot 7 (.pivot 18 (.leaf 8) (.leaf 19)) (.pivot 8 (.pivot 22 (.leaf 112) (.leaf 168)) (.leaf 0))) (.leaf 7)) (.pivot 17 (.pivot 8 (.pivot 21 (.pivot 19 (.pivot 22 (.pivot 13 (.pivot 11 (.pivot 7 (.pivot 10 (.pivot 18 (.leaf 12) (.leaf 19)) (.leaf 83)) (.leaf 6)) (.leaf 44)) (.leaf 278)) (.leaf 168)) (.leaf 56)) (.leaf 20)) (.leaf 32)) (.leaf 7))))) (.pivot 1 (.pivot 16 (.pivot 6 (.pivot 7 (.pivot 17 (.pivot 18 (.leaf 8) (.pivot 19 (.leaf 206) (.leaf 38))) (.pivot 13 (.pivot 10 (.pivot 9 (.leaf 4) (.pivot 18 (.pivot 21 (.pivot 8 (.pivot 20 (.leaf 82) (.pivot 23 (.leaf 81) (.pivot 12 (.leaf 42) (.pivot 14 (.pivot 19 (.pivot 11 (.pivot 22 (.leaf 12) (.leaf 253)) (.leaf 127)) (.leaf 129)) (.leaf 128))))) (.leaf 124)) (.pivot 11 (.pivot 12 (.leaf 42) (.leaf 252)) (.leaf 127))) (.leaf 209))) (.leaf 18)) (.leaf 69))) (.leaf 13)) (.pivot 17 (.pivot 18 (.pivot 7 (.pivot 21 (.pivot 9 (.leaf 227) (.pivot 10 (.pivot 13 (.pivot 12 (.leaf 245) (.pivot 14 (.pivot 19 (.pivot 8 (.pivot 11 (.pivot 22 (.leaf 12) (.leaf 253)) (.leaf 127)) (.leaf 124)) (.leaf 129)) (.leaf 128))) (.leaf 69)) (.leaf 18))) (.pivot 11 (.pivot 22 (.pivot 13 (.pivot 9 (.leaf 227) (.pivot 19 (.pivot 12 (.leaf 240) (.leaf 252)) (.leaf 129))) (.leaf 69)) (.leaf 90)) (.leaf 127))) (.leaf 13)) (.pivot 19 (.pivot 8 (.pivot 22 (.pivot 11 (.pivot 13 (.pivot 9 (.leaf 259) (.leaf 209)) (.leaf 69)) (.leaf 127)) (.leaf 39)) (.leaf 17)) (.leaf 38))) (.pivot 18 (.pivot 7 (.pivot 21 (.pivot 10 (.pivot 13 (.pivot 8 (.pivot 19 (.pivot 22 (.pivot 11 (.leaf 12) (.leaf 127)) (.leaf 161)) (.leaf 200)) (.leaf 124)) (.leaf 69)) (.leaf 18)) (.leaf 185)) (.leaf 13)) (.leaf 217)))) (.pivot 7 (.pivot 6 (.pivot 18 (.pivot 17 (.leaf 8) (.pivot 21 (.pivot 10 (.pivot 8 (.pivot 13 (.pivot 9 (.leaf 4) (.pivot 20 (.leaf 82) (.leaf 121))) (.leaf 69)) (.leaf 124)) (.leaf 18)) (.leaf 20))) (.leaf 19)) (.pivot 17 (.pivot 18 (.pivot 21 (.pivot 10 (.pivot 9 (.leaf 227) (.pivot 8 (.pivot 13 (.pivot 19 (.pivot 11 (.pivot 22 (.leaf 12) (.leaf 168)) (.leaf 127)) (.leaf 56)) (.leaf 69)) (.leaf 124))) (.leaf 18)) (.leaf 20)) (.leaf 19)) (.leaf 5))) (.leaf 13))) (.pivot 17 (.pivot 16 (.pivot 6 (.pivot 7 (.pivot 18 (.leaf 8) (.pivot 19 (.leaf 206) (.leaf 38))) (.leaf 13)) (.leaf 2)) (.pivot 6 (.pivot 7 (.pivot 18 (.leaf 8) (.leaf 19)) (.leaf 13)) (.leaf 2))) (.pivot 16 (.pivot 6 (.pivot 18 (.pivot 21 (.pivot 10 (.pivot 7 (.pivot 19 (.pivot 13 (.pivot 8 (.pivot 11 (.pivot 22 (.leaf 12) (.leaf 147)) (.leaf 127)) (.leaf 124)) (.leaf 69)) (.leaf 143)) (.leaf 13)) (.leaf 18)) (.leaf 28)) (.leaf 27)) (.leaf 2)) (.leaf 7))))) 16 13 (by decide +kernel)
theorem forces_006997 : MaskForcesClause (m := 27) fixedMasks 16 12 := by
  exact mask_tree_join 0 forces_006998 forces_007639
theorem forces_008103 : MaskForcesClause (m := 27) fixedMasks 35 28 := by
  exact ColourTree.checkMasks_sound (.pivot 17 (.pivot 7 (.pivot 18 (.leaf 135) (.pivot 21 (.leaf 144) (.pivot 20 (.leaf 146) (.leaf 43)))) (.pivot 8 (.pivot 11 (.pivot 20 (.leaf 280) (.leaf 213)) (.leaf 211)) (.leaf 0))) (.pivot 6 (.leaf 2) (.pivot 8 (.pivot 7 (.pivot 18 (.pivot 16 (.leaf 10) (.pivot 10 (.pivot 21 (.pivot 11 (.pivot 19 (.pivot 22 (.leaf 12) (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 89)) (.leaf 91)) (.leaf 176)) (.leaf 190)) (.pivot 9 (.pivot 12 (.pivot 14 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 89)) (.leaf 91)) (.leaf 265)) (.leaf 176)) (.leaf 190)))) (.pivot 9 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 179)) (.leaf 197)) (.leaf 182)) (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 179)) (.leaf 197)) (.leaf 182))) (.leaf 199))) (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 184)) (.leaf 196)) (.leaf 174)) (.leaf 188)) (.pivot 12 (.pivot 9 (.pivot 23 (.pivot 20 (.leaf 77) (.leaf 196)) (.leaf 184)) (.leaf 188)) (.leaf 174)))) (.pivot 11 (.pivot 19 (.pivot 22 (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 86)) (.leaf 141)) (.leaf 192)) (.pivot 9 (.pivot 14 (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 86)) (.leaf 141)) (.leaf 230)) (.leaf 265)) (.leaf 192))) (.leaf 90)) (.leaf 177)) (.leaf 183))) (.pivot 11 (.pivot 19 (.pivot 22 (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 173)) (.leaf 195)) (.leaf 133)) (.leaf 191)) (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 173)) (.leaf 195)) (.leaf 133)) (.leaf 191))) (.leaf 175)) (.leaf 181)) (.leaf 31)))) (.pivot 9 (.pivot 11 (.pivot 16 (.pivot 22 (.leaf 24) (.leaf 39)) (.pivot 22 (.pivot 19 (.pivot 10 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 216)) (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 216))) (.leaf 218)) (.leaf 38)) (.leaf 39))) (.leaf 215)) (.leaf 16))) (.pivot 18 (.pivot 11 (.pivot 22 (.pivot 19 (.pivot 16 (.leaf 33) (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 212)) (.leaf 213)) (.leaf 210)) (.leaf 3))) (.leaf 206)) (.leaf 214)) (.leaf 211)) (.leaf 8))) (.pivot 7 (.pivot 20 (.pivot 9 (.pivot 10 (.pivot 21 (.pivot 16 (.leaf 57) (.pivot 18 (.pivot 12 (.pivot 23 (.leaf 77) (.leaf 202)) (.leaf 203)) (.leaf 17))) (.leaf 205)) (.leaf 204)) (.leaf 1)) (.leaf 114)) (.leaf 0))))) 35 28 (by decide +kernel)
theorem forces_008310 : MaskForcesClause (m := 27) fixedMasks 3 60 := by
  exact ColourTree.checkMasks_sound (.pivot 16 (.pivot 8 (.pivot 22 (.pivot 6 (.leaf 113) (.pivot 17 (.leaf 7) (.pivot 11 (.pivot 19 (.pivot 18 (.pivot 7 (.pivot 10 (.pivot 21 (.leaf 12) (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 86)) (.leaf 141)) (.leaf 192)) (.pivot 9 (.pivot 14 (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 86)) (.leaf 141)) (.leaf 230)) (.leaf 265)) (.leaf 192)))) (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 173)) (.leaf 195)) (.leaf 133)) (.leaf 191)) (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 173)) (.leaf 195)) (.leaf 133)) (.leaf 191)))) (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 212)) (.leaf 213)) (.leaf 210)) (.leaf 3))) (.pivot 9 (.pivot 7 (.pivot 10 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 216)) (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 216))) (.leaf 218)) (.leaf 8)) (.leaf 16))) (.pivot 9 (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 21 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 179)) (.leaf 197)) (.leaf 182)) (.pivot 14 (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 179)) (.leaf 197)) (.leaf 182)) (.leaf 230)) (.leaf 265))) (.leaf 177)) (.leaf 38)) (.leaf 181)) (.leaf 206)) (.leaf 199))) (.pivot 10 (.pivot 7 (.pivot 18 (.pivot 21 (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 184)) (.leaf 196)) (.leaf 174)) (.leaf 188)) (.pivot 12 (.pivot 9 (.pivot 23 (.pivot 20 (.leaf 77) (.leaf 196)) (.leaf 184)) (.leaf 188)) (.leaf 174))) (.leaf 183)) (.leaf 215)) (.leaf 211)) (.leaf 31))))) (.pivot 20 (.pivot 6 (.leaf 115) (.pivot 17 (.leaf 7) (.pivot 9 (.pivot 12 (.pivot 23 (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 77) (.leaf 90)) (.leaf 39)) (.leaf 175)) (.leaf 214)) (.leaf 89)) (.leaf 176)) (.leaf 190)))) (.leaf 91))) (.pivot 9 (.pivot 20 (.pivot 12 (.pivot 6 (.leaf 118) (.pivot 17 (.leaf 7) (.pivot 23 (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 77) (.leaf 205)) (.leaf 17)) (.leaf 204)) (.leaf 0)) (.leaf 202)))) (.leaf 203)) (.leaf 116)) (.leaf 1))) (.pivot 8 (.pivot 11 (.pivot 7 (.pivot 19 (.pivot 22 (.pivot 6 (.pivot 17 (.leaf 112) (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 12) (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 86)) (.leaf 141)) (.leaf 194)) (.pivot 9 (.pivot 14 (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 86)) (.leaf 141)) (.leaf 230)) (.leaf 265)) (.leaf 194)))) (.pivot 9 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 171)) (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 171))) (.leaf 150))) (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 173)) (.leaf 223)) (.leaf 133)) (.leaf 191)))) (.pivot 18 (.pivot 10 (.pivot 21 (.leaf 12) (.pivot 9 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 86)) (.leaf 141)) (.pivot 14 (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 86)) (.leaf 141)) (.leaf 230)) (.leaf 265))) (.leaf 194))) (.pivot 20 (.pivot 13 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 15) (.leaf 173)) (.leaf 133)) (.leaf 191)) (.pivot 12 (.pivot 9 (.pivot 23 (.leaf 15) (.leaf 173)) (.leaf 191)) (.leaf 133))) (.leaf 223))) (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 171)) (.leaf 150)))) (.pivot 9 (.pivot 18 (.pivot 6 (.pivot 17 (.leaf 8) (.pivot 10 (.pivot 21 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 89)) (.leaf 91)) (.leaf 176)) (.pivot 12 (.pivot 14 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 89)) (.leaf 91)) (.leaf 265)) (.leaf 176))) (.leaf 90)) (.leaf 175))) (.pivot 10 (.pivot 21 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 89)) (.leaf 91)) (.leaf 176)) (.pivot 12 (.pivot 14 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 89)) (.leaf 91)) (.leaf 265)) (.leaf 176))) (.leaf 90)) (.leaf 175))) (.leaf 39)) (.leaf 189))) (.pivot 9 (.pivot 18 (.pivot 10 (.pivot 6 (.pivot 17 (.leaf 8) (.pivot 21 (.pivot 13 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 179)) (.leaf 197)) (.leaf 180)) (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 179)) (.leaf 197)) (.leaf 180))) (.leaf 177))) (.pivot 21 (.pivot 12 (.pivot 13 (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 179)) (.leaf 197)) (.pivot 20 (.pivot 23 (.leaf 77) (.leaf 179)) (.leaf 197))) (.leaf 180)) (.leaf 177))) (.leaf 178)) (.leaf 38)) (.leaf 199))) (.pivot 22 (.pivot 19 (.pivot 18 (.pivot 9 (.pivot 6 (.pivot 17 (.leaf 16) (.pivot 21 (.pivot 13 (.pivot 24 (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 220)) (.leaf 213)) (.leaf 210)) (.leaf 23)) (.pivot 12 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 220)) (.leaf 213)) (.leaf 210))) (.leaf 57))) (.pivot 23 (.pivot 20 (.pivot 12 (.leaf 15) (.leaf 210)) (.leaf 213)) (.leaf 220))) (.leaf 3)) (.leaf 10)) (.leaf 58)) (.leaf 221))) (.pivot 7 (.pivot 10 (.pivot 21 (.pivot 18 (.pivot 6 (.pivot 17 (.leaf 8) (.pivot 23 (.pivot 9 (.pivot 12 (.pivot 20 (.leaf 77) (.leaf 222)) (.leaf 174)) (.leaf 188)) (.leaf 93))) (.pivot 9 (.pivot 23 (.pivot 12 (.pivot 20 (.leaf 77) (.leaf 222)) (.leaf 174)) (.leaf 93)) (.leaf 188))) (.leaf 172)) (.leaf 140)) (.leaf 31)) (.leaf 211))) (.pivot 7 (.pivot 20 (.pivot 18 (.pivot 10 (.pivot 21 (.pivot 9 (.pivot 23 (.pivot 12 (.leaf 77) (.leaf 203)) (.leaf 234)) (.leaf 1)) (.leaf 235)) (.leaf 204)) (.leaf 17)) (.leaf 92)) (.leaf 0)))) 3 60 (by decide +kernel)

#print axioms forces_006998
#print axioms forces_007639
#print axioms forces_006997
#print axioms forces_008103
#print axioms forces_008310

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008102 : MaskForcesClause (m := 27) fixedMasks 3 28 := by
  exact mask_tree_join 5 forces_008103 forces_008310
theorem forces_008779 : MaskForcesClause (m := 27) fixedMasks 1 30 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 17 (.pivot 8 (.pivot 22 (.leaf 112) (.pivot 18 (.pivot 7 (.leaf 8) (.pivot 9 (.leaf 16) (.leaf 3))) (.leaf 39))) (.pivot 18 (.pivot 7 (.leaf 8) (.leaf 0)) (.leaf 17))) (.pivot 8 (.pivot 11 (.pivot 22 (.pivot 19 (.pivot 5 (.pivot 16 (.leaf 71) (.pivot 21 (.pivot 18 (.pivot 10 (.pivot 7 (.leaf 12) (.pivot 20 (.pivot 13 (.pivot 24 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 15) (.leaf 103)) (.leaf 210)) (.leaf 3)) (.leaf 26)) (.pivot 25 (.pivot 14 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 15) (.leaf 103)) (.leaf 210)) (.leaf 3)) (.leaf 265)) (.leaf 148))) (.leaf 104))) (.pivot 23 (.pivot 13 (.pivot 20 (.pivot 9 (.pivot 12 (.leaf 15) (.leaf 133)) (.leaf 191)) (.leaf 104)) (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 9 (.leaf 15) (.leaf 191)) (.leaf 104)) (.leaf 133)) (.leaf 148))) (.leaf 103))) (.leaf 27)) (.leaf 28))) (.pivot 16 (.pivot 21 (.pivot 18 (.pivot 10 (.pivot 7 (.leaf 12) (.pivot 20 (.pivot 13 (.pivot 24 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 15) (.leaf 103)) (.leaf 210)) (.leaf 3)) (.leaf 26)) (.pivot 25 (.pivot 14 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 15) (.leaf 103)) (.leaf 210)) (.leaf 3)) (.leaf 265)) (.leaf 148))) (.leaf 104))) (.pivot 23 (.pivot 13 (.pivot 20 (.pivot 9 (.pivot 12 (.leaf 15) (.leaf 133)) (.leaf 191)) (.leaf 104)) (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 9 (.leaf 15) (.leaf 191)) (.leaf 104)) (.leaf 133)) (.leaf 148))) (.leaf 103))) (.leaf 27)) (.leaf 28)) (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 12) (.leaf 28)) (.leaf 27)) (.leaf 101)) (.leaf 219)))) (.leaf 143)) (.leaf 147)) (.pivot 21 (.pivot 23 (.pivot 9 (.pivot 20 (.pivot 5 (.pivot 16 (.leaf 92) (.pivot 12 (.pivot 10 (.pivot 18 (.pivot 7 (.leaf 77) (.leaf 211)) (.leaf 27)) (.leaf 31)) (.leaf 174))) (.pivot 12 (.pivot 10 (.pivot 18 (.pivot 7 (.leaf 77) (.leaf 211)) (.leaf 27)) (.leaf 31)) (.leaf 174))) (.leaf 104)) (.leaf 188)) (.leaf 103)) (.leaf 28))) (.pivot 18 (.pivot 7 (.pivot 10 (.pivot 21 (.pivot 20 (.pivot 5 (.pivot 16 (.leaf 10) (.pivot 23 (.pivot 12 (.pivot 9 (.leaf 77) (.leaf 1)) (.leaf 203)) (.leaf 103))) (.pivot 16 (.pivot 23 (.pivot 12 (.pivot 9 (.leaf 77) (.leaf 1)) (.leaf 203)) (.leaf 103)) (.leaf 236))) (.leaf 104)) (.leaf 28)) (.leaf 204)) (.leaf 0)) (.leaf 11)))) (.pivot 17 (.pivot 9 (.pivot 13 (.pivot 8 (.pivot 11 (.pivot 5 (.pivot 16 (.pivot 7 (.pivot 22 (.leaf 24) (.pivot 21 (.leaf 57) (.leaf 90))) (.leaf 6)) (.pivot 12 (.pivot 20 (.pivot 23 (.pivot 22 (.pivot 19 (.leaf 15) (.pivot 7 (.pivot 14 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 77) (.leaf 177)) (.leaf 38)) (.leaf 83)) (.leaf 274)) (.leaf 6))) (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 77) (.leaf 90)) (.leaf 39)) (.leaf 83)) (.leaf 6))) (.pivot 10 (.pivot 19 (.pivot 22 (.pivot 14 (.pivot 7 (.pivot 18 (.pivot 21 (.leaf 12) (.leaf 87)) (.leaf 45)) (.leaf 6)) (.leaf 274)) (.leaf 89)) (.leaf 179)) (.leaf 81))) (.pivot 7 (.pivot 22 (.pivot 19 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 12) (.leaf 86)) (.leaf 43)) (.leaf 83)) (.leaf 197)) (.leaf 91)) (.leaf 6))) (.leaf 42))) (.pivot 16 (.pivot 12 (.pivot 20 (.pivot 23 (.pivot 22 (.pivot 19 (.leaf 15) (.pivot 7 (.pivot 14 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 77) (.leaf 177)) (.leaf 38)) (.leaf 83)) (.leaf 274)) (.leaf 6))) (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 77) (.leaf 90)) (.leaf 39)) (.leaf 83)) (.leaf 6))) (.pivot 10 (.pivot 19 (.pivot 22 (.pivot 14 (.pivot 7 (.pivot 18 (.pivot 21 (.leaf 12) (.leaf 87)) (.leaf 45)) (.leaf 6)) (.leaf 274)) (.leaf 89)) (.leaf 179)) (.leaf 81))) (.pivot 7 (.pivot 22 (.pivot 19 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 12) (.leaf 86)) (.leaf 43)) (.leaf 83)) (.leaf 197)) (.leaf 91)) (.leaf 6))) (.leaf 42)) (.pivot 7 (.pivot 22 (.pivot 19 (.pivot 10 (.pivot 21 (.pivot 18 (.leaf 12) (.leaf 52)) (.leaf 98)) (.leaf 83)) (.leaf 224)) (.leaf 226)) (.leaf 6)))) (.leaf 44)) (.leaf 32)) (.leaf 278)) (.leaf 85)) (.pivot 7 (.pivot 18 (.pivot 21 (.pivot 10 (.pivot 8 (.pivot 5 (.pivot 16 (.leaf 10) (.pivot 13 (.pivot 9 (.pivot 11 (.pivot 22 (.pivot 19 (.leaf 12) (.leaf 143)) (.leaf 147)) (.leaf 44)) (.leaf 85)) (.leaf 278))) (.pivot 16 (.pivot 13 (.pivot 9 (.pivot 11 (.pivot 22 (.pivot 19 (.leaf 12) (.leaf 143)) (.leaf 147)) (.leaf 44)) (.leaf 85)) (.leaf 278)) (.leaf 5))) (.leaf 32)) (.leaf 83)) (.leaf 28)) (.leaf 27)) (.leaf 6)))) 1 30 (by decide +kernel)
theorem forces_008101 : MaskForcesClause (m := 27) fixedMasks 1 28 := by
  exact mask_tree_join 1 forces_008102 forces_008779
theorem forces_009150 : MaskForcesClause (m := 27) fixedMasks 0 29 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 16 (.pivot 1 (.pivot 8 (.pivot 22 (.leaf 111) (.pivot 18 (.leaf 33) (.leaf 39))) (.pivot 7 (.pivot 18 (.leaf 10) (.leaf 17)) (.leaf 0))) (.pivot 6 (.pivot 17 (.leaf 5) (.pivot 8 (.pivot 22 (.leaf 111) (.leaf 147)) (.pivot 7 (.pivot 18 (.leaf 10) (.leaf 11)) (.leaf 0)))) (.pivot 17 (.pivot 8 (.pivot 7 (.pivot 11 (.pivot 22 (.leaf 24) (.pivot 21 (.leaf 57) (.leaf 90))) (.leaf 44)) (.leaf 6)) (.leaf 32)) (.pivot 7 (.pivot 8 (.pivot 18 (.leaf 10) (.leaf 27)) (.leaf 32)) (.leaf 6))))) (.pivot 1 (.pivot 22 (.pivot 19 (.pivot 11 (.pivot 8 (.pivot 18 (.pivot 7 (.pivot 21 (.pivot 10 (.leaf 12) (.pivot 6 (.pivot 17 (.leaf 8) (.pivot 23 (.pivot 24 (.pivot 13 (.pivot 25 (.pivot 9 (.pivot 12 (.pivot 20 (.leaf 15) (.leaf 110)) (.leaf 133)) (.leaf 191)) (.leaf 169)) (.pivot 25 (.pivot 12 (.pivot 9 (.pivot 20 (.leaf 15) (.leaf 110)) (.leaf 191)) (.leaf 133)) (.leaf 169))) (.leaf 21)) (.leaf 109))) (.pivot 23 (.pivot 17 (.pivot 24 (.pivot 13 (.pivot 25 (.pivot 9 (.pivot 12 (.pivot 20 (.leaf 15) (.leaf 110)) (.leaf 133)) (.leaf 191)) (.leaf 169)) (.pivot 25 (.pivot 12 (.pivot 9 (.pivot 20 (.leaf 15) (.leaf 110)) (.leaf 191)) (.leaf 133)) (.leaf 169))) (.leaf 21)) (.leaf 107)) (.leaf 109)))) (.leaf 20)) (.pivot 20 (.pivot 6 (.pivot 9 (.pivot 17 (.leaf 16) (.pivot 12 (.pivot 23 (.leaf 15) (.leaf 109)) (.leaf 210))) (.leaf 3)) (.pivot 17 (.pivot 21 (.pivot 24 (.pivot 23 (.pivot 12 (.pivot 9 (.leaf 15) (.leaf 3)) (.leaf 210)) (.leaf 109)) (.leaf 21)) (.leaf 20)) (.leaf 120))) (.leaf 36))) (.leaf 19)) (.pivot 7 (.pivot 18 (.pivot 20 (.pivot 6 (.pivot 17 (.leaf 8) (.pivot 10 (.pivot 21 (.pivot 24 (.pivot 13 (.pivot 25 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 77) (.leaf 109)) (.leaf 203)) (.leaf 1)) (.leaf 169)) (.pivot 25 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 77) (.leaf 109)) (.leaf 203)) (.leaf 1)) (.leaf 169))) (.leaf 21)) (.leaf 20)) (.leaf 204))) (.pivot 17 (.pivot 10 (.pivot 21 (.pivot 24 (.pivot 13 (.pivot 25 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 77) (.leaf 109)) (.leaf 203)) (.leaf 1)) (.leaf 169)) (.pivot 25 (.pivot 9 (.pivot 12 (.pivot 23 (.leaf 77) (.leaf 109)) (.leaf 203)) (.leaf 1)) (.leaf 169))) (.leaf 21)) (.leaf 20)) (.leaf 204)) (.leaf 201))) (.leaf 110)) (.leaf 17)) (.leaf 0))) (.pivot 21 (.pivot 10 (.pivot 7 (.pivot 18 (.pivot 6 (.pivot 17 (.leaf 8) (.pivot 23 (.pivot 13 (.pivot 24 (.pivot 20 (.pivot 9 (.pivot 12 (.leaf 77) (.leaf 174)) (.leaf 188)) (.leaf 110)) (.leaf 21)) (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 9 (.leaf 77) (.leaf 188)) (.leaf 110)) (.leaf 174)) (.leaf 169))) (.leaf 109))) (.pivot 17 (.pivot 23 (.pivot 13 (.pivot 24 (.pivot 20 (.pivot 9 (.pivot 12 (.leaf 77) (.leaf 174)) (.leaf 188)) (.leaf 110)) (.leaf 21)) (.pivot 25 (.pivot 12 (.pivot 20 (.pivot 9 (.leaf 77) (.leaf 188)) (.leaf 110)) (.leaf 174)) (.leaf 169))) (.leaf 109)) (.leaf 186))) (.leaf 19)) (.leaf 211)) (.leaf 31)) (.leaf 20))) (.leaf 56)) (.leaf 168)) (.pivot 6 (.pivot 17 (.pivot 7 (.pivot 18 (.leaf 8) (.leaf 19)) (.pivot 20 (.pivot 9 (.leaf 117) (.leaf 3)) (.leaf 36))) (.leaf 7)) (.pivot 17 (.pivot 9 (.pivot 8 (.pivot 23 (.pivot 12 (.pivot 13 (.pivot 20 (.pivot 11 (.pivot 19 (.pivot 22 (.leaf 15) (.leaf 168)) (.leaf 56)) (.leaf 44)) (.leaf 110)) (.leaf 278)) (.leaf 42)) (.leaf 109)) (.leaf 32)) (.leaf 85)) (.leaf 7))))) (.pivot 16 (.pivot 1 (.pivot 12 (.pivot 9 (.pivot 13 (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 6 (.pivot 17 (.leaf 8) (.pivot 21 (.pivot 20 (.pivot 23 (.leaf 77) (.pivot 11 (.pivot 14 (.pivot 8 (.pivot 19 (.pivot 22 (.leaf 12) (.leaf 89)) (.leaf 179)) (.leaf 124)) (.leaf 128)) (.leaf 64))) (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 19 (.pivot 22 (.leaf 12) (.leaf 91)) (.leaf 197)) (.leaf 127)) (.leaf 128)) (.leaf 60))) (.pivot 11 (.pivot 20 (.pivot 14 (.pivot 22 (.pivot 19 (.pivot 8 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 124)) (.leaf 177)) (.leaf 90)) (.leaf 128)) (.leaf 86)) (.leaf 127)))) (.pivot 21 (.pivot 20 (.pivot 23 (.leaf 77) (.pivot 11 (.pivot 17 (.pivot 14 (.pivot 8 (.pivot 19 (.pivot 22 (.leaf 12) (.leaf 89)) (.leaf 179)) (.leaf 124)) (.leaf 128)) (.leaf 160)) (.leaf 64))) (.pivot 8 (.pivot 17 (.pivot 14 (.pivot 11 (.pivot 19 (.pivot 22 (.leaf 12) (.leaf 91)) (.leaf 197)) (.leaf 127)) (.leaf 128)) (.leaf 198)) (.leaf 60))) (.pivot 17 (.pivot 11 (.pivot 20 (.pivot 14 (.pivot 22 (.pivot 19 (.pivot 8 (.pivot 23 (.leaf 15) (.leaf 87)) (.leaf 124)) (.leaf 177)) (.leaf 90)) (.leaf 128)) (.leaf 86)) (.leaf 127)) (.leaf 185)))) (.pivot 19 (.pivot 8 (.pivot 11 (.pivot 22 (.pivot 6 (.pivot 17 (.leaf 112) (.pivot 14 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 128))) (.pivot 14 (.pivot 17 (.pivot 20 (.pivot 23 (.leaf 15) (.leaf 45)) (.leaf 43)) (.leaf 217)) (.leaf 128))) (.leaf 39)) (.leaf 127)) (.leaf 17)) (.leaf 38))) (.leaf 18)) (.leaf 13)) (.leaf 69)) (.leaf 162)) (.leaf 157)) (.pivot 17 (.pivot 6 (.pivot 7 (.pivot 10 (.pivot 18 (.leaf 8) (.pivot 19 (.leaf 206) (.leaf 38))) (.leaf 18)) (.leaf 13)) (.leaf 2)) (.pivot 6 (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 21 (.pivot 11 (.pivot 13 (.pivot 19 (.pivot 8 (.pivot 22 (.leaf 12) (.leaf 147)) (.leaf 124)) (.leaf 143)) (.leaf 69)) (.leaf 127)) (.leaf 28)) (.leaf 27)) (.leaf 18)) (.leaf 13)) (.leaf 2)))) (.pivot 7 (.pivot 17 (.pivot 18 (.pivot 6 (.leaf 8) (.pivot 1 (.pivot 11 (.pivot 22 (.pivot 19 (.pivot 8 (.pivot 10 (.pivot 21 (.leaf 12) (.leaf 20)) (.leaf 18)) (.leaf 124)) (.leaf 56)) (.leaf 168)) (.leaf 127)) (.leaf 2))) (.leaf 19)) (.pivot 1 (.pivot 6 (.pivot 11 (.pivot 8 (.pivot 19 (.pivot 22 (.pivot 10 (.pivot 18 (.pivot 21 (.leaf 12) (.leaf 20)) (.leaf 19)) (.leaf 18)) (.leaf 168)) (.leaf 56)) (.leaf 124)) (.leaf 127)) (.leaf 5)) (.leaf 7))) (.leaf 13)))) 0 29 (by decide +kernel)
theorem forces_008100 : MaskForcesClause (m := 27) fixedMasks 0 28 := by
  exact mask_tree_join 0 forces_008101 forces_009150

#print axioms forces_008102
#print axioms forces_008779
#print axioms forces_008101
#print axioms forces_009150
#print axioms forces_008100

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_006996 : MaskForcesClause (m := 27) fixedMasks 0 12 := by
  exact mask_tree_join 4 forces_006997 forces_008100
theorem forces_004820 : MaskForcesClause (m := 27) fixedMasks 0 8 := by
  exact mask_tree_join 2 forces_004821 forces_006996
theorem forces_000000 : MaskForcesClause (m := 27) fixedMasks 0 0 := by
  exact mask_tree_join 3 forces_000001 forces_004820

#print axioms forces_006996
#print axioms forces_004820
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 2016, 2016, 2016, 1536, 1536, 1536, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 264, 272, 513, 514, 548, 552, 560, 580, 584, 592, 644, 648, 656, 1025, 1026, 1060, 1064, 1072, 1092, 1096, 1104, 1156, 1160, 1168]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056], [40, 72, 136, 520, 1032], [257], [513], [258], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396, ⟨[(2,5), (3,5), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨792, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨99, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨660, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨722, ⟨[(2,5), (4,5), (1,8), (4,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨196704, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨198, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨196611, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393408, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨197034, ⟨[(2,5), (3,5), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨327840, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨393482, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7081344, ⟨[(2,5,9), (3,5,9), (2,6,9), (3,6,9), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [548]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨328209, ⟨[(2,5), (4,5), (0,8), (4,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨14162688, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393792, ⟨[(2,5), (4,5), (1,9), (4,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨262412, ⟨[(2,5), (3,5), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1061, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨327685, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2162693, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨16842757, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨4260229, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨16842912, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4260256, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨917609, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨16908294, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨393222, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2228230, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4325766, ⟨[(2,5), (3,5), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨851977, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨3084, ⟨[(2,6), (3,6), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330, ⟨[(1,8), (3,8), (1,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨327968, ⟨[(2,5), (3,5), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨33620357, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨589957, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1114245, ⟨[(2,5), (4,5), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨524490, ⟨[(2,5), (3,5), (1,8), (3,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(2,5), (3,5), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4456460, ⟨[(2,8), (3,8), (2,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6291658, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2163345, ⟨[(2,5), (4,5), (0,8), (4,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4178, ⟨[(1,8), (4,8), (1,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1310740, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2122, ⟨[(1,8), (3,8), (1,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8650772, ⟨[(2,8), (4,8), (2,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨262726, ⟨[(2,5), (4,5), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨16843409, ⟨[(2,5), (4,5), (0,8), (4,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590353, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2163081, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2099270, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨689, ⟨[(2,5), (4,5), (0,8), (4,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨327782, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨425, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨262470, ⟨[(2,5), (3,5), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨16843145, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589833, ⟨[(0,8), (3,8), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2162848, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨589984, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1073428, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1048881, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨30740, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨6193, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8415252, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8390705, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨40980, ⟨[(2,7), (4,7), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨49201, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨24650, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨67117076, ⟨[(2,7), (4,7), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8229, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨67125297, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨590112, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52244, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨67128340, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨100728849, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨33562698, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4260869, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨11802240, ⟨[(2,5,9), (4,5,9), (2,6,9), (4,6,9), (2,5,10), (4,5,10), (2,6,10), (4,6,10)], [548]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1638417, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4263953, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨12648465, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8389714, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1048786, ⟨[(2,5), (4,5), (1,8), (4,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1094, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2101318, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨594, ⟨[(1,8), (4,8), (1,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145748, ⟨[(2,8), (4,8), (2,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨10485780, ⟨[(2,6), (4,6), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨5243466, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨12582936, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨6291468, ⟨[(2,6), (3,6), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨5242904, ⟨[(3,8), (4,8), (3,10), (4,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨1114400, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨8456224, ⟨[(3,6), (4,6), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10486342, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨524457, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1114226, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8454258, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2162790, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨917514, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨202802, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨197670, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200754, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8519698, ⟨[(1,8), (4,8), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1179666, ⟨[(1,8), (4,8), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨202833, ⟨[(3,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8587345, ⟨[(3,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨197701, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨200785, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8454161, ⟨[(0,8), (4,8), (0,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114129, ⟨[(0,8), (4,8), (0,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4260128, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨4325696, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨4260163, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1179968, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1114435, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1048856, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨1180224, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114691, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨197201, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨196805, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1114656, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨263465, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨270633, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨297, ⟨[(0,8), (3,8), (0,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨787497, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨794665, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2089, ⟨[(0,8), (3,8), (0,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨16425, ⟨[(0,8), (3,8), (0,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨524841, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨6291625, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4195369, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4199081, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨5140, ⟨[(2,6), (4,6), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33562665, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨393379, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨8390738, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1048914, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨3860, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2228618, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2164768, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨2101268, ⟨[(2,6), (4,6), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16908682, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨655370, ⟨[(1,8), (3,8), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2228387, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨16908451, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1179811, ⟨[(2,5), (4,5), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨4325386, ⟨[(1,8), (3,8), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨33685514, ⟨[(1,8), (3,8), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1179914, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨262676, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1048753, ⟨[(2,5), (4,5), (0,8), (4,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨5169, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8389681, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2101425, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨41009, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨67117105, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4145, ⟨[(0,8), (4,8), (0,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10485937, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨16908480, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨8519793, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4325481, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨561, ⟨[(0,8), (4,8), (0,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2229283, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨16909347, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨8520739, ⟨[(2,6), (4,6), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2236451, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2232355, ⟨[(2,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨4259849, ⟨[(0,8), (3,8), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨33619977, ⟨[(0,8), (3,8), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1114377, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨331828, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨329772, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8389652, ⟨[(2,6), (4,6), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6168, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨4195340, ⟨[(2,6), (3,6), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4198424, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨2621452, ⟨[(2,8), (3,8), (2,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨590892, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8912920, ⟨[(3,8), (4,8), (3,10), (4,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨593976, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨656460, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨659544, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨2099212, ⟨[(2,6), (3,6), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8390680, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨2228325, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨198729, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨198698, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2584, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨4260408, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [40, 72, 136, 520, 1032]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325976, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨1556, ⟨[(2,8), (4,8), (2,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2228820, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨197170, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2163252, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1180756, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1181784, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨1572888, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179761, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨524824, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨655465, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨196937, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8520024, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨4376, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨1292, ⟨[(2,8), (3,8), (2,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2228556, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655552, ⟨[(2,5), (3,5), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨788517, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨802853, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨262693, ⟨[(2,5), (4,5), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨4244, ⟨[(2,8), (4,8), (2,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2188, ⟨[(2,8), (3,8), (2,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8519892, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1048724, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325580, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨395340, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨397396, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨393317, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨394304, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨196774, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨8454324, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4260012, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1116216, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨1115188, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨589930, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4198474, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨4259946, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨393746, ⟨[(2,5), (4,5), (1,8), (4,8), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1182858, ⟨[(2,5), (4,5), (2,6), (3,6), (1,8), (3,8), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨41042, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33562636, ⟨[(2,7), (3,7), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨71315468, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨67117138, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨327875, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨8454456, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨2162988, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨196906, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2230307, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4326435, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4326406, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨4329490, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨6291782, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨12583250, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2099237, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨29720, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨2232338, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44056, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨67120152, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [40, 72, 136, 520, 1032]⟩⟩,
  .edge ⟨2230282, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨6291749, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨8455173, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨8456201, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨2101285, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨4198441, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨401443, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨393507, ⟨[(2,5), (3,5), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨4199052, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨393763, ⟨[(2,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2228882, ⟨[(2,5), (4,5), (1,8), (4,8), (1,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨655890, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1179782, ⟨[(2,5), (4,5), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨565772, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8521763, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨657443, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4329507, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨24588, ⟨[(2,7), (3,7), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8520710, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨47116, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨16875537, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨8521738, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16793612, ⟨[(2,7), (3,7), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨50331660, ⟨[(2,7), (3,7), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨17334796, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨377105, ⟨[(2,5), (3,5), (3,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨16458, ⟨[(1,8), (3,8), (1,9), (3,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨524874, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨655907, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2164745, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8262, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2166801, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [36, 72, 80, 136, 144, 520, 528, 544, 1032, 1040, 1056]⟩⟩,
  .edge ⟨1179939, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BLUHApVFAYGJAHtBADSLAAvhAAIPAAAaAAcjAALDAAAOAANNAAAKAAPXAAD-AARRAAD4AATnAABwAAVtAAFQAAXVAAAkAAZlAAAmAAbrAAAoAAAYAAelAAAmAAuNAAhDAAAEAAjXAAD-AAltAAFQAAnnAABwAApRAAD4AArVAAAkAAtrAAAoAAAYAAAQABRDABGjAAzNAAAEAA1PAAAaAA3VAAAkAA5lAAA2AA7rAAA4AA9XAAD-AA_bAACKABBnAAEeABDRAAD4ABFtAAEmAAAYABINAAAEABKPAAAaABMVAAAkABQlABPnAABMAAGcAAAQABTZAAE6ABVTAAFEABXbAACKABZPAAAaABbVAAAkAB3lABenAABMABgRAAAiABiXAAD-ABktAABOABuNABndAAEAABpjAAGyABrpAABWABtvAABaAAAeAB2jABxdAAEAABzpAABWAB1vAABaAAAeAADgACnNACKrAB7jAAFyAB9XAAD-AB_pAACsACBdAAEAACDtAAC0ACFnAAFiACHRAAD4ACJvAACuAAAeACYpACNRAAB4ACPjAAGMACRdAAEAACTXAAD-ACVnAAGKACXtAAC2AAAYACmvACbXAACAACdjAAFAACfdAAEAAChRAAD4ACjnAAFmACltAACyAAAYAACaADRjAC4rACrXAAD-ACtpAACsACvdAAEAACxtAAC0ACznAAFiAC1RAAD4AC3vAACuAAAeADEpAC7RAAB4AC9dAAEAAC_XAAD-ADBnAAGKADDtAAC2AAAYADQvADHXAACAADJdAAEAADLRAAD4ADNnAAFmADPtAACyAAAYAACaAAAQAHChAD1DADqNADXjAAAOADZTAACqADbRAABAADdvAADaADfZAABUADhbAAIsADjpAADcADlXAABYADnnAABwADptAAFQAAAeADsjAAAOADyPADvpAABIADxTAAAGAADqAD0lAAAmAAAQAD3tAAFQAD5nAABwAExXAD8rAAAoAD-VAAA-AEAPAAGmAEClAAAmAEaNAEFjAAF0AEHvAADaAERbAEKzAAFSAEMZAAFcAEOpAADcAEQTAAF4AACaAETxAAAqAEVpAADcAEXTAAF4AEZZAAFcAACaAEwjAEdvAADaAEnbAEgzAAFSAEiZAAFcAEkpAADcAEmTAAF4AACaAEpxAAAqAErpAADcAEtTAAF4AEvZAAFcAACaAAAQAFvRAE0PAAAAAE2lAAAiAE4pAADcAFUNAE7jAAGSAE9VAAGYAE_rAAAoAFBxAAAqAFLbAFEzAAFSAFGTAAACAFIZAAGWAFKvAADaAACaAFNzAAFSAFPTAAACAFRZAAGWAFTvAADaAACaAFujAFXVAAGYAFZrAAAoAFbxAAAqAFlbAFezAAFSAFgTAAACAFiZAAGWAFkvAADaAACaAFnzAAFSAFpTAAACAFrZAAGWAFtvAADaAACaAAAQAFxlAAAmAGLPAF0pAABIAGCNAF3jAADwAF5rAAAoAF7xAAAqAF9vAADaAF_ZAAGkAGBTAAAGAAAeAGETAAAGAGKjAGHZAAGkAGJvAADaAAAeAAAgAGNrAAAoAHBVAGoNAGRvAADaAGTjAADWAGVxAAAqAGfbAGYzAAFSAGaZAAEKAGcTAAF-AGepAADcAAAeAGhzAAFSAGjTAAF-AGlZAAEKAGnpAADcAAAeAHAjAGrvAADaAGtxAAAqAG3bAGwzAAFSAGyZAAEKAG0TAAF-AG2pAADcAAAeAG5zAAFSAG7TAAF-AG9ZAAEKAG_pAADcAAAeAAAQAAAYAHiDAHXNAHMjAHHPAAAMAHJRAABAAHLlAAA2AAAUAHORAABAAHQPAAAMAHSXAABYAHWtAHVrAAC0AAByAAAwAHhjAHeRAHbPAAAAAHdlAAAWAAAUAHgtAAEmAADeAAAKAHoRAHlPAAAAAHnlAAAiAAAUAHstAHrlAABOAABCAADeANhDAKiNAIVjAHyPAAAMAH0lAAA2AH2rAAA4AH4VAACmAH6RAABAAIILAH9hAAAKAH_bAAIsAIBTAACqAIDXAABYAIFtAAEmAIHnAAEeAAAYAIUhAILbAAIsAINTAACqAIPXAABYAIRtAAEmAITnAAEeAAAYAAAUAIXTAACqAIZbAAIsAIbRAABAAIdXAABYAJjLAIshAIhPAAAMAIjtAAHEAIlnAAHAAInVAACmAIprAADEAIrlAABoAAAYAIuZAABUAI8pAIxPAAAMAIztAAC2AI1nAAGKAI3VAACmAI5lAABWAI7rAACsAAAYAJMvAI_VAACiAJBnAAFmAJDtAACyAJFdAAIkAJHPAAAMAJJlAABaAJLrAACuAAAYAJWtAJPPAAAMAJRVAACmAJTlAABOAJVrAAC0AACaAJinAJZPAAAMAJbdAAIkAJdVAACmAJflAABMAJhrAAFiAACaAAAeAKbhAJmZAABUAJ0pAJpPAAAMAJrtAAC2AJtnAAGKAJvVAACmAJxlAABWAJzrAACsAAAYAKEvAJ3VAACiAJ5nAAFmAJ7tAACyAJ9dAAIkAJ_PAAAMAKBlAABaAKDrAACuAAAYAKOtAKHPAAAMAKJVAACmAKLlAABOAKNrAAC0AACaAKanAKRPAAAMAKTdAAIkAKVVAACmAKXlAABMAKZrAAFiAACaAAAeAKdPAAAMAKhtAKgrAAC0AAByAAAwANSjALBRAKmlAAAWAKoPAAAAAKqVAAGYAKsrAAA4AKupAADQAK4LAKxhAAHYAKzvAADOAK1ZAAGWAK3TAAACAACaALAhAK7vAADOAK9ZAAGWAK_TAAACAACaAAAUALfXALErAAA4ALGvAADOALITAAF4ALKpAADQALULALNZAAFcALPVAAA-ALRlAAA2ALTPAAGmAACaALehALXZAAFcALZVAAA-ALblAAA2ALdPAAGmAACaAAC4ALhtAAEmALjnAAEeAMfLALuhALnPAAG2ALpVAADKALrlAAA2ALtrAAA4AAAYALwrAAA4ALylAAA2AMGVAL1vAADOAL_bAL4zAAEoAL6ZAAEKAL8pAADQAL-TAAF-AAAeAMBpAADQAMDTAAF-AMFZAAEKAAAeAMePAMJpAADQAMVbAMMzAAEoAMOdAAISAMQTAAAGAMSZAAGkAMUvAADOAAAeAMXxAAA0AMZTAAAGAMbZAAGkAMdvAADOAAAeAAAYANRhAMirAAA4AMklAAA2AM4VAMnvAADOAMxbAMqzAAEoAMsZAAEKAMupAADQAMwTAAF-AAAeAMzpAADQAM1TAAF-AM3ZAAEKAAAeANQPAM7pAADQANHbAM-zAAEoANAdAAISANCTAAAGANEZAAGkANGvAADOAAAeANJxAAA0ANLTAAAGANNZAAGkANPvAADOAAAeAAAYAACOANYRANVlAAAiANXPAAAAAAAQANgtANblAABOANfPANeTAAAGAAAgAAAQAADgAU3LASAhAN1RANmPAAAAANopAAC4ANqlAAAiANsVAAGYANurAAHWANwTAAACANyvAAHUAN0ZAAGWAACaAOTXAN4PAAGmAN6VAAA-AN8rAAEYAN-lAAFYAOINAOBTAAF4AODvAAC6AOFZAAFcAOHpAAG8AACaAOSjAOLvAAC6AONTAAF4AOPZAAFcAORpAAG8AACaAAAQAO5PAOWtAAG6AOYnAAB0AOalAAAUAOcTAAAGAOkNAOfvAAG4AOhpAAGqAOjZAAGkAAAeAO4jAOnrAAByAOvbAOqZAAGkAOspAAGqAOuvAAG4AAAeAOxxAAAuAOzZAAGkAO1pAAGqAO3vAAG4AAAeAAAgAPjnAO8TAAGOAO-lAABMAPAVAAFkAPQNAPDrAAFiAPFZAAFoAPLbAPIpAAGKAPKvAAFmAACaAPNpAAGKAPPvAAFmAACaAPijAPTrAAFiAPbbAPWZAAFoAPYpAAGKAPavAAFmAACaAPdZAAFoAPfpAAGKAPhvAAFmAACaAAAQAQVtAPmTAAF6APolAABOAP-NAPrVAAFeAPtrAAC0AP3bAPwZAAFgAPydAAISAP0pAAC2AP2vAACyAACaAP5ZAAFgAP7pAAC2AP9vAACyAACaAQUjAQBVAAFeAQDrAAC0AQNbAQGZAAFgAQIdAAISAQKpAAC2AQMvAACyAACaAQPZAAFgAQRpAAC2AQTvAACyAACaAAAQARJNAQglAQZTAAEsAQbZAAFWAQdpAABWAQfvAABaAAAeAQyVAQjpAAG-AQrbAQmZAAEKAQoTAAF-AQqvAAFaAAAeAQtTAAF-AQvZAAEKAQxvAAFaAAAeARIrAQ1TAAGEARBbAQ4dAAISAQ6zAAHMAQ8ZAAEaAQ-pAACsARAvAACuAAAeARDZAAEaARFpAACsARHvAACuAAAeAAAYAR_jARUVARNTAAF-ARPZAAEKARRpAAG-ARTvAAFaAAAeARmlARXTAAEsARfbARaZAAFWARcpAABWARevAABaAAAeARhZAAFWARjpAABWARlvAABaAAAeAR-rAR1bARqTAAGEARsdAAISARuzAAHMARwZAAEaARypAACsAR0vAACuAAAeAR3TAAGEAR5ZAAEaAR7pAACsAR9vAACuAAAeAAAYAADgASWRASDTAAACASFpAADoASHZAAGWASVNASUjASLvAAGUASNPAAAAASPVAAGYASRlAAAiASTrAAGaAACaAAAOAADsASstASZpAAC2ASrNASqjASdTAAF8ASfZAAFgAShvAACyASjPAAGsASlVAAFeASnlAABOASprAAC0AACaAAAOAADmAU2NAU1jATKXASxVAAA-ASzPAAGmAS1lAAGuAS3rAAFuATBbAS6ZAAFcAS8TAAF4AS-vAAFwATApAAGIAACaATDTAAF4ATFZAAFcATHpAAGIATJvAAFwAACaATonATNTAAGOATPPAAGcATRVAAFqATTlAABMATVrAAFiAThbATYdAAISATazAAHMATcZAAFsATepAAGKATgvAAFmAACaATjZAAFsATlpAAGKATnvAAFmAACaAT-lATrTAAAgATtPAAAQATvVAAG0AT3bATyZAAGwAT0pAABWAT2vAABaAAAeAT5ZAAGwAT7pAABWAT9vAABaAAAeAUIPAUBTAAAGAUDZAAGkAUFpAAGqAUHvAAGoAAAeAUcVAUTbAUMTAAF-AUOZAAEKAUQpAAGGAUSvAAFaAAAeAUVTAAF-AUXZAAEKAUZpAAGGAUbvAAFaAAAeAU0rAUrbAUgTAAGAAUidAAISAUkzAAHMAUmZAAEaAUopAACsAUqvAACuAAAeAUtTAAGAAUvZAAEaAUxpAACsAUzvAACuAAAeAAAYAAAOAADiAX3jAX2NAVNRAU8PAAAAAU-pAADkAVATAAACAVCVAAGYAVErAAGaAVMhAVHlAAAiAVJZAAGWAVLvAAGUAACaAAByAVhPAVQlAAAQAVSXAAGmAVUtAAGsAVWnAAGcAVghAVZTAAAGAVbZAAGkAVdpAAGqAVfvAAGoAAAeAABCAV_lAVkTAAAgAVmXAAGuAV8hAVptAABOAVrnAABMAVtVAAG0AV1bAVwZAAGwAVypAABWAV0vAABaAAAeAV3ZAAGwAV5pAABWAV7vAABaAAAeAV-tAABOAAAwAX1hAWaVAWDXAAA-AWFnAAFqAWHtAAFeAWRbAWKTAAF-AWMZAAEKAWOpAAGGAWQvAAFaAAAeAWTTAAF-AWVZAAEKAWXpAAGGAWZvAAFaAAAeAW4rAWdXAAFuAWfnAAFiAWhtAAC0AWvbAWkTAAGAAWmdAAISAWozAAHMAWqZAAEaAWspAACsAWuvAACuAAAeAWxTAAGAAWzZAAEaAW1pAACsAW3vAACuAAAeAXMXAXDbAW8ZAAFcAW-TAAF4AXAvAAFwAXCpAAGIAACaAXFTAAF4AXHZAAFcAXJpAAGIAXLvAAFwAACaAXenAXPTAAGOAXXbAXSZAAFsAXUpAAGKAXWvAAFmAACaAXZZAAFsAXbpAAGKAXdvAAFmAACaAX0tAXrbAXiTAAF8AXkZAAFgAXmdAAISAXopAAC2AXqvAACyAACaAXtTAAF8AXvZAAFgAXxpAAC2AXzvAACyAACaAAAYAAAUAAAEAX_PAX6RAAAAAX8XAAGmAX-pAAGqAAIwAYFlAYErAYDpAABWAAEkAAEgAAEOAfUBAbJLAYyDAYhjAYMhAAAOAYONAAAEAYQlAAA2AYSrAAA4AYUVAAAkAYWPAAAaAYYnAAEeAYabAACKAYcRAAD4AYeXAAD-AYgtAAEmAAAYAYphAYkNAAAEAYmPAAAaAYolAAAmAAAQAYrNAAAEAYtPAAAaAYxlAYwnAABMAAGcAAAQAZchAY1PAAAaAZLNAY4jAAAKAY6lAAAmAY8rAAAoAY-VAAAkAZKTAZBRAAD4AZDbAACKAZFnAABwAZHXAAD-AZJtAAFQAAAYAAHGAZNlAAAmAZbjAZQrAAAoAZSVAAAkAZURAAD4AZWbAACKAZaTAZZpAADyAACkAAAIAAAQAaiNAZxjAZglAAGyAZiPAAAaAZkrAAFyAZmVAAAkAZobAACKAZqRAAD4AZsnAAGQAZutAAFCAZwXAAD-AAAYAZ_lAZ0nAABMAZ2RAAAiAZ4tAABOAZ6XAAD-AZ8bAACKAZ-TAAGiAAIGAaBPAAAaAaPrAaEXAAD-AaGtAAC0AaIbAACKAaOTAaLnAAECAaNZAAH4AAHgAAHGAahTAaSVAAAkAaUbAACKAagZAaXdAAEAAaZnAAECAabRAAD4AadXAAD-AaftAAH6AAAYAAHqAAHGAakPAAAaAbEjAanbAACKAapVAAAkAbDTAaslAAGiAayrAavXAAD-AaxZAAH4AABUAa0RAAD4AbCpAbBvAbAZAa5dAAEAAa7nAAECAa9XAAD-Aa_tAAH6AAAYAABUAACiAACkAAAIAbIlAbHnAABMAAGcAAAQAd5hAbsDAbhNAbOjAAAOAbQRAABAAbSrAAAoAbUnAABwAbWtAAFQAbYbAAIsAbaXAABYAbcPAAAMAbeVAACmAbglAAAmAAAYAbjjAAAOAbpPAbmRAAAAAbotAAFQAADgAbrlAAAmAAAQAcqNAcBjAbwPAADwAbyVAADWAb0lAAAmAb2rAAAoAb4RAAGSAb6xAAAqAb8XAAF0Ab-nAABwAcAtAAFQAAAYAcDrAAAoAcFlAAAmAcVPAcIRAAAAAcKtAAFQAcMnAABGAcOXAAGmAcUTAcTZAcSpAABIAADQAAHgAAHGAcpTAcYtAAFQAcaxAAAqAcoZAcnvAceVAAH0AcgXAAH2AcinAABwAcmRAclpAAFUAADQAAAYAADOAAHgAAHGAc6PActRAAAAAcvtAAFQAc5jAcynAABGAc0XAAGmAc4vAc3pAABIAAESAAEQAADgAd2jAc9tAAFQAc_nAABwAdHXAdCrAAAoAdEVAAA-AdGvAAH2AACiAdZRAdYTAdLVAAGYAdTbAdOzAAFSAdQlAAAiAdSpAAFUAACkAdVlAAAiAdXpAAFUAACkAAAIAd1vAd0TAdpbAdezAAFSAdopAdhdAAISAdjVAAH0AdllAAAmAdnrAAAoAAAYAACkAdzpAdsxAAAqAduVAAH0AdwlAAAmAdyrAAAoAAAYAACkAAAIAAEQAd4lAAAmAAAQAeXDAeMNAeDjAd-RAABAAeAPAAAMAeClAAA2AAAUAeFRAABAAeHPAAAMAeLtAeKrAAC0AAByAAAwAeWjAeTRAeQPAAAAAeSlAAAWAAAUAeVtAAEmAADeAAAKAe5NAeojAefPAecRAAAAAeelAAAQAABCAejRAeilAAAiAAAUAenlAemnAABMAAB0AAAUAewRAerPAAAAAevrAeulAAAiAAAUAAByAe4tAezrAAC0Ae3PAe2XAAGmAAEYAAByAADeAfTjAfARAe9PAAAAAe_lAAAiAAAUAfMPAfDXAAGmAfLvAfKpAfJtAfIlAABOAABCAADeAAC4AAC6AfSpAfRtAfQlAABOAAAUAAAwAACkAAAKAk4DAhxNAf-jAfpLAfahAAAKAfclAAA2AfePAAAMAfgrAAA4AfoTAfjtAAEmAflnAAEeAfnpAADqAACcAAAcAfrPAAAMAf7hAfulAAA2AfwrAAA4AfyVAACmAf6ZAf1bAAIsAf5TAf4pAADqAAEuAABmAAEwAf9rAAA4AAByAhALAgThAgCRAABAAgErAADEAgGPAAAMAgIbAAIsAgKlAABoAgMVAACmAgOtAAHEAgQnAAHAAgSXAABYAAAYAgjrAgWtAAC0AgYXAABYAganAAFiAgcRAABAAgebAAIsAgiTAghvAAC8AACgAABgAglPAAAMAg_TAgobAAIsAgqlAABcAgwtAgtVAACmAgvpAACwAADcAgyVAACmAg-ZAg1nAAImAg9pAg8vAg5RAABAAg7XAABYAAAYAACgAACcAACeAABSAhmhAhDPAAAMAhFbAAIsAhLrAhIXAABYAhKZAACoAAB8AhNVAACmAhlZAhkTAhRlAABcAhjvAhUdAAIkAhifAhhpAhYtAACwAhg1AhbnAAImAhdRAABAAhfXAABYAAAYAACMAAEuAACEAAEyAABmAAEwAhoPAAAMAhwrAhrRAABAAhvTAhutAAC0AAAwAABmAAByAj9jAisLAiHhAh2RAAHYAh4XAAF2Ah6PAAG2Ah8nAAEeAh-tAAEmAiAxAAA0AiCVAADKAiElAAA2AiGrAAA4AAAYAiJtAAEmAiLnAAEeAiVRAiOPAAAAAiQlAAAWAiUTAiTpAAEqAACcAAAcAirvAiYXAAIaAiaxAAA0AiqpAipTAiezAAEoAigrAAA4AioZAijlAAA2AilPAAIIAinVAAIUAAAYAACeAABgAACcAACgAjyhAi7PAiwRAAAAAiyXAAGmAi0tAAEmAi2nAAEeAi6ZAi5pAAIIAAB4AAB8Ai9rAAA4AjFVAjAtAAEmAjCRAAGYAjEvAAIUAAE8AjxZAjIlAAA2AjwvAjdbAjMdAAISAjOzAAEoAjcTAjbfAjSnAAEeAjUXAAIWAjapAjXtAAEmAjZRAAEqAAAYAAEuAACEAABmAjvTAjgxAAA0AjupAjtfAjs1AjlRAAEqAjnXAAIaAjpnAAEeAjrtAAEmAAAYAAE4AAE2AAEuAABmAAEyAAEwAj6PAj1RAAAAAj3XAAGmAj5tAAEmAADeAj8rAAA4AAByAkfLAkMhAkFPAkCRAAAAAkEtAAG6AADgAkLlAkIRAAAiAkKnAABMAAGcAAAQAkeTAkVtAkQlAABOAkUPAkTZAAIAAADYAAAQAkdRAkcZAkZPAAAAAkblAAAiAAAQAACeAADgAADuAk3hAkuPAkjRAAAAAktpAkmXAAGmAksZAkrtAkqTAAIAAAFEAADgAAB8AAB4Ak2lAk1pAk0ZAkznAABMAAGcAAE6AAEuAAAQAAAKAn0LAmthAlkPAk9RAAAAAlLNAlAjAAAKAlCXAAGmAlEtAAG6AlGnAAB0AlKTAlJpAADyAADQAAIGAlNXAAGmAlPtAAG6AljjAlSnAAB0AlivAlbbAlWxAAAuAlaTAlZpAADyAAESAACqAldxAAAuAlhTAlgpAADyAAESAACqAAEQAADgAmKNAlnjAAAKAl1rAlqRAAHWAlsXAAEYAlunAAFiAlwtAAC0Al0TAlzpAADyAADQAAIGAmFlAl4RAAAiAmETAl7XAAFYAl9tAABOAmDZAmAnAABMAmCpAADyAADQAAHgAAIEAmJTAmIpAADyAADQAAHGAmkjAmXRAmOlAAAiAmQVAAGYAmSrAAHWAmWTAmVpAAC4AACkAAAIAmfXAmarAAEYAmeTAmdpAADyAACkAAAIAmjTAmipAADyAACkAAAIAmoRAmnlAAAiAAAQAmsTAmrpAADyAACkAAAIAnPNAnOjAm3lAmytAABOAm0nAABMAm2TAAAgAABgAnBtAm6PAAGsAm8rAAC0AnATAm_pAADqAADcAAAcAnJnAnEPAAGcAnITAnHpAADqAADcAAAcAnNTAnMpAADqAACcAAAcAAAOAnzjAnyTAnjtAnipAnVlAABOAnbbAnaZAnZPAAIAAAHSAABUAnhPAneXAAGmAngZAAIAAABUAAHSAADcAnxRAnwvAnvZAnoPAAAAAnsbAnrlAAAiAAHSAnulAAAiAAHSAABUAACgAADiAACqAAAOAo2jAo1NAomhAoTPAn6lAAAQAn8RAAAAAn-XAAGmAoSZAoBtAAGsAoDnAAGcAoLbAoGdAAISAoKTAoJpAADqAAB4AAFEAoNxAAE-AoRTAoQpAADqAAB4AAFEAAB8AodVAoWRAAGYAocTAoZlAAAgAobpAADqAAB4AABmAolTAokZAohlAAAgAojpAADqAAEuAAEwAABmAosPAopRAAAAAorlAAAQAABCAo0TAoxRAowrAAGaAAByAozpAADqAAB4AABmAAAEApUhApTNApKrAo7XAAFuApJvApAlAo_nAABMAAIOApITApHZApGPApFRAAAAAAH-AAEOAAB8AAFEAACAApSPApRZApQVApPXAAA-AAHaAAFGAAE6AAEgAAAEAAAOA5zJAw2BAtNLAqwDAqVjApchAAAOApeNAAAEApgRAAD4ApiXAAD-ApknAAEeApmtAAEmApyPApprAAEgAprTAABmAptpAADQApvvAADOApxZAAE6AAAeAqEVAp1ZAAEwAp3vAADOAp5TAAFEAp_bAp8dAAEAAp-pAADQAAAeAqBdAAEAAqDpAADQAAAeAqKbAqHlAAH8AqJrAAFMAAAYAqMTAAFEAqOZAAE6AqQdAAEAAqSpAADQAqUvAADOAAAeAqfhAqYNAAAEAqaRAAD4AqcnAABwAqetAAFQAADgAqhNAAAEAqjRAAD4AqlTAAFEAqnZAAE6AqvpAqqPAAEuAqulAqtnAAGKAAGcAAAQAADkArMhAqzRAAD4ArDNAq2jAAAKAq4nAABwAq6tAAFQAq8XAAD-ArCPAq_TAABmArBrAAByAAA4AAA6ArLPArGTAABmArIrAAByArKtAAFQAAHiAAAMAseNAr7jArQRAAD4ArSnAAGQArUtAAFCArWXAAD-ArgPArZTAABmArbZAAE6ArdpAAEuArfvAAFAAAAeAriTAAFEArkdAAEAArsVArnZAAEwArpvAAEyArrpAAGMAAAeAr0bArvZAAE6ArxpAAGMArzvAAFAAAAeAr2ZAAE6Ar4pAAGMAr6vAAFAAAAeAr9ZAAE6Ar_RAAD4AsNvAsCXAACAAsEnAAFmAsGtAACyAsMPAsJTAABmAsLVAAEyAAHeAAA6AsPTAAFEAsdVAsStAAEGAscPAsVnAAC-AsXXAAD-AsZdAAEAAsbpAAEuAAAeAAA6AAIUAsgRAAD4AtAjAsjZAAE6AslTAAFEAstvAsoXAACAAssrAsrPAAE8AAAMAABkAs_rAs-bAs9lAsynAAD8As8PAs1tAAEEAs3XAAD-As5dAAEAAs7pAAEuAAAeAAAMAABcAAIsAACoAtMPAtDTAABmAtLtAtGZAAE6AtKlAtJpAAC2AADkAAAgAADgAAAMAvRhAtyDAtjNAtSjAAAOAtUTAACqAtWpAADcAtYvAADaAtaZAABUAtcRAABAAtenAABwAtgXAABYAtitAAFQAAAeAtljAAAOAtnnAABwAtptAAFQAtxRAtwPAttTAAACAtvpAADcAADqAAGcAADgAumNAuFjAt2TAADuAt4XAAF0At6RAAGSAt8nAABwAt-tAAFQAuAZAADYAuCpAADcAuEvAADaAAAeAuHtAAFQAuJnAABwAuRRAuMpAADcAuQrAuPPAABiAAIIAAA4AuXXAuUvAADaAuWrAAIqAAA4AulPAukrAubTAABSAudvAADaAujVAugZAAIuAuipAADcAAAeAAHeAAA4AAA6AuotAAFQAvKjAurnAABwAu5RAuuTAAACAuwpAADcAu2rAuzXAAIqAu1PAABiAAAMAu4vAADaAAC8AvJrAu8XAAIqAvIlAu_TAAAcAvBzAAFSAvDZAAIuAvFpAADcAvHvAADaAAAeAABsAAHiAvQRAvNTAAACAvPpAADcAADqAADgAv1DAvqNAvZjAvWRAABAAvYnAAEeAACOAvbRAABAAvdXAABYAvhPAvgnAABKAACOAvptAvonAvlTAACqAvnpAAC2AAC4AAB0AAAwAv0jAvxRAvupAADQAvwTAAACAADyAvznAAEeAACOAAAKAwXNAwEjAv9RAv6pAADkAv8TAAACAADyAwDnAwAPAAGcAwCpAAGKAAC4AACOAwWPAwRRAwMXAwJTAAACAwLpAADoAADyAwOpAADoAwQTAAACAADyAwVtAwUpAAC2AAC4AADeAAG2Aw1jAwsRAwjXAwcTAAACAweZAAFcAwiPAwhpAADoAADyAAAMAwrrAwqPAwnTAAACAwppAADoAADyAAAMAABkAw0lAwzrAwynAwxpAAGKAAC4AACOAADEAABCAAAKA2gDAz5NAxijAw7RAABAAxNhAw-LAAAKAxATAACqAxCXAABYAxEnAAEeAxGtAAEmAxMlAxLbAxKPAAAQAAAaAACKAAGeAxdPAxQTAAAIAxSnAABKAxcLAxVXAABYAxXtAAEmAxbVAxalAAAQAAAmAACYAACOAxhLAxgtAAEmAAAsAAAaAy2hAyTLAxmRAABAAxoXAABYAxqnAAHAAxstAAHEAx-PAxvTAAAIAxxpAACkAx5bAx0dAACGAx2vAADCAx4ZAABUAAAeAx7vAADCAx9ZAABUAAAeAyKbAyBdAACGAyDTAACqAyFvAADCAyHZAABUAyJpAADAAAAeAyMTAACqAyOvAADCAyQZAABUAySpAADAAAAeAyVTAACqAyXZAABUAy1bAyaXAABYAygpAydRAABAAyfPAACkAAAaAy0rAyjdAACGAynnAymPAABKAAAaAyzlAyyPAyrtAABQAytRAABAAyxVAywvAACiAAAeAAAkAAAaAAGeAAHmAACKAzwLAy5RAABAAzlPAy8TAAAIAzMtAy_ZAABUAzBvAACyAzDpAACkAzJbAzGdAACGAzIrAABQAAAoAzLrAABQAAAoAzOXAABYAzkVAzbbAzSdAACGAzUnAABKAzWZAABUAzYpAACkAzavAACiAAAeAzdnAABKAzfZAABUAzhpAACkAzjvAACiAAAeAACYAzvtAzoZAABUAzqvAACyAzsTAACqAzupAAC2AABIAAAsAz4PAzzRAABAAz1XAABYAz3nAABKAACOAAAaA1hjA00hA0TLAz-RAAHYA0AXAAF2A0CnAAEeA0EtAAEmA0GTAAGCA0IZAADMA0OPA0LpAADQA0NvAADOAAAeA0QpAADQA0SvAADOAAAeA0VnAAEeA0hXA0YZAAFcA0avAADOA0cTAAF4A0epAADQA0grAAHwAAH4A0lRA0klAAAWAAGeA0ntAAEmA0zrA0ylA0rTAAHGA0tZAAHqA0vpAADQA0xvAADOAAAeAAGeAAHmA1YLA03nAAEeA05tAAEmA1BRA08pAADQA1APA0_rAAEWAAAoAABGA1XPA1KXA1FvAADOA1JVA1IrAAHwAAAoAACYA1WrA1NTAAIEA1PvAADOA1VVA1SZAAHqA1UpAADQAAAeAACYAAAoAAAsA1eRA1dPA1crAAEWAAAoAAAaA1gnAAEeAACOA2PhA1-LA1tRA1mpAAC4A1qPA1pTAAACAADqA1sTAAACAADqA13PA12pA1xXAAG8A1znAAB0A11tAAC2AADgAADkA19pA16XAAG8A18nAAGKAAGcAADkA2OlA2JRA2CZAAGWA2IrA2FTAAACA2HpAADoAADqAAFyA2NtA2MpAAC2AADkAADgAAGyA2fLA2ePA2dVA2YRA2VTAAACA2XpAADoAADqA2cpA2btAAC2AADgAADkAADWAADwAAAKA4SLA3xhA3ARA2lpAAC4A25jA2oNAAAKA24PA2rnAAB0A2ttAAAwA21XA2wvAAC6A2yTAAACA20rAAByAAC8A23rAAByAABkAAAMA2_PA28tAAAwA2-lAAAUAAA2AAIIA3eNA3DjAAAKA3NXA3GvAAC6A3KPA3JrAAByAAA4A3MpAAG8AAIIA3XtA3UPA3RnAAB0A3TlAAAUAAA2A3WpAAC2AAIIA3dPA3anAAB0A3clAAAUAAA2AAA6A3sjA3nXA3iTAAF4A3kvAAC6A3mrAAEYAAC8A3rPA3qrAAByAABkAAAMA3wPA3vlAAAUAAA2AAAMA4FNA4EjA37RA32pAADkA36PA35lAAAQAAAmAABIA3_PA3-lAAAQAAAmA4DtA4CpAAC2AABIAAAsAAAOA4RjA4MRA4JTAAACA4LpAADoAADsA4QtA4PpAAC2AADmAADiAAAOA5GjA5FNA46hA4fTA4YRAAACA4aXAAF4A4cnAAGOA4elAAAgAAGeA4pRA4ipAADkA4kZAAGWA4oPA4nlAAAQAAGiAAAaA4xXA4sZAAFcA4wPA4vlAAAQAAGiAAAaA41nA40PAAGcAAAaA45lA44PAAAQAAAaAAGeA5EPA5BRA4-TAAACA5ApAADkAADyA5DlAAAQAAAmAAAaAAAEA5yhA5xNA5wrA5vlA5uVA5jXA5SpA5PZAAFcA5RtAAC2AAIQA5iPA5VZAAFcA5XTAAF4A5hbA5avAAFwA5gRA5fnA5etAAAYAAIQAAIoAAIwAACKAAAaA5npA5mnAAGKAAIOA5tPA5snA5rvAAFmAAIMAAIOAAAaAAAkAAA2AAA4AAAEAAAOBDnBA-ADA7tLA6wjA55hAAAOA57NAAAEA6DPA5-lAAEOA6ArAAEgA6CpAAEkAABWA6XlA6QVA6HRAAAWA6JnAADGA6LrAAFGA6NtAAEGA6PvAAFKAACuA6SRAAAWA6UXAAD-A6WTAAICAAAGA6fVA6arAAFGA6epA6dvAAFKAABaAABWA6hXAAD-A6vTA6uZA6tpA6mRAAD4A6onAAECA6qtAAEmA6srAAFOAAAYAABWAAEKAAAGA6yNAAAEA7WPA69hA62RAABqA64lAAAUA68TA67pAADyAABWAAAgA7NlA7ARAABqA7EVA7DtAAEGAADgA7MTA7LpA7KZA7JtAAEIAADgAAEKAADkAAF-A7VTA7UVA7RRAABqA7TtAAEGAADgAAG0AAAgA7slA7ZRAAD4A7rpA7ehA7dnAAA8AAGcA7iVA7hnAAD6AAGcA7qTA7pZA7ovA7nnAAECAAGcAAFaAAEKAAAGAADkAAAQA85hA7wjAAAOA8ENA7_pA70RAABAA72TAADsA74XAABYA7-VA79PA78lAAHSAAEsAAAGAAEUA8DPA8ClAAHSAABWAAGqA8yPA8llA8arA8JRAABiA8PVA8MnAAA8A8OtAAFQAADgA8RXAAIqA8ZpA8YTA8VnAAA8A8XtAAFQAADgAAEUAADkA8kpA8dRAAFUA8jvA8gnAAA8A8itAAFQAADgAACuAACsA8xTA8wpA8vvA8qRAAFUA8uZA8ttAAFQAADgAAGwAABaAABWAAAgA84lA83pA82nAAA8AAGcAAGqAAAQA9tPA9YNA9BjA8-RAABAA9AlAAAQAABCA9DRAABAA9XpA9ITA9HnAABKAACOA9KXAABYA9WVA9VrA9UlA9RbA9QtAABQAADeA9TtAABQAADeAABCAAEYAAEUAAC4A9sjA9fRA9crAAEWA9epAAEqAACsA9rpA9mXA9llA9knAADGAACOAABCA9qlA9pnAADGAACOAABCAAC4AAAKA91jA90lA9xRAAAWA9znAADGAAB0AAAUA9_NA9-TA95RAABAA99pA98tAACwAAAwAAC4AAAGAAAKBBgNA-_jA-eLA-FhAAAKA-NlA-IPAAAQA-KVAAG0A-MTAAAgAAAGA-ZPA-QnAAC-A-SRAABqA-UtAAFCA-YTA-XpAADqAABWAAEsA-dTA-cpAADqAABWAAAGA-yhA-rPA-ilAAAQA-kRAAGSA-mXAAF0A-qTA-ppAADqAABWAAEsA-xpA-uRAADkA-wTAADqAAAGAAGqA-6PA-1lAAAQA-5pA-4RAADkAABCAABWA--pA-9TAADqAAAGAAGqBANLA_OhA_HPA_ERAABqA_GrAAByAAA4A_NpA_KRAAC4A_MTAADyAAAGAADQBAMlA_5VA_wPA_TRAABqA_vrA_WnAAC-A_YtAAEEA_ibA_hTA_gZA_fpA_evAACaAADOAADQAAHgAAIGA_kdAAEAA_upA_nXAAD-A_tZA_svA_rTAACaAAIGAAB-AAB6AAB2AAA4A_4pA_3ZA_0RAAD0A_2tAAEGAAA6AAGkAADQBABPBAAvA__ZA_-tAAH6AAHeAAEKAADOBALZBAKTBAJpBAIvBAHtAAH6AAHeAADOAADQAAAGAAEKAAA2BBPhBBOrBBNlBA6PBAvVBAUnAAA8BAWRAABiBAYXAAIqBAkbBAbtAAFQBAjTBAiZBAhpBAgvAACaAADOAADQAAHgAAIGBAupBAtvBAsTBApZAACaBArtAAFQAAHgAAIGAADOAADQBA5vBAyXAAH2BA0RAABiBA4TBA3tAAFQAAHeAAEUAADOBBMpBBHVBA-nAAA8BBGTBBBtAAFQBBFZBBERAAFUAAA6AAGkAAAGBBLvBBKtAAFQAAHeAADOAADQAAA2AAA4BBfPBBeVBBdlBBcrBBbZBBapBBZvBBYTAACaAAGCAADOAADQAADMAAA4AAA2AADKAAG2BDGjBCJLBCIPBBthBBmRAABqBBorAAByBBsvBBrXAAC6AABkAACuBCHVBBwRAABqBCGbBCFlBCArBB1nAAC-BB3tAAEEBB_vBB-TBB9ZBB8pAACaAAESAABUAACqAAHkBCEZBCDtAAEGAAHiAABUAABsAAIsAACmAAAMBCzhBCyPBChrBCORAABiBCgVBCflBCebBCTXAAIqBCVnAAA8BCdvBCcTBCbZBCapAACaAAESAABUAACqAAEQAAIsAABsAACmBCxvBCwZBCvbBCqRBCpTBCopAAFUAACsAACqBCulBCtXAAH2AABkAABsAAIsAABUAACuAAAMBDFPBDErBDDlBDCVBDBbBDApBC_vBC-TBC9ZAACaAABUAACqAADCAADAAAIsAACmAABoAADEAAAMBDmPBDVLBDUlBDLhAAAUBDTVBDORAABqBDSrBDRtAAEEAADgAAA4AACmAAA2BDlhBDklBDjrBDiVBDbRAABiBDhpBDgbBDftAAFQAADgAAIsAADQAACmAAA4AAA2AAAKAAAMBH7LBFghBE3DBD-jBDtNAAAKBDvRAAHYBDxXAAF2BD5PBD0lAAAUBD4TBD3pAADyAABWAAEsBD9TBD8pAADyAAGqAAAGBEqNBElPBECnAABKBEErAAByBEGRAABABEkvBEJXAABYBEZbBEMdAACGBEUVBETpBEQTAADyBESlAAAUAAEsAACsBEYTBEXpAADyAACsAAEUBEjpBEcTAADyBEiVBEhZBEglAAAUAAEsAAEaAAEUAACsAACuBEpTBEopAADyAAGqAAAGBEyPBEtlAAAUBExTBEwpAADyAABWAAAgBE2pBE1TAADyAAAGAAGqBFDNBE6jAAAKBE-PBE9lAAAUAAA2BFCpBFBTAADyAAAGAADQBFbjBFaPBFHrAAByBFTRBFSvBFRZBFMlAAAUBFQTBFPpAAC4AABWAABcAABUAACuBFZvBFYZBFXlAAAUAABsAABUAACuAAAMBFfPBFelAAAUAAA2AAAMBHaDBGXjBGIPBFnNBFmlAAAQAAAmBGHlBGGrBFrRAAAWBF7VBFunAADGBF6pBFxXAAHIBFztAAEmBF5vBF4ZBF3TAACaAABgAACeAACgAACcBGFvBF-XAAHwBGAnAADGBGETBGDtAAEmAACYAABgAADaAAAoAAAmBGWpBGVTBGMNAADqBGUvBGTZBGQRAAEqBGSnAAEeAABGAAGkAADaAAAGAABIBHJNBG8PBG7vBG6rBGzTBGetAABQBGgnAABKBGypBGrbBGkdAACGBGqVBGplBGoZAACaAACeAAAmAACYBGxVBGwZBGvlAACaAAAmAACeAACYAACcBG5lBG4VBG3nAABKAABgAAF-AAAcAAAoAADaBHITBHHpBHGZBHFvBHCtAACwBHERAABAAAAsAADaAAGkAABIAAAGBHZPBHYVBHXlBHWrBHVpBHUZBHTvBHSTAACaAADuAADaAADYAADcAAAoAAAmAADWAADwBHmNBHljBHgPBHflAAAQAAAmBHkpBHjTAADqAAAGAABIAAAOBH6jBH5PBH4vBH3TBH2rBH1pBH0bBHzVBHylBHxZAACaAABUAAAmAACmAAIsAADcAAAoAACqAADaAAAMAAAOBKnDBJ8hBI7jBI6PBIJNBIClAAAQBIITBIFnAABKBIHXAABYAAGeAAEsBI5VBIorBIdlBIORAAAWBIcbBIRXAAHwBIbZBIUnAADGBIaTBIZpBIYvAACaAACAAAB4AAFEAAB8AACKBIfXAAHwBInbBImTBIjRAAEWBIlnAAEeAAGeAAEsAACKBI4ZBIzlBIybBItRAAAWBIxXBIwpAAHIAAB4AAHmAACKBI3pBI2XAAHIAAHmAABWAAEaAAAkAAAaBJpNBJoZBJnTBJmbBJBdAACGBJXpBJSvBJFtAACwBJHXAABYBJJnAAImBJRVBJQlBJPrBJOPAACaAAAaAAHmAAGeAAAkBJWVBJVXAABYAACAAAAkBJlPBJaXAABYBJkrBJjVBJenAABKBJilBJhRAABAAAB4AABWAAAkAACsAAAaAACKAAFEAAE6BJ7PBJ6lBJ5VBJ4rBJ3bBJ2pBJ1ZBJ0vBJzTAACaAAFEAAFAAAE6AAGMAACKAAFyAAAkAAGyAAAaBKmPBKTNBKSlBKBjAAAQBKRrBKQVBKPbBKOpBKHtAABQBKNvBKMZBKLTAACaAAFEAACeAACgAADcAACKAAAkAAAoAAAmBKljBKkrBKjlBKiVBKZRAAAWBKhpBKcXAAHIBKgvBKfnAADGAACOAACAAAB4AAAkAAAmAAAoAAAKAAAaBK9jBK2hBK1NBK0PBKtlAAAQBKzTBKyZBKxpAADqAABWAAE6AAEsAAAaAAAEBK8NBK7PBK6lAAAQAAAmAAAaAAAEBLThBLSNBLRrBLQVBLPlBLOPBLNbBLMZBLLTBLKpBLJvAACaAADOAADQAAFEAAE6AACKAAAaAAA2AAAkAAA4AAAEAAAOBtUFBc3JBTEBBOxLBMGDBLxjBLchAAAOBLeNAAAEBLgrAAA4BLiVAAAkBLklAAA2BLmPAAAaBLobAACKBLqZAAE6BLsTAAFEBLupAADQBLwvAADOAACaBL5hBL0NAAAEBL2PAAAaBL4lAAAmAAAQBL7NAAAEBL9PAAAaBMFlBMATAAEsBMCZAAE6BMEpAABWAADqAAAQBMyhBMJPAAAaBMdNBMMjAAAKBMOrAAAoBMQlAAAmBMSVAAAkBMcRBMVpAAB4BMbXBMYvAACABManAACOAADGAAHIAAAWBMflAAAmBMxjBMirAAAoBMkVAAAkBMmbAACKBMopAADcBMwtBMrvAACgBMtZAACeBMvTAAFEAACaAABQAAAQBN0jBNHNBM2PAAAaBM4lAAGyBM6VAAAkBM8rAAFyBM-bAACKBNApAAGMBNCZAAE6BNEvAAFABNGTAAFEAACaBNJZAAE6BNLTAAFEBNNbAACKBNzdBNepBNRPAAAaBNdXBNUrAACsBNWVAAAkBNcnBNZlAABWBNbRAAB4AABAAABKAABYBNkvBNhVAAAkBNjXAACAAABYBNytBNxXBNwnBNpVAAAkBNrlAAGeBNtrAAHmBNvPAAAaAACaAAImAABYAACwAACGBN2PAAAaBOoNBN5VAAAkBOLrBN8ZAAEaBOClBN_pAABWBOBXAAHmAAHIBOEbAACKBOKRBOHXAAHmBOJpAAB4AAHIAAAWBOXlBOWXBOPbAACKBORTAAEsBOVRBOUnAAGeAAEeAAEWAAHwBOnRBOabAACKBOmXBOdZAAB8BOlnBOgTAAFEBOipAAB4BOkvAACAAACaAADGAAHwAAAWBOwlBOrTAAEsBOvnBOuXAAGeAABYAABKAAAQBRNhBPUDBPJNBO2jAAAOBO4PAAAMBO6vAADaBO8TAACqBO-rAAAoBPApAADcBPCbAAIsBPEVAACmBPGlAAAmBPIZAABUAACaBPLjAAAOBPRPBPOpAABIBPQTAAAGAADqBPTlAAAmAAAQBQYjBPnNBPYPAADwBPaVAADWBPclAAAmBPerAAAoBPgpAADcBPiZAADYBPkvAADaBPmTAADuAACaBP1PBPqTAAAGBPspAABIBPuZAAGkBPwvAADaBP0tBPzRAAAsAABAAACwBP3vAADaBP5rAAAoBQBTBP8lAAAcBP-VAAF-BQAnAABgAABKBQXtBQWnBQFpAACcBQNbBQIVAACYBQKZAACeBQMlAAAmAACaBQVdBQQVAACYBQSlAAAmBQUZAACeAACaAACGAABKAABQBQoPBQbpAABIBQdTAAAGBQnNBQgvAADaBQiZAAGkBQmRBQlnAABGAAEeAAEqAADqBRKNBQrlAAAmBQtrAAAoBRJRBQ6VBQxvAADaBQ5XBQ4nBQ1TAABgBQ3tAACYAAEmAADGAAHwBRInBQ9pAACcBRHXBRGtBRBvAACgBRDZAACeBRFTAABgAACaAAEmAAHIAADGAAAWBRMlAAAmAAAQBR3DBRsNBRVjBRSPAAAMBRUlAAA2AAAUBRXPAAAMBRrrBRgRBRbvAACuBRdZAABUBRflAABsAAAUBRivAACuBRkZAABUBRqlBRnTAABcBRppAABWAAC4AAAUAAByBR2jBRzPBRwpAADQBRyTAAAGAADyBR1lAAA2AAAUAAAKBSxjBSGNBR_PBR8pAAGqBR-TAAAGAADyBSFlBSCTAAAgBSEpAABWAADyAAAUBSMPBSJTAAAGBSLpAAGqAADyBSwnBSvrBSuRBSRvAACuBStXBSebBSVpAACsBSdTBSYVAAEUBSaZAAEaBSclAAEsAAAUAADyBSsdBSlVBSiTAAEUBSkpAACsAADyBSnpAACsBSrTBSqlAAEsAAAUAADyAACGAABYAABAAAByAABKBTDNBTCRBTBXBS6PBS3TAAAGBS5pAAGqAADyBTAlBS9TAAEsBS_pAABWAADyAAAUAAF2AAHYAAAKBYsDBVNNBTojBTJPAAAMBTbLBTMhAAAKBTOlAAA2BTQrAAA4BTSVAACmBTaRBTVpAADQBTXbAAIsBTZtAADgAAFQAABiBTdlAAA2BTnhBTgVAACmBTmRBTjrAAA4BTltAADgAAEEAABqAAAUBUmLBT9hBTsPAAAMBTurAADEBTwlAABoBTyVAACmBT0bAAIsBT2pAADABT4vAADCBT6TAACqBT8ZAABUAACaBT_PAAAMBURrBUCvAACuBUEZAABUBUGbAAIsBUMRBUJlAABsBULXAABkAAH2BUOTAACqBUQpAACsAAFUBUlRBUUVAACmBUWlAABsBUYbAAIsBUkXBUjnBUcvAAEQBUeTAACqBUgZAABUBUipAAESAACaAAA8AAIqAABiBUoPAAAMBVEhBUrVAACmBVDRBUubAAIsBUwlAABsBU2rBUzZAABUBU1tAAHiAAEGBVCnBVBtBU6vAAHkBU8TAACqBU-ZAABUBVApAAESAACaAAEEAAC-AABqBVMRBVLrBVIvAACuBVKXAABkAAC6AAByAABqBXvjBWiLBVhhBVSPAAG2BVUVAADKBVWlAAA2BVYrAAA4BVaZAADMBVcpAADQBVevAADOBVgTAAGCAACaBVjrAAA4BVllAAA2BV5PBVopAADQBVuVBVrvAADOBVttAAHeAAFQBV4nBVxTAAAGBV3tBV0ZAAGkBV2RAAA6AAFUAAFQAAA8BWFVBV8vAADOBWEXBWDRBWATAAEUBWCtAAHeAAFQAABiAAH2BWhnBWgRBWfXBWUbBWLpAADQBWNvAADOBWPTAAIGBWTZBWStAAHgAAFQAACaBWetBWXTAAIGBWZZAAHgBWbpAADQBWdvAADOAACaAAFQAAIqAABiAAA8BXihBWllAAA2BW5VBWyPBWpZAAEKBWrTAAAGBWtpAADQBWvvAADOBWxtAAHeAAH6BW0vAADOBW2ZAAEKBW4tAAHeAAH6BXDPBW8pAADQBW-ZAAGkBXCRBXBtAAA6AAEGAAD0BXhRBXGrAAA4BXgnBXftBXWbBXVdBXMpAAB2BXUXBXPZAAB6BXRvAAB-BXTTAAIGAACaAAD-AAEABXYTAAIGBXaZAAHgBXcpAADQBXevAADOAACaAAEEAAC-AABqBXqPBXlpAADQBXpRBXoTAAAGAADyAAC4BXuRBXtrAAA4AAByAABqBYRLBX-hBX3PBX0pAAGqBX2TAAAGAADqBX9lBX6pAABWBX8RAABCAADkAAAQBYGPBYBpAAGqBYFRBYETAAAGAADqAADkBYQlBYPRBYOXBYLTAAEsBYNpAABWAADqAAF0AAGSAAAQBYrhBYklBYZPBYWTAAAGBYYpAABWAADqBYjnBYiRBYhtBYeTAAEsBYgpAABWAADqAAFCAABqAAC-BYqPBYpVBYoTAAAGAAAgAAG0AAAQAAAKBbALBZ1hBZCPBY7jBYyNAAAKBY0TAAAGBY6RBY3pAAC4BY5tAAAwAACwAABABY9lAAAUBZBRBZAnAAB0AADGAAAWBZYNBZFjAAAKBZTRBZIpAAC4BZOXBZLlAABCBZNnAACOAADGBZQlAABCBZSnAACOAADGBZXrBZWpAACsAAEqAAEWBZwjBZvRBZcpAAC4BZsTBZrXBZgVAAEUBZirAAEYBZklAABCBZobBZntAADeAABQBZqtAADeAABQAABYBZunAACOAABKAABABZ0RBZzlAABCAAAQAABABa_jBasNBZ_PBZ6lAAAQBZ8pAAGqBZ-nAAGcAAA8BaNlBaCTAAAgBaEpAABWBaGvAABaBaMRBaJZAAGwBaLtAADgAAFQAAFUBaZrBaQpAACsBaYRBaTvAACuBaXnBaWtAADgAAFQAAA8AAFUBarRBamVBalXBaepAADkBagTAAEUBaknBajtAADgAAFQAAA8AAIqBaqnBaptAADgAAFQAAA8AABiBaypBavPAAGqBaxlAABWAAHSBa-RBa9TBa8XBa3VAAEUBa5PAAAGBa7lAAEsAAHSAABYAADsAABAAAAOBb-jBb9NBbaPBbFlAAAQBbZRBbIpAADkBbWhBbTVBbMTAAAGBbOZAAEKBbQvAAFaBbSnAAGcAAECBbVnAAGcAAD6BbYnAAGcAAA8AAD4Bb0hBbllBbeTAAAgBbgVAAG0BbkRBbjtAADgAAEGAABqBbzRBbwVBbpTAAF-BbrpAADkBbtZAAEKBbvtAADgAAEIBbytAADgAAEGAABqBb8RBb7lBb4TAAAgBb6pAABWAADyAAAUAABqAAAEBc2hBc1NBcuPBcblBcUVBcTXBcGTAAAGBcIZAAEKBcKpAABWBcSRBcRnBcQtBcPrAAAYAAFOAAEmAAECAAD4AAD-BcarBcXpAABWBcZvAABaAAFKAAFGBcjVBciRBchXBcgTAAAGAAICAAD-AAAWBctRBcsnBcrrBcqtBcpvAACuAAFKAAEGAAFGAADGAAAWBc0lBczrBcypAABWAAEkAAEgAAEOAAAEAAAOBl1BBgMDBebLBdojBc9hAAAOBc_NAAAEBdBrAAA4BdDlAAA2BdFVAAAkBdRXBdOpBdJPAAAaBdLnAAIOBdNvAAIMAAFmBdQnAAIOAAGKBdjpBdUPAAAaBdiZBdhTBdYbAACKBdgvBdbRAAIwBddnAAIoBdftAAIQAAAYAAFwAAF4AAFcBdnZBdmtAAIQAAC2AAFcBdqNAAAEBd2hBdtPAAAaBdxRBdwlAAAmAAAQBd1TBd0pAADyAADkAAACBeSTBeJRBeCXBd_nBd8lAAGeBd-PAAAaAAAQBeBPAAAaAAGcBeIZBeFPAAAaBeHlAAGiAAAQAAFcBeRpBeQZBeNPAAAaBePlAAGiAAAQAAGWAADkBeaRBeZXBeYnBeXlAAGeAAAgAAGOAAF4AAACBe9hBeqNBefjAAAOBelRBeitAADiBekpAADmAAC2BepTBeopAADsAADoAAACBesjAAAOBe2RBezPBewtAAAsBeypAABIAAC2Be1lAAAmAAAQBe8pBe5PAABIBe7lAAAmAAAQAADkBfvRBfSNBfFjBfCPAAAMBfElAAA2AAAUBfLXBfIPAAAMBfKrAABkAAByBfRTBfQvBfPrAAC8AAEYAAC6AAF4BfujBflXBfctBfXPAAA6BfbnBfalAAA2AAAUAAB0BfgPBffpAAIIAAC2BfknBfjlAAA2AAAUAAB0BftvBfqPBfppAAIIAAG8BfsrAAA4AAByAAC6AAAKBgLpBf4jBfzPAAIIBf3tBf2lAAA2AAAUAAAwBgKNBf7PAAAMBgJnBgItBgBXBgArAABkAAByBgHvBgGTBgFrAAC8AAByAAACAAC6AAAwAAB0AAAKAAC4Bi0NBhNjBgghBgRLAAAKBgTPAADwBgVVAADWBgbRBgYpAADkBgatAADgAAC2BgfTBgepAADqAADoAAACBgyLBgjlAAGyBgpRBgmtAADgBgopAADkAAC2BgxZBgsrAAFyBgwTBgvpAADqAADoAAACAAGWBhERBg7PBg2pAADkBg6XBg5nAAGcAAGKAAG8Bg9pAADkBhDXBhCnBhBtAADgAAC2AAB0AAG8BhMpBhJPBhITAADqAAACBhLTAADqAAACAAC4Bh7hBhYLBhTRBhSnAACOAAEeBhVPAAAaBhXrAAAoAAEWBh6nBh5tBhyRBhdPAAAsBhrXBhgrAAAoBhqTBhpvBhkVAACYBhoZBhnpAAAeAADQAAHqAADOAAIEBhxvBhuVAACYBhwrAAAoAAHwAADOBh4pBh1PAABGBh3rAAAoAAEWAADQAAEmAAEeBidLBicnBiRXBiORBiNtBiCrAAHmBiElAAGeBiMTBiLZBiKpBiJvAAAeAADOAADQAAHqAAHGAAEmBiQlAAGeAAAWBibZBiavBiZTBiYpBiXrAAH4AAHwAADQAAF4AADOAAFcAAEeBizRBiyXBixnBiwtBivTBiuZBipPBiopBinvAAAeAADOAADQBitpBisvAAAeAADOAADQAADMAAGCAAEmAAEeAAF2AAHYBlMjBj5hBjALBi5PAAAaBi_RBi-XBi9nAACOAABKAABYAABABj4RBjNPBjEtAAAsBjMZBjLvBjKTBjJpAABIAAC2AACqAACyAABUBj3TBjotBjnXBjSVAACYBjcbBjbnBjaZBjZpBjYvAAAeAACiAACkAABUAABKBjmdBjlnBjkZBjjpBjivAAAeAACiAACkAABUAABKAACGAABYBj2ZBj1vBj0pBjvbBjurAAAoAABQBjzdBjyrAAAoAABQAACGAACkAACyAABUAAAIAABABkdLBkcTBkbZBj-bAACKBkaXBkVpBkCrAAHmBkUdBkRnBkGlAAGeBkIPAAAaBkQtBkPRBkMVAAAkBkOvAAAeAACiAABAAABQBkTPAAAaAABKAACGBkZRBkYPAAAaAACkAABAAABYAABUAACqBlLRBlKXBlJnBlItBk3PBksbBkrTBkqvBkpZBkopAAAeAADAAABUAADCAACqBk2dBk1TBk0vBkzZBkypAAAeAADAAABUAADCAACqAACGBlHTBlGpBk_bBk-vBk9ZAAAeAABUAADCBlFdBlEvBlDZAAAeAABUAADCAACGAACkAAAIAAHEAAHAAABYAABABl0RBljhBlUPBlRLAAAaBlTtAAAsAAEmBliTBlhnBlYLAACOBlgXBlftBlcVAACYBlelAAAmAAAQAAEmAABYAABKAAAIBlzLBlyTBlxXBlwnBlvtBlqlAAGeBlsbAACKBluPAAAaAAAQAAEmAAEeAABYAACqAAAKAABABpfLBnchBm5DBmYNBl7jAAAKBmFRBl-lAABCBmArAADEBmCnAACOBmEpAAC4AAGKBmPXBmIrAABkBmKPAAAMBmOTBmNpAADyAADoAAACBmXTBmWZBmTPAAAMBmVpAADyAADoAAFcAAACBmsjBmbPAAG2BmhRBmetAADeBmgpAAC4AAC2BmnXBmmpBmlTAADyAAACAADoBmrTBmqpAADyAADoAAACBm0RBmvnAACOBmzPBmypAAC4AAGKAAGcBm4pBm3TAADyAAACAADkBnFNBm8jAAAKBnARBm_nAACOAAEeBnEpBnDTAADyAAACAADQBnXjBnWRBnVXBnSPBnLtAAAwBnNnAAB0BnRTBnQpAAC4AAC2AACqBnUnAACOAABKAABYAABABnbRBnanAACOAAEeAABABo8DBoJNBoItBnnjBniRAADgBnmTBnlpAADqAADcAAACBoHnBn6RBnrrAAHiBn5XBnulAABsBn4TBn3zBn2ZBn1pBn0vAAAeAADaAADcAAIuAAFSAAAcAAIqBoGTBoFpBoArBn_vAAC8AADaBoEXBoDPAAAMAABiAAIqAADcAAACAABwAAFQBorjBoqtBopnBoiRBodXBoQPAAA6BoSrAAA4BocTBobvBoWVAAHeBoaZBoZpAAAeAADcAAIuAADaAABSBohvBogrAAA4AAIqAADaBoopBolrAAA4BonPAAIIAABiAADcAABwAAFQBo7TBo6XBo5RBo4nBo3tBo2ZBo1pBo0vAAAeAADaAADcAADYAAFQAABwAAGSAAF0AADuBpMNBpLjBpKnBpJtBpCRAADgBpEPAAGcBpITBpHpAADqAADcAAACAAFQAABwAAAOBpejBpdTBpcpBpbvBpaZBpZRBpYnBpXXBpWtAAAeAAFQAABYAABwAABAAABUAADaAADcAACqAAAOBr9DBrihBqRNBqQRBpxjBpmPAAAMBpwTBpptAADgBpvZBpslAAAgBpupAADkAAC2AAE6AABmBqPZBqOTBqHvBp2rAACoBp4bAAIsBp6lAABcBqGnBp9PAAAMBqFtBqEXBqDdBqCpAAAeAAEuAAEAAAD-AAEEAAD8BqNXBqKrAABkBqMPAAAMAAE8AACAAAFEAAE6AAD4Bq1jBq0ZBqzRBqmvBqlTBqYVAAIUBqktBqbPAAA6BqjnBqiXBqhdBqgpAAAeAAEuAAEAAAD-AAC-AAEGAAFEBqyXBqxnBqwtBqrPAAA6BqvTBquVAAHeAAEyAABmAACyAAFmAACAAAD4AAE6BrhRBrgnBrftBreXBrVPBrUTBrTdBrMVBrFbBrEZBrDpBrCvAAAeAAFAAAGMAAE6BrLZBrKpBrJvAAAeAAFAAAGMAAE6BrSZBrRvBrQpAAAeAAGMAAEyAAEwAAEAAAFEBrdTBrcZBrbpBravAAAeAAFAAAEuAAE6AABmAAD-AAFCAAGQAAD4Br8RBrtNBrmPAAAMBrsTBrrrBrqtAAHiAAFQAAByAABmBr7jBr6nBr5tBr4XBrzPAAA6Br3TBr2rAAA4AAByAABmAAD-AAFQAABwAAAKAAD4BsZjBsQhBsPNBsORBsNTBsMZBsFpAADkBsLPBsIlAAAQBsKnAAGcAAGKAAEuAAE6AAFEAAD4AAAEBsYNBsXRBsWnBsVtAADgAAFQAABwAAD4AAAEBtThBtSNBtRRBtQXBtPnBtOtBtDPBsyVBstbBssTBsrZBsqdBsppBsovAAAeAADOAADQAAEAAAE6AAFEBsxlBswrAAAYAAFMAAH8BtCZBtBvBtATBs7bBs6dBs5pAAAeAADQAAEABs_dBs-pAAAeAADQAAEAAAFEAADOAAEwBtNrBtMTBtLpBtKvBtJZAAAeAAE6AADOAADQAABmAAEgAAEmAAEeAAD-AAD4AAAEAAAOB-kJB3XBBx0DBu5LBt4jBtbhAAAOBtdNAAAEBtnrBtgPAAEgBtiZAAE6BtkVAAFGBtmXAAHaAAA-Bt3XBtqvAACABt0lBttTAAFEBtvZAAB8BtxPAAEOBtzRAAH-AAAABt2nAAIOAABMAAFuBt6NAAAEBuKhBuFPBt-TAABmBuCRBuBpAAB4AADqBuErAAByAAGaBuJRBuIlAABCAAAQAAAABuePBuVVBuOTAABmBuQZAAEwBuUlBuTpAAEuAADqAAAgBudRBuYTAABmBuclBubpAAB4AADqAAAgAAGYBu4lBu3RBu2XBujZAAB8Bu1tBu0nButbBusxBupTAAFEBurpAAB4AADqAAE-BuzdBuwTAAFEBuypAAB4AADqAAISAAGcAAGsAAGmAAAAAAAQBwBhBvgNBu9jAAAOBu_TAACqBvPtBvCRAADiBvEvAACgBvGZAABUBvOPBvLbBvKlAAHSAAAiBvNlAAHSAAAiAAAABvRpAADcBvflBvabBvVPAAHSBvZXBvYZAABUAAIAAAGmBvcZAABUBvePAAHSAAIAAABOBvijAAAOBv6lBvxtBvqnBvnTAAAcBvppAACcAADqBvwPBvtTAAAcBvvpAADcAADqAAGcBv5PBv4rBv1TAAAcBv3pAADcAADqAAC0AAGsBwAtBv_nBv-TAABgAAAgAABMAABOBxLPBwmNBwNjBwKRBwHTAAAIBwJpAACkAADyBwMlAAAQAAAiBwbRBwUXBwRTAAAIBwTpAACkAADyBwarBwXTAAAIBwZpAACkAADyAAEYBwllBwkVBwjrBwgTAAAIBwipAACkAAC4AAHWAAGYAAAiBxKjBw9rBwulBwrTAAHGBwtpAADQAADyBw8RBwxTAAIEBw7XBw6tBw1ZAAHgBw5nBw4pAADQAADyAABMAABOAAFYAAAiBxJRBxIXBxHnBxGtBxDTAAIGBxFpAADQAADyAAC0AAFiAAEYAAHWAAAKBxzRBxmNBxlXBxktBxRjAADgBxjnBxUvAAEQBxcbBxbxBxYTAACqBxapAAESAADyAAAuBxixBxfTAACqBxhpAAESAADyAAAuAAB0AAG6AAGmBxyjBxxXBxwtBxvnBxsTAAIGBxupAADQAADyAAB0AAG6AAGmAAAKAAAAB08NByxjByQLBx5hAAAKByDPBx8lAAAQBx-pAAEuByAZAAE6ByCnAAGcAABMByPRByGpAAB4ByOXByJZAAB8ByLtAADgByNTAAFEAAIAAAGmAAAABykhByTTAADuBydtByWRAADgByYZAACeBycPByblAAAQAAAiAAAAByjlBygPAAAQByiZAADYAAIAAABOBysPBynlAAAQByrRByqnAAGcAABMAAAiBywRByvtAADgAAG6AAAAB0DLBy-hBy3PBy2rAAByAAA4By9RBy8XBy7tAADeAAEmAAGmAAAABz2PBz1rBzuVBzDZAAEwBztlBzGvAAEyBzabBzJTAABmBzZxBzMpAAEuBzOfAAE2BzQ1AAE4BzYRBzXXBzWnBzVtAAAYAAEmAAEeAAIaAAEqAAA0BzsdBzrzBzeTAABmBzgfAACEBzqnBzpXBzkpAAEuBzotBznRAAAYAAEqAAEmAAIWAAEeAAEoAAISAAA2Bz0tBzzRBzyvAAE8AAIUAAGYAAEmAAA4B0CRB0BXB0AtBz_nBz8ZAAB8Bz-pAAB4AAIIAAEeAAEmAAGmAAAAB0phB0otB0nnB0eRB0JvAACgB0dXB0cxB0NpAACcB0PTAABgB0bzB0arB0TZAACeB0ZlB0YPB0XVAAAYAAIUAAIIAAA2AAA4AAEoAAA0AAIaB0mPB0llB0iTAAAcB0kpAACcAAEqAAAWAAAAAAEeAAEmB07RB06XB05PB04nB03tB02xB01VB00lB0zrAAAYAAA4AAA2AADKAAA0AAEmAAEeAAG2AAF2AAHYB2wjB1vLB1KhB1JPB1CrAAByB1IRB1FTAABmB1HtAAAwAAC0AABAAAAMB1uPB1tbB1orB1nVB1QZAAEwB1STAABmB1mlB1VvAAEyB1ldB1YfAACEB1apAAEuB1ktB1d1AACMB1jnB1iRB1hXAAAYAABYAABAAAImAACwAAIkAABcAACmB1sXB1rZAAB8AACoAABYAAIsAAAMB2dhB2OrB2NPB10TAABSB2MbB2LlB2GtB2FVB16ZAACeB2EnB19pAACcB1_vAACgB2DRB2CXAAAYAABYAABAAAImAACmB2KVB2JpAADcAACwAACmAABcAAIsAAAMB2ctB2bXB2anB2ZRB2YbB2VTAABgB2XvAACgAAC8AAIsAABAAAFiAABYAAC0B2vRB2urB2tPB2sbB2rlB2qVB2ptB2onB2nXAAAYAABYAAHAAAHEAACmAABoAAIsAAAMAADEAABAB3GLB3FPB22hB21rAAByAAA4B3ElB3DrB3CVB27ZAAEwB3BbB2-TAABmB3ApAAEuAADqAAIsAACmAAA4AAA2AAAMB3WhB3VlB3UPB3TrB3MTAAAcB3StB3RnB3QpAACcAADqAAEeAAEmAAA4AAAMAAA2AAAKB7jLB40hB4XDB32NB3djAAAKB3xRB3mPB3hpAACkB3jtAAAwB3llAAAUAABOB3wXB3pvAAC6B3rpAAC4B3ttAADeB3vlAABCAABOAAGmB31PB30lAAAUAAAiAAAAB4IjB4BRB36tAADeB4ArB39PAAByB3_XAAEYAAGmAAC0B4HPB4ErAAByB4GlAAAUAAAiAAAAB4SPB4PRB4MlAAAUB4OnAAB0AABMB4RlAAAUAAAiB4WRB4VlAABCAAAQAAAAB4jNB4ajAAAKB4eRB4dtAADeAAEmB4iPB4hlAAAUAAAWAAAAB4tjB4sRB4rPB4otAAAwB4qrAAByAAC0AAAMAABAB4zRB4yPB4xlAAAUAAA2AAAMAABAB7CDB6FNB52PB47jB46lAAAQAAAmB51tB50nB5tXB5cRB5BvAAEQB5DTAAAIB5PbB5GpAACkB5OxB5NVB5MlB5LrAAAYAAAoAAAmAAH0AAAqB5bzB5SpAACkB5adB5ZVB5YlB5XrAAAYAAAoAAAmAAH0AAISAAFSB5eTAAAIB5sVB5lbB5klB5jpAACkAAFUAAAiB5rzB5qlB5ppAACkAAFUAAAiAAFSAAGYB5zrB5yVB5xvAACiAAH2AAA-AAAoAABwAAFQB6ERB6DtB56jAADgB6CnB6BXB5-vAAEQB6ApAAESAABIAAGmAABGAAFQAAAAB6vjB6urB6tlB6ePB6LTAAHGB6dtB6cxB6PZAAHgB6RvAADOB6bVB6aXB6ZnB6WRAAAYB6YpAADQAAFUAABwAAH2AAH0AAAqAAFQB6sRB6rtB6qnB6pXB6kTAAHGB6mZAAHgB6opAADQAABIAAGmAABGAAFQAAAAAAAmAAAoB7BPB7AVB6_lB6-rB69RB68xB67XB66nB65tAAAYAAFQAABwAAF0AAAqAAGSAAAoAAAmAADWAADwB7ONB7NjB7IPB7HlAAAQAAAmB7MRB7LtAADgAAFQAAAAAAAOB7ijB7hRB7grB7fnB7etB7dbB7cXB7bPB7aVB7ZlAAAYAAAmAACmAAAMAABYAAIsAAFQAABwAAAoAABAAAAOB97DB9ShB8NNB8MPB7tjB7qlAAAQB7snAAGcAABMB8LbB8KVB7xTAAAIB8JlB8ErB8DRB72pAACkB74vAACiB76ZAABUB8CdB8BnB8AXB7_tAAAYAAH6AAD-AAECAAEAAAD4B8IXB8HZAABUAAH4AAD-AAGiAAAkAACKAAAaB8_jB8ylB8xPB8krB8TTAAHGB8jVB8ibB8XZAAHqB8hdB8gnB8fRB8eXB8dtAAAYAAH6AAD-AAD4AAECAAEAAACKAAAkB8wXB8vtB8ubB8pTAAHGB8tnB8sZAAHgAAH4AAECAACKAAC0AAD-AAAaB8-nB89RB88tB87XB86bB85TAAIGAAGiAACKAAD-AABOAAAiAABMB9RlB9QPB9PrB9OVB9NbB9MRB9LnB9KtB9JXAAAYAAD-AAFCAAGQAAD4AACKAAAkAAFyAAAaAAGyB96PB9lNB9klB9XjAAAQB9jrB9iVB9hRB9gbB9dTAAAIB9fpAACkAADyAACKAAD4AAAkAAAoAAAmB95jB94lB93rB92VB9rTAAHGB91RB90bB9znB9yXB9xtAAAYAAFQAAD-AABwAACKAAD4AAAkAAAoAAAmAAAKAAAaB-NjB-GhB-FNB-EPB-BlAAAQB-DnAAGcAABMAAAaAAAEB-MNB-LPB-KlAAAQAAAmAAAaAAAEB-jhB-iNB-hlB-grB-fVB-ePB-dnB-cbB-bRB-aXB-ZtAAAYAAEmAAD-AAD4AACKAAEeAAAaAAAkAAA4AAA2AAAEAAAOCO-BCJLDCB2LB-3jB-wPB-rlAAEOB-trAAEgB-vpAAEkAABWB-2RB-1XB-0pAAIwAAGqAAGmAAAAB-5NAAAECBjRCBQPCAzlB--hAAAUCAaVB_9rB_qXB_ZnB_EtAAAYB_ObB_NTB_MZB_LpB_KvAACaAACyAAC2AAFgAAF8B_YTB_XZB_WdB_VpB_UvAACaAACyAAC2AAISAAFgAAF8B_pTB_ibB_hZB_gpB_fvAACaAAFmAAGKAAFsB_oZB_npB_mvAACaAAFmAAGKAAFsAAGOB_0bB_zTB_yZB_xpB_wvAACaAAFwAAGIAAFcAAF4B_8ZB_7TB_6vB_5pAACaAAGIAAFwAAF4AAFcCAZXCAYnCAXtCAKbCAJTCAIZCAHpCAGvAAAeAACuAACsAAEaAAGACAWTCAVdCAUzCATZCASpCARvAAAeAACuAACsAAEaAAHMAAISAAGAAAC0AAFiAAFuCAyXCAxnCAwtCAnbCAmTCAlZCAkpCAjvAAAeAAFaAAGGAAEKAAF-CAvTCAuZCAtpCAsvAAAeAAFaAAGGAAEKAAF-AAFeAAFqAAA-CBPTCBOXCA5hCA4tAAAwAABOCBNtCBMnCBLVCBEbCBDZCBCpCBBvAAAeAABaAABWAAGwCBKZCBJpCBIvAAAeAABaAABWAAGwAAG0AABMAABOAAGuAAAgCBilCBhXCBgtCBfnCBWhAABCCBeTCBdZCBcpCBbvAAAeAAGoAAGqAAGkAAAGAAGcAAGsAAGmAAAQCB1PCB0pCBzTCByVCBxrCBqhAAByCBwlCBvZCBuvAACaAAGUAAGWAAAiAAGaAAGYAAACAADkAAAACEuhCEZRCEEtCB7NAADiCB9jAAAOCDpXCDMnCC3lCCuPCCbVCCErAAAYCCObCCNTCCMZCCLpCCKvAAAeAACuAACsAAEaAAGACCaTCCZdCCYzCCXZCCWpCCVvAAAeAACuAACsAAEaAAHMAAISAAGACClbCCkTCCjZCCipCChvAAAeAAFaAAGGAAEKAAF-CCtTCCsZCCrpCCqvAAAeAAFaAAGGAAEKAAF-CC2TCC1ZCC0pCCzvAAAeAAGoAAGqAAGkAAAGCDLTCDKPCDJVCDCbCDBZCDApCC_vAAAeAABaAABWAAGwCDIZCDHpCDGvAAAeAABaAABWAAGwAAG0AAAQAAAgCDoTCDnPCDmVCDllCDkrCDZbCDYZCDXpCDWvAACaAAFmAAGKAAFsCDjdCDizCDhZCDgpCDfvAACaAAFmAAGKAAFsAAHMAAISAAFiAABMAAFqAAGcAAGOCEDVCECPCEBlCEArCD3bCD2TCD1ZCD0pCDzvAACaAAFwAAGIAAFcAAF4CD_ZCD-TCD9vCD8pAACaAAGIAAFwAAF4AAFcAAFuAAGuAAGmAAA-CEYpCEHNAADmCEJjAAAOCEXTCEWZCEVvCEUPCETVCESlCERrAACaAAC0AABOAAFeAAGsAACyAAFgAAF8AAC2CEtTCEspCErZCEeNAADsCEgjAAAOCEqvCEpPCEoVCEnlCEmrAACaAAGaAAAiAAGYAAAAAAGUAAGWAADoAAACCI6RCIdXCH4PCHPnCGetCFrNCE2jAADgCFiVCFRlCE6rAAAYCFEbCFDTCFCZCFBpCFAvAAAeAACuAACsAAEaAAGECFQTCFPdCFOzCFNZCFMpCFLvAAAeAACuAACsAAEaAAHMAAISAAGECFhTCFabCFZZCFYpCFXvAAAeAABaAABWAAFWCFgZCFfpCFevAAAeAABaAABWAAFWAAEsCFqTCFpZCFopCFnvAAAeAAFaAAG-AAEKAAF-CGVlCGEVCFvrAAAYCGDTCF4bCF3ZCF2pCF1vAAAeAACuAACsAAEaCGCdCGBzCGAZCF_pCF-vAAAeAACuAACsAAEaAAHMAAISAAGECGUpCGNbCGMTCGLZCGKvAAAeAAFaAAEKAAF-CGTZCGSTCGRvAAAeAAFaAAF-AAEKAAG-CGdTCGcZCGbpCGavAAAeAABaAABWAAFWAAEsCHOTCHNlCG4NCGjjAAAQCG3VCG2rCGtbCGsZCGrpCGqvAACaAACyAAC2AAFgCG1ZCG0dCGzpCGyvAACaAACyAAC2AAISAAFgAAC0AAFeCHMVCHLrCHCbCHBZCHApCG_vAACaAACyAAC2AAFgCHKZCHJdCHIpCHHvAACaAACyAAC2AAISAAFgAAC0AAFeAABOAAF6CH3TCH2lCH1VCHmNCHVjAAAQCHlrCHebCHdZCHcpCHbvAACaAAFmAAGKAAFoCHkZCHjpCHivAACaAAFmAAGKAAFoAAFiCH0rCHzZCHubCHtpCHsvAACaAAFmAAGKCHypCHxvAACaAAFmAAGKAAFoAAFiAAFkAABMAAGOCIctCIbnCIalCIZTCISNCH_jAAAgCIRrCIKbCIJxCIIZCIHpCIGvAAAeAAG4AAGqAAGkAAAuCIQZCIPpCIOvAAAeAAG4AAGqAAGkAAByCIYvCIXpCIWZAAAeAAGkAAGqAAG4AAAGAAAUAAB0AAG6CI5PCI4VCI3rCI2lCItNCIkjAAAQCIsvCIrTCIqZCIppAACaAAG8AAFcAAF4AAC6CI1TCI0vCIzZCIypAACaAAG8AAFcAAC6AAF4AAFYAAEYAAA-AAGmCJKPCJJpCJIlCJHVCJGrCJFTCJEvCJDZAACaAAGWAAHUAAACAAHWAAGYAAAiAAC4AAAACMLNCJcjCJXRCJQtAADgCJWlCJTPAAAQCJVTAAAgAAAGAABOCJblCJaPAAAQAAAAAAAiCLuRCLRXCLQtCLPnCKULCJjhAACOCKTrCKSlCJ_VCJoPAAAYCJ-pCJzbCJyxCJxTCJwZCJvvAAAeAADOAAGkAAAGAAA0CJ9zCJ8dCJ7TCJ6ZCJ5vAAAeAADOAAGkAAAGAAISAAEoAADQCKRvCKIbCKHpCKGTCKFZAAAeAAEKAAF-AADQCKQzCKPZCKOpCKNTAAAeAAF-AADQAAEKAAEoAADOAAA2AAA4CLGhCLFrCLElCKxVCKaPAAAYCKwpCKlbCKkxCKjTCKiZCKhvAAAeAADOAAGkAAAGAAA0CKvzCKudCKtTCKsZCKrvAAAeAADOAAGkAAAGAAISAAEoAADQCLDvCK6bCK5pCK4TCK3ZAAAeAAEKAAF-AADQCLCzCLBZCLApCK_TAAAeAAF-AADQAAEKAAEoAADOAAA2AAA4CLOPCLNVCLMlCLLrAAAYAAA4AAA2AADKAAG2AAEeAAEmCLtrCLsvCLrTCLqpCLhLCLYhAAC4CLgZCLfVCLelCLdPAACaAAGmAAA2AAA-AAFcCLpZCLoVCLnlCLmPAACaAAGmAAA2AAA-AAFcAADQAAF4AADOAAA4CMKlCMJPCMIVCMHrCMGpCL9LCL2hAAAUCL8vCL7ZCL6TAACaAAACAAGWAADOCMFhCMEvCMDZCMCTAACaAAACAAGWAADOAAHYAADQAAA4AAGYAAAAAAAWCOZjCOYTCOXbCOWRCOVXCNQLCMZhCMYPCMVtAAAwCMXrAAByAAC0AAAMCNPZCNCpCMzvCMqtCMfnAAAeCMpPCModCMnVCMmlCMlrAACaAAFiAABMAACmAAIkAAAMCMyPCMxVCMwlCMvrAACaAAC0AABOAACmAAAMCNBVCNAnCM_tCM-dCM9PCM8lCM7rAAAYAACuAABaAAAMAAIkAACyAAFmAACiCNOPCNNtCNMnCNLVCNKlCNJrAAAYAACsAABWAACmAAGKAAC2AAAMAABUCOIhCOHZCN6pCNrvCNitCNXnAAAeCNhPCNgdCNfVCNelCNdrAACaAAFiAABMAACmAAIkAAAMCNqPCNpVCNolCNnrAACaAAC0AABOAACmAAAMCN5VCN4nCN3tCN2dCN1PCN0lCNzrAAAYAACuAABaAAAMAAIkAACyAAFmAACiCOGPCOFtCOEnCODVCOClCOBrAAAYAACsAABWAACmAAGKAAC2AAAMAABUCOUPCOTtCOSnCORVCOQrCOPlAAAYAABoAADEAACmAAHAAAHEAAAMAABYAABAAAIsAACqCO9PCO8lCO7rCO6VCO5RCOsLCOhhAAAUCOrbCOqTCOpXCOotCOnnAAAYAAEeAAEmAABYAACqAAIsCO4hCO3bCO2TCO1XCO0tCOznAAAYAAEeAAEmAABYAACqAAIsAAAKAABAAACmAAA4AAA2AAAMCTaLCPrhCPMDCPHRCPEtAADeCPGlAABCAABOCPLPCPKlAAAUAAAiAAAACPYNCPPjAAAKCPTRCPStAADeAAEmCPXPCPWlAAAUAAAWAAAACPkjCPjRCPiPCPhXCPetAAAwCPgrAAByAAC0AABYAAAMAABACPqPCPpRCPolAAAUAAA2AABAAAAMCS5DCS4tCS3nCSAXCRDRCRClCQpPCQorCP1VAAAYCQPNCP4jAAAQCQOvCQNxCQEbCQDzCQCTCQBZCQApAAAeAADcAAEKAAF-AAFSCQMzCQLZCQKTCQJpAAAeAADcAAF-AAEKAAFSAAAqAADaCQnvCQmjCQlxCQcbCQbzCQaTCQZZCQYpAAAeAADcAAEKAAF-AAFSCQkzCQjZCQiTCQhpAAAeAADcAAF-AAEKAAFSAAAqAADWAADaAAAoCRBpCQ0NCQzTCQujAAAgCQyZCQxvAAAeAADaAAGkAAAGCRAjCQ_rCQ-xCQ9vCQ8ZCQ7TAAAeAAAGAAGkAADaAAAqAAAoAADwAABIAAAmCR_PCR-lCR9pCRiNCRJjAAAQCRhVCRgrCRfxCRWbCRVzCRUTCRTZCRSvAACaAADaAAGWAAACAAFSCRezCRdTCRcZCRbvAACaAADaAAGWAAACAAFSAAAqAAAoAAGYCR8jCR7VCR6rCR5xCRwbCRvzCRuTCRtZCRsvAACaAADaAAGWAAACAAFSCR4zCR3TCR2ZCR1vAACaAADaAAGWAAACAAFSAAAqAAAoAAGYAAGSAADcAAAiAAAACS2rCS1VCS0PCSzlCScNCSHjAAAQCSbvCSSbCSRxCSQpCSPTCSOZAACaAAFcAAF4AADcAAAqCSazCSZZCSYpCSXTAACaAAF4AADcAAFcAAFSAADaCSyjCSxvCSobCSnxCSmpCSlTCSkZAACaAAFcAAF4AADcAAAqCSwzCSvZCSupCStTAACaAAF4AADcAAFcAAFSAADaAAF0AAAmAAGmAAA-AAAoAABwAAFQCTFNCTEjCS_PCS-lAAAQAAAmCTDpCTCTAADqAAAGAABIAAAOCTZjCTYTCTXRCTWvCTVZCTUbCTTpCTSXCTRnCTQtAAAeAAFQAABwAABYAADcAAIsAABUAADaAABAAACqAAAOCV-hCVdDCVcZCVbTCVabCVZPCVYVCU9lCUONCTljAAAQCT_rCT0pCTpvAACaCTzXCTydCTxRCTwnCTvtAAAYAACyAAFmAAD4AAEAAACACT-RCT9dCT8XCT7nCT6tAAAYAAC2AAGKAAD-AAEAAAB4CUNXCUMpCULdCUKtCUJnCUIRCUHvAAAeAACuAAD4AAFiAAC0AAEAAACsAAD-CUsrCUfpCUSvAACaCUeXCUdjCUcdCUbRCUanCUZtAAAYAACyAAFmAAD4AAEAAAFAAACACUrRCUqjCUpdCUoXCUnnCUmtAAAYAAC2AAGKAAD-AAEAAAGMAAB4CU8jCU7XCU6pCU5dCU4tCU3nCU2RCU1vAAAeAACuAAD4AAFiAAC0AAEAAACsAAD-AAFyCVXnCVWRCVVXCVUtCVLNCVEjAADgCVKdCVJpCVIvAAAeAABaAABWAAEACVTdCVSjCVRpCVQvAAAeAABaAABWAAGyAAEAAABOAAD-AAAiAABMAAAkAAAaAACKAAFEAAE6CVpjCVoNCVnPCVmVCVjlAAAQCVlnAAGcAABMAAAkAAAaAAAECV9NCV8PCV7VCV6lCV5rCV4XCV3bCV2nCV1RCV0tAAAYAAEmAAD4AAEeAACKAAD-AAA4AAA2AAAkAAAaAAAECWmPCWTjCWSlCWDNAAAQCWRDCWQXCWPtCWOnCWNRCWMVCWLrAAAYAAAoAAAkAAD4AABwAAFQAAD-AAAEAAAmCWlDCWkNCWjXCWiRCWhnCWgtCWfVCWelCWdrAAAYAAAoAAAmAAAkAAFQAABwAAD4AAD-AAAKAAAOAAAa"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 5, 9), (2, 5, 10), (2, 6, 9), (2, 6, 10), (2, 7, 9), (2, 7, 10), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (3, 7, 9), (3, 7, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10), (4, 7, 9), (4, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model01282
