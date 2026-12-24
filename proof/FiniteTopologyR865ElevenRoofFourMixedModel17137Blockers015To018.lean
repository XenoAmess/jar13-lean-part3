module

public import FiniteTopologyR865ElevenRoofFourMixedModel17137MaskWindow006
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_004803 : MaskForcesClause (m := 24) fixedMasks 64 4096 := by
  exact mask_tree_join 0 forces_004804 forces_006513
theorem forces_007788 : MaskForcesClause (m := 24) fixedMasks 262145 4160 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 19 (.pivot 7 (.pivot 8 (.pivot 2 (.leaf 8) (.pivot 21 (.leaf 111) (.pivot 23 (.pivot 3 (.leaf 127) (.pivot 9 (.leaf 141) (.pivot 22 (.leaf 109) (.pivot 20 (.leaf 21) (.pivot 11 (.leaf 73) (.pivot 14 (.pivot 10 (.leaf 142) (.pivot 15 (.leaf 105) (.leaf 228))) (.leaf 120))))))) (.pivot 20 (.leaf 21) (.pivot 22 (.leaf 109) (.pivot 14 (.pivot 1 (.leaf 4) (.pivot 9 (.leaf 184) (.pivot 16 (.leaf 18) (.leaf 282)))) (.pivot 9 (.pivot 11 (.pivot 1 (.leaf 4) (.pivot 10 (.pivot 3 (.leaf 147) (.pivot 4 (.leaf 12) (.pivot 5 (.leaf 148) (.leaf 140)))) (.leaf 129))) (.leaf 120)) (.leaf 130)))))))) (.pivot 2 (.pivot 1 (.leaf 4) (.pivot 14 (.leaf 11) (.leaf 88))) (.pivot 14 (.pivot 20 (.leaf 16) (.pivot 23 (.pivot 1 (.leaf 4) (.pivot 9 (.leaf 184) (.pivot 17 (.leaf 78) (.leaf 171)))) (.pivot 21 (.leaf 168) (.pivot 22 (.leaf 167) (.pivot 9 (.leaf 184) (.pivot 16 (.pivot 15 (.pivot 1 (.leaf 4) (.pivot 17 (.pivot 10 (.leaf 179) (.pivot 11 (.leaf 82) (.leaf 68))) (.leaf 171))) (.leaf 50)) (.leaf 47))))))) (.leaf 88)))) (.pivot 1 (.leaf 4) (.pivot 2 (.pivot 14 (.leaf 11) (.pivot 3 (.pivot 23 (.leaf 104) (.pivot 21 (.leaf 103) (.pivot 20 (.leaf 65) (.pivot 8 (.pivot 22 (.leaf 102) (.pivot 16 (.leaf 84) (.pivot 9 (.pivot 11 (.pivot 10 (.pivot 4 (.pivot 5 (.leaf 42) (.leaf 181)) (.leaf 182)) (.leaf 129)) (.leaf 120)) (.leaf 130)))) (.leaf 88))))) (.leaf 183))) (.pivot 14 (.pivot 21 (.leaf 168) (.pivot 15 (.pivot 20 (.leaf 16) (.pivot 16 (.pivot 22 (.leaf 167) (.pivot 23 (.leaf 105) (.pivot 8 (.pivot 17 (.pivot 4 (.leaf 14) (.pivot 10 (.pivot 9 (.pivot 11 (.leaf 43) (.leaf 215)) (.leaf 170)) (.leaf 169))) (.leaf 218)) (.leaf 6)))) (.leaf 216))) (.leaf 217))) (.leaf 19))))) (.pivot 7 (.pivot 2 (.pivot 1 (.pivot 8 (.leaf 6) (.pivot 14 (.leaf 11) (.leaf 88))) (.pivot 8 (.leaf 8) (.pivot 14 (.leaf 11) (.leaf 88)))) (.pivot 1 (.pivot 8 (.pivot 3 (.leaf 90) (.pivot 21 (.leaf 111) (.pivot 10 (.pivot 22 (.leaf 109) (.pivot 14 (.leaf 179) (.leaf 157))) (.leaf 223)))) (.pivot 14 (.pivot 10 (.leaf 179) (.pivot 21 (.leaf 168) (.leaf 223))) (.leaf 88))) (.pivot 14 (.pivot 21 (.leaf 168) (.leaf 187)) (.leaf 154)))) (.leaf 2))) (.pivot 1 (.pivot 19 (.leaf 4) (.pivot 7 (.pivot 2 (.pivot 21 (.leaf 103) (.pivot 14 (.pivot 15 (.pivot 10 (.leaf 259) (.pivot 20 (.leaf 65) (.leaf 244))) (.leaf 231)) (.leaf 158))) (.pivot 10 (.pivot 14 (.pivot 3 (.leaf 305) (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 5 (.leaf 299) (.pivot 4 (.leaf 169) (.pivot 11 (.pivot 20 (.leaf 295) (.pivot 21 (.leaf 301) (.pivot 22 (.leaf 302) (.pivot 23 (.leaf 300) (.leaf 140))))) (.pivot 20 (.leaf 295) (.leaf 243))))) (.pivot 20 (.leaf 295) (.leaf 93))) (.pivot 20 (.leaf 295) (.leaf 49))) (.pivot 20 (.leaf 295) (.leaf 52)))) (.pivot 21 (.pivot 3 (.leaf 196) (.pivot 22 (.leaf 302) (.leaf 157))) (.leaf 158))) (.pivot 3 (.pivot 21 (.leaf 196) (.leaf 223)) (.pivot 14 (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 20 (.pivot 5 (.leaf 122) (.pivot 4 (.leaf 124) (.pivot 11 (.pivot 21 (.pivot 22 (.pivot 23 (.leaf 72) (.leaf 220)) (.leaf 224)) (.leaf 223)) (.pivot 21 (.pivot 22 (.pivot 23 (.leaf 72) (.leaf 219)) (.leaf 221)) (.leaf 222))))) (.leaf 244)) (.leaf 233)) (.leaf 226)) (.leaf 230)) (.leaf 129))))) (.leaf 1))) (.pivot 2 (.pivot 19 (.pivot 7 (.pivot 8 (.leaf 9) (.pivot 3 (.pivot 9 (.leaf 287) (.pivot 4 (.pivot 5 (.pivot 20 (.leaf 65) (.pivot 23 (.leaf 104) (.pivot 21 (.leaf 103) (.pivot 11 (.leaf 252) (.pivot 14 (.pivot 16 (.pivot 15 (.pivot 17 (.leaf 144) (.leaf 171)) (.leaf 50)) (.leaf 47)) (.leaf 88)))))) (.leaf 281)) (.leaf 254))) (.pivot 9 (.leaf 287) (.leaf 285)))) (.leaf 1)) (.pivot 7 (.pivot 3 (.pivot 5 (.pivot 23 (.leaf 104) (.pivot 20 (.leaf 65) (.pivot 21 (.leaf 103) (.pivot 14 (.pivot 15 (.pivot 4 (.pivot 16 (.pivot 17 (.leaf 144) (.leaf 78)) (.leaf 49)) (.leaf 60)) (.leaf 52)) (.leaf 16))))) (.pivot 14 (.pivot 23 (.leaf 104) (.leaf 132)) (.pivot 4 (.pivot 21 (.leaf 103) (.leaf 158)) (.leaf 66)))) (.pivot 14 (.pivot 15 (.pivot 17 (.pivot 16 (.pivot 5 (.pivot 20 (.leaf 65) (.pivot 23 (.leaf 143) (.pivot 11 (.pivot 4 (.pivot 10 (.pivot 21 (.leaf 103) (.pivot 22 (.leaf 102) (.pivot 8 (.pivot 9 (.leaf 43) (.leaf 285)) (.leaf 86)))) (.leaf 244)) (.leaf 60)) (.leaf 219)))) (.pivot 11 (.pivot 9 (.pivot 23 (.leaf 172) (.leaf 132)) (.leaf 281)) (.leaf 160))) (.pivot 23 (.leaf 310) (.leaf 293))) (.leaf 292)) (.leaf 289)) (.leaf 136))) (.leaf 1))) (.pivot 19 (.pivot 7 (.pivot 8 (.pivot 3 (.pivot 9 (.pivot 20 (.leaf 21) (.pivot 21 (.leaf 112) (.pivot 23 (.leaf 198) (.pivot 22 (.leaf 110) (.pivot 11 (.pivot 10 (.pivot 17 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 43) (.leaf 45)) (.leaf 36)) (.leaf 15)) (.leaf 95)) (.leaf 213)) (.leaf 212)))))) (.leaf 214)) (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 20 (.leaf 21) (.pivot 22 (.leaf 110) (.pivot 17 (.pivot 23 (.leaf 81) (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 43) (.leaf 45)) (.leaf 36)) (.leaf 15))) (.leaf 46)))) (.leaf 294)) (.leaf 213)) (.leaf 214))) (.leaf 23)) (.leaf 1)) (.pivot 7 (.pivot 14 (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 3 (.pivot 20 (.leaf 123) (.leaf 94)) (.pivot 10 (.pivot 11 (.pivot 9 (.pivot 8 (.leaf 43) (.leaf 23)) (.leaf 214)) (.leaf 294)) (.leaf 213))) (.pivot 3 (.pivot 21 (.leaf 196) (.leaf 96)) (.leaf 46))) (.leaf 45)) (.leaf 36)) (.leaf 15)) (.leaf 1)))))) 262145 4160 (by decide +kernel)
theorem forces_008242 : MaskForcesClause (m := 24) fixedMasks 8193 266304 := by
  exact ColourTree.checkMasks_sound (.pivot 19 (.pivot 14 (.pivot 1 (.pivot 20 (.leaf 16) (.pivot 8 (.pivot 7 (.pivot 9 (.leaf 184) (.leaf 121)) (.pivot 2 (.leaf 15) (.pivot 9 (.pivot 15 (.pivot 23 (.leaf 105) (.pivot 17 (.pivot 21 (.leaf 97) (.pivot 22 (.leaf 303) (.pivot 16 (.pivot 10 (.pivot 11 (.leaf 43) (.leaf 161)) (.leaf 125)) (.leaf 199)))) (.leaf 71))) (.pivot 11 (.pivot 10 (.pivot 21 (.leaf 304) (.leaf 207)) (.leaf 125)) (.leaf 126))) (.leaf 121)))) (.leaf 67))) (.pivot 7 (.pivot 8 (.pivot 20 (.leaf 16) (.pivot 9 (.leaf 184) (.leaf 121))) (.pivot 20 (.leaf 16) (.leaf 67))) (.pivot 2 (.pivot 20 (.leaf 16) (.pivot 8 (.pivot 9 (.pivot 23 (.pivot 15 (.leaf 105) (.pivot 11 (.pivot 3 (.leaf 114) (.leaf 176)) (.leaf 126))) (.pivot 11 (.pivot 10 (.pivot 17 (.pivot 21 (.leaf 97) (.pivot 15 (.pivot 22 (.leaf 303) (.pivot 16 (.leaf 43) (.leaf 199))) (.leaf 207))) (.leaf 71)) (.leaf 125)) (.leaf 161))) (.leaf 121)) (.leaf 67))) (.pivot 9 (.pivot 15 (.pivot 20 (.leaf 16) (.pivot 8 (.pivot 21 (.leaf 304) (.leaf 258)) (.leaf 6))) (.leaf 217)) (.leaf 170))))) (.pivot 8 (.pivot 7 (.pivot 20 (.leaf 21) (.leaf 118)) (.pivot 1 (.pivot 9 (.pivot 20 (.pivot 2 (.leaf 94) (.pivot 11 (.pivot 15 (.leaf 52) (.pivot 10 (.pivot 21 (.pivot 17 (.leaf 97) (.pivot 22 (.pivot 23 (.leaf 68) (.leaf 71)) (.leaf 155))) (.leaf 156)) (.leaf 129))) (.pivot 15 (.leaf 52) (.leaf 228)))) (.leaf 118)) (.leaf 130)) (.pivot 2 (.pivot 9 (.pivot 20 (.pivot 11 (.pivot 10 (.pivot 21 (.pivot 17 (.leaf 97) (.pivot 23 (.pivot 22 (.leaf 68) (.leaf 155)) (.leaf 71))) (.leaf 156)) (.leaf 129)) (.pivot 3 (.pivot 17 (.leaf 93) (.leaf 232)) (.leaf 159))) (.leaf 118)) (.leaf 130)) (.leaf 19)))) (.leaf 88))) (.pivot 7 (.pivot 1 (.pivot 14 (.pivot 2 (.leaf 15) (.pivot 9 (.leaf 184) (.pivot 8 (.pivot 10 (.leaf 179) (.pivot 16 (.leaf 18) (.leaf 226))) (.pivot 15 (.pivot 16 (.pivot 10 (.leaf 179) (.pivot 17 (.pivot 20 (.pivot 22 (.pivot 21 (.pivot 23 (.leaf 72) (.leaf 298)) (.leaf 223)) (.leaf 224)) (.leaf 67)) (.leaf 171))) (.leaf 47)) (.leaf 50))))) (.pivot 8 (.pivot 9 (.pivot 11 (.pivot 2 (.leaf 6) (.pivot 10 (.pivot 21 (.pivot 22 (.pivot 3 (.leaf 90) (.pivot 4 (.leaf 20) (.pivot 17 (.leaf 82) (.pivot 20 (.pivot 23 (.leaf 68) (.leaf 71)) (.leaf 118))))) (.leaf 155)) (.leaf 156)) (.leaf 129))) (.pivot 21 (.pivot 2 (.leaf 6) (.pivot 3 (.leaf 90) (.leaf 159))) (.leaf 120))) (.leaf 130)) (.leaf 88))) (.pivot 14 (.pivot 9 (.leaf 184) (.pivot 2 (.pivot 8 (.pivot 16 (.leaf 18) (.pivot 11 (.pivot 10 (.leaf 179) (.leaf 226)) (.leaf 151))) (.pivot 16 (.pivot 17 (.pivot 15 (.pivot 20 (.pivot 23 (.pivot 21 (.pivot 22 (.leaf 72) (.leaf 261)) (.leaf 263)) (.leaf 298)) (.leaf 67)) (.leaf 50)) (.leaf 171)) (.leaf 47))) (.pivot 16 (.pivot 8 (.leaf 18) (.pivot 15 (.pivot 17 (.pivot 20 (.pivot 23 (.pivot 21 (.pivot 22 (.leaf 72) (.leaf 188)) (.leaf 187)) (.leaf 298)) (.leaf 67)) (.leaf 171)) (.leaf 50))) (.leaf 296)))) (.pivot 2 (.pivot 8 (.pivot 11 (.pivot 9 (.pivot 22 (.pivot 21 (.pivot 10 (.pivot 20 (.pivot 23 (.leaf 68) (.pivot 17 (.leaf 82) (.leaf 71))) (.leaf 118)) (.leaf 129)) (.leaf 156)) (.leaf 155)) (.leaf 130)) (.pivot 21 (.pivot 20 (.pivot 23 (.pivot 16 (.leaf 18) (.leaf 151)) (.leaf 161)) (.leaf 118)) (.leaf 120))) (.leaf 88)) (.leaf 154)))) (.leaf 2))) 8193 266304 (by decide +kernel)
theorem forces_008520 : MaskForcesClause (m := 24) fixedMasks 3 274496 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 8 (.pivot 19 (.pivot 9 (.pivot 2 (.leaf 6) (.pivot 20 (.leaf 21) (.pivot 14 (.pivot 10 (.pivot 3 (.leaf 90) (.pivot 11 (.pivot 23 (.leaf 81) (.pivot 4 (.leaf 20) (.pivot 21 (.leaf 269) (.pivot 22 (.leaf 268) (.pivot 16 (.pivot 5 (.leaf 91) (.leaf 140)) (.leaf 199)))))) (.pivot 16 (.pivot 23 (.leaf 286) (.leaf 161)) (.leaf 151)))) (.leaf 125)) (.leaf 118)))) (.pivot 14 (.pivot 2 (.leaf 6) (.pivot 16 (.pivot 20 (.leaf 21) (.leaf 121)) (.leaf 296))) (.leaf 130))) (.pivot 14 (.pivot 2 (.leaf 6) (.pivot 16 (.pivot 15 (.pivot 10 (.pivot 9 (.pivot 3 (.leaf 90) (.pivot 11 (.pivot 17 (.leaf 43) (.pivot 23 (.pivot 4 (.leaf 20) (.pivot 5 (.leaf 91) (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 68) (.leaf 98)) (.leaf 97)) (.leaf 93)))) (.leaf 71))) (.pivot 17 (.pivot 23 (.pivot 4 (.leaf 20) (.pivot 5 (.leaf 91) (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 72) (.leaf 221)) (.leaf 222)) (.leaf 243)))) (.leaf 161)) (.leaf 232)))) (.pivot 17 (.pivot 3 (.leaf 90) (.pivot 11 (.pivot 4 (.leaf 20) (.pivot 20 (.pivot 21 (.pivot 22 (.pivot 23 (.leaf 72) (.leaf 298)) (.leaf 297)) (.leaf 283)) (.leaf 121))) (.pivot 23 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 72) (.leaf 221)) (.leaf 222)) (.leaf 121)) (.leaf 161)))) (.leaf 280))) (.pivot 17 (.pivot 9 (.pivot 3 (.leaf 90) (.pivot 20 (.pivot 23 (.pivot 21 (.pivot 22 (.leaf 72) (.leaf 224)) (.leaf 223)) (.leaf 220)) (.leaf 125))) (.pivot 20 (.pivot 21 (.pivot 23 (.pivot 22 (.leaf 72) (.leaf 224)) (.leaf 298)) (.leaf 223)) (.leaf 121))) (.pivot 3 (.leaf 90) (.leaf 233)))) (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 3 (.leaf 90) (.pivot 21 (.pivot 23 (.pivot 4 (.leaf 20) (.pivot 20 (.pivot 22 (.leaf 68) (.leaf 229)) (.leaf 52))) (.leaf 105)) (.leaf 207))) (.leaf 228)) (.leaf 230)) (.leaf 279))) (.pivot 9 (.pivot 10 (.pivot 3 (.leaf 90) (.pivot 11 (.pivot 22 (.pivot 21 (.pivot 23 (.pivot 20 (.leaf 68) (.leaf 49)) (.leaf 99)) (.leaf 227)) (.leaf 199)) (.leaf 151))) (.leaf 226)) (.leaf 296)))) (.pivot 21 (.pivot 9 (.pivot 22 (.pivot 10 (.pivot 11 (.pivot 2 (.leaf 6) (.pivot 20 (.pivot 23 (.leaf 68) (.pivot 3 (.leaf 90) (.leaf 114))) (.leaf 16))) (.pivot 3 (.leaf 90) (.leaf 159))) (.leaf 129)) (.leaf 155)) (.leaf 130)) (.leaf 156)))) (.pivot 14 (.pivot 16 (.pivot 15 (.pivot 9 (.pivot 19 (.pivot 20 (.leaf 41) (.leaf 67)) (.pivot 10 (.pivot 3 (.leaf 173) (.pivot 17 (.pivot 2 (.leaf 170) (.pivot 11 (.pivot 20 (.pivot 21 (.pivot 22 (.pivot 23 (.leaf 72) (.leaf 262)) (.leaf 261)) (.leaf 263)) (.leaf 67)) (.pivot 23 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 72) (.leaf 221)) (.leaf 222)) (.leaf 67)) (.leaf 161)))) (.leaf 264))) (.pivot 3 (.leaf 173) (.pivot 17 (.pivot 20 (.pivot 2 (.leaf 170) (.pivot 23 (.pivot 21 (.pivot 22 (.leaf 72) (.leaf 224)) (.leaf 223)) (.leaf 220))) (.leaf 67)) (.leaf 264))))) (.pivot 17 (.pivot 20 (.pivot 19 (.pivot 2 (.leaf 94) (.pivot 23 (.pivot 10 (.leaf 38) (.pivot 11 (.leaf 35) (.pivot 21 (.pivot 22 (.leaf 72) (.leaf 261)) (.leaf 263)))) (.leaf 298))) (.pivot 21 (.pivot 23 (.pivot 22 (.leaf 72) (.leaf 261)) (.leaf 298)) (.leaf 263))) (.leaf 67)) (.leaf 171))) (.leaf 50)) (.leaf 47)) (.leaf 88))) (.leaf 1)) 3 274496 (by decide +kernel)
theorem forces_008787 : MaskForcesClause (m := 24) fixedMasks 1 274498 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 19 (.pivot 8 (.pivot 9 (.pivot 14 (.pivot 11 (.pivot 3 (.pivot 20 (.leaf 21) (.pivot 10 (.pivot 23 (.leaf 81) (.pivot 22 (.leaf 268) (.pivot 16 (.pivot 17 (.pivot 15 (.leaf 43) (.pivot 21 (.leaf 269) (.leaf 207))) (.leaf 71)) (.leaf 199)))) (.leaf 125))) (.pivot 10 (.pivot 20 (.leaf 21) (.leaf 309)) (.pivot 23 (.leaf 81) (.leaf 290)))) (.pivot 3 (.pivot 16 (.pivot 15 (.pivot 23 (.leaf 270) (.leaf 161)) (.leaf 228)) (.leaf 151)) (.leaf 294))) (.pivot 11 (.pivot 10 (.pivot 20 (.leaf 21) (.leaf 118)) (.leaf 129)) (.pivot 3 (.pivot 21 (.leaf 269) (.leaf 120)) (.leaf 136)))) (.pivot 14 (.pivot 2 (.pivot 3 (.pivot 20 (.leaf 21) (.leaf 121)) (.leaf 285)) (.leaf 214)) (.leaf 130))) (.pivot 9 (.pivot 14 (.pivot 16 (.pivot 15 (.pivot 3 (.pivot 20 (.leaf 41) (.leaf 67)) (.pivot 17 (.pivot 20 (.leaf 41) (.leaf 67)) (.leaf 264))) (.leaf 50)) (.leaf 47)) (.leaf 88)) (.pivot 14 (.pivot 16 (.pivot 17 (.pivot 15 (.pivot 20 (.pivot 23 (.pivot 2 (.pivot 21 (.pivot 11 (.leaf 35) (.pivot 22 (.leaf 72) (.leaf 261))) (.leaf 263)) (.leaf 23)) (.leaf 298)) (.leaf 67)) (.leaf 50)) (.leaf 171)) (.leaf 47)) (.leaf 88)))) (.pivot 14 (.pivot 2 (.pivot 8 (.pivot 11 (.pivot 9 (.pivot 16 (.pivot 15 (.pivot 10 (.pivot 17 (.leaf 43) (.pivot 3 (.pivot 23 (.pivot 5 (.pivot 4 (.leaf 42) (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 68) (.leaf 276)) (.leaf 97)) (.leaf 60))) (.leaf 267)) (.leaf 71)) (.leaf 292))) (.pivot 17 (.pivot 20 (.pivot 5 (.pivot 3 (.pivot 4 (.leaf 144) (.leaf 271)) (.pivot 23 (.pivot 22 (.pivot 21 (.leaf 72) (.leaf 291)) (.leaf 224)) (.leaf 290))) (.leaf 272)) (.leaf 125)) (.pivot 3 (.pivot 5 (.pivot 20 (.pivot 23 (.pivot 4 (.pivot 21 (.pivot 22 (.leaf 140) (.leaf 224)) (.leaf 97)) (.leaf 271)) (.leaf 71)) (.leaf 125)) (.leaf 267)) (.leaf 288)))) (.pivot 3 (.pivot 5 (.pivot 20 (.pivot 21 (.pivot 23 (.pivot 4 (.pivot 10 (.leaf 42) (.pivot 22 (.leaf 140) (.leaf 224))) (.pivot 10 (.pivot 22 (.leaf 68) (.leaf 276)) (.leaf 271))) (.leaf 105)) (.leaf 207)) (.leaf 52)) (.leaf 277)) (.leaf 289))) (.pivot 10 (.pivot 22 (.pivot 3 (.pivot 5 (.pivot 4 (.leaf 42) (.leaf 273)) (.leaf 152)) (.pivot 23 (.pivot 20 (.pivot 21 (.leaf 68) (.leaf 291)) (.leaf 49)) (.leaf 293))) (.leaf 199)) (.leaf 226))) (.pivot 20 (.pivot 23 (.pivot 5 (.pivot 21 (.pivot 16 (.pivot 3 (.pivot 4 (.pivot 15 (.pivot 17 (.leaf 144) (.leaf 280)) (.leaf 279)) (.pivot 17 (.pivot 22 (.pivot 15 (.leaf 72) (.leaf 279)) (.leaf 276)) (.leaf 278))) (.leaf 285)) (.pivot 22 (.pivot 3 (.pivot 4 (.leaf 140) (.leaf 273)) (.leaf 285)) (.leaf 199))) (.leaf 283)) (.leaf 281)) (.leaf 298)) (.leaf 121))) (.pivot 23 (.pivot 20 (.pivot 16 (.pivot 21 (.pivot 5 (.pivot 3 (.pivot 4 (.pivot 15 (.pivot 17 (.leaf 144) (.leaf 232)) (.leaf 228)) (.leaf 275)) (.leaf 294)) (.leaf 160)) (.leaf 222)) (.leaf 151)) (.pivot 3 (.pivot 16 (.pivot 15 (.pivot 5 (.pivot 4 (.pivot 17 (.leaf 144) (.leaf 232)) (.leaf 60)) (.leaf 160)) (.leaf 52)) (.leaf 49)) (.leaf 243))) (.leaf 161))) (.pivot 16 (.pivot 15 (.pivot 17 (.pivot 3 (.pivot 4 (.pivot 5 (.leaf 144) (.pivot 9 (.pivot 21 (.pivot 10 (.pivot 23 (.pivot 20 (.pivot 22 (.leaf 72) (.leaf 261)) (.leaf 67)) (.leaf 132)) (.leaf 272)) (.leaf 263)) (.leaf 87))) (.leaf 55)) (.leaf 86)) (.pivot 9 (.pivot 3 (.pivot 4 (.pivot 23 (.pivot 21 (.pivot 5 (.pivot 20 (.pivot 22 (.leaf 140) (.leaf 261)) (.leaf 67)) (.leaf 267)) (.leaf 97)) (.leaf 71)) (.leaf 55)) (.leaf 86)) (.leaf 171))) (.leaf 50)) (.leaf 47))) (.pivot 16 (.pivot 9 (.pivot 15 (.pivot 3 (.pivot 10 (.pivot 21 (.pivot 8 (.pivot 11 (.pivot 17 (.leaf 43) (.pivot 22 (.pivot 23 (.pivot 20 (.leaf 68) (.leaf 94)) (.leaf 71)) (.leaf 95))) (.pivot 23 (.pivot 17 (.pivot 4 (.pivot 20 (.pivot 22 (.leaf 72) (.leaf 188)) (.leaf 94)) (.leaf 275)) (.leaf 232)) (.leaf 161))) (.leaf 23)) (.leaf 187)) (.leaf 149)) (.pivot 17 (.pivot 10 (.pivot 11 (.pivot 8 (.leaf 43) (.leaf 23)) (.leaf 150)) (.leaf 149)) (.leaf 46))) (.leaf 36)) (.leaf 214)) (.leaf 45))) (.pivot 2 (.pivot 8 (.pivot 21 (.pivot 3 (.pivot 22 (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 20 (.pivot 4 (.pivot 5 (.leaf 42) (.pivot 23 (.leaf 68) (.leaf 132))) (.leaf 66)) (.leaf 16)) (.pivot 15 (.pivot 4 (.pivot 23 (.pivot 20 (.pivot 5 (.leaf 140) (.leaf 160)) (.leaf 16)) (.leaf 161)) (.leaf 66)) (.leaf 164))) (.leaf 129)) (.leaf 130)) (.leaf 155)) (.leaf 136)) (.leaf 156)) (.leaf 88)) (.leaf 15)))) (.leaf 1)) 1 274498 (by decide +kernel)

#print axioms forces_004803
#print axioms forces_007788
#print axioms forces_008242
#print axioms forces_008520
#print axioms forces_008787

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008519 : MaskForcesClause (m := 24) fixedMasks 1 274496 := by
  exact mask_tree_join 1 forces_008520 forces_008787
theorem forces_008241 : MaskForcesClause (m := 24) fixedMasks 1 266304 := by
  exact mask_tree_join 13 forces_008242 forces_008519
theorem forces_007787 : MaskForcesClause (m := 24) fixedMasks 1 4160 := by
  exact mask_tree_join 18 forces_007788 forces_008241
theorem forces_009160 : MaskForcesClause (m := 24) fixedMasks 0 4161 := by
  exact ColourTree.checkMasks_sound (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 14 (.pivot 7 (.pivot 8 (.pivot 1 (.pivot 2 (.leaf 6) (.pivot 3 (.leaf 90) (.pivot 9 (.leaf 184) (.leaf 27)))) (.pivot 21 (.leaf 111) (.pivot 22 (.leaf 109) (.pivot 9 (.leaf 184) (.pivot 17 (.pivot 20 (.leaf 16) (.pivot 23 (.leaf 78) (.pivot 16 (.leaf 18) (.leaf 282)))) (.leaf 280)))))) (.pivot 2 (.pivot 1 (.leaf 15) (.pivot 9 (.leaf 184) (.pivot 17 (.pivot 16 (.pivot 3 (.pivot 11 (.leaf 82) (.pivot 15 (.pivot 20 (.leaf 16) (.pivot 21 (.leaf 97) (.pivot 22 (.leaf 98) (.pivot 23 (.leaf 78) (.pivot 4 (.pivot 5 (.leaf 144) (.leaf 33)) (.leaf 13)))))) (.leaf 50))) (.leaf 27)) (.leaf 47)) (.leaf 171)))) (.leaf 266))) (.pivot 1 (.pivot 2 (.leaf 15) (.pivot 3 (.leaf 136) (.pivot 17 (.pivot 15 (.pivot 16 (.pivot 22 (.leaf 167) (.pivot 20 (.leaf 16) (.pivot 21 (.leaf 97) (.pivot 23 (.leaf 78) (.pivot 4 (.leaf 133) (.pivot 8 (.pivot 5 (.leaf 146) (.leaf 140)) (.leaf 13))))))) (.leaf 54)) (.leaf 89)) (.leaf 177)))) (.leaf 22))) (.pivot 7 (.pivot 8 (.pivot 9 (.pivot 2 (.pivot 1 (.leaf 6) (.pivot 11 (.pivot 23 (.leaf 73) (.pivot 21 (.leaf 111) (.pivot 20 (.leaf 21) (.pivot 22 (.leaf 109) (.pivot 10 (.pivot 17 (.leaf 82) (.pivot 3 (.pivot 5 (.pivot 4 (.leaf 42) (.leaf 56)) (.leaf 128)) (.leaf 117))) (.leaf 129)))))) (.pivot 21 (.leaf 111) (.leaf 120)))) (.leaf 10)) (.leaf 130)) (.leaf 88)) (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 17 (.leaf 46) (.pivot 9 (.pivot 4 (.pivot 5 (.pivot 20 (.leaf 60) (.pivot 21 (.leaf 187) (.pivot 23 (.leaf 132) (.pivot 22 (.leaf 188) (.pivot 11 (.pivot 8 (.pivot 10 (.leaf 42) (.leaf 129)) (.leaf 88)) (.leaf 120)))))) (.leaf 139)) (.leaf 56)) (.leaf 130))) (.leaf 117)) (.leaf 10)) (.leaf 22)))) (.pivot 7 (.pivot 2 (.pivot 1 (.pivot 14 (.leaf 15) (.pivot 3 (.pivot 8 (.leaf 6) (.leaf 88)) (.leaf 117))) (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 22 (.leaf 109) (.pivot 10 (.leaf 179) (.leaf 224))) (.pivot 16 (.leaf 18) (.leaf 151))) (.pivot 11 (.pivot 9 (.pivot 21 (.leaf 111) (.leaf 158)) (.leaf 130)) (.pivot 3 (.pivot 21 (.leaf 111) (.leaf 120)) (.leaf 29)))) (.pivot 14 (.pivot 11 (.pivot 9 (.leaf 184) (.pivot 16 (.pivot 21 (.leaf 168) (.leaf 312)) (.leaf 47))) (.pivot 16 (.pivot 21 (.leaf 168) (.leaf 222)) (.leaf 47))) (.leaf 88)))) (.pivot 1 (.pivot 14 (.pivot 3 (.leaf 136) (.pivot 8 (.pivot 9 (.leaf 184) (.leaf 27)) (.leaf 266))) (.leaf 10)) (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 184) (.leaf 64)) (.leaf 266)) (.leaf 10)))) (.leaf 2))) (.pivot 19 (.pivot 2 (.pivot 14 (.pivot 1 (.leaf 15) (.pivot 8 (.pivot 20 (.leaf 16) (.pivot 7 (.pivot 9 (.leaf 184) (.leaf 121)) (.leaf 22))) (.pivot 3 (.pivot 20 (.leaf 16) (.leaf 67)) (.leaf 331)))) (.pivot 8 (.pivot 3 (.pivot 7 (.pivot 1 (.leaf 6) (.pivot 20 (.leaf 21) (.leaf 118))) (.pivot 1 (.pivot 17 (.leaf 46) (.pivot 9 (.pivot 20 (.leaf 94) (.leaf 118)) (.leaf 130))) (.leaf 22))) (.leaf 117)) (.leaf 88))) (.pivot 9 (.pivot 14 (.pivot 7 (.leaf 184) (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 136) (.pivot 8 (.pivot 17 (.pivot 20 (.leaf 16) (.leaf 65)) (.leaf 177)) (.leaf 266))) (.leaf 89)) (.leaf 22))) (.leaf 10)) (.leaf 64))) (.pivot 2 (.pivot 8 (.pivot 7 (.pivot 1 (.leaf 6) (.leaf 4)) (.leaf 2)) (.pivot 7 (.pivot 1 (.pivot 14 (.leaf 15) (.leaf 88)) (.leaf 4)) (.leaf 2))) (.pivot 7 (.pivot 9 (.pivot 1 (.pivot 14 (.leaf 184) (.leaf 10)) (.leaf 4)) (.leaf 64)) (.leaf 2))))) (.pivot 7 (.pivot 1 (.pivot 18 (.pivot 19 (.pivot 2 (.pivot 8 (.leaf 6) (.pivot 9 (.leaf 170) (.pivot 11 (.pivot 3 (.leaf 189) (.leaf 27)) (.pivot 14 (.pivot 3 (.pivot 4 (.pivot 5 (.pivot 10 (.leaf 169) (.pivot 16 (.pivot 15 (.pivot 17 (.leaf 144) (.leaf 171)) (.leaf 50)) (.leaf 47))) (.leaf 33)) (.leaf 13)) (.leaf 27)) (.leaf 88))))) (.pivot 8 (.pivot 9 (.pivot 3 (.leaf 90) (.pivot 11 (.pivot 10 (.pivot 17 (.pivot 20 (.leaf 21) (.pivot 15 (.pivot 14 (.pivot 4 (.leaf 20) (.pivot 16 (.leaf 43) (.leaf 17))) (.leaf 10)) (.leaf 89))) (.leaf 177)) (.leaf 24)) (.leaf 29))) (.leaf 64)) (.leaf 266))) (.pivot 2 (.pivot 14 (.pivot 11 (.pivot 8 (.leaf 6) (.pivot 15 (.leaf 314) (.leaf 50))) (.pivot 3 (.pivot 8 (.leaf 6) (.pivot 15 (.pivot 10 (.leaf 259) (.pivot 16 (.pivot 17 (.pivot 4 (.pivot 5 (.leaf 144) (.leaf 34)) (.leaf 13)) (.leaf 232)) (.leaf 47))) (.leaf 50))) (.leaf 29))) (.pivot 3 (.pivot 9 (.leaf 170) (.leaf 130)) (.leaf 117))) (.pivot 14 (.pivot 15 (.pivot 17 (.pivot 16 (.pivot 10 (.pivot 3 (.leaf 305) (.pivot 11 (.pivot 8 (.pivot 9 (.leaf 43) (.leaf 27)) (.leaf 266)) (.leaf 29))) (.leaf 24)) (.leaf 54)) (.pivot 3 (.pivot 9 (.leaf 173) (.leaf 64)) (.leaf 177))) (.leaf 89)) (.leaf 10)))) (.pivot 2 (.pivot 8 (.leaf 6) (.pivot 14 (.pivot 3 (.pivot 9 (.leaf 170) (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 4 (.pivot 5 (.leaf 144) (.leaf 33)) (.leaf 13)) (.leaf 171)) (.leaf 47)) (.leaf 50))) (.leaf 331)) (.leaf 88))) (.pivot 14 (.pivot 8 (.pivot 9 (.pivot 19 (.pivot 3 (.leaf 90) (.pivot 20 (.leaf 21) (.leaf 65))) (.pivot 3 (.leaf 90) (.pivot 16 (.pivot 15 (.pivot 17 (.pivot 10 (.pivot 11 (.leaf 43) (.leaf 29)) (.leaf 24)) (.leaf 177)) (.leaf 89)) (.leaf 54)))) (.leaf 64)) (.leaf 266)) (.leaf 10)))) (.leaf 0)) (.leaf 1))) 0 4161 (by decide +kernel)
theorem forces_007786 : MaskForcesClause (m := 24) fixedMasks 0 4160 := by
  exact mask_tree_join 0 forces_007787 forces_009160

#print axioms forces_008519
#print axioms forces_008241
#print axioms forces_007787
#print axioms forces_009160
#print axioms forces_007786

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_004802 : MaskForcesClause (m := 24) fixedMasks 0 4096 := by
  exact mask_tree_join 6 forces_004803 forces_007786
theorem forces_000000 : MaskForcesClause (m := 24) fixedMasks 0 0 := by
  exact mask_tree_join 12 forces_000001 forces_004802

#print axioms forces_004802
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1936, 1936, 2016, 2016, 1536, 1920, 1920, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 164, 168, 196, 200, 257, 258, 292, 296, 324, 328, 529, 530, 548, 552, 580, 584, 1041, 1042, 1060, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[17, 514, 528, 1026, 1040], [130], [129], [513, 514, 528], [257]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12291, ⟨[(0,4), (1,4), (0,7), (1,7)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨12480, ⟨[(0,4), (1,4), (0,8), (1,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨528576, ⟨[(0,4), (1,4), (0,8), (1,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨270528, ⟨[(0,4), (1,4), (0,8), (1,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨786435, ⟨[(0,4), (1,4), (0,7), (1,7)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨786624, ⟨[(0,4), (1,4), (0,8), (1,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨390, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12677, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨270725, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨786821, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨20485, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨286725, ⟨[(0,4), (1,4), (0,7), (2,7), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨270737, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨337, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨286737, ⟨[(0,4), (1,4), (0,7), (2,7), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨24582, ⟨[(1,7), (2,7), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1597440, ⟨[(1,9), (2,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨69649, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨74112, ⟨[(1,8), (2,8), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨20678, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨402, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1573248, ⟨[(1,8), (2,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨195, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨12614, ⟨[(0,4), (1,4), (1,7), (2,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1093, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1105, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨17481, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨585, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨18521, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨2121, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨16977, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨50273, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51281, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨609, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨2145, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1607808, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨45062, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1605857, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1574016, ⟨[(1,8), (2,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1573073, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573065, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1573504, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3900, ⟨[(2,5,7), (3,5,7), (2,6,7), (3,6,7), (2,5,8), (3,5,8), (2,6,8), (3,6,8)], [164]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨249600, ⟨[(2,5,8), (3,5,8), (2,6,8), (3,6,8), (2,5,9), (3,5,9), (2,6,9), (3,6,9)], [292]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573187, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨73734, ⟨[(1,7), (2,7), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨139278, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨69952, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨336192, ⟨[(0,4), (1,4), (0,8), (2,8), (1,9), (2,9)], [257]⟩⟩,
  .edge ⟨1646592, ⟨[(1,9), (2,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨37184, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨303424, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (2,8), (1,9), (3,9)], [257]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1613824, ⟨[(2,5), (3,5), (1,9), (3,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨24773, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨69637, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨786770, ⟨[(0,4), (1,4), (1,7), (2,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨135185, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨14481, ⟨[(0,4), (1,4), (2,6), (3,6), (0,7), (2,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨12933, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨13445, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572882, ⟨[(1,7), (2,7), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨139473, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2129, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨73925, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨581, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1310725, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨544786, ⟨[(0,4), (1,4), (1,7), (2,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1311040, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15732480, ⟨[(2,5,8), (3,5,8), (2,6,8), (3,6,8), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [292]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4329477, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2232325, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨8785920, ⟨[(0,9), (3,9), (0,10), (3,10)], [513, 514, 528]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15974400, ⟨[(2,5,9), (3,5,9), (2,6,9), (3,6,9), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [548]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8661120, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4208773, ⟨[(0,4), (1,4), (2,6), (3,6), (0,7), (2,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2111621, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨145536, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1576965, ⟨[(0,4), (1,4), (0,7), (2,7), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨9052160, ⟨[(1,9), (3,9), (1,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨4333765, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2236613, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8915072, ⟨[(1,8), (3,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨141440, ⟨[(1,8), (3,8), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1573061, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨335877, ⟨[(0,4), (1,4), (0,7), (2,7), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨41157, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨528714, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨529250, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨20800, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36869, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨394, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨930, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨545152, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1712136, ⟨[(2,5), (3,5), (1,9), (3,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨1572870, ⟨[(1,7), (2,7), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4333574, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2236422, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2760704, ⟨[(1,9), (3,9), (1,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨4857868, ⟨[(2,5), (3,5), (1,9), (3,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨8986636, ⟨[(2,5), (3,5), (1,9), (2,9), (1,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨8915011, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨141379, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4456453, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2359301, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8650765, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8953856, ⟨[(1,9), (3,9), (1,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨594304, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨561536, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨660352, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4465024, ⟨[(0,4), (1,4), (1,8), (2,8), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4981120, ⟨[(0,4), (1,4), (1,8), (2,8), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2367872, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2883968, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34885, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨8937480, ⟨[(2,5), (3,5), (1,9), (2,9), (1,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨45440, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1319296, ⟨[(0,4), (1,4), (1,8), (2,8), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨20489, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1331200, ⟨[(0,9), (2,9), (0,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨143752, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2119744, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1311296, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1343521, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1310729, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1310737, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1311808, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1345600, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨8659336, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2117665, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21568, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨21056, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨25155, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8912930, ⟨[(1,7), (3,7), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨24594, ⟨[(1,7), (2,7), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨25667, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4218914, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨24586, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13473, ⟨[(0,4), (1,4), (2,6), (3,6), (0,7), (3,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨144512, ⟨[(0,4), (1,4), (2,6), (3,6), (1,8), (2,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨135201, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15728700, ⟨[(2,5,7), (3,5,7), (2,6,7), (3,6,7), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [164]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8659840, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8660096, ⟨[(0,4), (1,4), (2,6), (3,6), (1,8), (2,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8650785, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨245820, ⟨[(2,5,7), (3,5,7), (2,6,7), (3,6,7), (2,5,9), (3,5,9), (2,6,9), (3,6,9)], [164]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12681, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨57378, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨270729, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨271265, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨787526, ⟨[(0,4), (1,4), (1,7), (2,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨788558, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨71744, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨593954, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (3,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨544778, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨544774, ⟨[(0,4), (1,4), (1,7), (2,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4476928, ⟨[(0,9), (2,9), (0,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨2379776, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨4739072, ⟨[(0,4), (1,4), (0,9), (2,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨2641920, ⟨[(0,4), (1,4), (2,5), (3,5), (0,9), (2,9), (1,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨22600, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨14434, ⟨[(0,4), (1,4), (1,7), (3,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8652864, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨287808, ⟨[(0,4), (1,4), (0,8), (2,8), (1,9), (2,9)], [257]⟩⟩,
  .edge ⟨287296, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (3,8), (1,9), (2,9)], [257]⟩⟩,
  .edge ⟨321600, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (3,8), (1,9), (2,9)], [257]⟩⟩,
  .edge ⟨70019, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨37251, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4481024, ⟨[(0,4), (1,4), (1,9), (2,9), (0,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨2383872, ⟨[(0,4), (1,4), (2,5), (3,5), (1,9), (2,9), (0,10), (3,10)], [513, 514, 528]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1170, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨646, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨136000, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨8651269, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨650, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1343714, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1310930, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1310922, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨135181, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨135685, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨25728, ⟨[(1,8), (2,8), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨545920, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2117858, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨20690, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨20682, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨25216, ⟨[(2,5), (3,5), (1,8), (3,8), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1446400, ⟨[(2,5), (3,5), (0,9), (3,9), (0,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨1311265, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2621446, ⟨[(2,5), (3,5), (1,7), (2,7), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4718598, ⟨[(1,7), (2,7), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2190, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨69897, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨36873, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨135177, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4456465, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4456713, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2359569, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2359305, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8651033, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8650761, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4526080, ⟨[(0,9), (2,9), (0,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨4493568, ⟨[(2,5), (3,5), (0,9), (3,9), (0,10), (2,10)], [513, 514, 528]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4592384, ⟨[(2,5), (3,5), (0,9), (3,9), (0,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨8651537, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨37137, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨70433, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2429184, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨36897, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2396160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨4457249, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359329, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8721152, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨402240, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (2,8), (1,9), (3,9)], [257]⟩⟩,
  .edge ⟨2111558, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨13382, ⟨[(0,4), (1,4), (1,7), (2,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨12870, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2099334, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨69830, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37062, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨2232518, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨8919104, ⟨[(0,4), (1,4), (0,8), (3,8), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨8918092, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (2,8), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4724812, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (3,8), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2627648, ⟨[(0,4), (1,4), (0,8), (3,8), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2626628, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (2,8), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4723776, ⟨[(0,4), (1,4), (0,8), (2,8), (1,10), (2,10)], [257]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4788224, ⟨[(0,4), (1,4), (0,9), (2,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨70720, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨2691076, ⟨[(0,4), (1,4), (2,5), (3,5), (0,9), (2,9), (1,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨38976, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨4755460, ⟨[(0,4), (1,4), (2,5), (3,5), (0,9), (3,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨37956, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2658304, ⟨[(0,4), (1,4), (0,9), (3,9), (1,10), (3,10)], [513, 514, 528]⟩⟩,
  .edge ⟨137280, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨136268, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨4466828, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (3,8), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4465792, ⟨[(0,4), (1,4), (1,8), (2,8), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨80012, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (3,8), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨78976, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨47232, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨46212, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2369664, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2368644, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1575048, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1579080, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (3,8), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1578048, ⟨[(0,4), (1,4), (0,8), (2,8), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨336960, ⟨[(0,4), (1,4), (0,8), (2,8), (1,9), (2,9)], [257]⟩⟩,
  .edge ⟨4530176, ⟨[(0,4), (1,4), (1,9), (2,9), (0,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨337996, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (3,8), (1,9), (2,9)], [257]⟩⟩,
  .edge ⟨2433028, ⟨[(0,4), (1,4), (2,5), (3,5), (1,9), (2,9), (0,10), (3,10)], [513, 514, 528]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4718789, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8913101, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2621637, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨788621, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨787589, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨12626, ⟨[(0,4), (1,4), (1,7), (2,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨546952, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (3,8), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4456646, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩
]

def witnesses040 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8650958, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨2359494, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1158, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1319458, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4456768, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨8651080, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2359616, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨401736, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (2,8), (1,9), (3,9)], [257]⟩⟩
]

def witnesses041 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨287040, ⟨[(0,4), (1,4), (0,8), (2,8), (1,9), (2,9)], [257]⟩⟩,
  .edge ⟨325, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨143394, ⟨[(0,4), (1,4), (1,7), (3,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4718976, ⟨[(1,8), (2,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2621824, ⟨[(2,5), (3,5), (1,8), (2,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8913288, ⟨[(2,5), (3,5), (1,8), (2,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨13394, ⟨[(0,4), (1,4), (1,7), (2,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨13410, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (3,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses042 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨77842, ⟨[(0,4), (1,4), (1,7), (2,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨45106, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (2,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨14418, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (2,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4464658, ⟨[(0,4), (1,4), (1,7), (2,7), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨45090, ⟨[(0,4), (1,4), (1,7), (3,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨143954, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (2,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨37440, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨135744, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses043 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12898, ⟨[(0,4), (1,4), (1,7), (3,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8458816, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨2359872, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8401490, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (2,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨12874, ⟨[(0,4), (1,4), (1,7), (3,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8913792, ⟨[(2,5), (3,5), (1,8), (2,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨787077, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨144458, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (3,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses044 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨45066, ⟨[(0,4), (1,4), (1,7), (3,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8401994, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (3,7), (0,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2367498, ⟨[(0,4), (1,4), (1,7), (3,7), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨143370, ⟨[(0,4), (1,4), (1,7), (3,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8466442, ⟨[(0,4), (1,4), (2,6), (3,6), (1,7), (3,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨14410, ⟨[(0,4), (1,4), (1,7), (3,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1311875, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨70212, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses045 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4457028, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨8651328, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨50338, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨8701059, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2376835, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4457603, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4743168, ⟨[(1,9), (2,9), (1,10), (2,10)], [513, 514, 528]⟩⟩,
  .edge ⟨2646016, ⟨[(2,5), (3,5), (1,9), (2,9), (1,10), (3,10)], [513, 514, 528]⟩⟩
]

def witnesses046 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17546, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨2638033, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4767969, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8929497, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1318922, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8683525, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4718915, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2621763, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses047 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8683718, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨34950, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨14497, ⟨[(0,4), (1,4), (0,7), (3,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨14473, ⟨[(0,4), (1,4), (0,7), (3,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨13457, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨12937, ⟨[(0,4), (1,4), (0,7), (3,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨1573955, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8671744, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513, 514, 528]⟩⟩
]

def witnesses048 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21025, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨4465284, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (3,8), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨593926, ⟨[(0,4), (1,4), (1,7), (2,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2368128, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨78468, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (3,8), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨45696, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8659584, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨144000, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses049 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12961, ⟨[(0,4), (1,4), (0,7), (3,7), (1,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨659974, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨329, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨74051, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨41283, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨29218, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨336452, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (3,8), (1,9), (2,9)], [257]⟩⟩,
  .edge ⟨4722705, ⟨[(0,4), (1,4), (0,7), (2,7), (1,10), (2,10)], [129]⟩⟩
]

def witnesses050 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4465442, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨144146, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8659730, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2367522, ⟨[(0,4), (1,4), (1,7), (3,7), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨2367762, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨4464906, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,10), (2,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨8658954, ⟨[(0,4), (1,4), (1,7), (3,7), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨78090, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (3,7), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def witnesses051 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨45330, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨270918, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,8), (3,8)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨595072, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨9175558, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,10), (3,10)], [17, 514, 528, 1026, 1040]⟩⟩,
  .edge ⟨561158, ⟨[(0,4), (1,4), (2,5), (3,5), (1,7), (2,7), (0,9), (3,9)], [17, 514, 528, 1026, 1040]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039 ++ witnesses040 ++ witnesses041 ++ witnesses042 ++ witnesses043 ++ witnesses044 ++ witnesses045 ++ witnesses046 ++ witnesses047 ++ witnesses048 ++ witnesses049 ++ witnesses050 ++ witnesses051

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BLCZAcbNAG-BACdbAAGPAAACAAIDAAAAAA2lAAjFAAMdAAAUAAORAAIUAAQTAACAAAenAAdHAAUhAABsAAWfAACyAAYjAAFiAAaVAAAwAAcXAAA6AABWAAC0AAiHAAhpAACCAAAqAAC0AA1RAAmdAACwAAoHAAKWAA0TAArfAABkAAthAABeAAvjAAFWAAxJAAAaAAzLAABCAAEgAAFUAAAMABsnABPFAA6dAAAUAA8fAACyABCjAA_HAAFiABBTAACAAAFaABEhAABsABGVAAAwABOHABJXAAA6ABLRAAIUABNTAAA2AABWAAJiABVdABSHAADqABUTAAEEAAFUABnXABYHAAA6ABmRABbfAABkABlVABehAABeABgjAAHQABiJAAAaABkLAABEAAEgAAIGAAAMABrRABqfAABkAAJ0AAAMACEFABvRAAIUABxTAACAACDHAB0XAAA6AB2VAAAwAB4jAAFiACCpAB7fAACyAB9dAAAUACBJACAhAAAiAABWAAAoAAAqAAC0ACcRACbTACYXACJdAACwACLHAAA2ACNJAAAaACPLAABCACXVACShAABeACUfAABkACWjAAFWAAEgAAFSACaHAAA2AAF6AAFUAAAMADtlAC2nACpFACiPAAAEACkTAACAACmDAAAIACodAAAUAAFwACxRACsPAAAEACuDAAAIACwdAACwAAAeACzPAAAEAC1DAAAIAAAMADKFAC5TAACAAC7dAAAUADJPAC-DAAAsADAfAACyADIHADDRAAIUADFjAAFiADHpAACCAAAgAAEQAAFwADedADNRAACwADPHAADqADZPADSDAAAsADYjADVTAAEEADXpAADsAAC8AABcADdDADcpAADsAAAqAAAMADsDADlRADiHAAKWADkpAACGAAAgADrpADoPAAAsADqTAADyAAFwAAAgAAAeAEvnADwPAAAEAECFAD5DAD0dAAAUAD2RAAIUAD4TAACAAAFwAD7dAAAUAEBHAD-RAAIUAEATAAA2AAFwAAEQAEoDAETRAEGdAACwAEMXAEJhAABeAELrAAG8AAFQAESTAEPhAABeAERrAAJwAAFQAAFwAEfdAEaXAEXHAAA6AEZrAADwAADeAEcTAAEEAEerAAE8AADeAEjXAEihAAEuAAAkAEntAEmVAAHAAAFmAADaAEudAErHAADqAEtRAACwAAAMAAAeAFtdAFOPAEzDAAAsAE1FAAAUAE3HAADqAFNjAE6TAAEEAE8JAABwAE-LAAEWAFMpAFLrAFKvAFJtAFEXAADwAFGRAACwAFIVAAECAABUAAF4AAEIAAF2AAB4AABcAFQRAACwAFSTAAEEAFUFAAAUAFsDAFZXAFYrAADwAADeAFrvAFqrAFppAFotAFfVAAECAFnjAFiHAADqAFkLAAEAAFmJAABwAABUAACkAADaAAAqAADeAACSAAAMAGJPAFwDAAAsAGIFAGHHAF0jAAFiAF2fAACyAF4hAABsAGGtAGFpAGErAGDvAGCJAF_RAAAaAGBLAAEYAAEkAAEKAACcAADCAAAgAAFOAAEQAAAeAGnRAGMFAAIUAGmDAGlTAGQjAAFWAGShAABeAGUHAAA2AGkXAGXfAABkAGjpAGirAGhtAGgvAGdJAAAaAGfLAABCAAEgAACcAADEAADCAAAgAACkAAFwAAAeAG3DAG2rAG1tAG0TAGtjAAIwAGzpAGyvAGxhAAI0AAAkAACcAAAgAAFwAADaAADeAG9FAG8HAG7TAAA2AAFwAAC0AAAMAVWlARBbAM2DAHDPAAACALXnAHodAHHFAAAeAHJRAACwAHLrAAE4AHNHAAEQAHPtAAE2AHRTAAEEAHTVAAECAHfXAHWfAAFIAHYJAACEAHavAAFCAHcpAAAgAHeLAAFAAAEYAHhpAAAgAHjJAACEAHnLAHmvAAEIAACIAABUAIUFAHrhAABaAHtTAAGsAHvfAABIAH5HAHyjAABcAH0VAAEqAH2XAAEsAH4RAAAuAABWAH7VAAEqAH9rAAF2AH_RAAAuAILXAICvAAFCAIEjAAHQAIGJAAImAIIpAAC8AIKtAAF4AACQAITjAIOtAAC-AIQvAACOAISpAAC8AACIAABWAI-RAIXhAABeAIZfAABkAIrjAIcTAAFWAIeHAACsAIgJAABuAIivAACOAIkrAADCAImLAAIWAIopAACGAIqtAAIKAAEYAItHAACsAIvJAABuAI9LAIyTAACuAI0rAAIOAI2VAAIgAI4vAAEIAI6pAACGAI8tAAIKAACQAAEgAJeXAJBvAAFCAJPpAJEHAAHmAJGhAABiAJIfAABoAJKLAAFAAJMJAAB4AJOjAAHQAAEgAJRhAAEuAJTrAAG8AJVLAAFAAJXHAAJMAJZJAAImAJbfAAHIAJdjAAHQAAEgAJ-TAJhpAADyAJjvAAJUAJlLAAIyAJnrAAI2AJvhAJqtAAGOAJsHAAI6AJuJAAIiAAEYAJxHAAI6AJ5JAJ0jAAIsAJ2tAAIoAJ4fAAIuAACQAJ7fAAIuAJ9jAAIwAAEgAKQhAKBVAAHEAKDtAAGOAKLHAKGvAAJKAKIpAABiAKKrAAJGAACIAKNLAAEwAKPJAAIiAABUAKmfAKTHAAJCAKVLAAIqAKXpAABoAKZrAAGeAKbvAADSAKhJAKeVAAIeAKgtAAIoAACIAKlVAKktAAHAAAEYAABUALGVAK3jAKqHAAJAAKsLAAIWAKupAAD6AKwvAACOAKyJAAIeAK0rAADCAK2tAAHAAAEYAK5pAAD6AK7LAAIgALDHAK-vAAJEALAtAAHAALCrAAJGAACQALFJAAIeAAEgALWjALJHAAJIALLvAACOALNLAAIWALVJALQpAAB4ALSrAADCALUtAAIoAACIAABUAABWAL9RALuTALbdAACwALdhAABeALfjAAFWALhfAABkALjpAACGALlvAAJUALnFAAAuALprAAIOALtXALstAAIKAACQAABGALwdAACwALyhAABeAL0fAABkAL6HAL3jAAIQAL5pAACGAABSAL8pAACGAABSAMHTAMAdAAEEAMCFAAGsAMEHAAI6AMGpAADyAAAqAMTdAMOXAMLHAAEQAMNrAADwAAIaAMQVAAECAMSpAADsAAAqAMdXAMWHAAJMAMYhAAEuAMafAAHIAMcvAAFCAAIcAMlHAMiVAMhvAAJEAACiAMkpAAJqAAAqAM1pAMoVAAD6AM0vAMztAMshAAGOAMujAACOAMyfAMxrAAGeAAIaAABWAAIYAACiAAAqAM4PAAACAOGRAM7dAACwAM9hAABeAM_fAABkANZTANCjAAFWANEpAACGANMnANHrAAIOANJvAAJUANLtAAIKAACQANYFANPvAAJUANXVANWXANTrAAIOANVtAAIKAACQAABGAABMAAC8AODnANqVANpHANejAAIQANgpAACGANoFANjvAAG4ANlrAAG-ANntAAHAAACQAAFUAAFaAOCHANtjAAIQAOBFAN4XANxvAAFCANzpAACGAN1rAAG8AN3tAAG6AACQAN6pAACGAN8rAAIOAN-tAAIKAOAvAAIMAACQAAFUAAFaAOFpAACGAABSAQanAOddAOKrAAE4AOMTAAEEAOOtAAE2AOQVAAECAOUXAOTHAAE-AAC0AOcFAOXpAAAgAObvAOaHAADkAAC0AACIAAAMAQZFAOwhAOhTAAJQAOjVAAHEAOvHAOmXAAEuAOotAAGOAOqrAAHGAOsvAADGAOupAABiAACIAAC0APEfAOzTAAIuAO1VAAHMAO3XAAHIAPDHAO6rAAGeAO8vAADSAPCJAO_pAABoAPBtAAHKAACIAAAoAAC0APeVAPJjAPIHAAHSAAC0APTTAPMpAADyAPOrAAG-APQvAAJUAPStAAHAAACQAPdHAPWpAAD6APYvAAG4AParAAG-APctAAHAAACQAAC0AP4TAPhjAAIwAP3HAPsXAPlvAAFCAPnpAADyAPprAAG8APrtAAG6AACQAP2JAPvpAADyAPxrAAI2APztAAJSAP1vAAJUAACQAAAoAAC0AQYHAQJXAP8jAAHQAP-vAAFCAQIJAQHLAQCpAAHmAQErAAG8AQGtAAG6AACQAAC2AAAoAQXjAQMvAACOAQWJAQVLAQQpAAC6AQSrAADCAQUtAADEAACIAAC2AAAoAABWAAC0AAAMAQkTAQddAAEEAQjFAQghAAJQAQipAADyAAAqAAAMARAFAQ_pAQodAADsAQqVAAD6AQ-HAQxXAQuhAAEuAQwvAAFCAAI8AQ9vAQ8JAQ7rAQ6tAQ3hAAGOAQ5LAAEYAAC2AAIYAAIaAAAoAACiAAC0AAAqAAAMATJnAREPAAAEASODARjdARIFAAE0ARKRAACwARUXARNrAADwARPpAADsARRvAAFCARThAAEuAAAkARWTAAEEARYtAAE2ARarAAE4ARcVAAECARepAADsARivARhjAACOAACkAACIASNTAR2FARnhAAJQAR1RARqfAABkARsjAAFWARupAACGARwvAAJUARyrAAF2AR0tAAF4AACQAAAkASGRAR5hAABeAR7jAAFWAR9fAABkAR_pAACGASBvAAJUASDrAAIOASFtAAIKAACQASMhASJXAAEuASLVAAHEAAFmAAAkAAFwASudASRRAACwASTTAAEEASbXASWrAADwASaFASZHAAE-AAC0AAAMAStFASeVAAECASgrAAE4ASitAAE2ASsHASrJASqjASnpAADsASpvAACOAACIAACkAAAoAAC0AAAMATIFATHTATCRASzfAABkAS1hAABeATBVAS4jAAFWAS6pAACGAS8tAAHAAS-rAAG-ATAvAAJUAACQAAFmATGVATFhAAHEAAAkAAFmAAFwAAAeAT_dATMRAACwAT8PATlDATQFAAAmATSTAAEEATUpAADsATaXATXHAAE-ATZjAAHQAAC6ATcVAAECATerAAE4ATkjAThvAACOATjtAAE2AACIAADCATnTAAEEATppAADsAT7FATuXATtfAAHIAABoAT6fATxVAAECATzrAAE4AT5jAT2tAAE2AT4vAACOAACIAADCAABoAAC8AT-pAADsAAAqAUzDAUqPAUNFAUETAAFUAUGfAAGyAUMpAUJRAAAMAULrAAIEAAJgAAAgAUppAUQRAACGAUSTAADyAUivAUVXAAFCAUXVAAD6AUZjAACOAUhrAUcfAAGeAUgtAUfhAAGOAABWAAJeAADCAUofAUlXAAD8AUnHAAFgAADkAADSAAAgAUuRAUtpAACGAAAgAUypAUxTAADyAAFwAAAgAVVpAU2RAACGAVSPAVRFAU6TAADyAVCfAU9XAAD8AU_VAAD6AVBrAAGeAAJgAVQvAVFjAACOAVPrAVOtAVJhAAGOAVLVAAD6AVNXAAFCAABWAAJeAADCAADSAAAeAVUTAADyAAFwAAAgAZibAYJDAWmFAV1nAVcPAAACAVedAAAeAVgfAABIAVihAABaAVojAVlHAABcAVnrAADAAAGIAVyHAVrVAAGqAVtXAAJMAVvTAAGsAVxRAAAuAABWAV0pAAC8AAD2AV3PAAACAV5RAAAuAWPHAV8TAAGsAV-VAAGqAWAXAAJMAWOpAWNtAWEjAABcAWMvAWHdAAAeAWJfAABIAWLhAABaAABWAACiAADcAAAqAWRTAAGsAWlpAWkrAWjvAWitAWXXAAGoAWZVAAGqAWbjAAC-AWddAAAeAWffAABIAWhhAABaAABWAADcAAGMAADgAAAqAXqnAWpPAAACAXPHAWsdAAEQAWufAAJCAWwjAAJIAW0hAWzvAAJKAAJsAW8LAW3XAAFAAW5TAAIyAW7vAAEIAAFYAXOpAXNvAXAXAAG2AXCJAAB4AXEVAAHoAXMrAXLtAXIRAACsAXKTAAI6AABWAADMAADOAAEeAACCAXZLAXWdAXTJAACEAXVrAAE8AADOAXYvAAEIAADQAXpvAXopAXnrAXedAAAgAXgfAABoAXiJAAB4AXkhAABiAXmjAACcAAEgAADOAACCAADQAXsPAAACAYIRAXxHAXwTAAI6AAI-AYHTAX0JAAH8AX2LAAIyAYGpAYFvAYErAYDXAX8dAACwAX-hAABeAYAfAABkAYCjAAFWAAEgAAH4AADOAADQAACCAAI-AAASAZhnAYMPAAACAZWFAYvVAYsHAYRdAAECAYTfAAHMAYVhAAHEAYXjAAHSAYZpAAHoAYrLAYqJAYjXAYerAAG8AYgtAAG6AYivAAG2AACQAYlrAAG-AYntAAHAAYpvAAG4AACQAAD4AAD0AYurAAG-AAGIAY3dAYyrAAE8AY2HAY1tAAE6AAJcAAGIAZVHAY8fAY7pAABoAAJOAZAhAY_pAABiAAJOAZEjAZDpAAC6AAJOAZULAZTJAZKXAZJpAAHmAAJOAZSpAZRrAZQtAZPvAAEYAAJYAAJcAAJaAAJOAAFSAAJWAAJiAZgrAZZdAAE8AZbfAAHOAZfVAZepAAHoAACCAAIGAADOAAAIAaKnAZlPAAAEAZ_FAZsDAZpdAAE0AZrrAAF2AAFQAZ0RAZvdAACwAZzVAZyrAAG-AAFQAAFmAZ-HAZ9rAZ4VAAG-AZ8tAZ7dAAE6AAFmAADaAADeAAC0AaFDAaERAaDdAACwAAAWAAAQAaJRAaIdAACwAAAWAAAMAbEPAbDDAaoFAaPdAAAmAanrAaSfAAGyAampAaVhAAGwAaltAakvAaZRAAAMAabjAAG0AajJAaeVAAFSAagTAAFUAaiXAAGuAABWAAAcAADSAAFOAAAgAAFQAbCdAarHAAFuAbBvAbArAa_pAawRAACwAa-tAa9hAa0TAAEEAa2XAADwAa4VAAECAa6JAAFsAa8LAAFqAABUAACoAADMAACCAADOAADQAAAWAAAIAbqRAblFAbIdAACwAbkpAbdvAbcrAbbtAbaTAbPhAABeAbRfAABkAbZDAbUjAAFWAbYVAbXXAACIAACkAAFmAAAIAAFwAAFOAAFQAbjDAbiTAbhjAAFWAACcAAFwAAAIAAAgAbpDAbodAACwAAAWAAAIAcaFAcZrAcIvAcHpAcGtAb_dAbyTAAEEAb0XAADwAb-DAb3VAAECAb9HAb8JAb7LAAEYAAEoAAAYAAEmAAAIAcFDAcETAcDhAAI0AAAkAAFwAAAIAADaAAAqAcYHAcXTAcWtAcVpAcUXAcPdAADwAcTVAcSfAAHIAADSAAEcAACSAAAqAADaAAEaAAD-AADeAAAQAwVBAoolAlVbAhiPAdPFAciDAAAAAckRAAAOAcmdAAAUAcoTAAB0Ac8XAcrrAACWActHAAJ4AcvVAAB2AcxtAACUAczfAACyAc1jAACYAc3hAABsAc5pAACCAc7vAACSAACQAc-VAAB2AdAhAABsAdCfAACyAdOjAdFHAAFiAdHrAACMAdJtAACKAdLpAACCAdNvAACOAACIAABWAeBRAdSHAAEiAd0nAdVdAAC4AdXJAAAYAdZfAADWAdbhAAAkAdhTAdeLAAEoAdgjAADYAAEgAdjrAADeAdltAADaAdtjAdovAACOAdqpAAAqAdsLAAEWAAEYAdvpAAAqAdzvAdyLAAEeAAEgAACQAd2DAAAAAd4JAAAYAd-LAd7TAAEoAd9rAADeAAF2AeAtAADaAAF4AerdAeEDAAAAAeonAeHrAAE4AeJtAAE2AeLpAAAgAebvAeOHAADkAeQVAAEcAeSTAAFwAeUXAACSAeWjAACOAeYJAAAcAeaLAAEeAABUAedVAAFmAefTAAFwAenXAeiHAADqAekJAAAcAemLAAJ2AAEYAACIAeqrAAE4AAF2AetDAAAAAg_nAe8jAexXAACYAezTAAKQAe1VAAEUAe3HAAGAAe5JAABwAe7LAAEWAABUAfgfAe_pAABoAfBXAAHcAfDrAAGeAfRVAfGhAAHaAfIvAADSAfKLAAESAfMJAAJ6AfOHAAF-AfQtAAHWAAEYAfTTAAKMAfdtAfWhAAGOAfYJAAGCAfaHAAF-AfcLAAGcAABUAffvAADSAACIAgUhAfjVAAHaAfltAAGOAfzXAfoHAAJ4AfqvAACSAfsJAAAiAfuLAAJ2AfwpAABiAfyrAAHgAAEYAgBTAf2pAABSAf4HAAJ8Af6LAAKSAf8JAAAiAf-rAAKIAgAvAAKOAAEYAgDpAABiAgLrAgGHAAGIAgILAAGiAgKJAAAiAABUAgTvAgOHAAGMAgQJAAAiAgSLAAEeAABUAACIAgeXAgXvAACSAgZHAAJ4AgbJAAByAgdLAAJ2AAEgAguTAghLAAKSAgjHAAJ8AgtJAgmpAABSAgotAAGCAgqvAAKOAgsrAAKIAACQAAEgAg-VAgxJAAJ6AgzLAAESAg9HAg2pAABMAg4vAAEcAg6rAAGIAg8tAAHWAACQAAEgAABWAhFLAhCjAAEWAhErAAGiAAF2AhRjAhIXAACYAhKHAAGAAhMJAABwAhOTAAKQAhQVAAEUAABUAhVHAhUrAAGIAAF2AhZJAhYtAAGCAAF4AhhrAhcfAAGeAhghAhftAAGOAAF4AAEgAAF2AhkDAAAAAisFAhndAAAUAh_HAhqjAAFiAhshAABsAhufAACyAhwpAACCAhyvAADQAh4nAh1rAADOAh3tAADMAACQAh-RAh7rAADOAh9tAADMAACQAAAqAiVnAiChAABsAiEfAACyAiIjAiHTAAFkAAFaAiKpAACCAiURAiNtAADMAiPrAADOAiTvAiSTAAFYAAFaAACQAAC0AirRAiYhAABsAiapAACCAicfAACyAiqTAifjAAFkAihvAAFYAipVAioXAilrAADOAintAADMAACQAABGAABMAABSAAC0Ak4nAjBdAiwrAAE4AiytAAE2Ai0HAADqAi2pAAAgAjATAi5JAAAcAi7vAAKAAi_RAi-LAAKCAAEYAAAMAAFUAjhHAjEfAAF-AjGjAAGAAjgRAjJhAAF8AjTJAjMtAAGCAjOrAAGGAjQvAAGKAjSpAAD2AACQAjfVAjWrAAGIAjeXAjZvAAGMAjbpAAD2AjdtAAGEAACQAAGuAAFSAAAMAk3RAj0fAjlJAAGWAjnrAAGeAjzTAjqLAAGcAjstAAGQAjyVAjvvAADSAjxpAABoAAEYAAFSAAFUAkIJAj3tAAGCAkHTAj6jAABwAj8hAAAiAkGVAkFXAkApAAD4AkCrAAGGAkEvAAGUAACQAAF6AAIGAAFUAk2TAkbLAkMhAAGYAkOjAAEWAkaVAkZXAkSpAAF0AkUrAAGiAkWtAAGgAkYvAAEeAACQAAF6AAFSAk1VAkohAkftAAGOAknXAkivAAGkAkkpAABiAkmrAAGaAAEYAAF6Ak0jAkzXAksvAACOAkupAAFyAkwrAADCAkytAAGSAAEYAAF6AAEgAAFSAAFUAAAMAlURAk9HAk8rAAGIAAF2AlTpAlAdAADsAlCJAAD4AlGLAlFTAAF0AAFUAlSVAlRTAlQtAlLhAAGOAlNjAAFyAlPfAAGQAAEgAAF4AAFUAAFSAAC8AAAMAm_nAmIFAlxPAlaDAAAIAlcRAAASAledAAAUAlgpAACCAlifAACyAlmjAllHAAFiAAEQAlohAABsAlwHAlrvAADQAltrAADOAlvtAADMAACQAAEQAlzDAAAIAl1dAAAUAmHHAl4fAACyAl6jAAFiAmGJAl9tAADMAl_pAACCAmBhAAAiAmDvAADQAmFrAADOAACQAAEKAAEQAmmPAmPRAmMDAAAIAmOdAAC4AAAeAmjdAmSDAAAIAmUrAAE4AmWtAAE2AmijAmZpAADsAmbHAADqAmdvAACOAmfLAAEWAmhJAABwAAEYAAC-AmlDAAAIAAAeAmoDAAAIAm-dAmrHAADqAmtrAAE4AmvtAAE2Am9jAm8TAmzLAAEWAm7RAm2JAABwAm4vAACOAm6pAADsAAEYAAAMAAFUAABcAAAeAnFFAnCdAAAUAnEpAACCAAAgAojDAnUHAnPPAnKdAADqAnMRAAC0AnOpAAD2AAAgAnRpAAD2AnTdAADqAAAgAn8pAnXdAADsAnrPAnaJAAD4AneLAndvAAEeAADkAnqvAnptAnijAACOAnorAnlhAAGOAnnfAAGeAAEgAADCAAJeAADkAn7vAnujAACOAn6rAn5tAnyLAAEeAn0JAAD4An2hAAGOAn4fAAGeAAEgAADEAADCAADkAoQPAoPdAoOjAoBLAAEWAoDJAABwAoFvAACOAoNfAoMhAoJtAAE2AoLrAAE4AAEYAABiAABoAAC6AAAgAoidAohRAogjAoVLAAEWAoXvAACOAoffAoaJAABwAoctAAE2AoerAAE4AAEYAABoAAC6AAAqAAAgAondAompAADsAAC8AAAeAtMbArrPAosDAAAAAqCnApPRAowfAADWAoydAAC4Ao-jAo1TAADYAo3HAADuAo5hAAAkAo7XAACYAo9pAAAqAADyApAhAAAkApCpAAAqApOTApNXApGFAAAOApIHAAEiApKLAAJ2ApMJAAByAAEgAAD8AADyApfFApYjApTTAAB0ApVXAACYApXpAACaAACGApadAAAUApcfAACyApepAACaAACGApldApiTAAFwApkpAAAgAACGAqBpAp0XAppjAACYAprfAABGAptTAABSApvhAABiApxHAAHkApzvAACiAAIMAp2TAABSAp4VAABMAqAvAp7fAABoAp9jAACcAp_hAABiAABWAAFCAACGAqoFAqFTAAB0AqHRAAAOAqRXAqKjAACYAqMVAAB2AqQpAqPrAACWAAIOAACGAqTVAAB2AqnpAqcjAqXHAAFiAqbvAqarAACMAAIOAAFCAqmvAqlrAqgdAAAUAqifAACyAqkhAABsAABWAAIOAAFCAACGArCTAqrHAAJ8AqtLAAKSAq9RAq8XAqxjAACYAqzfAADmAq7VAq2JAAByAq4dAAFmAq6hAAAkAAEgAAEqAAEsArBXArAJAAByAABuAAEsAraRArFHAAEiArZXArYVArJJAAByArLLAAESArNjAACYArXpArWvArRfAADmArThAAAkArVdAAFmAAEgAAEIAAB4AAEqAAEsAreXArdJAAByAABuArqpArpvAroVArnrArmtArlJAAJ6AABuAAF4AAF2AAEqAAFCAACGArtDAAAAAtLnAsIFArxpAACaAsHHAr0jAAFiAr2fAACyAr4dAAAUAr6hAABsAsGRAsFJAsETAsDLAsCXAsBVAABUAAD6AAD8AAFcAADyAAFeAACGAAFgAsyHAsLfAAF-AsNdAADqAshpAsQjAAC6AsgRAsThAABiAsfTAseVAsdXAsctAsbrAsavAACIAAJyAAIEAAIAAAJ0AAIGAAFUAAAMAsxRAswTAsljAAGAAsvVAsuXAsphAAF8AsttAssJAAKgAAFeAAIAAAD8AAD6AADyAAAMAtKRAtJpAtIrAs3dAAAgAs5fAABoAtHvAtGVAs9jAACcAtFTAtAhAABiAtEXAtDtAACIAAIAAAF6AAFUAAIGAAICAAIEAAFgAAAMAAAKAwUPAuHnAtwRAtjDAtSFAAAMAtUdAAC4AtWhAADUAtiTAtZfAADWAtbpAAAqAtdHAAC0AthXAtgtAAIYAAFOAAD8AAFGAtldAAC4AtvFAtofAACyAtqhAABsAtspAAAqAtutAAIYAAFOAAAeAuGdAtzFAAAUAuBDAt2HAADqAuAhAt5JAAAiAt7LAAEwAt_pAt-tAAE6AAIKAACGAABgAuDHAADqAuFrAAE8AAIOAAISAvbDAu4RAuLFAAAMAujdAuOHAAC0AuQhAAFKAuiTAuTLAAC2AuhpAugvAuXJAAAoAufrAuetAudVAucXAACIAAHuAAHqAAHsAAHwAADGAABiAAKeAulhAAFKAu3TAuoHAAC0AuqfAAFMAu2pAu1vAu0rAuztAuyVAuxXAACIAAFIAAFEAAFOAAFQAADGAAAgAAFGAvadAu7FAAAUAu9HAADqAvZhAvYjAvXfAvCLAAEWAvEJAAAiAvOTAvNpAvMvAvLrAvKtAACQAAIKAAIOAAIMAACGAvWpAvVvAvUrAvTtAACQAAIKAAIOAAIMAACGAABmAAIQAABgAAISAv3FAvedAAAUAv2RAv1HAvijAAFiAvkfAACyAv0pAvzrAvohAABsAvytAvxvAvwVAvvJAvuLAAEYAAEkAAEKAAFEAACcAAFOAADCAAAgAAEQAAISAwTdAv6HAADqAwSpAwRrAwQvAwPtAwOhAwNjAwCLAAEAAwEJAAAiAwMRAwLTAwKVAwJXAACIAAEsAAEqAAK0AABuAABcAABaAAF4AAKuAAF2AAC8AAAeAAAGBGDlA-UbA3_PAx0DAxNRAwwnAwddAAC4AwfFAAAMAwvTAwivAAEaAwkfAADWAwmjAADYAwohAAAkAwqrAADeAwspAAAqAwutAADaAACQAACAAwyHAAC0AxMTAw1dAAFwAw3FAAAMAw5JAAAoAxLXAw8jAACYAw-fAADmAxKVAxBvAACSAxDrAADeAxFtAADaAxHhAAAkAxJLAAC2AAEgAAAwAAA4AAA2AxzFAxQdAAAeAxyHAxhnAxUfAABIAxWhAABaAxYjAABcAxaTAAFUAxcXAAF6AxgJAxfVAAFSAABWAAAaAxjXAAF6AxlTAAFUAxxJAxoVAAFSAxwLAxrfAABIAxtjAABcAxvhAABaAABWAABCAAAaAAKWAAIUA16nAyrRAx4dAAC4AyITAx7vAAEaAx9rAADeAx_tAADaAyBpAAAqAyDfAADWAyFjAADYAyHhAAAkAACQAyKfAADWAyMhAAAkAyYXAyPjAACYAyRrAADeAyTtAADaAyVvAACSAyXpAAAqAACQAyqHAybrAADeAydtAADaAyfvAAD-AypJAyipAAAqAyoFAynLAymjAADuAACQAABCAACAAAA8AAA2AzBdAyurAAE4AywtAAE2AyyVAAFmAy0TAAFwAy4XAy3HAAH-AAA2AzAHAy7pAAAgAy_FAy-vAADkAACIAAAwAAA2A0NXAziTAzFjAACYAzHfAAHcAzTVAzKhAAHaAzMvAACSAzOpAABMAzQrAAHgAzStAAHWAACQAzhFAzWhAAKKAzYvAACSAzgHAzbpAABSAzdrAAHgAzftAAHUAACQAAA0AAAwAz2VAzlhAAHaAznjAACYAzpfAAHcAzrvAACSAz1FAz0HAzvpAABMAzxrAAHgAzztAAHUAACQAAA2AACAA0MFA0LHAz6fAAHcAz8hAAHYAz-jAACYA0KJA0BvAACSA0JLA0EpAAHkA0GrAAHgA0ItAAHUAACQAAA-AAAaAAA0AAAwA05TA0iVA0RhAAHaA0TfAAKMA0VjAAEUA0hJA0gFA0ZpAABMA0brAAHiA0dtAAHWA0fvAAEcAACQAADiAAAaA0kfAAKMA04FA03JA0ohAAKKA0qjAAKQA02HA01LA0upAABSA0wrAAKIA0ytAAKEA00vAAKOAACQAAA-AAA0AAAaAAAwA1RVA08hAAHaA1QJA1PFA1OHA1BfAAHeA1DjAAEUA1NLA1GpAABMA1IrAAHiA1KtAAHWA1MvAAEcAACQAABCAAA2AACAAAAaA15HA14FA13JA1ehA1XtAAGOA1ZrAAHGA1bvAADGA1dpAABiAACIA1qfA1hrAAGeA1jvAADSA1pLA1mpAABoA1otAAHKAACIAABCA12jA11LA1uvAACOA1wpAAC6A1yrAADCA10tAADEAACIAAA-AABWAAAaAAAwAAA0A3GRA2RTA1-vAAEaA2AtAADaA2CrAADeA2QXA2FjAACYA2PFA2IfAADmA2KhAAAkA2MdAAFwA2OpAADoAACQAAF2AADIA2rXA2UrAADeA2WtAADaA2qFA2lVA2ajAACYA2cfAADmA2evAACSA2ghAAAkA2idAAFmA2kpAADoAACQA2njAACYA2ppAADoAAJ-AACAA21VA2utAADaA20FA2xrAADeA2zvAAEcAADIAACAA3FFA2-dA25rAADeA27tAADaA29pAADoAAJ-A3EHA3DJA3CvAAD-AADIAAAyAAA0AAAwA3YTA3XFA3MXA3LrAAHgAAJwA3OdAAFwA3SVA3RrAAHiAAJwA3WJA3VrAAKIAAJwAAAaAAIUA3iXA3hFA3eVA3drAAHgAAJwA3grAAHgAAJwAACAA3-FA3rVA3mdAAFmA3qJA3prAAHiAAJwAAAaA39JA38HA37rA3wdAAE4A36LA3zhAAHwA35pA34vA33tAAEYAAJuAADIAABYAABCAAJwAAA2AAAaAACAA-TDA8gnA4XdA4EFAAAeA4GHAAEQA4ItAAE2A4KrAAE4A4MJAACEA4QLA4PTAAKcAAA2A4WTA4TpAAAgA4VvAAKAAAEYAAA2A55FA4ahAABaA4cfAABIA4ijA4fHAABcA4hTAAKUAAA2A5GJA4tHA4mpAAB4A4orAAF2A4qtAAF4A4svAAKuAACQA45LA44TA4xpAAB4A4zrAAF2A41tAAF4A43vAAEIAACQAAA2A5FTA48pAAB4A4-tAAF4A5ERA5BrAAF2A5DvAAKmAACQAAKWAAA2A5eHA5RLA5KrAAF2A5MpAAC8A5OvAAEIA5QtAAF4AACQA5dXA5cTA5VpAAC8A5XrAAF2A5ZvAAKuA5btAAF4AACQAAA8AABAA54XA53TA52VA51RA5sLA5lpAAC8A5nrAAF2A5ptAAF4A5rvAAEIAACQA5upAAC8A5wrAAF2A5ytAAF4A50vAAK4AACQAAAaAAAyAAA2AAA4A67HA58fAAJCA6aJA5_hAAIiA6BjAAJIA6NLA6MRA6FrAAJGA6HpAAB4A6JtAAIoA6LvAAEIAACQAAIUA6ZRA6YTA6RpAAB4A6TrAAJGA6VtAAIoA6XvAAKmAACQAABCAAIUA6ehA6dRAAKwAAAaA6gjAAJIA66XA65TA64RA63VA6uLA6npAAIIA6prAAJGA6rtAAKiA6tvAAEIAACQA6wpAAJqA6yrAAJGA60tAAKsA62vAAKuAACQAAAwAAAaAAA8AABAA7nJA7QLA6_fAAIkA7BhAAEwA7PTA7ORA7FjAAIWA7HpAAB4A7JrAAKoA7LtAAIoA7NvAAEIAACQAAIUAAA2A7mRA7lTA7UfAAKyA7WhAAIiA7YjAAKkA7kVA7jXA7cpAAB4A7erAAKqA7gtAAIoA7ivAAKmAACQAAA6AAAwAAA2AAIUA8fXA8eTA8dRA78LA7thAAEwA7vfAAIqA7xjAAIWA77VA70pAAIIA72rAAKoA74tAAKiA76vAAEIAACQAAAwA8cVA8HhA8AtAAGOA8CrAAGaA8EvAAGkA8GpAABiAAEYA8RfA8KrAAGeA8MvAADSA8OpAABoA8QtAAGQAAEYA8bjA8UvAACOA8WpAAFyA8YrAADCA8atAAGSAAEYAAEgAAAwAAAaAAA2AAA4A9IHA8jdAAEQA89FA84JA8nfAABIA8phAABaA8rjAABcA8tpAAJqA83RA82LA8xrAAJGA8ztAAIoA81vAAKuAACQAABKAAAqA86fAABIA88pAAJqAABOA9HRA9EJA9BfAAJCA9DtAAIoAAHyA9GpAAJqAABOAAIUA9OdA9LFAAAeA9NpAADsAABQA9qJA9pRA9kFA9TfAABIA9VhAABaA9jpA9iTA9ZjAAFyA9bLAAIIA9hXA9gVA9ftAAIoAAJmAAA0AAA6AAA2AABQA9oTA9ntAAIoAAHyAAA2AAKWA-SRA-RXA-CFA-BTA-ApA9_rA9yhAABaA90LAAIIA92fAABIA94jAADAA9-VA99tA98vAACIAAJoAAJmAAAyAAJkAABOAAA2A-QTA-PpA-OtA-HLAAIIA-NVA-MrA-LvAACIAAH0AAH2AAAwAAHyAABOAAA2AAA4AAAaAAAsBBknBArPA_MRA-zDA-aFAAAMA-cdAAC4A-yTA-fpAAAqA-hhAADUA-jHAAC0A-xXA-wVA-nrAADgA-ptAADcA-rvAACiA-tJAAAoA-vLAAC2AAEYAAAwAAA6AACAA-1dAAC4A_LTA-4tAADcA-6rAADgA-8jAADYA_KFA_JXA_ApAAAqA_CvAACiA_IVA_FhAADUA_HfAADWAACQAAEMAADKAAAeAAEGA_uDA_tFA_QdAAE0A_STAAFUA_YXA_VfAAJ0A_XHAAF6AAA2A_sJA_bVAAFSA_rHA_qLA_fhAAEwA_hfAAK6A_jpAAB4A_lvAAEIA_nrAAF2A_ptAAF4AACIAABCAAA0AAAaAAIUBAadBAZFA_yrAAE4A_6XA_1tAAE2A_3pAADsA_5HAAH-AAKWA_8tAAE2A_-VAAFoBAYJBAXHBAOTBADpAABSBANjBAGvAACOBAMLBALfBAKhAAEgAAKYAAKaAABEAADKBAWLBAVjBAUfBAThAAEgAAKYAAKaAADKAABCAAA6AAAaAAIUBAqFBApHBAofBAnJBAmhBAhtAAGOBAjrAAGeBAlVAAK2AAEMAAKYAAAaAAKaAAEQAAAeBBjDBBIFBAvdAAE0BBHTBAyhAAKGBA0fAAK6BA2jAAKUBBGJBA5pAAB4BBFVBBEXBBDRBA-vAAK4BBArAAF2BBCtAAF4AACQAAAkAACkAAFmAAB6AAFwBBidBBLtAAE2BBNrAAE4BBhjBBgTBBRJAACEBBfRBBUvAACOBBeXBBdVBBYpAADsBBchBBbfAABWAACqAAB-AAAwAAB8AAAaAACAAACeAABqAAAsBEkPBDRDBCadBCBFBBqRAAAMBCAHBBtTAAFUBBvVAAIGBBxXAAF6BB_JBB0pAADsBB2rAAE4BB-LBB9jBB8fBB7hAAEgAABiAABoAADCAABCAAAaAAKWBCZRBCYTBCFHAAC0BCVjBCIvAACOBCUfBCLtAAE2BCTVBCOJAAAoBCSXBCRhAABWAADGAAA6AAAwAADSBCXvAAKAAACcAACAAAIUBC2HBCzFBCeRAAAMBCgTAAFUBCyJBCxrBCkXAAF6BCwLBCvpBCoVAAFSBCutBCrvAAEYBCtfAAGeAADSAAJeAAAgAABCAAJgAAAaBC1RAAC0AAIUBC6FBC5RAAAMAAKWBDQRBDPTBDAjBC_vAACOAADkBDOvBDDJAAAoBDNXBDMVBDLpBDKrBDJtAACIAADEAADCAAAgAAAwAAA4AACcAAA2AAIUBEBdBD4FBD1RBDWpAADsBDevBDZTAAKABDbjAACOBDdrAAE4AADCBD0XBDzfBDirAAE4BDyjBDltAAE2BDxVBDwLBDvhBDuJBDrHAAEgBDtTAABWAAA2AAB4AABiAAEIAAJ-AACcAABoAADIBD3pAADsAABYBEARBD9jBD8pAADsAAC8BD_rAAE4AADAAAIUBEjFBEYRBEXHBEWJBERLBEQpBEPrBEOtBELvAAEYBENfAAGQAADSAAJeAAJgAAAgBEVfBEUtAAGQAAEOAAEkAAEKAAEQBEipBEhHBEgJBEfrBEefAAGeAAKaAAJgAAAaAAEQAAAgAAAeBGCDBFNdBEopAADsBFMFBFLRBE-XBE9TBE8fBE5jBEwtAAE2BE4hBEzrAAE4BE1vAACOBE3VAABWAABMAABiBE7rAAE4AADCAABoAABSBFKHBFJfBFIjBFDtAAE2BFHJBFGvAACOAACiAABOAACkAABGAAA6AAAqAACmBGBFBGApBF5JBFiRBFhTBFUjAAFyBFgrBFfvBFetBFZhAAGOBFdXBFcVAACIAAFmAACkAAJeAACcAADCAAFwBF4HBF3rBF2tBFxvBFoLAAEYBFwTBFrjAACOBFvXBFuhAAGOAAAkAABEAABCBF1TBF0jAAFyAACcAAFwAAIYAAIaAAKWBF_RBF-TBF9jAAFyAAB6AAA8AAAaAAAgAABqAAAsBJrbBIsnBHxDBGyFBGXPBGKRAAAMBGWHBGNdAAAeBGPfAABIBGRjAABcBGThAABaBGVpAAC8AACGAAKWBGZdAAAeBGvHBGcfAABIBGejAABcBGghAABaBGipAAC8BGuLBGtJBGsRBGrTBGqXBGpVAABUAAD6AAD8AADyAACGAAD4AAD0BGxpAAC8AAD2BHQHBG1dAAEQBHPRBG4PAAC0BG6fAAJCBHOpBHNvBG-hAABiBHAjAACcBHCJAAB4BHMTBHLXBHKVBHJtBHIrAACIAADOAADMAAAwAABAAAA8AAJsAACCAAIUBHwRBHbPBHaTBHVdAAC4BHXfAADWBHZpAAAqAACCAAA2BHvpBHedAAAgBHuvBHhJAAB4BHtTBHsXBHrrBHmfAABoBHqVBHptAACIAADMAAAwAADOAAA4AAA2AADQAACCAAIUBIrPBIORBH1pAAAqBINTBH4fAADWBH6dAAC4BIMXBH9jAACYBH_hAAAkBIBvAACiBILFBIKHBIJLBIIJBIHVAABUAAD6AAD4AAD0AAD2AACCAAD8AADyBIqpBIpHBISXAAHkBIUTAABSBIoFBInrBIYdAAAgBImJBIlvBIchAABiBIefAABoBIgjAACcBIkLBIjVAABMAABWAABCAAFCAAAaAAIOAACAAAKWAACGAAAsBJqPBJpDBJMFBJJHBIyRAAAMBI0TAAFUBJIJBJHLBI4fAABIBI6jAABcBI8dAAAeBI-hAABaBJGpBJFrBJCXAAF6BJEVAAFSAABWAAIOAACGAABCAAAaBJLRAAAMAAKWBJQHBJPTAAFaAACABJoRBJnTBJUJAAAoBJmXBJXfAADmBJlVBJajAACYBJkpBJjvBJedAAFmBJirBJhtAACIAADMAADOAADQAACCAAAwAAA6AAA2AAIUAAAIAAAKBLBPBKWRBJ_nBJ0DBJxFAAAMBJzdAAC4AAAWBJ2dAAC4BJ-FBJ9TBJ8HBJ7tAAIYAAFOAAEQAAEGAAAWBKVDBKCFAAAMBKUTBKFHAAC0BKTdBKSpBKRvBKQrBKPXBKOVBKNtAACIAADMAAAwAAA6AADOAADQAACCAAAWAACAAAAIBK2DBK1FBKcnBKbdAAE0AAISBK0HBKzdBKgTAAFUBKypBKxJBKkVAAFSBKwrBKnXAAF6BKvvBKuLBKthBKstAAEYAAIKAABgAABCAAFCAAIOAAAaAACGAAISAAKWAAIUBLAnBK_dBK-HBK9FBK8rAAE8AAIOAAIUAAKWAAISAAAIAAAGB5qNBlxBBQElBMdbBLIPAAAGBL0RBLVDBLMnAAAIBLOdAAISBLQHAAKWBLSFAAIUBLUrAAIOAAE8BLXFAAIUBLxnBLaHAAKWBLcdAAISBLwTBLfpAACGBLhJAAAaBLvVBLkrAAIOBLuXBLnvAAFCBLpLAABCBLrhAABgBLttAAIKAAEYAAF6AAFSAAFUBLzdAAISAAE0BMMnBL3DAAAIBMLFBL6TAACABMKHBL9dAAAWBL_pAACCBMBvAADQBMDrAADOBMFXAAA6BMHVAAAwBMJtAADMAACIAAC0AAAMBMYDBMXdBMQFAAAWBMSTAAEGBMUHAAEQBMWtAAFOAAIYAAC4BMcFBMbdAAAWAAC4AAAMBNdnBMgPAAAKBMiDAAAIBNAFBM9HBMmRAAIUBMoTAAA2BM8JBMrXAAA6BM7fBMuVAAAwBM6jBMxpAACCBMzvAADQBM5dBM2rAADOBM4tAADMAACIAAFmAACYAADmAAAoBM_TAACAAAFaBNEHBNDRAAKWAAAMBNcRBNbTBNIJAAAaBNKLAABCBNafBNZjBNYdBNXhBNQpAACGBNSrAAIOBNWXBNVVAABWAAFSAAF6AABaAAAeAABcAABIAAFUAAAMBOZDBNgPAAAsBN-RBNjpAACGBNlHAAKWBN9XBN8TBNpFAACABNrrAAIOBN7dBNuJAAAaBNwvAAFCBN6hBN5fBN4jBN1LAABCBN3VAABWAABMAACcAABoAABiAAAgAABSAAHkBOYpBOBTAADyBOXfBOWdBOFXAAD8BOVjBOUhBOTvBOKFAACCBOMHAAD2BOOLAAD0BOQJAAD4BOSVAAD6AABUAACiAAAkAACYAAC4AADWAAAqBPZFBO8HBOdRAAIUBOzPBOgpAACCBOydBOjvAADQBOxJBOmTAAA2BOoXAAA4BOqrAADOBOwfBOtVAAAwBOvtAADMAACIAABoAAB4AAAgBO1TAAA2BO7dBO6fBO5pAACCAAAqAADWAAC4BPYdBO_RAAIUBPXPBPWfBPDpAACCBPFvAAJsBPVhBPUjBPTJBPKTAAA8BPMXAABABPOVAAAwBPQtAADMBPSrAADOAACIAAB4AACcAABiAAJCAAC0AAEQBP1PBP0dBPfHBPepAAD2AAC8BPzfBPyjBPxhBPwpBPlLAAD0BPnJAAD4BPpRAACGBPrTAADyBPtXAAD8BPvVAAD6AABUAAC8AABaAABcAABIAAAeBQDRBP4HAAKWBQCdBQBfBQAjBP_hBP-pAACGAAC8AABaAABcAABIAAAeAAAMBX0bBUlnBRmPBQJDAAAsBQ_dBQMFAABqBQOpAAAgBQWJBQRRAAAaBQTTAAA8BQVjAAB6AAFyBQuRBQZHAAKWBQbrAAIaBQdtAAIYBQjvBQgTAAFwBQijAACcAAFyBQtLBQmTAABCBQsjBQpXAABEBQrhAAAkAAGOAACOAAEYBQwTAAFwBQ-jBQzrAADCBQ1vAACcBQ3tAAJeBQ9hBQ6XAACkBQ8VAAFmAACIAAGOAAFyBRlpBRCFAACmBRERAAAqBRSXBRHHAAA6BRJfAABGBRLjAACkBRRtBROJAABOBRQvAACiAACOAAE2BRUTAABSBRWfAABoBRajBRZrAADCAAE4BRktBRdhAABiBRjrBRivBRhVAABMAABWAACOAAE4AAE2AADsBS6DBSLdBRqFAAAeBR2RBRtpAAAgBRvHAAEQBRxJAAAaBRzrAAJgBR1fAAKaAAGeBR4HAAEQBR6JAAEKBSALBR9fAAEkBR_tAAEOAAGQBSCpAAAgBSErAAJgBSGtAAJeBSKvBSJfAADSAAGQAAEYBSVFBSORAAIUBSSjBSRrAADAAAE4BSUpAAC8AADsBSZRBSYpAABYAADsBS5pBSyvBSdXAADIBSffAABoBSxrBSijAACcBSwtBSlVAAJ-BSnLAAEIBSphAABiBSrJAAB4BSvHBSuTAAA2AABWAAEgAAE2AAE4BS4TBS3jBS2rAADCAAE4AACOAAKAAADsBTydBTXHBTUFBS_RAAIUBTBTAAA2BTRjBTEvAACcBTQJBTHXAAA4BTJVAAAwBTLpAAAgBTNrAADCBTPtAADEAACIAAAoBTTvAADkAACOBTWRAAKWAAAMBTbFBTaRAAIUAAC0BTxRBTwTBTfJAAAaBThrAAJgBTvXBTkLAABCBTmpAAAgBTuVBTptAAJeBTtvBTsfAADSAAGeAAEYAAFSAAF6AAFUAAAMBUMFBT1RAAIUBT3TAACABULHBT8jBT7vAACcAAKABUKvBT_fAADSBUJtBUCVAAAwBUIJBUFXAAA6BUHhAADGAABWAAAoAAE2AACOAAC0BUkRBUPHAAKWBUjTBUiVBUhXBUUJAAAaBUgpBUfrBUYLAABCBUajAADCBUcfAABoBUehAABiAAEgAAE4AADsAAF6AAIGAAFUAAAMBVfPBUoDAAAsBVEFBUrdAABqBVDtBVCrBUvjAACeBUxTAACABVBJBU0RAAAaBVAvBU3XAAB8BU5VAAAwBU_pBU8hAAB-BU-fAACqAABWAADsAACOAACEAAE4AAE2BVedBVHTAAFwBVdhBVcfBVbjBVMJAAB6BVapBVPVAAFmBVRXAACkBVTRAAAkBVZvBVYrBVXtAACQAAF4AAF2AAK4AAB4AAKUAAK6AAKGAAE0BW_RBWeDBVzdBVkFAAAeBVmHAAEQBVofAAKaBVqJAAAaBVshAAKYBVytBVxrBVwVAAEMAAK2AAGeAAGOBV1FAAIUBWdrBWWXBWVtBWUVBV7JAAAaBV9HAAA6BWHTBWALAABCBWCjAADKBWEfAAKaBWGhAAKYAAEgBWTpBWKjAADKBWSvBWNLAABEBWPfAAKaBWRhAAKYAAEgAACOAABSAAFoAAE2BWctBWbpBWaHAAKWAAH-AADsAAE2AAE4BWgFAAIUBW-dBW9TBW4XBWlJAAAaBW3VBWoHAAA0BWqLAABCBW2hBW1fBW0pBWzvBWyrBWxtAACIAAF4AAF2AAEIAAB4AAK6AAEwAAFSBW8fBW7HAAA2AAF6AAJ0AAFUAAE0BXZDBXYdBXDTAAEGBXXtBXWrBXVjBXIFAAAeBXKXAADKBXUpBXTvBXOVAAEMBXShBXRfAACQAADWAADUAACiAAAqAADYAADgAADcAAC4BXzFBXydBXdTAACABXxpBXwhBXvHBXiXAAA6BXkVAAAwBXurBXttBXsvBXrJBXqLAAEYAAC2AAAoAACiAADcAADgAAC0AADUAAAqAAC4AAAMBeKPBX3DAAAsBZrnBZEHBY_dBYkJBX9RAAAaBX_XAAA4BYPFBYCTAAA2BYEpAABOBYGtAAHyBYOLBYJVAAAwBYLrAAH2BYNvAAH0AACIAAIIBYRTAAA2BYTpAABOBYVrAAJkBYjhBYiLBYhfBYgjBYbVAAAyBYdtAAJmBYfvAAJoAACIAADAAABIAAIIAABaBYmRAAKWBYsFBYpTAAA2BYrtAAHyAAIoBY-fBY9hBYwpAABQBYyTAAA2BY8jBY7LBY2XAAA6BY4VAAA0BY6tAAJmAAIoAAIIAAFyAABaAABIBZDFBZCpAABQAADsAAAeBZqdBZRFBZIRAAIUBZMJBZLpAABOAAJqBZQfBZPtAAHyAAIoAAJCBZXJBZWfBZVpAABOAAJqAABIBZpfBZohBZnjBZmpBZdRAAAqBZfLAABKBZlrBZktBZjvAACQAAKuAAIoAAJGAAJqAABcAABaAABIAAEQBd1dBcUFBbTHBaoJBZxXAAA4BZzTAAA2BZ1RAAAaBaXLBZ4VAAAwBaOhBaFfBZ8jAAEgBaEvBaDpBaCrBaBtAAEYAAGSAADCAAFyAACOBaNrBaMvBaLpBaKtAAEYAAGQAABoAADSAAGeBaWtBaVrBaUvBaTpAAEYAABiAAGkAAGaAAGOBanhBamfBaljBacVAAAwBakpBajrBaitBahvAACQAAEIAAKiAAKoAAIIAAIWAAIqAAEwBbALBarRAAIUBatTAAA2Ba_fBa-hBa9jBayVAAAwBa0XAAA6Ba8pBa7rBa6tBa5vAACQAAKmAAIoAAKqAAB4AAKkAAIiAAKyBbSfBbRhBbETAAA2BbGRAAIUBbQjBbPpBbOrBbNtBbMvAACQAAEIAAIoAAKoAAB4AAIWAAEwAAIkBcTfBb2JBbzhBbyjBbZXAABABbbTAAA8BbdRAAAaBbfVAAAwBbpLBbopBbnrBbmtBblvAACQAAKuAAKsAAJGAAJqBbxpBbwrBbvtBbuvAACQAAEIAAKiAAJGAAIIAAJIBb1RAAAaAAKwBcShBcRjBcGLBb7RAAIUBb9TAABCBcFpBcErBcDtBcCvAACQAAKmAAIoAAJGAAB4BcIRAAIUBcQrBcPpBcOtBcNvAACQAAEIAAIoAAB4AAJGAAJIAAIiAAJCBd0hBdzfBdujBdLJBc0HBcbXAAA4BcdTAAA2BcfVAAAyBchRAAAaBcrLBcqpBcprBcotBcnvAACQAAK4AAF4AAF2AAC8BczpBcyrBcxtBcwvAACQAAEIAAF4AAF2AAC8BdCLBc3XAABABc5TAAA8BdBpBdArBc_vBc-tAACQAAF4AAKuAAF2AAC8BdKrBdJpBdIvBdHtAACQAAF4AAEIAAC8AAF2BdlHBdaLBdPTAAA2BdZpBdYtBdTRAAKWBdXrBdWvAACQAAKmAAF2AAF4AAB4BdcTAAA2BdkpBdjrBditBdhvAACQAAEIAAF4AAF2AAB4BdtpBdsrBdrtBdqvAACQAAKuAAF4AAF2AAB4BdyHBdxTAAA2AAKUAABcAABIAABaBeJFBeIHBeHtBeGrBeFJBeCLBd9TAAA2BeBpBeAvAAEYAAKAAAAgBeETAAA2AAKcAACEAAE4AAE2AAEQAAAeBkWDBgRnBfGRBe1TBesXBeRFAACABelVBeUJAAAaBeWHAAA2BeYrAAJwBekdBebLAABCBejhBeepAABYBegvAADIBeitAAJuAAEYAAHwAAE4BerdBeoJAAAaBeqrAAJwAAHiAAFmBeuFAACABeyVBexrAAJwAAHgBe0rAAJwAAHgBe3FAAIUBfDXBfCdBe_VBe8JAAAaBe-rAAJwAAKIBfBrAAJwAAHiAAFwBfFrAAJwAAHgBf8TBfjXBfaVBfLFAAAwBfTdBfOHAAA0BfQJAAAyBfSvAADIAAD-BfZrBfYtBfXpAAJ-AADoAADaAADeBfitBfdFAACABfhrBfgvAADIAAEcAADeAADaBf7rBf6tBfnFAACABftVBfsjBfrpAAJ-AADoAACYBf5jBf4fBf3vBf2hBf1dBf0pAACQAADoAAFmAAAkAACSAADmAACYAADaAADeBgQvBgPtBgOrBgBXAADIBgNjBgEFAAF2BgMfBgLhBgKdBgJpAACQAADoAAFwAAAkAADmAACYAADeAADaAAEaBjhRBjMdBiBXBhWTBg_VBgYHAAA0BgaFAAAwBgcJAAAaBg2hBgrfBggjAABWBgiLAAA-BgqvBgppBgorBgntAACIAADEAADCAAC6AACOBg1rBg0vBgvLAABCBgzpBgytAACIAAHKAABoAADSAAGeBg-tBg9rBg8vBg7pAACIAABiAADGAAHGAAGOBhVhBhCJAAAaBhEFAACABhGHAAA2BhUfBhTjBhKLAABCBhSpBhRrBhQtBhPvAACQAAEcAAHWAAHiAABMAAEUAAHeAAHaBhuVBhtfBhaFAAAwBhcJAAAaBhshBhrjBhgHAAA0BhiLAAA-BhqpBhprBhotBhnvAACQAAKOAAKEAAKIAABSAAKQAAKKAAKMBiAhBh_fBh-jBhzJAAAaBh1FAADiBh9pBh8rBh7tBh6vAACQAAEcAAHWAAHiAABMAAEUAAKMAAHaBitTBiaVBiFFAAAwBiHHAAA0BiZfBiYhBiXjBiMJAAAaBiWvBiPLAAA-BiVpBiUrBiTtAACQAAHUAAHgAAHkAACSAACYAAHYAAHcBishBirjBiqfBipvBigFAACABiiHAAA2BiopBinrBimtAACQAAHUAAHgAABMAACSAAHcAACYAAHaBjLjBjKfBi_VBiyFAAAwBi-hBi9vBi2HAAA0Bi8pBi7rBi6tAACQAAHUAAHgAABSAACSAAKKBjJhBjIvBjHpBjGrBjFtAACQAAHWAAHgAABMAACSAAHaAAHcAACYBjgrBjftBjeVBjdTBjaXBjTHAAA2BjZpBjWFAAAwBjYvAACIAADkAAAgBjcHAAA2AAH-AAFwAAFmAAE2AAE4BkVdBkGTBkFfBkEhBj5XBjoHAAA2Bj4rBj3tBj2vBjtJAAA8Bj1pBjwFAACABjyLAABCBj0jAACQAADuAAAqAAD-AADaAADeBkDjBkCrBkBtBkAvBj_pAACQAAAqAACSAADaAADeAACYAAAkAADWBkUvBkTrBkStBkRpBkQfBkPjBkOhAACQAAAkAADYAADWAAAqAADaAADeAAEaAAC4Bk-RBkZFAAIUBk9dBkcHAAKWBkunBktXBksTBkhJAAAaBkrVBkkLAABCBkqfBkpjBkohAABWAABaAABcAABIAAFSAAFUAAF6Bk8fBk7hBk6jBk5TBk4XBk1JAAAaBk3VAABWAAFSAAF6AAFUAABcAABaAABIAAAeBlcnBlbHBlCTAAA2BladBlZFBlYJBlHXAAA4BlXjBlWfBlLVAAAwBlVvBlUrBlTtBlShBlRLAAEgAAC2AAAkAADaAADeAACSAADmAACYAAAoAAAMAAFwAAC0BlwdBlvFBlgTAACABluvBltfBlsjBlrhBlqrBlppBlotAACQAADaAAAqAADeAAAkAADYAADWAAEaAAAMAAC4BtflBo8bBl1PAAAGBoDnBmwDBmVFBl6dAAAeBmUHBl9pAAC8Bl_rAAF2BmBvAAKuBmDtAAF4BmFhAABaBmHjAABcBmTLBmSJBmLRAABuBmNTAAK0BmPVAAEqBmRXAAEsAACIAAAiAAEAAADqBmvdBmYRAAISBmaHAAEQBmujBmtfBmepAAAgBmgrAADCBmshBmjtAAFOBmlvAACcBmnVAAFEBmpJAAEKBmrLAAEkAAEYAABsAACyAAFiAAAUBnURBmzdAAISBnTFBnSHBm3hAABgBm5jAAIQBm7fAABmBnRLBnQJBnHTBnApAACGBnCvAAIMBnErAAIOBnGtAAIKAACQBnJpAACGBnLvAAIMBnNrAAIOBnPtAAIKAACQAAAiAAEWAADqAAAUBoCFBnrdBnqhBnZTAAFGBnpHBnofBndpAAAgBnfvAADGBnhrAAFQBnjtAAFOBnlVAAFEBnnXAAFIAACIAAFMAAC0AAFKBoBHBoAhBnvTAAKeBn_LBnypAABiBn0vAADGBn-JBn3rAAHwBn5tAAHsBn7VAAHqBn9XAAHuAACIAAAoAAC2AAFKAAC0AAAMBobRBoGdAAISBoaFBoNDBoMHBoLrAAIOAAE8AADqBoZHBoQhAABgBoYJBoXLBoUpAACGBoWtAAIKAAE6AAEwAAAiAADqAAAUBopDBoodBofFAAAeBonfBomhBolpBoktAAFOAAIYAAAqAABsAACyAAC4Bo7FBo6dBo5hBouTAAFGBo4fBo3pBo2HBozXAAD8Bo1tAAFOAAIYAAC0AAAqAADWAADUAAC4AAAMBqePBqdDBpAnAAAKBqEFBpbHBpERAAAMBpGpAAFgBpIrAAIEBpadBpZfBpMvAAICBpOVAAIGBpYjBpRTAAFUBpXhBpUXAAF6BpWtAAIAAACIAABiAACcAABoAAAgBqDfBqCdBpvpBpgRAAAMBpiTAADyBpujBplVAAD6BpnXAAD8BpthBpqtAAIABpsJAAFeAAKgAAF8AAGABqBjBpyRAAAMBqAhBp1TAAFUBp3VAAIGBp5XAAJ0Bp7tAAIABp9rAAIEBp_vAAJyAACIAABiAAC6AADqAAF-BqcpBqHHAAFgBqbjBqafBqZdBqYhBqNRAACGBqPJAAFeBqRTAADyBqTLAAFcBqVXAAD8BqXVAAD6AABUAABsAAAUAACyAAFiAACaAAAABteDBsJnBrkFBrLTBq0RBqxXBqmpAACGBqovAAFCBqqVAAEqBqsrAAF2BqutAAF4BqwJAABuAAJ6BqzJAABuAAByBrKHBq3XAAEsBq5VAAEqBrJJBrILBrHjBq-pAAB4BrAvAAEIBrGfBrFhBrEdAAEgAAFmAAAkAADmAACYAAESAAByAAEiBrjHBriLBrTRBrQXAAEsBrSJAABuAAByBrVXAAEsBrhjBrgfBrZVAAEqBrfJBredBrdhAAEgAAAkAAFmAAByAADmAACYAAKSAAJ8BsITBsHRBr-XBr9VBrqpAACGBr2jBrtvAAFCBrvrAAIOBr1dBr0fBrzhAABWAABsAACyAAAUBr8HBr5vAAFCBr7rAAIOAACMAAFiAAB2BsGjBsFVBsCpAACGBsErAAIOAACWAAB2AACYAAAOAAB0Bs9RBsuFBspdBsOpAACGBscXBsbTBsaVBsTvAAFCBsZfBsYjBsXhAABWAABiAACcAABoAABMAABSBsojBsnfBsmTBslhBskHBsjvAAIMAACiAAHkAABiAABSAABGAACYBstTBsspAACGAAAgAAFwBs2jBs1dBs0fBszpAACGAACaAACyAAAUBs8TBs7XBs6pAACGAACaAACYAAB0BtdfBtcdBtRjBtQhBtPpBtETAADyBtGXAAD8BtOFBtNHBtMLBtLJAAEgAAByAAJ2AAEiAAAOAAAqAAAkBtbTBtaHBtZhBtYXBtXpAADyAAAqAACYAAAkAADuAADYAAC4AADWAAAABwzbBvKnBvFFBtoDBtldAAAeBtnpAAC8AADsBu4HBuRpBt-PBttdAAAgBtvRAAAqBtxjAAC6Bt9LBt8vBt1fAABoBt7JBt6tBt5rAAEYAAE4AAE2AABwAACOAAEWBuAdAAAgBuCjAAC6BuQLBuPJBuOvBuHfAABoBuJhAABiBuNtBuMrAAEYAAE4AAE2AACOAABwAAEWBu3dBukPBuVvAADkBujjBuYrAADCBuatAADEBuiLBuhJBughBuffAAEgAAGeAAGOAAD4AAEeAACOBu2JBuzLBuovAADkBuqtAAJeBuyjButrAADCBuxhBuwfAAEgAAGeAAGOAACOBu1vAADkAAEeAAD4AADsBu-PBu9pBu8dAAAgAADqAAD2BvEdBvDRBvCpAAAgAAD2AAC0AADqBvJdBvIpAAAgAACCAAAUBwCFBvlPBvkDBvPdAAAeBvjHBvirBvhtBvUjAABcBvWTAAFUBvgLBvZRAAAMBvfJBvevBvdpAAEYAADsAACOAABwAAEWAAE2AAE4AADqAAAIBv9RBvqdBvpDAAAeAAAIBv8DBv7rBv6tBvvjAAC-Bv5pBv4HBv3vBv2LBv1JAAEYAABwAAEWAACOAADqAADsAAE2AAE4AAAIBwBDBwAdAAAeAAC4AAAIBwaPBwZDBwYdBwHHAAEQBwXfBwWjBwLJAAEKBwVtBwUpBwThBwSvBwRrAACQAADOAADQAAAiAACCAADMAAFiAACyAAAUAAAIBwyDBwxRBwwdBwvpBwufBwrjBwqhBwjHAAEQBwpvBworBwntAACQAADMAADOAADQAABsBwtHAAEQAAFiAACyAACCAAAUAAASAAAIB0nPB0mDBzfFBxUnBw5RAAAMBxRHBw8pAAC8BxQdBxPJBxMLBxBVAAFSBxDTAAFUBxFtAAF4BxLhBxKjBxJfAAEgAAGQAAFyAAGOBxOTAAFUAAF0AAD4AADsBxTrAAF2AAGIBzMdBytHBxYRAAAMBycfByJJBxcTAAFUBx4LBxfVAAFSBxthBxijAAEgBxkXAAF6BxsvBxrpBxqrBxptAAEYAAGSAADCAAFyAACOBx3tBxwXAAF6Bx2vBx1pBx0rAAEYAAGaAABiAAGkAAGOByIhByHjBx8VAAFSBx-XAAF6ByGpByFrByEtByDvAACQAAEeAAGgAAGiAAF0AAEWAAGYBybtByMTAAFUByajByZhByQVAAIGBySXAAF6ByYpByXrByWvAACQAAGUAAGGAAD4AAAiAABwAAGCBysJByrrBygTAAFUByqLByptBykVAAFSByovBynpAAEYAABoAADSAAGQAAGcAAGeAAGWBzLfBzKjByxRAAAMBzJhBzAJBy1VAAFSBy_rBy4XAAGuBy-vBy9pBy8tAACQAAGEAAD2AAGMAAGIBzItBzHrBzGvBzFpAACQAAD2AAGKAAGGAAGCAAF8AAGAAAF-BzerBzdtBzcHBzbpBzSTAAFUBzaJBzZvBzWRAAAMBzYLAAEYAAKCAAKAAAAcAAAgAADqAAE2AAE4B0ldB0OHBz5nBzkRAAC0Bz4hBz3pBz2fBzpTAABSBz1jBz0vBztVAABMBzvXAABGBzzrBzytAACQAADMAADOAAFYAAFkAACyAACCAABsB0NhB0MfB0JjB0IpBz_RAAC0B0HtB0GrB0DvAACQB0FTAAFaAAFYAADOAADMAACCB0LTAAFaAAFkAACyAABsB0kjB0jhB0ifB0hpB0gvB0bnB0WRAAAqB0arB0ZtAACQAADMAADOB0frB0etAACQAADMAADOAADQAACCAACyAABsAAFiAAAUAAAAB47FB4KRB3hdB3gDB1PnB1KLB0_jB08HB05JB0yrAAF2B04fB01hAAEgB03tAAF4AAGOAAGeB07tAAF4AAGCB0-rAAF2AAGIB1JXB1IHB1HJB1GTB1FVAABUAAEUAAKQAABwAAGAAACYB1OjB1NrAAF2AAGiAAEWB3TjB2wfB19hB10XB1lTB1WVAABWB1kJB1jLB1aHAAEgB1ipB1hvB1grB1ftAACQAAHWAAGIAAEcAABMAAESAAJ6B1zLB1yHB1pJAAEgB1xpB1wtB1vvB1urAACQAAKIAAKOAAGCAABSAAJ8AAKSB18vB17HB16JB15LAAEgAAJ2AAByAAJ4AACSB2vVB2utB2hXB2UTB2TpB2MrB2FvAACIB2LHB2KJB2JLAABUAAEeAAAiAAGMB2SHB2RLB2QJAABUAAAiAAGiAAGIAABiB2gpB2fHB2eLB2dJB2crB2bvAAEYAAKOAAKIAAAiAAKSAAJ8AABSB2tHB2svB2rJB2qLB2ppB2orAAEYAAHgAABiAAJ2AAAiAACSAAJ4AAGOAAHaB3SpB3RXB3QrB3DVB3CTB25tB24vAACIAADSB3BhB3AJB2_HB2-LAABUAAGcAAF-AAGCAAGOAAKMB3PhB3OvB3NLB3MJB3LHB3KtAAEYAAHWAAF-AAJ6AAESAADSAAHaAAGeAAHcAABoB3fXB3eTB3dVB3cHB3bJB3aLAABUAAEWAABwAAGAAAEUAAKQAACYAAAAB4JDB3mnB3lrAAF2AAE4B4IrB4HtB4GpB33vB32VB31TB3uXAACIB30HB3zJB3yLAAEYAAJ2AAAcAADqAAFwAAFmB4FHB4EVB4DTB4CXB4BjB4AJB3_LAABUAAEeAAAcAACOAACSAAFwAAEcAADkAAAgAAE2AAE4AAAAB46HB4ZnB4YDB4XJB4SLB4RtAAF4AADaB4WTB4VrAAF2AADeAAEoAAAYAAAAB45dB44JB43fB42hB4xTB4wrB4vtB4ojB4npB4kvAACQB4mLAAEgAAEeAAAqB4uvB4tpB4sLAAEYAAEWAAAqAACOAADaAADeB41LB40jAAEgAADYAAEoAAAkAADWAAAYAAC4AAEiB5pDB5oRB5ndB5mTB5TXB5SVB5RhB5QfB5FjAABWB5PHB5OrB5NtB5MpB5LvAACIAACOAACCAACKAACMAAFiAACyAABsAAB2B5lrB5kHB5jVB5itB5hfB5gjB5fhB5epB5dvAACQAACSAACCAABsAACYAACyAACUAAB2AAJ4AACWAAB0AAAUAAAOAAAACPIBCAxlB8mbB7_nB7GPB6hRB5yFAAAQB50rAADeB6GvB53HAAD-B55TAAEaB57tAADaB59pAAAqB5_XAACSB6FdB6CVAAEcB6EfAADSAAHIAADwB6IpAAAqB6KtAADaB6SdB6NDAAAIB6PTAAFwB6RhAAAkAAI0B6gTB6fXB6WDAAAIB6eVB6ZHAAEmB6bJAAAYB6dLAAEoAAEYAAECAADwAAEEB6nFB6kDAAAIB6mdAAAWAACwB7FdB6qpAAAgB6yvB6tDAAAIB6vTAAFwB6xjAACcAAFWB60rAAFQB62tAAFOB64TAAFwB7EhB7DfB68DAAAIB7CjB6_VAAFmB7BXAACkAACIAAFWAABkAABeAACwB7IDAAAIB7kFB7LdAAAWB7jHB7OvAADQB7QrAADOB7SpAACCB7iRB7VtAADMB7XhAACoB7hTB7gXB7fVB7eJB7dLAABUAAFqAAFsAAECAADwAAEEAACwAAFuB7-dB7nrAAFQB79fB7qpAAAgB78hB7ttAAFOB7vvAADSB77RB76jB7zJAAAcB75VB74TB73XAABWAAGuAAFUAAFSAAG0AAAMAAGwAAGyAAAmB8lPB8MFB8HDB8ERAAAMB8GdAAAWAACwB8JRAAAQB8LdAAAWAACwB8gDB8ZRB8QHAAC0B8SrAADeB8YVB8VtAADaB8XdAAFmAAE6AAG-B8fdB8cVAAFmB8erAAFQAAG-AACwB8kdB8jrAAFQAAF2AAE0AAAEB-ADB8pnAAAIB9_PB82FB8trAADOB81dB80fB8xVAAIGB8zpAACCAAHoAAHOAAE8B9eVB9XdB86HAAJiB9UfB9RhB9OjB8_LAAJWB9BJAAFSB9LXB9EpAAJOB9GrAAJaB9ItAAJcB9KvAAJYAAEYB9NpAAJOAAHmB9QpAAJOAAC6B9TpAAJOAABiB9WpAAJOAABoB9drB9aHAAGIB9ctAAJcAAE6AAE8B9iHB9hrAAGIAAG-B9-dB99fB98hB97jB96pB9pLAAD0B9rJAAD4B9zXB9yrB9xtB9wvAACQAAG4AAHAAAG-B95rB94tB93vAACQAAG2AAG6AAG8AAHoAAHSAAHEAAHMAAECAAACB_kFB-hnB-gPB-FRAAASB-dHB-ITAAI-B-cJB-bLB-MpAACCB-OvAADQB-QrAADOB-SXAAH4B-adB-ZhB-YfB-XjAAEgAAFWAABkAABeAACwAAIyAAH8B-fTAAI-AAI6AAACB_jPB--HB-1LB-mvAADQB-opAACCB-qrAADOB-0dB-zfB-yJB-xhB-wjAAEgAACcAABiAAB4AABoAAAgB-5dB-4vAADQAAEIB-9JB-8rAADOAAE8AACEB_idB_hfB_gjB_dhB_WLB_FpAACCB_HvAAEeB_VXB_UJB_TVB_MrAADOB_OtAADMB_SRB_RTAABWAAI6AACsAAHoAAB4AAG2B_cXB_bTB_avAAFYAAEIAAIyAAFAB_fvAAJsAAJKAAJIAAJCAAEQAAACCAWnCAVPCAURB__HB_-TB_rpAAAqB_trAADgB_vvAAGMB_xtAADcB_9XB_8VB_7jB_6dB_5fB_4hAABWAABaAABIAAAeAAC-AAGqAAGoAAGsCATTCASVCARXCAEpAAAqCAGtAADcCAQjCAJvAACiCAPdCAOfCANhAABWAABaAABIAAAeAABcAAJMAAGqAAGsAAAuAAACCAwPCAvdCAufCAthCAojCAfHCAepAAD2AAC8CAnVCAmXCAlTCAkRAABWAAAuAAGsAAJMAAGqCAsHCArrAAGIAADAAABcAABaAABIAAAeAAACCFHbCDAnCCLdCBYDCA3pAAAgCBXRCA8PCA7TAAFwAADyCA-FAAAeCBWTCBPfCBCvAADSCBOjCBFrAADCCBHtAAJeCBNhCBMVCBLXAABWAAFCAAD6AAGOAACOCBVXCBUVCBTrAAJgAAGeAAD6AAD8AADyAACGCBiPCBfRCBcpAAAgCBeTAAFwAADyCBhpAAAgAACGCCAFCBlpAAAgCB_RCB-TCBvvCBqfAADSCBuXCBtHAADkAAFgAAD8CB9XCB8VCB7jCB0rAADCCB6fCB3tAAJeCB5hAABWAAGOAAGeAACOAAD6AAFCAADyAACGCCKTCCJfCCEpAAAgCCIRCCHrAAJgAAIEAAAMAAGyAAFUCC_RCCQPCCPpAAAqAADsCCoDCCnTCCmpCCVFAAC8CCjXCCYfAABoCCiVCChrCCcjAADCCCgtCCfvAACIAACOAAE2AAE4AAECCClfAABoAAHIAADsAAEECC-FCC9TCC8pCC3XCC2VCC1rCCwjAADCCC0vCCztAACIAAE2AACOAAE4AAECCC7HCC6jAAC6AAHQAAE-AADsAAEEAAAmAACwCFGPCD9DCDedCDFFAAAeCDHTAAFwCDNRCDKVAAFmCDMhAAAkAAHECDdfCDchCDRVAAFmCDbjCDapCDZtCDYrCDXvAACQAAJUAAG-AAHAAACGAAFWAABeAABkCD8RCD7TCD0XCDjFAAAMCDzVCDyrCDxtCDoHAAC0CDqJAAAoCDsjAACkCDwpCDvvAACIAACOAADsAAE2AAE4AAECCD6rCD3FAAAMCD5HAAC0AAE-AADwAAEEAACwCEpdCEATAAFwCEYFCEJRCEEhAAAkCEIXCEHVAAFmAAHEAAEuCEXhCEWjCEVfCEUpCETvCESrCERtAACQAAIKAAIOAAJUAACGAABkAAFWAABeCEohCEbRAAAkCEnfCEmjCElpCEkvCEjrCEitAACQAAF4AAF2AAJUAACGAAFWAABkAAJQCFFFCFERCE7XCE6TCE5tCE4rCE3VCE2pCEzvAACICE1jAACkAACOAADsAAECAAE4AAE2AAEECFDrCFCpCFBvCFAhAAAkAAEuAAFCAADsAADwAACwAAE0AAAECJTDCJSPCIFRCFynCFpTCFOFAAAMCFQpAAAqCFodCFnVCFUHAAC0CFiXCFXvAACiCFZJAAAoCFbrAAIaCFdtAAIYCFhhCFgLAAC2AAEYAAGOCFmhCFlvAAI8AAFCAAEuAAD6AADsCFxdCFsFAAAMCFwhCFvpAAAqAADyAAJQAAEECHwdCF1FAAAMCHfhCHMfCGzVCGaTCF7HAAC0CGLXCF-jAABWCGKvCGBJAAAoCGDLAAC2CGJpCGIrCGHtAACIAADEAADCAAC6AACOCGZjCGYvCGPJAAAoCGRLAAC2CGXpCGWrCGVtAACQAAG6AAG8AAHmAAFCAAHQCGyjCGdHAAC0CGpXCGgJAAAoCGopCGnrCGmtCGlvAACQAAJUAAJSAAI2AADyCGxvCGwpCGvrCGutAACQAAG6AAG8AADyAAFCAAIwCHJjCHATCG3HAAC0CG_pCG-vCG9rCG8tAACQAAHAAAG-AAG4AAD6CHIpCHHrCHGvCHFtAACQAAHAAAJUAAG-AADyCHLHAAC0AAHSCHeTCHdVCHcXCHRHAAC0CHbrCHavCHVJAAAoCHZpCHYtAACIAAHKAABoAADSAAGeAAHIAAHMAAIuCHvTCHuVCHjHAAC0CHtXCHstCHrrCHqvCHppAACIAABiAADGAAHGAAGOAAEuAAHEAAJQCIErCIDTCICtCIBVCH-XCH3FAAAMCH9pCH6vAACICH8HAAC0AADkAAAgCIAHAAC0AAE-AAECAAE2AAEEAAE4CJRdCJQhCJPfCI2TCINnCIMpAABSAACGCInVCIQHAAFaCImjCITFAAFUCIdXCIcpCIbrCIatCIZvAACQAAIMAAIKAAIOAACGCIlvCIkpCIjrCIitAACQAAG6AAG8AACGAAFCAAIQCIpHAAFaCI1jCI0pCItFAAFUCIzvCIyrCIxtAACQAAHAAAG-AAG4AACGAAIQCJOjCJNpCJGnCI7FAAC8CJFvCI-VAABMCJAXAABGCJErCJDtAACQAAIKAAIOAAJUCJMrCJLvCJKtAACQAAIKAAJUAAIOAACGAAFWAABkAABeAACwAAACCPHPCK0nCKPRCKGTCJ7dCJyXCJrHCJcpAAAqCJqVCJfvAACiCJhtAAIYCJphCJojCJlfAABWCJnrAAIaAAGeAACOAAGOAAD6CJvVCJupAAAqAAJqCJxvAACiAAJECJ6HCJ5hCJ4fCJ3vAAIcAAFCAAHIAAEuAAJMCKBXCKAVCJ_pAAAqAADsAAECCKFHCKErAAIaAADwAAEQCKOdCKNFCKMHCKLpAAAqAADyAAI6AAGsAAEECKfTCKedCKdhCKcfCKXHCKWpAABSAACGCKbjCKapAABSAACGAAIQAABkAABeAACwCKzdCKyhCKxjCKwfCKvpCKuvCKtFCKsrCKpXAABGCKrtAACQAAIKAAIOAAAuAAJUAACGAABkAAFWAABeAACwCOkdCN5FCNQRCMxXCMSTCMBhCLsfCLNVCK-jAABWCLMHCLLvCLKLCLDJAABUCLJpCLIrCLHtAACIAAIoAADCAAB4AAIWAACOAAJICLdjCLcpCLbLCLUHCLTJAAEgAAIeCLavCLZtCLYrAACQAAJGAAHAAAJEAAIgAAD6CLrHCLqLCLppCLovCLnJCLmrCLltAAEYAAHAAADCAAIeAACOAAD6AAIWAAJACMAHCL_LCL-pCL9rCL8vCL3JCL0VAABUCL2tAAEYAAHACL7VCL6tAACIAAIoAAIeAADSAAGeAABoAAIqAAJCCMRVCMQtCMJHCMILCMHJAABUAAIiAAEwCMPvCMOpCMNrAACIAAJGAABiAAJKAAGOAAHECMwpCMvvCMuLCMtrCMmhCMlHCMeJCMdfCMcjAAEgAAIwAAIuCMkjCMjtCMifAACQAAIuAAIoAAIsAAI6CMstCMrHCMqJAAEYAAIiAAI6AAGOAAI2AAIyAAJUAADyCNPvCNCpCNBhCNArCM_LCM-HCM9JCM8fCM7jAAEgAAHQAAHIAAImAAJMAAFAAAG8AAEuCNOHCNNhCNMfCNLLCNKJCNJjAAEgAAHQAAB4AAFAAABoAABiAAHmAAFCCN4hCN3fCNmjCNlHCNkJCNXLAAEgCNjTCNirCNhVCNgvCNfpCNetAACQAAIKAACGAAEIAAIgAAIOAACuAABuAACsCN2TCN1HCN0JCNzvCNyrCNxLCNwpCNvtAAEYAAIKAACGAAIWAADCAACOAABuAACsAAFWAABkAABeCOjhCOiTCOhfCOYHCOXVCOWrCOVRCOKXCODjAABWCOJtCOIvCOHpAACIAAC8AACOAAC-COUvCOTjCOSJCORpCOQtAACQAAF4AAC8AAImAAHQAAFCAAAuAAF2AAEqCOgjCOfVCOeXCOdRAABWAAAuAAEsAAEqAABcAABIAAGsAABaCPGFCPFRCPErCPDHCPCtCPBTCPAVCO1XCO0pCOzJCOwLAABUCOyvAACIAAEIAACEAAAgCO_fCO-JCO9vCO8pCO7LAAEYAAFAAAAgAAFCAACEAAFIAAECAAEEAAE2AAEQAAE4AACwAAAeAAACCTqbCSblCRanCQddCQCPCPlRCPWDCPRFAAAMCPTHAAC0CPVTAAFwAAA2CPYrAADeCPatAADaCPcTAAFwCPkjCPfpAAAgCPhvAACcCPjhAAAkAAI0AAIwCQBFCPoDAAAeCPqTAAFwCQAjCP_hCP-HCPvXAACkCP9fCPypAAAgCP0rAADCCP2tAADECP4vAACcCP8JCP7LAAEgAABCAAAaAABkAAA2AABeAAFWAAIUCQcDCQFFAAAeCQHHAAEQCQbjCQafCQZhCQMtAAFOCQOpAAAgCQQrAADCCQSvAACcCQUJAAEKCQYRCQXLAAEkAAEYAAAaAABsAACyAAFiAAAsCQ9PCQ8RCQ7TCQ6FCQjDAAAMCQ3XCQmvAACSCQorAADeCQqpAAAqCQstAADaCQ2VCQvjAACkCQ1HCQ0LCQzJAABUAABwAAEAAADqAAECCQ5rAADeAADwAAAUAAEEAACwCRZDCRYFCRXHCRCjAABcCRWTCRVJCRULCRHpAAB4CRJrAAF2CRLvAAEICRNtAAF4CRTXCRSRCRRVAABUAAECAACwAADwAAEWAABwAAEEAADqAAAUAAAsCSaPCSJFCRkDCRfdAAAeCRjHCRiRAAAMAACwAADqCR6RCRvdCRsXCRptAADaCRrVAAFmAAHACRuhAAAkAAEuCR1XCR0TCRzrAADeAAE8AAEECR5HCR4rAADeAADwAAA6CSIdCSDXCR-TAAFwCSChCSBrAAFQAAJwAABeCSHhCSGrAAFQAAG8AABeAACwCSTDCSSdCSNHAAEQCSRRCSQTAAFwAAA2AAIUAAAUCSZdCSYRCSXTAAFwAACAAAIUAAAUAAAECTTnCTAFCStdCSgDAAAeCSoRCSjpAAAgCSnPCSmTAAFwAADyAAAsCSsHCSrpAAAgAACGAAKWCS_RCS-HCS1PCSyDAAAMCS0pAAAqAADsCS9DCS4jAABcCS8TCS7pAAC8AADsAAEEAAAsAADqAACwCTSTCTRdCTEPAAFwCTQDCTPfCTIHAAEQCTORCTNjCTMpAAAgAACCAAFiAAIUAACyAAAsAAAUAACACThFCTaRCTZPCTYDAAAMAAAIAAAECTgPCTfDCTedAAAeAACwAAAIAAAECTpPCToTCTnDCTmdAAFwAAAUAAAIAACAAAAECWCPCWBDCVUlCUfnCUIFCTxRAAAMCTzTAAFUCT3XCT2HAAF6AAA2CUHdCUGHCUFJCUELCT9VAAFSCUDhCUCfCUBjAAEgAAFWAABkAABeAABCAAAaAAA2AACwCUeRCUdTCUMHAAC0CUcXCUbVCUajCURpAAAqCUZfCUYdCUVJAAAoCUXhAABWAAAiAAAUAACyAAFiAAAwAAA6AACAAAIUCU9FCU4dCUnXCUkRAAAMCUmfAAJ0AABkCU3HCUqRAAAMCU2fCUtVAAIGCU1hCU0jCUzJCUyLAAEgAABEAAAaAAHQAABeAABkAAA6CU8HCU7TAAFUAAEEAADqCVTdCVSfCVNjCVMhCVLVCVEHAAJiCVKXCVJRCVITAABWAAA2AAIUAAA6AAAwAABsCVRHCVQTAAFaAACAAAFiAACyAAAUCVoFCVXRAAAMCVndCVmHCVbTAAFUCVlfCVkhCVjjCViJCVhLAAEgAABCAAAaAAFWAABeAABkAAKWAACwCWAdCV_RCV-TCVxnCVuHAAC0CVwpAAAqAACCCVzHAAC0CV9hCV8fCV7jCV6VCV5XAABWAAA6AAAwAAFiAACyAABsAACAAAIUAAAUAAAAAAAC"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(0, 4, 9), (0, 4, 10), (1, 4, 9), (1, 4, 10), (2, 5, 7), (2, 5, 8), (2, 5, 9), (2, 5, 10), (2, 6, 7), (2, 6, 8), (2, 6, 9), (2, 6, 10), (3, 5, 7), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 7), (3, 6, 8), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17137
