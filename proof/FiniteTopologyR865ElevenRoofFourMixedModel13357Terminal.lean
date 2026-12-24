module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[12768, 14752, 47392, 299360, 268704, 301344, 366624, 78048, 77958, 266630, 10560, 45318, 110598, 12300, 299270, 102, 266252, 12409, 266361, 492, 65772, 117, 10630, 99404, 85, 98314, 51, 1107, 1094, 13386, 267338, 1539, 12490, 394, 74880, 266346, 9504, 2595, 4707, 65689, 332000, 67209, 1584, 1605, 50688, 82192, 267849, 149056, 278800, 172294, 426246, 68265, 3078, 2565, 4613, 2608, 12809, 266761, 2985, 51744, 42240, 139276, 8713, 393228, 49253, 409, 139781, 197706, 49417, 111680, 147536, 282704, 9091, 197824, 66764, 49155, 147, 9292, 163936, 114697, 12678, 14102, 98361, 75936, 108576, 10329, 75968, 81929, 15370, 1818, 98412, 2101, 204949, 49296, 82064, 123392, 90624, 74437, 281, 4720, 74384, 8796, 1680, 1616, 147555, 107056, 101388, 151040, 2640, 266560, 303664, 9104, 148547, 164108, 5020, 13072, 168720, 8976, 287232, 166912, 147945, 237574, 152064, 8762, 172042, 8858, 139744, 9226, 74371, 107011, 139654, 58112, 11276, 393606, 301088, 393536, 284720, 149552, 287792, 140294, 13369, 9273, 300032, 168960, 173056, 58377, 304128, 149539, 278537, 155657, 33043, 50245, 393493, 393510, 147461, 333984, 83466, 280074, 199690, 150672, 150531, 2476, 110675, 5516, 83584, 395680, 149929, 51237, 201856, 1929, 395141, 15635, 53856, 294922, 205024, 57964, 198, 59433, 34569]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 19) fixedMasks 9728 0 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 0 (.leaf 62) (.pivot 1 (.leaf 127) (.pivot 4 (.pivot 14 (.pivot 15 (.leaf 44) (.pivot 6 (.leaf 103) (.pivot 7 (.leaf 102) (.pivot 5 (.leaf 42) (.pivot 2 (.pivot 18 (.leaf 118) (.pivot 12 (.leaf 13) (.pivot 8 (.leaf 117) (.leaf 3)))) (.leaf 15)))))) (.pivot 2 (.pivot 6 (.leaf 77) (.pivot 15 (.pivot 8 (.leaf 60) (.pivot 17 (.leaf 61) (.pivot 5 (.leaf 42) (.leaf 104)))) (.leaf 75))) (.pivot 5 (.leaf 42) (.pivot 15 (.pivot 17 (.leaf 144) (.leaf 154)) (.leaf 75))))) (.pivot 15 (.pivot 14 (.leaf 44) (.pivot 2 (.pivot 17 (.leaf 61) (.pivot 6 (.leaf 77) (.leaf 70))) (.pivot 17 (.leaf 144) (.leaf 154)))) (.pivot 14 (.pivot 2 (.pivot 7 (.pivot 16 (.leaf 34) (.pivot 8 (.pivot 5 (.leaf 36) (.leaf 26)) (.leaf 150))) (.leaf 76)) (.pivot 6 (.pivot 8 (.pivot 5 (.leaf 36) (.leaf 26)) (.leaf 150)) (.leaf 24))) (.leaf 75)))))) (.pivot 15 (.pivot 14 (.leaf 44) (.pivot 4 (.pivot 8 (.leaf 60) (.pivot 5 (.leaf 42) (.pivot 7 (.leaf 102) (.pivot 6 (.leaf 103) (.pivot 2 (.pivot 17 (.leaf 144) (.pivot 0 (.pivot 18 (.leaf 146) (.leaf 135)) (.leaf 120))) (.leaf 19)))))) (.pivot 0 (.pivot 17 (.leaf 144) (.pivot 8 (.leaf 60) (.pivot 18 (.leaf 146) (.leaf 48)))) (.pivot 8 (.leaf 60) (.leaf 98))))) (.pivot 4 (.pivot 6 (.leaf 103) (.pivot 8 (.leaf 117) (.pivot 5 (.leaf 42) (.pivot 7 (.leaf 102) (.pivot 2 (.pivot 18 (.pivot 0 (.pivot 1 (.leaf 31) (.leaf 33)) (.pivot 14 (.leaf 118) (.leaf 68))) (.pivot 12 (.pivot 0 (.leaf 54) (.pivot 14 (.pivot 17 (.leaf 122) (.leaf 78)) (.leaf 68))) (.leaf 3))) (.leaf 19)))))) (.pivot 0 (.pivot 1 (.leaf 31) (.pivot 2 (.pivot 14 (.pivot 17 (.leaf 66) (.pivot 16 (.leaf 96) (.leaf 25))) (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 25)) (.leaf 93))) (.pivot 18 (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 25)) (.pivot 14 (.leaf 118) (.leaf 93))) (.leaf 173)))) (.pivot 14 (.pivot 8 (.pivot 16 (.leaf 96) (.pivot 5 (.leaf 36) (.leaf 82))) (.leaf 98)) (.pivot 8 (.pivot 16 (.pivot 7 (.leaf 34) (.leaf 93)) (.leaf 79)) (.leaf 68))))))) 9728 0 (by decide +kernel)
theorem forces_000176 : MaskForcesClause (m := 19) fixedMasks 9216 512 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 3 (.pivot 1 (.leaf 127) (.pivot 2 (.pivot 17 (.leaf 61) (.pivot 6 (.leaf 77) (.pivot 5 (.pivot 11 (.leaf 132) (.pivot 4 (.pivot 0 (.leaf 141) (.pivot 8 (.leaf 36) (.pivot 18 (.leaf 146) (.leaf 135)))) (.leaf 108))) (.pivot 0 (.pivot 14 (.leaf 145) (.pivot 4 (.pivot 12 (.leaf 13) (.leaf 122)) (.leaf 70))) (.pivot 12 (.leaf 13) (.leaf 38)))))) (.pivot 0 (.pivot 14 (.leaf 145) (.pivot 4 (.pivot 5 (.leaf 141) (.pivot 8 (.leaf 60) (.pivot 17 (.leaf 144) (.pivot 18 (.leaf 146) (.leaf 153))))) (.pivot 17 (.leaf 144) (.pivot 6 (.pivot 8 (.leaf 60) (.pivot 18 (.leaf 146) (.leaf 48))) (.leaf 70))))) (.pivot 5 (.pivot 17 (.leaf 144) (.pivot 8 (.leaf 36) (.pivot 18 (.leaf 146) (.pivot 7 (.pivot 4 (.pivot 16 (.leaf 34) (.pivot 14 (.leaf 93) (.leaf 154))) (.leaf 152)) (.leaf 133))))) (.pivot 4 (.pivot 17 (.leaf 144) (.pivot 14 (.pivot 18 (.leaf 146) (.pivot 8 (.leaf 60) (.leaf 153))) (.leaf 154))) (.leaf 26)))))) (.pivot 17 (.leaf 144) (.pivot 8 (.leaf 60) (.pivot 18 (.leaf 146) (.pivot 2 (.pivot 6 (.pivot 0 (.pivot 1 (.leaf 28) (.pivot 14 (.leaf 151) (.pivot 4 (.leaf 24) (.leaf 48)))) (.pivot 7 (.pivot 16 (.leaf 34) (.pivot 14 (.pivot 1 (.leaf 28) (.pivot 4 (.leaf 93) (.leaf 98))) (.leaf 87))) (.pivot 4 (.pivot 1 (.leaf 28) (.leaf 33)) (.leaf 65)))) (.leaf 135)) (.leaf 63)))))) (.pivot 3 (.pivot 2 (.pivot 1 (.leaf 127) (.pivot 0 (.pivot 4 (.pivot 5 (.leaf 141) (.pivot 6 (.leaf 24) (.pivot 17 (.leaf 61) (.leaf 78)))) (.pivot 14 (.pivot 17 (.leaf 61) (.pivot 6 (.leaf 77) (.pivot 12 (.leaf 13) (.pivot 5 (.pivot 8 (.leaf 36) (.leaf 116)) (.leaf 78))))) (.pivot 6 (.leaf 77) (.pivot 12 (.leaf 13) (.pivot 5 (.pivot 17 (.leaf 61) (.leaf 70)) (.leaf 99)))))) (.pivot 5 (.pivot 7 (.pivot 6 (.leaf 77) (.pivot 8 (.leaf 36) (.pivot 4 (.pivot 17 (.leaf 61) (.pivot 12 (.leaf 13) (.pivot 14 (.pivot 18 (.leaf 138) (.leaf 109)) (.leaf 75)))) (.leaf 150)))) (.pivot 4 (.pivot 14 (.pivot 18 (.leaf 138) (.pivot 6 (.leaf 77) (.pivot 8 (.leaf 36) (.pivot 17 (.leaf 61) (.leaf 135))))) (.leaf 75)) (.leaf 76))) (.pivot 11 (.leaf 132) (.leaf 37))))) (.pivot 0 (.pivot 4 (.pivot 5 (.leaf 141) (.pivot 1 (.leaf 127) (.pivot 6 (.pivot 8 (.leaf 98) (.pivot 18 (.pivot 14 (.leaf 148) (.pivot 11 (.leaf 85) (.leaf 59))) (.pivot 17 (.pivot 11 (.leaf 85) (.pivot 12 (.pivot 14 (.leaf 70) (.leaf 59)) (.leaf 5))) (.leaf 50)))) (.leaf 15)))) (.pivot 14 (.pivot 1 (.leaf 127) (.pivot 6 (.pivot 8 (.pivot 5 (.leaf 36) (.pivot 11 (.leaf 10) (.leaf 55))) (.pivot 18 (.leaf 148) (.pivot 17 (.leaf 149) (.leaf 50)))) (.pivot 5 (.pivot 8 (.leaf 36) (.pivot 18 (.leaf 148) (.pivot 17 (.leaf 149) (.leaf 50)))) (.leaf 15)))) (.pivot 6 (.pivot 7 (.pivot 8 (.pivot 5 (.leaf 36) (.pivot 11 (.leaf 10) (.leaf 55))) (.pivot 16 (.leaf 34) (.leaf 45))) (.leaf 93)) (.pivot 5 (.pivot 8 (.leaf 36) (.pivot 18 (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 45)) (.leaf 93)) (.leaf 48))) (.pivot 12 (.pivot 11 (.pivot 1 (.leaf 88) (.leaf 15)) (.leaf 55)) (.leaf 99)))))) (.pivot 1 (.leaf 127) (.pivot 5 (.pivot 8 (.leaf 36) (.pivot 4 (.pivot 14 (.pivot 18 (.leaf 138) (.pivot 7 (.pivot 16 (.leaf 34) (.pivot 17 (.pivot 11 (.leaf 137) (.leaf 53)) (.leaf 50))) (.pivot 12 (.pivot 17 (.pivot 6 (.leaf 70) (.leaf 176)) (.leaf 50)) (.leaf 9)))) (.leaf 75)) (.leaf 150))) (.pivot 6 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 4 (.pivot 17 (.pivot 14 (.leaf 70) (.leaf 75)) (.pivot 18 (.pivot 14 (.pivot 12 (.leaf 71) (.leaf 54)) (.leaf 75)) (.leaf 50))) (.leaf 26))) (.leaf 37)) (.leaf 15)))))) (.pivot 0 (.pivot 1 (.pivot 2 (.pivot 6 (.leaf 28) (.pivot 17 (.leaf 139) (.pivot 5 (.pivot 4 (.leaf 26) (.pivot 8 (.leaf 36) (.pivot 14 (.pivot 11 (.leaf 52) (.leaf 108)) (.leaf 70)))) (.leaf 78)))) (.pivot 5 (.pivot 4 (.leaf 26) (.pivot 8 (.leaf 36) (.pivot 17 (.pivot 14 (.pivot 6 (.leaf 104) (.pivot 11 (.leaf 147) (.leaf 108))) (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 45)) (.leaf 93))) (.leaf 113)))) (.pivot 6 (.pivot 4 (.leaf 27) (.pivot 11 (.pivot 17 (.pivot 14 (.leaf 112) (.pivot 7 (.pivot 16 (.leaf 34) (.pivot 8 (.leaf 10) (.leaf 45))) (.leaf 93))) (.pivot 8 (.leaf 10) (.leaf 113))) (.leaf 55))) (.pivot 12 (.pivot 17 (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 90)) (.pivot 11 (.pivot 16 (.pivot 8 (.pivot 4 (.leaf 171) (.pivot 14 (.leaf 160) (.leaf 93))) (.leaf 19)) (.leaf 20)) (.pivot 4 (.pivot 8 (.pivot 16 (.pivot 14 (.leaf 45) (.leaf 59)) (.leaf 20)) (.leaf 19)) (.leaf 55)))) (.leaf 78)) (.pivot 18 (.pivot 4 (.pivot 14 (.pivot 7 (.leaf 76) (.pivot 8 (.leaf 48) (.leaf 19))) (.leaf 172)) (.leaf 99)) (.leaf 16)))))) (.pivot 5 (.pivot 8 (.leaf 36) (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 25)) (.leaf 33))) (.pivot 6 (.pivot 18 (.pivot 8 (.pivot 4 (.pivot 14 (.leaf 48) (.pivot 17 (.leaf 135) (.pivot 11 (.leaf 10) (.leaf 59)))) (.pivot 11 (.leaf 10) (.leaf 55))) (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 25)) (.leaf 33))) (.leaf 173)) (.pivot 18 (.pivot 2 (.pivot 4 (.pivot 14 (.pivot 17 (.leaf 154) (.leaf 78)) (.pivot 17 (.pivot 16 (.pivot 7 (.leaf 34) (.pivot 8 (.leaf 152) (.leaf 33))) (.leaf 25)) (.leaf 78))) (.pivot 14 (.pivot 17 (.leaf 154) (.leaf 78)) (.pivot 11 (.pivot 12 (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 25)) (.leaf 93)) (.leaf 99)) (.leaf 55)))) (.leaf 15)) (.leaf 173))))) (.pivot 5 (.pivot 8 (.leaf 36) (.pivot 4 (.pivot 14 (.pivot 18 (.leaf 138) (.pivot 2 (.pivot 1 (.pivot 6 (.leaf 15) (.pivot 17 (.leaf 139) (.leaf 135))) (.leaf 173)) (.pivot 17 (.pivot 12 (.pivot 7 (.pivot 16 (.leaf 34) (.pivot 11 (.leaf 137) (.leaf 53))) (.pivot 1 (.pivot 11 (.leaf 137) (.leaf 53)) (.leaf 33))) (.leaf 16)) (.leaf 63)))) (.leaf 68)) (.leaf 98))) (.pivot 4 (.pivot 14 (.pivot 2 (.pivot 1 (.pivot 7 (.pivot 6 (.leaf 28) (.pivot 8 (.pivot 17 (.leaf 130) (.leaf 78)) (.pivot 17 (.leaf 139) (.leaf 78)))) (.pivot 11 (.leaf 52) (.pivot 18 (.pivot 6 (.leaf 28) (.pivot 8 (.leaf 48) (.leaf 58))) (.pivot 12 (.pivot 17 (.leaf 139) (.pivot 8 (.pivot 6 (.leaf 28) (.leaf 78)) (.leaf 58))) (.leaf 57))))) (.pivot 18 (.pivot 16 (.pivot 7 (.leaf 34) (.pivot 8 (.leaf 45) (.leaf 33))) (.leaf 25)) (.leaf 173))) (.pivot 18 (.pivot 6 (.pivot 8 (.leaf 48) (.pivot 7 (.pivot 16 (.leaf 34) (.pivot 17 (.leaf 70) (.leaf 113))) (.pivot 11 (.pivot 12 (.leaf 71) (.leaf 54)) (.leaf 53)))) (.pivot 7 (.pivot 16 (.leaf 34) (.leaf 90)) (.pivot 8 (.leaf 48) (.leaf 19)))) (.pivot 12 (.pivot 17 (.pivot 7 (.pivot 16 (.leaf 34) (.pivot 1 (.pivot 6 (.leaf 70) (.leaf 90)) (.leaf 25))) (.pivot 6 (.leaf 70) (.pivot 1 (.pivot 16 (.pivot 8 (.leaf 45) (.leaf 19)) (.leaf 20)) (.leaf 15)))) (.leaf 63)) (.leaf 16)))) (.pivot 2 (.pivot 1 (.pivot 11 (.leaf 52) (.leaf 59)) (.leaf 75)) (.pivot 11 (.pivot 6 (.pivot 18 (.pivot 16 (.pivot 8 (.leaf 10) (.leaf 68)) (.leaf 79)) (.leaf 148)) (.leaf 64)) (.leaf 53)))) (.pivot 14 (.pivot 1 (.pivot 2 (.pivot 7 (.pivot 6 (.leaf 28) (.pivot 12 (.pivot 8 (.leaf 80) (.leaf 98)) (.leaf 99))) (.pivot 11 (.leaf 52) (.leaf 55))) (.pivot 6 (.pivot 11 (.pivot 8 (.leaf 10) (.leaf 98)) (.leaf 53)) (.leaf 21))) (.leaf 26)) (.pivot 11 (.pivot 6 (.pivot 8 (.leaf 10) (.leaf 68)) (.pivot 2 (.pivot 1 (.leaf 52) (.leaf 26)) (.leaf 21))) (.leaf 55)))))))) 9216 512 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 19) fixedMasks 9216 0 := by
  exact mask_tree_join 9 forces_000003 forces_000176
theorem forces_000796 : MaskForcesClause (m := 19) fixedMasks 8704 1024 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 0 (.pivot 3 (.leaf 62) (.pivot 2 (.pivot 1 (.pivot 8 (.leaf 117) (.pivot 5 (.leaf 26) (.pivot 7 (.leaf 76) (.pivot 17 (.leaf 66) (.pivot 12 (.leaf 54) (.pivot 15 (.pivot 16 (.leaf 129) (.leaf 168)) (.leaf 143))))))) (.pivot 6 (.leaf 24) (.pivot 17 (.leaf 66) (.pivot 16 (.pivot 15 (.pivot 14 (.leaf 95) (.pivot 5 (.leaf 105) (.pivot 8 (.leaf 117) (.pivot 18 (.pivot 7 (.leaf 100) (.leaf 33)) (.leaf 135))))) (.pivot 12 (.leaf 54) (.leaf 143))) (.leaf 67))))) (.pivot 1 (.pivot 8 (.leaf 117) (.pivot 5 (.leaf 26) (.pivot 7 (.leaf 76) (.pivot 6 (.pivot 12 (.pivot 14 (.pivot 15 (.leaf 75) (.pivot 17 (.leaf 70) (.leaf 113))) (.pivot 11 (.leaf 108) (.leaf 161))) (.leaf 163)) (.leaf 19))))) (.pivot 6 (.pivot 8 (.leaf 117) (.pivot 15 (.pivot 5 (.pivot 11 (.leaf 55) (.leaf 52)) (.pivot 7 (.pivot 14 (.leaf 93) (.pivot 11 (.leaf 108) (.leaf 52))) (.leaf 33))) (.pivot 18 (.pivot 11 (.leaf 108) (.leaf 52)) (.leaf 173)))) (.leaf 28))))) (.pivot 14 (.pivot 8 (.leaf 117) (.pivot 16 (.leaf 96) (.pivot 6 (.pivot 12 (.pivot 5 (.leaf 99) (.pivot 3 (.pivot 2 (.leaf 13) (.pivot 17 (.leaf 70) (.pivot 18 (.leaf 71) (.pivot 1 (.pivot 7 (.leaf 32) (.pivot 11 (.leaf 108) (.leaf 165))) (.leaf 153))))) (.pivot 17 (.leaf 70) (.pivot 18 (.leaf 71) (.pivot 1 (.pivot 2 (.pivot 7 (.leaf 176) (.pivot 11 (.leaf 108) (.leaf 165))) (.leaf 63)) (.pivot 2 (.pivot 11 (.leaf 108) (.leaf 158)) (.leaf 63))))))) (.pivot 15 (.pivot 5 (.pivot 11 (.leaf 55) (.pivot 3 (.pivot 2 (.leaf 101) (.pivot 1 (.leaf 123) (.leaf 52))) (.pivot 17 (.leaf 70) (.pivot 7 (.leaf 93) (.leaf 168))))) (.pivot 7 (.leaf 93) (.pivot 18 (.leaf 118) (.pivot 11 (.leaf 108) (.leaf 4))))) (.pivot 17 (.leaf 70) (.leaf 143)))) (.pivot 18 (.leaf 118) (.pivot 12 (.pivot 17 (.leaf 122) (.leaf 135)) (.leaf 109)))))) (.pivot 3 (.pivot 2 (.pivot 1 (.pivot 8 (.leaf 117) (.pivot 6 (.leaf 101) (.pivot 17 (.leaf 61) (.pivot 12 (.leaf 13) (.pivot 15 (.pivot 18 (.leaf 173) (.leaf 109)) (.leaf 143)))))) (.pivot 17 (.leaf 61) (.pivot 6 (.leaf 101) (.leaf 112)))) (.pivot 1 (.pivot 15 (.pivot 5 (.leaf 123) (.pivot 7 (.leaf 125) (.pivot 17 (.leaf 124) (.leaf 154)))) (.pivot 5 (.leaf 123) (.pivot 6 (.pivot 11 (.leaf 108) (.leaf 167)) (.leaf 64)))) (.pivot 6 (.pivot 11 (.leaf 108) (.leaf 52)) (.leaf 28)))) (.pivot 15 (.pivot 8 (.leaf 117) (.pivot 5 (.pivot 16 (.leaf 105) (.leaf 87)) (.pivot 6 (.pivot 11 (.leaf 108) (.pivot 7 (.pivot 1 (.pivot 2 (.leaf 176) (.pivot 16 (.leaf 100) (.leaf 87))) (.pivot 17 (.pivot 16 (.leaf 100) (.leaf 87)) (.leaf 147))) (.pivot 17 (.pivot 2 (.pivot 16 (.pivot 1 (.leaf 121) (.leaf 33)) (.leaf 87)) (.leaf 161)) (.leaf 166)))) (.pivot 1 (.pivot 7 (.pivot 16 (.leaf 100) (.leaf 87)) (.pivot 2 (.pivot 17 (.pivot 16 (.leaf 121) (.leaf 87)) (.leaf 120)) (.leaf 19))) (.pivot 17 (.pivot 2 (.pivot 18 (.pivot 7 (.pivot 16 (.leaf 100) (.leaf 87)) (.leaf 33)) (.leaf 148)) (.leaf 15)) (.leaf 104)))))) (.pivot 8 (.leaf 117) (.leaf 68)))))) (.pivot 0 (.pivot 14 (.pivot 3 (.leaf 62) (.pivot 2 (.pivot 15 (.pivot 1 (.leaf 75) (.pivot 17 (.leaf 66) (.pivot 16 (.leaf 95) (.pivot 11 (.leaf 53) (.leaf 158))))) (.pivot 17 (.leaf 66) (.pivot 12 (.leaf 54) (.leaf 143)))) (.pivot 1 (.pivot 15 (.leaf 75) (.pivot 16 (.leaf 96) (.pivot 6 (.pivot 17 (.pivot 12 (.leaf 122) (.pivot 18 (.leaf 118) (.leaf 16))) (.pivot 12 (.pivot 11 (.pivot 8 (.leaf 10) (.leaf 113)) (.leaf 106)) (.leaf 143))) (.leaf 23)))) (.pivot 6 (.pivot 15 (.pivot 8 (.leaf 131) (.pivot 16 (.leaf 95) (.pivot 18 (.leaf 118) (.pivot 17 (.pivot 12 (.leaf 122) (.leaf 16)) (.leaf 63))))) (.pivot 18 (.leaf 118) (.leaf 173))) (.leaf 28))))) (.pivot 2 (.pivot 12 (.leaf 54) (.pivot 17 (.leaf 66) (.pivot 11 (.leaf 53) (.pivot 7 (.pivot 6 (.pivot 15 (.pivot 1 (.leaf 176) (.pivot 16 (.leaf 97) (.pivot 3 (.leaf 62) (.leaf 158)))) (.leaf 119)) (.leaf 70)) (.leaf 159))))) (.pivot 3 (.leaf 62) (.pivot 6 (.pivot 8 (.pivot 11 (.leaf 10) (.pivot 17 (.pivot 18 (.leaf 135) (.pivot 15 (.pivot 5 (.leaf 78) (.pivot 1 (.pivot 7 (.leaf 72) (.pivot 12 (.pivot 16 (.leaf 129) (.leaf 94)) (.leaf 16))) (.leaf 52))) (.pivot 12 (.pivot 1 (.pivot 7 (.leaf 72) (.leaf 93)) (.leaf 52)) (.leaf 16)))) (.pivot 15 (.pivot 1 (.pivot 7 (.leaf 72) (.leaf 159)) (.leaf 52)) (.leaf 119)))) (.pivot 7 (.pivot 16 (.pivot 5 (.pivot 11 (.leaf 83) (.pivot 1 (.leaf 128) (.leaf 52))) (.pivot 18 (.pivot 11 (.leaf 86) (.pivot 1 (.leaf 128) (.leaf 52))) (.leaf 48))) (.leaf 45)) (.pivot 15 (.pivot 1 (.pivot 16 (.leaf 129) (.leaf 45)) (.leaf 33)) (.leaf 93)))) (.pivot 1 (.pivot 16 (.pivot 7 (.leaf 128) (.pivot 15 (.leaf 129) (.leaf 93))) (.pivot 7 (.pivot 8 (.leaf 72) (.leaf 45)) (.leaf 74))) (.leaf 28)))))) (.pivot 14 (.pivot 1 (.pivot 15 (.pivot 2 (.pivot 8 (.leaf 131) (.pivot 3 (.pivot 16 (.leaf 25) (.pivot 17 (.leaf 61) (.pivot 18 (.leaf 118) (.pivot 6 (.pivot 5 (.leaf 15) (.pivot 7 (.leaf 176) (.pivot 12 (.leaf 13) (.leaf 168)))) (.leaf 135))))) (.leaf 98))) (.pivot 3 (.pivot 16 (.leaf 25) (.pivot 6 (.pivot 8 (.leaf 131) (.pivot 18 (.leaf 118) (.pivot 17 (.leaf 124) (.leaf 152)))) (.leaf 24))) (.pivot 8 (.leaf 131) (.leaf 98)))) (.pivot 2 (.pivot 12 (.pivot 7 (.pivot 8 (.leaf 80) (.pivot 3 (.leaf 13) (.leaf 98))) (.pivot 3 (.leaf 13) (.pivot 8 (.pivot 16 (.leaf 96) (.leaf 39)) (.leaf 65)))) (.pivot 18 (.leaf 118) (.leaf 142))) (.pivot 6 (.pivot 12 (.pivot 8 (.pivot 7 (.pivot 5 (.leaf 0) (.pivot 11 (.leaf 10) (.leaf 91))) (.pivot 18 (.leaf 109) (.pivot 11 (.leaf 10) (.pivot 17 (.leaf 122) (.leaf 119))))) (.pivot 3 (.pivot 18 (.leaf 118) (.pivot 17 (.leaf 122) (.leaf 152))) (.leaf 98))) (.pivot 18 (.leaf 118) (.leaf 142))) (.leaf 24)))) (.pivot 6 (.pivot 15 (.pivot 5 (.pivot 8 (.leaf 131) (.pivot 16 (.leaf 95) (.pivot 3 (.pivot 2 (.leaf 175) (.pivot 17 (.leaf 78) (.pivot 18 (.leaf 118) (.leaf 152)))) (.leaf 98)))) (.leaf 26)) (.pivot 8 (.pivot 18 (.leaf 118) (.pivot 12 (.pivot 3 (.pivot 5 (.pivot 7 (.leaf 0) (.leaf 76)) (.leaf 26)) (.leaf 173)) (.leaf 142))) (.leaf 150))) (.leaf 27))) (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 17 (.leaf 61) (.pivot 12 (.leaf 13) (.pivot 6 (.pivot 7 (.leaf 176) (.pivot 15 (.pivot 16 (.leaf 25) (.leaf 94)) (.leaf 93))) (.leaf 70)))) (.pivot 8 (.pivot 7 (.pivot 12 (.leaf 80) (.pivot 17 (.leaf 130) (.pivot 6 (.leaf 176) (.leaf 70)))) (.pivot 15 (.pivot 16 (.pivot 17 (.leaf 49) (.pivot 12 (.leaf 11) (.pivot 6 (.pivot 11 (.leaf 10) (.leaf 159)) (.leaf 70)))) (.leaf 39)) (.leaf 93))) (.leaf 98))) (.pivot 3 (.pivot 6 (.pivot 17 (.pivot 15 (.leaf 124) (.pivot 7 (.pivot 8 (.leaf 33) (.pivot 5 (.pivot 16 (.leaf 174) (.leaf 45)) (.pivot 11 (.pivot 16 (.leaf 86) (.leaf 45)) (.leaf 91)))) (.leaf 93))) (.leaf 154)) (.leaf 24)) (.pivot 6 (.pivot 8 (.pivot 16 (.pivot 11 (.leaf 10) (.pivot 17 (.pivot 5 (.pivot 7 (.leaf 126) (.pivot 18 (.leaf 135) (.leaf 148))) (.leaf 91)) (.leaf 154))) (.leaf 87)) (.leaf 98)) (.leaf 24)))) (.pivot 6 (.pivot 8 (.pivot 11 (.leaf 10) (.pivot 17 (.pivot 5 (.pivot 7 (.leaf 126) (.leaf 76)) (.leaf 26)) (.leaf 160))) (.pivot 3 (.pivot 15 (.pivot 5 (.pivot 16 (.pivot 2 (.leaf 90) (.pivot 11 (.leaf 84) (.leaf 52))) (.leaf 45)) (.leaf 26)) (.leaf 75)) (.leaf 98))) (.leaf 27)))))) 8704 1024 (by decide +kernel)
theorem forces_001413 : MaskForcesClause (m := 19) fixedMasks 8192 1536 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 0 (.pivot 4 (.pivot 14 (.pivot 3 (.pivot 17 (.leaf 70) (.pivot 15 (.pivot 16 (.leaf 79) (.pivot 8 (.leaf 68) (.pivot 2 (.leaf 24) (.pivot 1 (.leaf 75) (.pivot 18 (.leaf 148) (.pivot 7 (.leaf 93) (.leaf 133))))))) (.pivot 12 (.pivot 18 (.leaf 71) (.pivot 7 (.pivot 2 (.leaf 13) (.pivot 8 (.leaf 65) (.pivot 1 (.leaf 32) (.leaf 50)))) (.pivot 2 (.leaf 13) (.pivot 8 (.leaf 98) (.pivot 1 (.pivot 5 (.leaf 17) (.pivot 11 (.leaf 85) (.leaf 119))) (.leaf 50)))))) (.leaf 143)))) (.pivot 2 (.leaf 24) (.pivot 17 (.leaf 70) (.pivot 15 (.pivot 1 (.leaf 75) (.pivot 18 (.pivot 8 (.leaf 48) (.pivot 7 (.leaf 93) (.leaf 33))) (.leaf 63))) (.pivot 18 (.pivot 8 (.leaf 48) (.leaf 113)) (.leaf 63)))))) (.pivot 2 (.leaf 24) (.pivot 3 (.pivot 15 (.pivot 1 (.pivot 7 (.leaf 76) (.pivot 5 (.leaf 26) (.pivot 8 (.leaf 98) (.pivot 16 (.leaf 25) (.leaf 164))))) (.pivot 11 (.leaf 85) (.leaf 52))) (.leaf 44)) (.pivot 15 (.pivot 1 (.pivot 5 (.leaf 26) (.pivot 8 (.leaf 150) (.pivot 7 (.leaf 76) (.pivot 12 (.pivot 16 (.leaf 162) (.leaf 164)) (.leaf 163))))) (.pivot 11 (.pivot 18 (.pivot 8 (.leaf 10) (.pivot 16 (.pivot 5 (.leaf 84) (.pivot 7 (.leaf 86) (.leaf 33))) (.leaf 156))) (.leaf 157)) (.leaf 52))) (.leaf 44))))) (.pivot 14 (.pivot 5 (.pivot 15 (.pivot 3 (.pivot 2 (.leaf 64) (.pivot 1 (.leaf 75) (.pivot 11 (.leaf 177) (.leaf 52)))) (.pivot 2 (.leaf 64) (.pivot 7 (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 16 (.leaf 83) (.pivot 1 (.leaf 75) (.leaf 89)))) (.pivot 17 (.leaf 78) (.pivot 1 (.leaf 75) (.leaf 52)))) (.leaf 102)))) (.pivot 17 (.pivot 7 (.pivot 3 (.leaf 149) (.pivot 1 (.leaf 104) (.pivot 8 (.leaf 126) (.leaf 89)))) (.leaf 102)) (.pivot 12 (.pivot 7 (.pivot 3 (.pivot 2 (.leaf 13) (.pivot 11 (.pivot 16 (.leaf 7) (.pivot 8 (.leaf 0) (.pivot 1 (.leaf 32) (.pivot 18 (.leaf 148) (.leaf 50))))) (.leaf 119))) (.pivot 8 (.leaf 0) (.pivot 1 (.pivot 2 (.leaf 15) (.leaf 113)) (.leaf 89)))) (.leaf 102)) (.leaf 143)))) (.leaf 42)) (.pivot 7 (.pivot 5 (.pivot 8 (.pivot 12 (.leaf 0) (.pivot 17 (.leaf 126) (.leaf 122))) (.pivot 16 (.pivot 15 (.pivot 11 (.leaf 83) (.pivot 1 (.pivot 2 (.leaf 15) (.pivot 17 (.leaf 78) (.leaf 107))) (.pivot 17 (.leaf 78) (.leaf 107)))) (.leaf 44)) (.leaf 45))) (.leaf 42)) (.leaf 102)))) (.pivot 1 (.pivot 7 (.pivot 2 (.leaf 176) (.pivot 12 (.pivot 5 (.pivot 8 (.leaf 0) (.pivot 16 (.leaf 7) (.pivot 3 (.leaf 32) (.pivot 14 (.pivot 15 (.pivot 4 (.leaf 93) (.leaf 98)) (.leaf 178)) (.leaf 87))))) (.pivot 11 (.pivot 3 (.leaf 32) (.pivot 14 (.pivot 4 (.pivot 8 (.leaf 10) (.pivot 15 (.leaf 93) (.leaf 178))) (.leaf 42)) (.pivot 8 (.leaf 10) (.pivot 15 (.pivot 4 (.pivot 16 (.leaf 86) (.leaf 87)) (.leaf 42)) (.leaf 44))))) (.leaf 53))) (.leaf 54))) (.pivot 3 (.pivot 15 (.pivot 2 (.pivot 17 (.leaf 61) (.pivot 12 (.leaf 13) (.pivot 16 (.leaf 25) (.leaf 168)))) (.pivot 17 (.leaf 124) (.pivot 11 (.pivot 12 (.pivot 18 (.leaf 173) (.pivot 8 (.leaf 10) (.leaf 170))) (.leaf 54)) (.leaf 53)))) (.pivot 14 (.pivot 12 (.pivot 4 (.pivot 18 (.leaf 71) (.pivot 2 (.leaf 13) (.pivot 11 (.pivot 8 (.leaf 10) (.pivot 17 (.leaf 70) (.leaf 170))) (.leaf 53)))) (.leaf 102)) (.pivot 17 (.pivot 2 (.leaf 61) (.leaf 54)) (.leaf 143))) (.leaf 44))) (.pivot 8 (.pivot 14 (.pivot 4 (.pivot 18 (.leaf 48) (.pivot 12 (.pivot 16 (.leaf 45) (.leaf 41)) (.leaf 57))) (.leaf 102)) (.pivot 16 (.pivot 15 (.pivot 2 (.pivot 17 (.leaf 49) (.pivot 12 (.leaf 11) (.leaf 122))) (.pivot 11 (.leaf 10) (.leaf 53))) (.leaf 44)) (.leaf 41))) (.leaf 169)))) (.leaf 31))) (.pivot 4 (.pivot 0 (.pivot 14 (.pivot 3 (.pivot 15 (.pivot 1 (.leaf 75) (.pivot 2 (.pivot 17 (.leaf 61) (.pivot 16 (.leaf 79) (.pivot 8 (.leaf 68) (.pivot 18 (.leaf 148) (.leaf 135))))) (.leaf 28))) (.pivot 17 (.leaf 149) (.pivot 8 (.leaf 98) (.pivot 18 (.leaf 148) (.leaf 135))))) (.pivot 1 (.pivot 15 (.leaf 75) (.pivot 17 (.pivot 2 (.leaf 154) (.pivot 16 (.pivot 5 (.leaf 26) (.pivot 8 (.leaf 45) (.pivot 7 (.leaf 76) (.leaf 19)))) (.leaf 23))) (.pivot 7 (.leaf 76) (.pivot 5 (.leaf 26) (.leaf 78))))) (.pivot 2 (.pivot 17 (.leaf 154) (.pivot 16 (.pivot 15 (.pivot 8 (.leaf 45) (.pivot 7 (.leaf 93) (.leaf 33))) (.pivot 18 (.pivot 8 (.leaf 45) (.pivot 7 (.leaf 94) (.leaf 33))) (.leaf 173))) (.leaf 67))) (.leaf 28)))) (.pivot 17 (.pivot 2 (.pivot 3 (.leaf 61) (.pivot 1 (.pivot 15 (.pivot 8 (.leaf 49) (.pivot 16 (.leaf 121) (.pivot 7 (.leaf 76) (.leaf 164)))) (.leaf 44)) (.pivot 18 (.pivot 16 (.pivot 5 (.pivot 11 (.leaf 91) (.pivot 7 (.leaf 92) (.pivot 8 (.leaf 152) (.leaf 33)))) (.pivot 15 (.pivot 7 (.leaf 92) (.pivot 8 (.leaf 152) (.leaf 33))) (.leaf 44))) (.leaf 156)) (.leaf 157)))) (.pivot 1 (.pivot 15 (.pivot 3 (.leaf 124) (.pivot 7 (.leaf 76) (.pivot 5 (.leaf 26) (.pivot 8 (.leaf 150) (.leaf 19))))) (.leaf 44)) (.leaf 28))) (.leaf 47))) (.pivot 2 (.pivot 14 (.pivot 3 (.pivot 17 (.leaf 61) (.pivot 12 (.leaf 13) (.pivot 15 (.pivot 7 (.leaf 93) (.pivot 16 (.pivot 1 (.leaf 25) (.leaf 31)) (.leaf 73))) (.leaf 143)))) (.pivot 1 (.pivot 8 (.pivot 7 (.pivot 12 (.leaf 80) (.pivot 18 (.leaf 48) (.leaf 46))) (.pivot 16 (.leaf 45) (.leaf 41))) (.pivot 7 (.pivot 15 (.leaf 93) (.leaf 178)) (.leaf 169))) (.leaf 31))) (.pivot 17 (.pivot 3 (.leaf 61) (.pivot 1 (.pivot 15 (.pivot 8 (.leaf 49) (.pivot 16 (.leaf 121) (.leaf 87))) (.leaf 44)) (.leaf 31))) (.leaf 47))) (.leaf 43))) (.leaf 103))) 8192 1536 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000176
#print axioms forces_000002
#print axioms forces_000796
#print axioms forces_001413

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000795 : MaskForcesClause (m := 19) fixedMasks 8192 1024 := by
  exact mask_tree_join 9 forces_000796 forces_001413
theorem forces_000001 : MaskForcesClause (m := 19) fixedMasks 8192 0 := by
  exact mask_tree_join 10 forces_000002 forces_000795
theorem forces_001880 : MaskForcesClause (m := 19) fixedMasks 1536 8192 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 4 (.leaf 103) (.pivot 0 (.pivot 2 (.leaf 43) (.pivot 14 (.pivot 17 (.leaf 47) (.pivot 3 (.pivot 1 (.leaf 31) (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 16 (.leaf 87) (.leaf 121)) (.leaf 49)))) (.leaf 61))) (.pivot 3 (.pivot 1 (.leaf 31) (.pivot 8 (.pivot 7 (.leaf 169) (.pivot 15 (.leaf 178) (.leaf 93))) (.pivot 7 (.pivot 16 (.leaf 41) (.leaf 45)) (.pivot 12 (.pivot 18 (.leaf 46) (.leaf 48)) (.leaf 80))))) (.pivot 17 (.pivot 12 (.pivot 15 (.leaf 143) (.pivot 7 (.pivot 16 (.leaf 73) (.pivot 1 (.leaf 31) (.leaf 25))) (.leaf 93))) (.leaf 13)) (.leaf 61))))) (.pivot 14 (.pivot 17 (.leaf 47) (.pivot 2 (.pivot 1 (.leaf 28) (.pivot 15 (.leaf 44) (.pivot 3 (.pivot 7 (.pivot 5 (.pivot 8 (.leaf 19) (.leaf 150)) (.leaf 26)) (.leaf 76)) (.leaf 124)))) (.pivot 3 (.pivot 1 (.pivot 18 (.leaf 157) (.pivot 16 (.leaf 156) (.pivot 5 (.pivot 15 (.leaf 44) (.pivot 7 (.pivot 8 (.leaf 33) (.leaf 152)) (.leaf 92))) (.pivot 11 (.pivot 7 (.pivot 8 (.leaf 33) (.leaf 152)) (.leaf 92)) (.leaf 91))))) (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 16 (.pivot 7 (.leaf 164) (.leaf 76)) (.leaf 121)) (.leaf 49)))) (.leaf 61)))) (.pivot 3 (.pivot 1 (.pivot 2 (.leaf 28) (.pivot 17 (.pivot 16 (.leaf 67) (.pivot 15 (.pivot 18 (.leaf 173) (.pivot 8 (.pivot 7 (.leaf 33) (.leaf 94)) (.leaf 45))) (.pivot 8 (.pivot 7 (.leaf 33) (.leaf 93)) (.leaf 45)))) (.leaf 154))) (.pivot 15 (.pivot 17 (.pivot 7 (.pivot 5 (.leaf 78) (.leaf 26)) (.leaf 76)) (.pivot 2 (.pivot 16 (.leaf 23) (.pivot 5 (.pivot 8 (.pivot 7 (.leaf 19) (.leaf 76)) (.leaf 45)) (.leaf 26))) (.leaf 154))) (.leaf 75))) (.pivot 15 (.pivot 17 (.pivot 8 (.pivot 18 (.leaf 135) (.leaf 148)) (.leaf 98)) (.leaf 149)) (.pivot 1 (.pivot 2 (.leaf 28) (.pivot 17 (.pivot 16 (.pivot 8 (.pivot 18 (.leaf 135) (.leaf 148)) (.leaf 68)) (.leaf 79)) (.leaf 61))) (.leaf 75))))))) (.pivot 0 (.pivot 1 (.leaf 31) (.pivot 7 (.pivot 3 (.pivot 8 (.leaf 169) (.pivot 14 (.pivot 16 (.leaf 41) (.pivot 15 (.leaf 44) (.pivot 2 (.pivot 11 (.leaf 53) (.leaf 10)) (.pivot 17 (.pivot 12 (.leaf 122) (.leaf 11)) (.leaf 49))))) (.pivot 4 (.leaf 102) (.pivot 18 (.pivot 12 (.leaf 57) (.pivot 16 (.leaf 41) (.leaf 45))) (.leaf 48))))) (.pivot 15 (.pivot 14 (.leaf 44) (.pivot 12 (.pivot 17 (.leaf 143) (.pivot 2 (.leaf 54) (.leaf 61))) (.pivot 4 (.leaf 102) (.pivot 18 (.pivot 2 (.pivot 11 (.leaf 53) (.pivot 8 (.pivot 17 (.leaf 170) (.leaf 70)) (.leaf 10))) (.leaf 13)) (.leaf 71))))) (.pivot 2 (.pivot 17 (.pivot 11 (.leaf 53) (.pivot 12 (.leaf 54) (.pivot 18 (.pivot 8 (.leaf 170) (.leaf 10)) (.leaf 173)))) (.leaf 124)) (.pivot 17 (.pivot 12 (.pivot 16 (.leaf 168) (.leaf 25)) (.leaf 13)) (.leaf 61))))) (.pivot 2 (.pivot 12 (.leaf 54) (.pivot 5 (.pivot 11 (.leaf 53) (.pivot 3 (.pivot 14 (.pivot 8 (.pivot 15 (.leaf 44) (.pivot 4 (.leaf 42) (.pivot 16 (.leaf 87) (.leaf 86)))) (.leaf 10)) (.pivot 4 (.leaf 42) (.pivot 8 (.pivot 15 (.leaf 178) (.leaf 93)) (.leaf 10)))) (.leaf 32))) (.pivot 8 (.pivot 16 (.pivot 3 (.pivot 14 (.leaf 87) (.pivot 15 (.leaf 178) (.pivot 4 (.leaf 98) (.leaf 93)))) (.leaf 32)) (.leaf 7)) (.leaf 0)))) (.leaf 176)))) (.pivot 4 (.pivot 14 (.pivot 7 (.leaf 102) (.pivot 5 (.leaf 42) (.pivot 8 (.pivot 16 (.leaf 45) (.pivot 15 (.leaf 44) (.pivot 11 (.pivot 1 (.pivot 17 (.leaf 107) (.leaf 78)) (.pivot 2 (.pivot 17 (.leaf 107) (.leaf 78)) (.leaf 15))) (.leaf 83)))) (.pivot 12 (.pivot 17 (.leaf 122) (.leaf 126)) (.leaf 0))))) (.pivot 5 (.leaf 42) (.pivot 15 (.pivot 17 (.pivot 12 (.leaf 143) (.pivot 7 (.leaf 102) (.pivot 3 (.pivot 8 (.pivot 1 (.leaf 89) (.pivot 2 (.leaf 113) (.leaf 15))) (.leaf 0)) (.pivot 2 (.pivot 11 (.leaf 119) (.pivot 16 (.pivot 8 (.pivot 1 (.pivot 18 (.leaf 50) (.leaf 148)) (.leaf 32)) (.leaf 0)) (.leaf 7))) (.leaf 13))))) (.pivot 7 (.leaf 102) (.pivot 3 (.pivot 1 (.pivot 8 (.leaf 89) (.leaf 126)) (.leaf 104)) (.leaf 149)))) (.pivot 3 (.pivot 2 (.pivot 7 (.leaf 102) (.pivot 11 (.pivot 17 (.pivot 1 (.leaf 52) (.leaf 75)) (.leaf 78)) (.pivot 8 (.pivot 16 (.pivot 1 (.leaf 89) (.leaf 75)) (.leaf 83)) (.leaf 10)))) (.leaf 64)) (.pivot 2 (.pivot 1 (.pivot 11 (.leaf 52) (.leaf 177)) (.leaf 75)) (.leaf 64)))))) (.pivot 14 (.pivot 2 (.pivot 3 (.pivot 15 (.leaf 44) (.pivot 1 (.pivot 11 (.leaf 52) (.pivot 18 (.leaf 157) (.pivot 8 (.pivot 16 (.leaf 156) (.pivot 5 (.pivot 7 (.leaf 33) (.leaf 86)) (.leaf 84))) (.leaf 10)))) (.pivot 5 (.pivot 8 (.pivot 7 (.pivot 12 (.leaf 163) (.pivot 16 (.leaf 164) (.leaf 162))) (.leaf 76)) (.leaf 150)) (.leaf 26)))) (.pivot 15 (.leaf 44) (.pivot 1 (.pivot 11 (.leaf 52) (.leaf 85)) (.pivot 7 (.pivot 5 (.pivot 8 (.pivot 16 (.leaf 164) (.leaf 25)) (.leaf 98)) (.leaf 26)) (.leaf 76))))) (.leaf 24)) (.pivot 3 (.pivot 2 (.pivot 17 (.pivot 15 (.pivot 18 (.leaf 63) (.pivot 8 (.leaf 113) (.leaf 48))) (.pivot 1 (.pivot 18 (.leaf 63) (.pivot 8 (.pivot 7 (.leaf 33) (.leaf 93)) (.leaf 48))) (.leaf 75))) (.leaf 70)) (.leaf 24)) (.pivot 17 (.pivot 15 (.pivot 12 (.leaf 143) (.pivot 18 (.pivot 7 (.pivot 2 (.pivot 8 (.pivot 1 (.leaf 50) (.pivot 5 (.pivot 11 (.leaf 119) (.leaf 85)) (.leaf 17))) (.leaf 98)) (.leaf 13)) (.pivot 2 (.pivot 8 (.pivot 1 (.leaf 50) (.leaf 32)) (.leaf 65)) (.leaf 13))) (.leaf 71))) (.pivot 16 (.pivot 8 (.pivot 2 (.pivot 1 (.pivot 18 (.pivot 7 (.leaf 133) (.leaf 93)) (.leaf 148)) (.leaf 75)) (.leaf 24)) (.leaf 68)) (.leaf 79))) (.leaf 70))))))) 1536 8192 (by decide +kernel)
theorem forces_002345 : MaskForcesClause (m := 19) fixedMasks 1024 8704 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 0 (.pivot 14 (.pivot 1 (.pivot 6 (.leaf 27) (.pivot 8 (.pivot 3 (.leaf 98) (.pivot 15 (.leaf 75) (.pivot 5 (.leaf 26) (.pivot 16 (.leaf 45) (.pivot 2 (.pivot 11 (.leaf 52) (.leaf 84)) (.leaf 90)))))) (.pivot 11 (.pivot 17 (.leaf 160) (.pivot 5 (.leaf 26) (.pivot 7 (.leaf 76) (.leaf 126)))) (.leaf 10)))) (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 24) (.pivot 8 (.leaf 98) (.pivot 16 (.leaf 87) (.pivot 11 (.pivot 17 (.leaf 154) (.pivot 5 (.leaf 91) (.pivot 7 (.pivot 18 (.leaf 148) (.leaf 135)) (.leaf 126)))) (.leaf 10))))) (.pivot 6 (.leaf 24) (.pivot 17 (.leaf 154) (.pivot 15 (.pivot 7 (.leaf 93) (.pivot 8 (.pivot 5 (.pivot 11 (.leaf 91) (.pivot 16 (.leaf 45) (.leaf 86))) (.pivot 16 (.leaf 45) (.leaf 174))) (.leaf 33))) (.leaf 124))))) (.pivot 3 (.pivot 8 (.leaf 98) (.pivot 7 (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 39) (.pivot 17 (.pivot 12 (.pivot 6 (.leaf 70) (.pivot 11 (.leaf 159) (.leaf 10))) (.leaf 11)) (.leaf 49)))) (.pivot 12 (.pivot 17 (.pivot 6 (.leaf 70) (.leaf 176)) (.leaf 130)) (.leaf 80)))) (.pivot 17 (.pivot 12 (.pivot 6 (.leaf 70) (.pivot 7 (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 94) (.leaf 25))) (.leaf 176))) (.leaf 13)) (.leaf 61))))) (.pivot 1 (.pivot 6 (.leaf 27) (.pivot 15 (.pivot 8 (.leaf 150) (.pivot 18 (.pivot 12 (.leaf 142) (.pivot 3 (.leaf 173) (.pivot 5 (.leaf 26) (.pivot 7 (.leaf 76) (.leaf 0))))) (.leaf 118))) (.pivot 5 (.leaf 26) (.pivot 8 (.pivot 16 (.pivot 3 (.leaf 98) (.pivot 2 (.pivot 17 (.pivot 18 (.leaf 152) (.leaf 118)) (.leaf 78)) (.leaf 175))) (.leaf 95)) (.leaf 131))))) (.pivot 15 (.pivot 2 (.pivot 6 (.leaf 24) (.pivot 12 (.pivot 18 (.leaf 142) (.leaf 118)) (.pivot 8 (.pivot 3 (.leaf 98) (.pivot 18 (.pivot 17 (.leaf 152) (.leaf 122)) (.leaf 118))) (.pivot 7 (.pivot 18 (.pivot 11 (.pivot 17 (.leaf 119) (.leaf 122)) (.leaf 10)) (.leaf 109)) (.pivot 5 (.pivot 11 (.leaf 91) (.leaf 10)) (.leaf 0)))))) (.pivot 12 (.pivot 18 (.leaf 142) (.leaf 118)) (.pivot 7 (.pivot 3 (.pivot 8 (.leaf 65) (.pivot 16 (.leaf 39) (.leaf 96))) (.leaf 13)) (.pivot 8 (.pivot 3 (.leaf 98) (.leaf 13)) (.leaf 80))))) (.pivot 2 (.pivot 3 (.pivot 8 (.leaf 98) (.leaf 131)) (.pivot 16 (.pivot 6 (.leaf 24) (.pivot 8 (.pivot 18 (.pivot 17 (.leaf 152) (.leaf 124)) (.leaf 118)) (.leaf 131))) (.leaf 25))) (.pivot 8 (.pivot 3 (.leaf 98) (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 6 (.leaf 135) (.pivot 5 (.pivot 7 (.pivot 12 (.leaf 168) (.leaf 13)) (.leaf 176)) (.leaf 15))) (.leaf 118)) (.leaf 61)) (.leaf 25))) (.leaf 131)))))) (.pivot 14 (.pivot 2 (.pivot 3 (.pivot 6 (.pivot 1 (.leaf 28) (.pivot 16 (.pivot 7 (.leaf 74) (.pivot 8 (.leaf 45) (.leaf 72))) (.pivot 7 (.pivot 15 (.leaf 93) (.leaf 129)) (.leaf 128)))) (.pivot 8 (.pivot 7 (.pivot 15 (.leaf 93) (.pivot 1 (.leaf 33) (.pivot 16 (.leaf 45) (.leaf 129)))) (.pivot 16 (.leaf 45) (.pivot 5 (.pivot 18 (.leaf 48) (.pivot 11 (.pivot 1 (.leaf 52) (.leaf 128)) (.leaf 86))) (.pivot 11 (.pivot 1 (.leaf 52) (.leaf 128)) (.leaf 83))))) (.pivot 11 (.pivot 17 (.pivot 15 (.leaf 119) (.pivot 1 (.leaf 52) (.pivot 7 (.leaf 159) (.leaf 72)))) (.pivot 18 (.pivot 15 (.pivot 12 (.leaf 16) (.pivot 1 (.leaf 52) (.pivot 7 (.leaf 93) (.leaf 72)))) (.pivot 5 (.pivot 1 (.leaf 52) (.pivot 7 (.pivot 12 (.leaf 16) (.pivot 16 (.leaf 94) (.leaf 129))) (.leaf 72))) (.leaf 78))) (.leaf 135))) (.leaf 10)))) (.leaf 62)) (.pivot 12 (.pivot 17 (.pivot 11 (.pivot 7 (.leaf 159) (.pivot 6 (.leaf 70) (.pivot 15 (.leaf 119) (.pivot 1 (.pivot 16 (.pivot 3 (.leaf 158) (.leaf 62)) (.leaf 97)) (.leaf 176))))) (.leaf 53)) (.leaf 66)) (.leaf 54))) (.pivot 3 (.pivot 2 (.pivot 1 (.pivot 6 (.leaf 28) (.pivot 15 (.pivot 18 (.leaf 173) (.leaf 118)) (.pivot 8 (.pivot 16 (.pivot 18 (.pivot 17 (.leaf 63) (.pivot 12 (.leaf 16) (.leaf 122))) (.leaf 118)) (.leaf 95)) (.leaf 131)))) (.pivot 15 (.pivot 16 (.pivot 6 (.leaf 23) (.pivot 17 (.pivot 12 (.leaf 143) (.pivot 11 (.leaf 106) (.pivot 8 (.leaf 113) (.leaf 10)))) (.pivot 12 (.pivot 18 (.leaf 16) (.leaf 118)) (.leaf 122)))) (.leaf 96)) (.leaf 75))) (.pivot 15 (.pivot 17 (.pivot 12 (.leaf 143) (.leaf 54)) (.leaf 66)) (.pivot 1 (.pivot 17 (.pivot 16 (.pivot 11 (.leaf 158) (.leaf 53)) (.leaf 95)) (.leaf 66)) (.leaf 75)))) (.leaf 62)))) (.pivot 0 (.pivot 14 (.pivot 3 (.pivot 15 (.pivot 8 (.leaf 68) (.leaf 117)) (.pivot 8 (.pivot 5 (.pivot 6 (.pivot 1 (.pivot 17 (.leaf 104) (.pivot 2 (.leaf 15) (.pivot 18 (.leaf 148) (.pivot 7 (.leaf 33) (.pivot 16 (.leaf 87) (.leaf 100)))))) (.pivot 7 (.pivot 2 (.leaf 19) (.pivot 17 (.leaf 120) (.pivot 16 (.leaf 87) (.leaf 121)))) (.pivot 16 (.leaf 87) (.leaf 100)))) (.pivot 11 (.pivot 7 (.pivot 17 (.leaf 166) (.pivot 2 (.leaf 161) (.pivot 16 (.leaf 87) (.pivot 1 (.leaf 33) (.leaf 121))))) (.pivot 1 (.pivot 17 (.leaf 147) (.pivot 16 (.leaf 87) (.leaf 100))) (.pivot 2 (.pivot 16 (.leaf 87) (.leaf 100)) (.leaf 176)))) (.leaf 108))) (.pivot 16 (.leaf 87) (.leaf 105))) (.leaf 117))) (.pivot 2 (.pivot 1 (.pivot 6 (.leaf 28) (.pivot 11 (.leaf 52) (.leaf 108))) (.pivot 15 (.pivot 5 (.pivot 6 (.leaf 64) (.pivot 11 (.leaf 167) (.leaf 108))) (.leaf 123)) (.pivot 5 (.pivot 7 (.pivot 17 (.leaf 154) (.leaf 124)) (.leaf 125)) (.leaf 123)))) (.pivot 1 (.pivot 17 (.pivot 6 (.leaf 112) (.leaf 101)) (.leaf 61)) (.pivot 8 (.pivot 6 (.pivot 17 (.pivot 12 (.pivot 15 (.leaf 143) (.pivot 18 (.leaf 109) (.leaf 173))) (.leaf 13)) (.leaf 61)) (.leaf 101)) (.leaf 117))))) (.pivot 8 (.pivot 16 (.pivot 6 (.pivot 18 (.pivot 12 (.leaf 109) (.pivot 17 (.leaf 135) (.leaf 122))) (.leaf 118)) (.pivot 12 (.pivot 15 (.pivot 17 (.leaf 143) (.leaf 70)) (.pivot 5 (.pivot 7 (.pivot 18 (.pivot 11 (.leaf 4) (.leaf 108)) (.leaf 118)) (.leaf 93)) (.pivot 11 (.pivot 3 (.pivot 17 (.pivot 7 (.leaf 168) (.leaf 93)) (.leaf 70)) (.pivot 2 (.pivot 1 (.leaf 52) (.leaf 123)) (.leaf 101))) (.leaf 55)))) (.pivot 5 (.pivot 3 (.pivot 17 (.pivot 18 (.pivot 1 (.pivot 2 (.leaf 63) (.pivot 11 (.leaf 158) (.leaf 108))) (.pivot 2 (.leaf 63) (.pivot 7 (.pivot 11 (.leaf 165) (.leaf 108)) (.leaf 176)))) (.leaf 71)) (.leaf 70)) (.pivot 2 (.pivot 17 (.pivot 18 (.pivot 1 (.leaf 153) (.pivot 7 (.pivot 11 (.leaf 165) (.leaf 108)) (.leaf 32))) (.leaf 71)) (.leaf 70)) (.leaf 13))) (.leaf 99)))) (.leaf 96)) (.leaf 117))) (.pivot 3 (.pivot 2 (.pivot 1 (.pivot 6 (.leaf 28) (.pivot 8 (.pivot 15 (.pivot 18 (.leaf 173) (.pivot 11 (.leaf 52) (.leaf 108))) (.pivot 5 (.pivot 7 (.leaf 33) (.pivot 14 (.pivot 11 (.leaf 52) (.leaf 108)) (.leaf 93))) (.pivot 11 (.leaf 52) (.leaf 55)))) (.leaf 117))) (.pivot 8 (.pivot 5 (.pivot 7 (.pivot 6 (.leaf 19) (.pivot 12 (.leaf 163) (.pivot 14 (.pivot 11 (.leaf 161) (.leaf 108)) (.pivot 15 (.pivot 17 (.leaf 113) (.leaf 70)) (.leaf 75))))) (.leaf 76)) (.leaf 26)) (.leaf 117))) (.pivot 1 (.pivot 6 (.pivot 17 (.pivot 16 (.leaf 67) (.pivot 15 (.pivot 12 (.leaf 143) (.leaf 54)) (.pivot 14 (.pivot 5 (.pivot 8 (.pivot 18 (.leaf 135) (.pivot 7 (.leaf 33) (.leaf 100))) (.leaf 117)) (.leaf 105)) (.leaf 95)))) (.leaf 66)) (.leaf 24)) (.pivot 8 (.pivot 5 (.pivot 7 (.pivot 17 (.pivot 12 (.pivot 15 (.leaf 143) (.pivot 16 (.leaf 168) (.leaf 129))) (.leaf 54)) (.leaf 66)) (.leaf 76)) (.leaf 26)) (.leaf 117)))) (.leaf 62)))) 1024 8704 (by decide +kernel)
theorem forces_001879 : MaskForcesClause (m := 19) fixedMasks 1024 8192 := by
  exact mask_tree_join 9 forces_001880 forces_002345

#print axioms forces_000795
#print axioms forces_000001
#print axioms forces_001880
#print axioms forces_002345
#print axioms forces_001879

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002963 : MaskForcesClause (m := 19) fixedMasks 512 9216 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 3 (.pivot 0 (.pivot 5 (.pivot 4 (.pivot 14 (.pivot 11 (.leaf 55) (.pivot 6 (.pivot 2 (.leaf 21) (.pivot 1 (.leaf 26) (.leaf 52))) (.pivot 8 (.leaf 68) (.leaf 10)))) (.pivot 1 (.leaf 26) (.pivot 2 (.pivot 6 (.leaf 21) (.pivot 11 (.leaf 53) (.pivot 8 (.leaf 98) (.leaf 10)))) (.pivot 7 (.pivot 11 (.leaf 55) (.leaf 52)) (.pivot 6 (.pivot 12 (.leaf 99) (.pivot 8 (.leaf 98) (.leaf 80))) (.leaf 28)))))) (.pivot 14 (.pivot 2 (.pivot 11 (.leaf 53) (.pivot 6 (.leaf 64) (.pivot 18 (.leaf 148) (.pivot 16 (.leaf 79) (.pivot 8 (.leaf 68) (.leaf 10)))))) (.pivot 1 (.leaf 75) (.pivot 11 (.leaf 59) (.leaf 52)))) (.pivot 2 (.pivot 18 (.pivot 12 (.leaf 16) (.pivot 17 (.leaf 63) (.pivot 7 (.pivot 6 (.pivot 1 (.leaf 15) (.pivot 16 (.leaf 20) (.pivot 8 (.leaf 19) (.leaf 45)))) (.leaf 70)) (.pivot 16 (.pivot 1 (.leaf 25) (.pivot 6 (.leaf 90) (.leaf 70))) (.leaf 34))))) (.pivot 6 (.pivot 7 (.pivot 8 (.leaf 19) (.leaf 48)) (.pivot 16 (.leaf 90) (.leaf 34))) (.pivot 8 (.pivot 7 (.pivot 11 (.leaf 53) (.pivot 12 (.leaf 54) (.leaf 71))) (.pivot 16 (.pivot 17 (.leaf 113) (.leaf 70)) (.leaf 34))) (.leaf 48)))) (.pivot 1 (.pivot 18 (.leaf 173) (.pivot 16 (.leaf 25) (.pivot 7 (.pivot 8 (.leaf 33) (.leaf 45)) (.leaf 34)))) (.pivot 7 (.pivot 11 (.pivot 18 (.pivot 12 (.leaf 57) (.pivot 17 (.pivot 8 (.leaf 58) (.pivot 6 (.leaf 78) (.leaf 28))) (.leaf 139))) (.pivot 6 (.pivot 8 (.leaf 58) (.leaf 48)) (.leaf 28))) (.leaf 52)) (.pivot 6 (.pivot 8 (.pivot 17 (.leaf 78) (.leaf 139)) (.pivot 17 (.leaf 78) (.leaf 130))) (.leaf 28))))))) (.pivot 8 (.pivot 4 (.leaf 98) (.pivot 14 (.leaf 68) (.pivot 18 (.pivot 2 (.pivot 17 (.leaf 63) (.pivot 12 (.leaf 16) (.pivot 7 (.pivot 1 (.leaf 33) (.pivot 11 (.leaf 53) (.leaf 137))) (.pivot 16 (.pivot 11 (.leaf 53) (.leaf 137)) (.leaf 34))))) (.pivot 1 (.leaf 173) (.pivot 6 (.pivot 17 (.leaf 135) (.leaf 139)) (.leaf 15)))) (.leaf 138)))) (.leaf 36))) (.pivot 1 (.pivot 5 (.pivot 6 (.pivot 18 (.leaf 173) (.pivot 2 (.leaf 15) (.pivot 4 (.pivot 14 (.pivot 11 (.leaf 55) (.pivot 12 (.leaf 99) (.pivot 7 (.leaf 93) (.pivot 16 (.leaf 25) (.leaf 34))))) (.pivot 17 (.leaf 78) (.leaf 154))) (.pivot 14 (.pivot 17 (.leaf 78) (.pivot 16 (.leaf 25) (.pivot 7 (.pivot 8 (.leaf 33) (.leaf 152)) (.leaf 34)))) (.pivot 17 (.leaf 78) (.leaf 154)))))) (.pivot 18 (.leaf 173) (.pivot 8 (.pivot 7 (.leaf 33) (.pivot 16 (.leaf 25) (.leaf 34))) (.pivot 4 (.pivot 11 (.leaf 55) (.leaf 10)) (.pivot 14 (.pivot 17 (.pivot 11 (.leaf 59) (.leaf 10)) (.leaf 135)) (.leaf 48)))))) (.pivot 8 (.pivot 7 (.leaf 33) (.pivot 16 (.leaf 25) (.leaf 34))) (.leaf 36))) (.pivot 2 (.pivot 5 (.pivot 6 (.pivot 12 (.pivot 18 (.leaf 16) (.pivot 4 (.leaf 99) (.pivot 14 (.leaf 172) (.pivot 7 (.pivot 8 (.leaf 19) (.leaf 48)) (.leaf 76))))) (.pivot 17 (.leaf 78) (.pivot 7 (.pivot 11 (.pivot 4 (.leaf 55) (.pivot 8 (.leaf 19) (.pivot 16 (.leaf 20) (.pivot 14 (.leaf 59) (.leaf 45))))) (.pivot 16 (.leaf 20) (.pivot 8 (.leaf 19) (.pivot 4 (.pivot 14 (.leaf 93) (.leaf 160)) (.leaf 171))))) (.pivot 16 (.leaf 90) (.leaf 34))))) (.pivot 4 (.pivot 11 (.leaf 55) (.pivot 17 (.pivot 8 (.leaf 113) (.leaf 10)) (.pivot 14 (.pivot 7 (.leaf 93) (.pivot 16 (.pivot 8 (.leaf 45) (.leaf 10)) (.leaf 34))) (.leaf 112)))) (.leaf 27))) (.pivot 4 (.pivot 8 (.pivot 17 (.leaf 113) (.pivot 14 (.pivot 7 (.leaf 93) (.pivot 16 (.leaf 45) (.leaf 34))) (.pivot 6 (.pivot 11 (.leaf 108) (.leaf 147)) (.leaf 104)))) (.leaf 36)) (.leaf 26))) (.pivot 6 (.pivot 17 (.pivot 5 (.leaf 78) (.pivot 4 (.pivot 8 (.pivot 14 (.leaf 70) (.pivot 11 (.leaf 108) (.leaf 52))) (.leaf 36)) (.leaf 26))) (.leaf 139)) (.leaf 28))))) (.pivot 2 (.pivot 0 (.pivot 1 (.pivot 5 (.pivot 6 (.leaf 15) (.pivot 11 (.leaf 37) (.pivot 8 (.pivot 4 (.leaf 26) (.pivot 17 (.pivot 18 (.leaf 50) (.pivot 14 (.leaf 75) (.pivot 12 (.leaf 54) (.leaf 71)))) (.pivot 14 (.leaf 75) (.leaf 70)))) (.leaf 10)))) (.pivot 8 (.pivot 4 (.leaf 150) (.pivot 14 (.leaf 75) (.pivot 18 (.pivot 7 (.pivot 12 (.leaf 9) (.pivot 17 (.leaf 50) (.pivot 6 (.leaf 176) (.leaf 70)))) (.pivot 16 (.pivot 17 (.leaf 50) (.pivot 11 (.leaf 53) (.leaf 137))) (.leaf 34))) (.leaf 138)))) (.leaf 36))) (.leaf 127)) (.pivot 4 (.pivot 14 (.pivot 6 (.pivot 5 (.pivot 12 (.leaf 99) (.pivot 11 (.leaf 55) (.pivot 1 (.leaf 15) (.leaf 88)))) (.pivot 8 (.pivot 18 (.leaf 48) (.pivot 7 (.leaf 93) (.pivot 16 (.leaf 45) (.leaf 34)))) (.leaf 36))) (.pivot 7 (.leaf 93) (.pivot 8 (.pivot 16 (.leaf 45) (.leaf 34)) (.pivot 5 (.pivot 11 (.leaf 55) (.leaf 10)) (.leaf 36))))) (.pivot 1 (.pivot 6 (.pivot 5 (.leaf 15) (.pivot 8 (.pivot 18 (.pivot 17 (.leaf 50) (.leaf 149)) (.leaf 148)) (.leaf 36))) (.pivot 8 (.pivot 18 (.pivot 17 (.leaf 50) (.leaf 149)) (.leaf 148)) (.pivot 5 (.pivot 11 (.leaf 55) (.leaf 10)) (.leaf 36)))) (.leaf 127))) (.pivot 5 (.pivot 1 (.pivot 6 (.leaf 15) (.pivot 8 (.pivot 18 (.pivot 17 (.leaf 50) (.pivot 11 (.pivot 12 (.leaf 5) (.pivot 14 (.leaf 59) (.leaf 70))) (.leaf 85))) (.pivot 14 (.pivot 11 (.leaf 59) (.leaf 85)) (.leaf 148))) (.leaf 98))) (.leaf 127)) (.leaf 141)))) (.pivot 1 (.pivot 0 (.pivot 5 (.pivot 11 (.leaf 37) (.leaf 132)) (.pivot 7 (.pivot 4 (.leaf 76) (.pivot 14 (.leaf 75) (.pivot 18 (.pivot 6 (.pivot 8 (.pivot 17 (.leaf 135) (.leaf 61)) (.leaf 36)) (.leaf 77)) (.leaf 138)))) (.pivot 6 (.pivot 8 (.pivot 4 (.leaf 150) (.pivot 17 (.pivot 12 (.pivot 14 (.leaf 75) (.pivot 18 (.leaf 109) (.leaf 138))) (.leaf 13)) (.leaf 61))) (.leaf 36)) (.leaf 77)))) (.pivot 4 (.pivot 14 (.pivot 6 (.pivot 12 (.pivot 5 (.leaf 99) (.pivot 17 (.leaf 70) (.leaf 61))) (.leaf 13)) (.leaf 77)) (.pivot 17 (.pivot 6 (.pivot 12 (.pivot 5 (.leaf 78) (.pivot 8 (.leaf 116) (.leaf 36))) (.leaf 13)) (.leaf 77)) (.leaf 61))) (.pivot 5 (.pivot 6 (.pivot 17 (.leaf 78) (.leaf 61)) (.leaf 24)) (.leaf 141)))) (.leaf 127)))) (.pivot 3 (.pivot 17 (.pivot 8 (.pivot 18 (.pivot 2 (.leaf 63) (.pivot 6 (.leaf 135) (.pivot 0 (.pivot 7 (.pivot 4 (.leaf 65) (.pivot 1 (.leaf 33) (.leaf 28))) (.pivot 16 (.pivot 14 (.leaf 87) (.pivot 1 (.pivot 4 (.leaf 98) (.leaf 93)) (.leaf 28))) (.leaf 34))) (.pivot 1 (.pivot 14 (.pivot 4 (.leaf 48) (.leaf 24)) (.leaf 151)) (.leaf 28))))) (.leaf 146)) (.leaf 60)) (.leaf 144)) (.pivot 1 (.pivot 2 (.pivot 0 (.pivot 5 (.pivot 4 (.leaf 26) (.pivot 17 (.pivot 14 (.leaf 154) (.pivot 18 (.pivot 8 (.leaf 153) (.leaf 60)) (.leaf 146))) (.leaf 144))) (.pivot 17 (.pivot 8 (.pivot 18 (.pivot 7 (.leaf 133) (.pivot 4 (.leaf 152) (.pivot 16 (.pivot 14 (.leaf 154) (.leaf 93)) (.leaf 34)))) (.leaf 146)) (.leaf 36)) (.leaf 144))) (.pivot 14 (.pivot 4 (.pivot 17 (.pivot 6 (.leaf 70) (.pivot 8 (.pivot 18 (.leaf 48) (.leaf 146)) (.leaf 60))) (.leaf 144)) (.pivot 5 (.pivot 8 (.pivot 17 (.pivot 18 (.leaf 153) (.leaf 146)) (.leaf 144)) (.leaf 60)) (.leaf 141))) (.leaf 145))) (.pivot 17 (.pivot 6 (.pivot 5 (.pivot 0 (.pivot 12 (.leaf 38) (.leaf 13)) (.pivot 14 (.pivot 4 (.leaf 70) (.pivot 12 (.leaf 122) (.leaf 13))) (.leaf 145))) (.pivot 11 (.pivot 4 (.leaf 108) (.pivot 0 (.pivot 8 (.pivot 18 (.leaf 135) (.leaf 146)) (.leaf 36)) (.leaf 141))) (.leaf 132))) (.leaf 77)) (.leaf 61))) (.leaf 127)))) 512 9216 (by decide +kernel)
theorem forces_003582 : MaskForcesClause (m := 19) fixedMasks 0 9728 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 15 (.pivot 4 (.pivot 0 (.pivot 14 (.pivot 8 (.leaf 68) (.pivot 16 (.leaf 79) (.pivot 7 (.leaf 93) (.leaf 34)))) (.pivot 8 (.leaf 98) (.pivot 16 (.pivot 5 (.leaf 82) (.leaf 36)) (.leaf 96)))) (.pivot 1 (.pivot 2 (.pivot 18 (.leaf 173) (.pivot 7 (.pivot 14 (.leaf 93) (.leaf 118)) (.pivot 16 (.leaf 25) (.leaf 34)))) (.pivot 14 (.pivot 7 (.leaf 93) (.pivot 16 (.leaf 25) (.leaf 34))) (.pivot 17 (.pivot 16 (.leaf 25) (.leaf 96)) (.leaf 66)))) (.leaf 31))) (.pivot 6 (.pivot 8 (.pivot 5 (.pivot 7 (.pivot 2 (.leaf 19) (.pivot 18 (.pivot 12 (.leaf 3) (.pivot 0 (.pivot 14 (.leaf 68) (.pivot 17 (.leaf 78) (.leaf 122))) (.leaf 54))) (.pivot 0 (.pivot 14 (.leaf 68) (.leaf 118)) (.pivot 1 (.leaf 33) (.leaf 31))))) (.leaf 102)) (.leaf 42)) (.leaf 117)) (.leaf 103))) (.pivot 14 (.pivot 4 (.pivot 0 (.pivot 8 (.leaf 98) (.leaf 60)) (.pivot 17 (.pivot 8 (.pivot 18 (.leaf 48) (.leaf 146)) (.leaf 60)) (.leaf 144))) (.pivot 8 (.pivot 5 (.pivot 7 (.pivot 6 (.pivot 2 (.leaf 19) (.pivot 17 (.pivot 0 (.leaf 120) (.pivot 18 (.leaf 135) (.leaf 146))) (.leaf 144))) (.leaf 103)) (.leaf 102)) (.leaf 42)) (.leaf 60))) (.leaf 44))) (.pivot 0 (.pivot 1 (.pivot 4 (.pivot 15 (.pivot 14 (.leaf 75) (.pivot 2 (.pivot 6 (.leaf 24) (.pivot 8 (.leaf 150) (.pivot 5 (.leaf 26) (.leaf 36)))) (.pivot 7 (.leaf 76) (.pivot 16 (.pivot 8 (.leaf 150) (.pivot 5 (.leaf 26) (.leaf 36))) (.leaf 34))))) (.pivot 14 (.pivot 2 (.pivot 17 (.leaf 154) (.leaf 144)) (.pivot 17 (.pivot 6 (.leaf 70) (.leaf 77)) (.leaf 61))) (.leaf 44))) (.pivot 14 (.pivot 2 (.pivot 5 (.pivot 15 (.leaf 75) (.pivot 17 (.leaf 154) (.leaf 144))) (.leaf 42)) (.pivot 6 (.pivot 15 (.leaf 75) (.pivot 8 (.pivot 17 (.pivot 5 (.leaf 104) (.leaf 42)) (.leaf 61)) (.leaf 60))) (.leaf 77))) (.pivot 15 (.pivot 6 (.pivot 7 (.pivot 5 (.pivot 2 (.leaf 15) (.pivot 18 (.pivot 12 (.pivot 8 (.leaf 3) (.leaf 117)) (.leaf 13)) (.leaf 118))) (.leaf 42)) (.leaf 102)) (.leaf 103)) (.leaf 44)))) (.leaf 127)) (.leaf 62))) 0 9728 (by decide +kernel)
theorem forces_002962 : MaskForcesClause (m := 19) fixedMasks 0 9216 := by
  exact mask_tree_join 9 forces_002963 forces_003582
theorem forces_001878 : MaskForcesClause (m := 19) fixedMasks 0 8192 := by
  exact mask_tree_join 10 forces_001879 forces_002962
theorem forces_000000 : MaskForcesClause (m := 19) fixedMasks 0 0 := by
  exact mask_tree_join 13 forces_000001 forces_001878

#print axioms forces_002963
#print axioms forces_003582
#print axioms forces_002962
#print axioms forces_001878
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1968, 2000, 2016, 768, 1280, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 257, 274, 276, 290, 296, 513, 530, 532, 580, 584, 1025, 1058, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[18, 260, 272, 516, 520, 528, 576], [34, 264, 288, 1028, 1032, 1056, 1088], [68, 520, 576, 1028], [129], [257], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12768, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨14752, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨47392, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨299360, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨268704, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨301344, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨366624, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨78048, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨77958, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨266630, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨10560, ⟨[(2,8), (3,8), (2,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨45318, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨110598, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨12300, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 576, 1028]⟩⟩,
  .edge ⟨299270, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(1,4), (2,4), (1,7), (2,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨266252, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 576, 1028]⟩⟩,
  .edge ⟨12409, ⟨[(1,4), (2,4), (2,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨266361, ⟨[(1,4), (2,4), (2,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨492, ⟨[(1,4), (2,4), (1,5), (3,5), (2,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨65772, ⟨[(1,4), (2,4), (1,5), (3,5), (2,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨117, ⟨[(1,4), (2,4), (0,7), (2,7), (0,8), (1,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨10630, ⟨[(1,5), (3,5), (1,7), (2,7), (2,9), (3,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨99404, ⟨[(1,4), (2,4), (1,5), (3,5), (2,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨98314, ⟨[(1,5), (3,5), (1,7), (3,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1107, ⟨[(1,4), (2,4), (0,7), (1,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1094, ⟨[(1,4), (2,4), (1,7), (2,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨13386, ⟨[(1,4), (2,4), (2,6), (3,6), (1,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨267338, ⟨[(1,4), (2,4), (2,6), (3,6), (1,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨1539, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12490, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨394, ⟨[(1,5), (3,5), (1,7), (3,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨74880, ⟨[(1,5), (3,5), (1,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨266346, ⟨[(1,4), (2,4), (2,6), (3,6), (1,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨9504, ⟨[(1,8), (3,8), (1,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨2595, ⟨[(1,4), (2,4), (0,7), (1,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨4707, ⟨[(1,4), (2,4), (0,7), (1,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨65689, ⟨[(1,5), (3,5), (0,7), (3,7), (0,8), (1,8)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332000, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨67209, ⟨[(1,5), (3,5), (0,7), (3,7), (0,9), (1,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨1584, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1605, ⟨[(1,4), (2,4), (0,7), (2,7), (0,9), (1,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨50688, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨82192, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨267849, ⟨[(1,4), (2,4), (2,6), (3,6), (0,7), (3,7), (0,9), (1,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨149056, ⟨[(1,4), (2,4), (0,9), (1,9), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278800, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨172294, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨426246, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨68265, ⟨[(1,4), (2,4), (1,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨3078, ⟨[(1,4), (2,4), (1,7), (2,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨2565, ⟨[(0,7), (2,7), (0,9), (2,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨4613, ⟨[(0,7), (2,7), (0,9), (2,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨2608, ⟨[(1,4), (2,4), (0,8), (1,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12809, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨266761, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨2985, ⟨[(1,4), (2,4), (1,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨51744, ⟨[(1,4), (2,4), (0,9), (2,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨42240, ⟨[(1,5), (3,5), (1,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨139276, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 576, 1028]⟩⟩,
  .edge ⟨8713, ⟨[(0,7), (3,7), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨393228, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 576, 1028]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49253, ⟨[(1,4), (2,4), (0,7), (2,7), (0,10), (1,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨409, ⟨[(1,5), (3,5), (0,7), (3,7), (0,8), (1,8)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨139781, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨197706, ⟨[(1,4), (2,4), (1,7), (3,7), (2,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨49417, ⟨[(1,5), (3,5), (0,7), (3,7), (0,10), (1,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨111680, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨147536, ⟨[(0,8), (2,8), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨282704, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9091, ⟨[(1,5), (3,5), (0,7), (1,7), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨197824, ⟨[(1,4), (2,4), (1,5), (3,5), (2,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨66764, ⟨[(1,4), (2,4), (1,5), (3,5), (2,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨147, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨9292, ⟨[(1,4), (2,4), (2,7), (3,7), (1,9), (3,9)], [68, 520, 576, 1028]⟩⟩,
  .edge ⟨163936, ⟨[(1,4), (2,4), (1,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨114697, ⟨[(1,5), (3,5), (0,7), (3,7), (0,10), (1,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12678, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨14102, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨98361, ⟨[(1,5), (3,5), (0,7), (3,7), (0,8), (1,8)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨75936, ⟨[(1,4), (2,4), (1,5), (3,5), (2,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨108576, ⟨[(1,4), (2,4), (1,5), (3,5), (2,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨10329, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨75968, ⟨[(1,5), (3,5), (1,8), (2,8), (2,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨81929, ⟨[(0,7), (3,7), (0,10), (3,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15370, ⟨[(1,4), (2,4), (2,6), (3,6), (1,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨1818, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨98412, ⟨[(1,4), (2,4), (1,5), (3,5), (2,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨2101, ⟨[(1,4), (2,4), (0,7), (2,7), (0,8), (1,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨204949, ⟨[(1,5), (3,5), (2,6), (3,6), (0,7), (2,7), (0,8), (1,8)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨49296, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨82064, ⟨[(1,5), (3,5), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨123392, ⟨[(1,5), (3,5), (0,9), (3,9), (0,10), (1,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨90624, ⟨[(0,9), (3,9), (0,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨74437, ⟨[(1,5), (3,5), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨281, ⟨[(0,7), (3,7), (0,8), (3,8)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨4720, ⟨[(1,4), (2,4), (0,8), (1,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨74384, ⟨[(1,5), (3,5), (0,8), (1,8), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨8796, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 576, 1028]⟩⟩,
  .edge ⟨1680, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1616, ⟨[(1,4), (2,4), (0,8), (2,8), (0,9), (1,9)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147555, ⟨[(1,4), (2,4), (0,7), (1,7), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨107056, ⟨[(1,5), (3,5), (0,8), (1,8), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨101388, ⟨[(1,4), (2,4), (1,5), (3,5), (2,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨151040, ⟨[(1,4), (2,4), (0,9), (1,9), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨2640, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨266560, ⟨[(2,6), (3,6), (2,8), (3,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨303664, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨9104, ⟨[(1,5), (3,5), (0,8), (1,8), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148547, ⟨[(1,4), (2,4), (0,7), (1,7), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨164108, ⟨[(1,5), (3,5), (2,7), (3,7), (1,10), (2,10)], [68, 520, 576, 1028]⟩⟩,
  .edge ⟨5020, ⟨[(1,5), (3,5), (2,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨13072, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨168720, ⟨[(1,5), (3,5), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨8976, ⟨[(0,8), (3,8), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨287232, ⟨[(0,9), (3,9), (0,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨166912, ⟨[(1,4), (2,4), (1,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147945, ⟨[(1,4), (2,4), (1,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨237574, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨152064, ⟨[(0,9), (2,9), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨8762, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨172042, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨8858, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨139744, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨9226, ⟨[(1,7), (3,7), (1,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74371, ⟨[(1,5), (3,5), (0,7), (1,7), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨107011, ⟨[(1,5), (3,5), (0,7), (1,7), (0,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨139654, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨58112, ⟨[(1,5), (3,5), (0,9), (3,9), (0,10), (1,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨11276, ⟨[(1,4), (2,4), (2,7), (3,7), (1,9), (3,9)], [68, 520, 576, 1028]⟩⟩,
  .edge ⟨393606, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨301088, ⟨[(1,4), (2,4), (2,6), (3,6), (1,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨393536, ⟨[(2,6), (3,6), (2,8), (3,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨284720, ⟨[(1,4), (2,4), (2,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨149552, ⟨[(1,4), (2,4), (0,8), (1,8), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨287792, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨140294, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨13369, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨9273, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨300032, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨168960, ⟨[(1,9), (2,9), (1,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨173056, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨58377, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨304128, ⟨[(1,9), (3,9), (1,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨149539, ⟨[(1,4), (2,4), (0,7), (1,7), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨278537, ⟨[(0,7), (3,7), (0,10), (3,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨155657, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨33043, ⟨[(1,5), (3,5), (0,7), (1,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨50245, ⟨[(1,4), (2,4), (0,7), (2,7), (0,10), (1,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393493, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨393510, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨147461, ⟨[(0,7), (2,7), (0,10), (2,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨333984, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨83466, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨280074, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨199690, ⟨[(1,4), (2,4), (1,7), (3,7), (2,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨150672, ⟨[(1,4), (2,4), (0,8), (1,8), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨150531, ⟨[(1,4), (2,4), (0,7), (1,7), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨2476, ⟨[(1,4), (2,4), (1,5), (3,5), (2,7), (3,7)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨110675, ⟨[(1,5), (3,5), (2,6), (3,6), (0,7), (1,7), (0,8), (2,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨5516, ⟨[(1,5), (3,5), (2,7), (3,7), (1,9), (2,9)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨83584, ⟨[(1,5), (3,5), (0,9), (1,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨395680, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨149929, ⟨[(1,4), (2,4), (1,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨51237, ⟨[(1,4), (2,4), (0,7), (2,7), (0,10), (1,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201856, ⟨[(1,5), (3,5), (1,9), (2,9), (2,10), (3,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨1929, ⟨[(1,5), (3,5), (0,7), (3,7), (0,9), (1,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨395141, ⟨[(1,5), (3,5), (2,6), (3,6), (0,7), (2,7), (0,9), (1,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨15635, ⟨[(1,4), (2,4), (2,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨53856, ⟨[(1,4), (2,4), (0,9), (2,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨294922, ⟨[(1,7), (3,7), (1,10), (3,10)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩,
  .edge ⟨205024, ⟨[(1,4), (2,4), (1,5), (3,5), (2,6), (3,6)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨57964, ⟨[(1,4), (2,4), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 576, 1028]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨59433, ⟨[(1,4), (2,4), (0,7), (3,7), (2,9), (3,9), (0,10), (1,10)], [18, 260, 272, 516, 520, 528, 576]⟩⟩,
  .edge ⟨34569, ⟨[(1,5), (3,5), (0,7), (3,7), (0,9), (1,9)], [34, 264, 288, 1028, 1032, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AdWbAMbVACwTABNHAAGBAAB8AAIDAAD-AAuJAAbdAAMfAABYAAONAADOAAQPAADMAASLAABUAAaFAAVlAADsAAXZAAAaAAZRAADqAAAGAAAeAAnFAAeNAACaAAmfAAhRAAB4AAjjAAB6AAlLAABUAADQAACWAApLAABUAAtfAAsjAAEgAAE0AACWAA6fAAxdAABYAA3FAA0jAAB6AA2NAACaAACMAA5jAAEgAAE0ABMdABFFABEPAA_hAABEABDRABCLAABIAAA0AAEsAACYABLNABKRABJLAABIAAA0AAEsAAAwAACWABtfABQdAABYABiJABTRAAB4ABVLAABUABXPAADMABZNAADOABhFABcjAAEgABgBABflAAEkAAEOAADwAAAmABqBABljAAEgABnRAAB4ABplAAEkAABgABsRAAB4AADEACJJABwNAADOAByRAADqAB0LAABUAB2PAADMACIFAB_lAB8BAB7DAAA-AABCAB-dAADsAACIACHZACCBAABsACGdACFjAAD0AACcAACIAAAGAAAmAChBACMDAAA-ACYFACTdACQjAACEACShAADAAAAyACXPACWhAABEAAAyAAC6ACglACdPACchAABEAAAyACfdAADsAAC6AAFaACpdACoRAClhAADAACnLAABIAACkAADEACvRACuhACtPAABEAAC6AACeAACIAEifAEBHAC0DAAD-ADQFAC3jAAB6AC5NAACaADFLAC8XAAEIADEJAC_BAAEaADBRAABIADDlAAEkAAEOAADYADNBADIdAAEiADMJADLZAAAaAAD0AACMADPZAAAaAABMADmBADTdAAEiADdJADWLAAEaADYRAAB4ADajAAEgADclAAEkAAEyADfjAAEgADlNADiRAAB4ADklAAEkAABgAACMAD2LADpjAAEgADrRAABIADtlAAEkAD1PAD0JADxhAABEADzdAAC6AAE0AAEwAAEKAEAJAD5jAAEgAD_dAD8lAAEkAD-RAAB4AAEyAAE0AAA0AEDjAAEgAEFRAAB4AEHlAAEkAEhFAEgNAERBAEMDAAA4AEOdAAEuAEQJAAAwAABgAEbPAEUhAABEAEadAEXDAAA4AEZJAAC6AADEAACuAEfJAEeDAAA4AABCAACCAAEOAAB-AHgHAFlFAEmDAAD-AFEBAEvJAEqLAAEaAEsNAAAwAEujAAB6AACcAE7dAEyjAAB6AE0NAACaAE2ZAAAaAE6LAE5RAABIAADoAACcAE9NAACaAE_ZAAAaAFDLAFCjAAB6AACMAADGAFiLAFVPAFINAACaAFKRAABIAFUJAFNjAAB6AFPZAAAaAFTdAFSlAAEUAADaAACWAAEsAFhJAFgdAFZlAAEUAFbNAACaAFdRAABIAFfjAAB6AAEOAACWAACYAFkXAAEIAABKAGzBAF-JAFpLAAEaAFrDAAD-AF9NAFuRAADEAF0lAFxdAAEoAFzXAACqAAB2AF8jAF3XAACqAF7ZAF6dAACMAAB2AAAKAABkAAAeAGWdAGBDAAD-AGNNAGIRAGFLAABIAGHXAAAUAABuAGKlAAEoAGMjAAEqAABkAGVLAGQRAABIAGSlAAEoAGUjAAEqAABkAAAeAGiNAGhPAGeRAGbLAABIAGdXAAAUAABuAGghAABEAABaAAC6AGsLAGlRAABIAGrlAGqPAGphAABEAABaAAC6AABgAGyZAGxXAGwDAACwAAAeAABuAADGAG1DAAD-AHNLAG4RAABIAHMJAHLdAG8lAAEUAHEPAG_hAABEAHDjAHCXAAESAABqAABkAHKZAHJjAHINAACMAAFgAABkAAASAACWAAEsAHfNAHeXAHRRAAAUAHdJAHWjAHVdAACMAACWAHclAHbdAHaZAACOAABsAACWAABkAAA0AABKAAAeAJ2BAI7DAHyFAHlNAAA4AHnjAAEWAHxLAHqJAAA0AHsRAABIAHwdAHvXAABoAADYAACMAACcAIELAH1JAAA0AH3RAABIAIDjAH-dAH7NAADQAH9XAAEmAADYAICPAIBhAABEAABaAAC6AADiAIWNAIHJAAA2AIVXAISjAILdAADgAIRPAIOhAABEAIQRAAAUAABaAAC6AIURAAAUAADiAABuAIwZAIvjAIcPAIbhAABEAAC0AImXAIlhAIkRAIhJAAFWAIjdAAFAAAC6AAAmAAAoAIuJAItRAIshAIrdAABaAAB2AAAoAAAmAABuAACcAI6lAI5JAI4dAI1PAACYAI3RAABgAAAmAAFYAADGAAAgAJDLAI-RAABIAJCPAJBhAABEAAAyAABCAJXNAJWlAJRRAJOJAJJdAABgAJLjAAEOAJNXAAAUAAB2AJQXAAAUAABuAJVPAJUhAABEAAAyAABCAAFaAJ1lAJ0FAJnJAJedAJdjAAE0AACcAJmjAJlhAJiPAABEAJkRAAEwAABCAAAyAACcAJrdAJqjAAE0AACcAJzXAJyZAJxPAJwhAABEAAAyAAC6AADGAABuAAAeAAFaAKWLAJ5RAABIAKVJAKUdAJ9lAAEUAKFFAKEDAKBNAAAeAKDjAAEWAAEOAAFaAKTjAKSZAKNPAKKhAABEAKMXAAESAABqAKRDAKQXAAESAABqAABCAAAgAAB-AACIAADEAL6JALpdAK-FAK1DAKkPAKdNAAA4AKhRAKgjAAEEAACcAKjjAAEWAACcAKmXAABoAKslAKpNAAA4AKrRAABgAAB0AK0ZAKvjAAEWAKzRAKyNAAA4AACcAAB0AAByAK9lAK8hAK5PAABEAK7RAABaAABCAAAyAAFaALUlALNNALCRAABgALIPALFhAABEALHjAACMAADiALMXALLZAACOAABsAABqALRPALQhAABEAAC0ALTRAABgAAAmALoZALnjALePALZhAABEALdDALcNAACMAAC0AAAyALgNAACMALmDALlhALkRAABaAAAmAAAoAAAeAAB-AAAgALvFALuDALtXAABoAAB2AACWAL5XAL4NAL3lAL2hAL1RAAAUAACIAACeAAEoAACAAABqAMQdAMPDAMIFAMFPAMANAAA4AMEZAMDRAACgAADEAADGAMHXAABoAABuAMONAMNXAMMRAAAUAADEAABqAAAqAAA0AMaXAMVNAMURAAAUAACIAMZFAMYDAABoAAA0AAAqAABuAWFTAQaJANvBAMgHAAB8ANGFAMxDAMkRAADqAMmLAAA0AMoPAACYAMqjAACEAMsZAABsAMwfAMvhAAECAAFQAAEeAMzNAAAwAM1jAACEANFhANCfAM5dAAC-AM7LAADSAM9RAADqANBlANAPAADIAABCAAEOANEZAABsAAEeAACGANaDANJRAADqANLLAAA0ANNPAACYANZNANYZANVdANSfAACWANUjAACMAADiANXXAADYAAFCAAFGAAAmANuNANdRAADqANpfANiLANhXAABuAABoANoPANldAAC6ANnXAADYAABoAABCANtlANsXAADYAABoAAFaAAA4AO3dANyRAADqAN0hAADAAOwNAOXZAN4LAADGAOGHAN7FAAAaAN9jAACMAN_lAACOAOFDAOCPAABAAOEXAADYAAFKAAEyAOIjAACMAOKlAACOAOSDAORFAOOPAAFgAOQXAADYAAFKAAB-AOWFAOVXAADYAAE8AAB-AOtfAOmLAObXAABuAOhHAOeFAADKAOgDAAD2AABoAOjjAACMAOlPAAC6AAFQAOoPAAC6AOqlAADsAOsXAADYAAAIAOvjAACMAAEeAOylAADsAO2ZAO1jAAD0AAEOAADaAPhHAPMFAPHDAO8RAADqAO-NAADKAPAjAAB6APCZAAAaAPGfAPFlAAFaAADaAAEeAPJjAAB6APLNAADKAADgAPcDAPVfAPQLAAD2APSPAAD6APUjAAD4AAE0APXLAAD2APbNAPaXAADYAAFOAACAAPgNAPfXAADYAABoAAA4AQXfAPkRAADqAPoLAPnhAADSAACuAQANAPrXAADYAP3PAPyDAPvFAAFgAPxhAADIAACuAP2jAP1hAADIAACuAAEmAP_jAP-FAP9hAP8DAADyAABCAACuAAFCAAFMAQMDAQFPAQEhAADIAACuAQLFAQKjAQJhAADyAACuAADwAAAmAQWjAQVFAQUlAQTPAQShAADIAACuAABCAAEoAAAeAADQAQZRAADqAACIASuBARTdAQeHAAB8AQuFAQpfAQiDAACWAQkjAACEAQmhAAC-AQoXAABqAAE8AQrjAACEAQtZAABsAAEeARCDAQxfAACWAQzhAADAARBNAQ6jAQ3ZAAD0AQ5lAADsAAAgARAZAQ_XAQ-RAAAUAADiAADUAAEeAAAuARSNARPfARGRAAEGARIhAAC-ARKlAADsAROjARNZAAD0AAAgAAB-ARRlAADsAAFaAAA4ARnFARWZAABsARYjAACEARaXAABqARmPARlNARkfARfDAAFgARhhAADCARjHAAB8AAE8AADuAACMAAE-ARpHAAB8AShNASKRARtXAAAUASDjARwlAAEOAR8fARzLAACcAR7DAR2PAACQAR6ZAR5hAAECAAC8AAAgAABoASCZASBDASAPAACQAAC6AABoAAAgASJfASIDASHPAACQAAE-AABoAADuASaPASZhASSLASPXAACmASRDAAEAAABoASYlASVXAACsASXDAAEAAABoAABgAABaASgfASfDASehAAECAABaAABCAAC6AStDASohASlPAAEAASnfAAECAAC6ASsPASrRAACQAABaAACUAAA4AUgdAUBDATUfATFFAS0RAAEGATEHAS3hAAAyAS5jAAB6AS7lAADsATDNAS-LAAAeATAPAAFgATCZAAAaAAFQAAEOAADEATRHATIhAAAyATQNATLRAAEGATNlAADsATPjAAD4AAEwAAAwATTRAAEGAADEATmFATjZATcPATZRAACgATbHAAAaAADEATeHAAAaATiRAThhAADAAABOAACCATllAADsAAEcAUANAT9ZAT2RATvPATsLAAAAATuXAAAUAAC2ATxlAADaATzXAAAUAT1jAAD0AADuAT8HAT5lAADsAT7jAAD0AAEwAADEAT_lAADsAAEcAAAwAUfNAUSfAURLAUGRAAEGAUIhAAC-AUQHAULFAAFeAUNjAACcAUPlAADsAAEwAADEAAA0AUeRAUVlAADsAUdZAUcHAUbLAUaPAAAAAACYAAA0AAFaAAEcAAEsAAA2AVsDAVHFAUwHAUljAAB6AUnZAAAaAUvNAUqPAAFgAUufAUthAAAyAAC8AAC6AACMAVGRAU5PAU0ZAACgAU2jAAEEAU4NAAFgAACMAVFfAVEhAU9jAABiAU_ZAAAWAVDNAVCXAAAUAAE-AACMAABOAAC6AADEAVbHAVaNAVZjAVMfAAD4AVYPAVPRAABCAVTLAVShAAFcAABaAVXXAVWhAACsAABaAAC2AAC6AAE0AAAwAVrNAVqRAVphAVgXAAAUAVojAVnLAVkPAAD8AVmlAAEOAAEoAAC2AAE0AACuAADEAAAwAWENAV3RAVwXAAAUAV2jAV1LAV0PAAD8AACYAAA0AAFAAWDHAWCfAWBLAWAhAV9FAAC0AV_XAACoAABoAABaAAA0AACWAADEAAA2Aa3NAZKBAXxJAXEdAWxHAWMjAACMAWafAWPhAACeAWRRAACIAWTFAAAwAWVDAACWAWXlAAEoAWZPAAC6AAEKAWwZAWdlAACOAWlPAWgFAAAaAWiRAACCAWkDAABAAABkAWnFAAAaAWpRAADEAWvDAWsLAAAiAWuXAACqAADuAABkAAEeAWzFAAAwAW1jAACMAW_fAW4DAACWAW-lAW7RAABgAW9PAAC6AABCAAB-AXDlAXCRAABgAADiAAB-AXGFAAAwAXWHAXVfAXSDAXLPAACYAXNLAAA0AXPRAADEAXRhAAAyAAFIAXUXAACqAABoAABYAXwfAXjDAXaLAAA0AXcRAAEsAXePAACYAXiZAXhhAAFEAAFIAAFGAXvXAXulAXnRAAAUAXthAXqLAACoAXsPAACsAABCAAE4AAE6AABoAABYAYxdAYwLAYNfAX8HAX3FAACAAX5DAACWAX7XAAFiAABoAX-FAACAAYMPAYHXAYCRAAAUAYEhAACmAYGDAACWAACyAYJjAACcAYLDAACWAABoAADMAYXjAYWPAYRHAAEqAYTDAADQAYVRAAD8AACyAADMAYvZAYuPAYnHAYcFAAAaAYmXAYfhAAAOAYhRAAAAAYjDAABAAYllAAEoAABkAADuAYpRAAAAAYtDAYsFAAAeAADiAACyAADMAAEeAABUAZJPAZILAY5RAY2ZAAAAAY4jAAD8AAD0AZHhAZGfAY9XAACmAZDDAZAFAAAeAZCjAACcAADWAZFjAACcAADWAABYAABaAABUAADMAa2DAZzPAZOFAAFgAZyZAZdLAZSRAAAAAZUhAAAOAZWHAABAAZcdAZbfAZaJAAC6AADEAAFkAACuAZxXAZgHAABAAZodAZnJAZkRAAAUAZmfAAC6AAFkAABUAZqRAAAUAZwfAZvJAZuhAACsAACuAABUAABYAABqAABsAadHAaIfAZ9FAZ4jAAB6AZ6ZAAAaAZ8hAAAyAAFQAZ_jAAD4AaHXAaGZAaDlAAFaAaFRAAAUAAFUAABsAABqAacdAaXZAaWJAaNlAACOAaPFAAAaAaVXAaSRAAAUAaUjAACMAAFUAABqAADMAabjAaaFAAB6AABsAAEeAABYAa1RAaodAanJAailAABgAamZAalhAABaAABSAAByAADMAa0hAazfAawFAatjAABiAavZAAAWAAD0AayXAAAUAABqAABYAABSAAFSAAA-AdVJAcmBAb3dAbQHAbJfAa-DAACWAbIFAbBjAAB6AbDhAACeAbFRAACIAbHlAAEoAAEOAAA4AbLjAAEqAbNRAADEAbPlAAEoAAEOAbkDAbTfAACWAbfjAbWFAAE0AbehAbZLAAA0AbbRAABaAbdPAACYAAAmAAAuAbhPAACYAbjLAAA0AACcAb2FAbnjAAE0Ab1hAbufAbrRAABaAbtPAAC6AABCAb0lAbxRAABaAbzPAAC8AABCAAFaAACGAAA4AcljAcYFAb7HAAB6AcFDAcEfAb_RAABiAcBhAADyAcDPAACYAAFIAABYAcXlAcWhAcPLAcKXAAC2AcMPAAC4AcORAAEwAABCAcVfAcSPAAC4AcURAAEwAABCAABYAAE4AAE6AckDAcjfAccHAAD4AcePAACYAcgLAAA0AciRAAEsAAAmAABYAAA4AABeAdUFAdHdAc2HAcrjAAB6ActZAAAaAc1fAcwPAAC6Ac0hAczDAAAyAAA-AACSAAEeAdGDAdBRAc-PAc7ZAACgAc9lAABgAABcAdAhAABaAABSAdFPAdEfAAC6AAFkAAFSAAA-AdTjAdKHAAB6AdSDAdRfAdORAABiAdQhAADyAACuAABYAAA-AABeAABWAADOAuSVAkpTAf4NAdbJAADOAeLBAdeFAABWAdsdAdhjAABeAdrHAdkDAAA-AdmfAABYAdqRAdphAACuAADyAABiAAB6Ad-HAdvDAAA-Ad1RAdyPAAFSAd0fAAFkAAC6Ad5PAd4hAABSAABaAd9ZAd8lAABcAABgAACgAeKjAeJZAeCfAAEeAeIPAeFhAACSAeHDAAA-AAAyAAC6AAAaAAB6Ae7dAeOjAABeAecFAeRDAAA4AeTfAABYAebHAeaPAeZLAeYRAAAmAAEsAAA0AACYAAD4Ae6HAexDAeglAAE6AeihAAE4AeqLAelfAABYAepPAeoRAABCAAEwAAC4AewXAevPAeuRAABCAAEwAAC4AAC2AezfAABYAe5RAe4hAe3PAAFIAACYAADyAABiAAB6AfjHAfQDAe_FAAA4AfPjAfChAACGAfKfAfFlAAFaAfJRAfIPAABCAAC8AABaAfORAfNPAABCAAC6AABaAAE0AfifAfXjAfWPAfVLAACcAAA0AACYAfhFAfahAAAuAfgLAffRAfePAAAmAACYAABaAAA0AAE0AACWAfrfAfqjAfpRAfolAAEOAAEoAADEAAEqAf3DAfuFAAA4Af2jAf1hAf0RAfzlAAEOAAEoAACIAACeAAB6AACWAhmBAf7DAAA-Ag_PAgWHAf_RAAFSAgNdAgChAABSAgEfAABYAgIFAgHXAABqAAAUAgMjAgLZAAD0AAAWAABiAgPJAADMAgVlAgSZAAByAgUhAABSAABaAABgAgsfAgZdAABYAgfZAgcjAAEeAgeFAABsAAB6AghJAADMAgrlAgqFAglXAABqAgpRAgojAAFUAACMAAAUAAAaAACOAg4FAg3jAgwXAABqAgyZAABsAg2lAg1RAAFUAAAUAAFaAAD4Ag-jAg9ZAg8hAAFQAAAyAAAaAAB6AhlFAhCZAABsAhYLAhFXAABqAhXHAhQdAhPRAhKfAABYAhMJAABUAhOhAACuAACsAAAUAhSJAABUAhWRAhVfAAFkAAC6AAAUAABAAhkRAhjhAhiHAhddAACuAhffAAFkAhhJAADEAAC6AABAAAAOAAAAAAFgAjAJAiBdAhqPAADMAhsLAABUAh8RAhvhAABaAhxfAABYAh7XAh2DAh1jAADWAACcAh6FAh5jAADWAACcAAAeAACmAiAZAh_jAAD0AAD8AAAAAiDLAABUAinfAiejAiHZAAEeAiJPAADMAiRHAiQRAiNDAACyAiPFAADiAAAeAAAAAidFAiUXAADuAichAibRAiaDAiZlAABkAAEoAABAAAAAAAAOAAAaAigPAADMAimHAilDAikRAACyAAD8AADQAAEqAi5HAi4FAirPAADMAixXAiwjAivDAABoAACWAACcAi3RAi2hAi1DAACyAACWAACmAAAUAACAAi_FAi-DAi9XAABoAAFiAACWAACAAjudAjtFAjeHAjFfAABYAjTDAjIXAABoAjKlAAE6AjSRAjNhAAE4AjRLAjQPAABCAACsAACoAAAUAjdLAjcRAjbPAjYZAAFGAjahAAFIAAFEAACYAAEsAAA0AjgfAABYAjkDAjjXAABoAACqAjsPAjrLAjqRAjphAAFIAAAyAADEAAA0AACYAAAwAkCHAkBFAkAjAj3fAj0lAAB-Aj2RAADiAABgAj_DAj6lAAB-Aj-RAj9PAABCAAC6AABgAACWAACMAAAwAkojAkbfAkGZAAEeAkalAkTPAkSFAkRRAkMDAABkAkQLAkPXAADuAACqAAAiAADEAAAaAkZFAkYRAkXDAABkAABAAACCAAAaAACOAknhAkmRAklFAkkDAkjlAkiPAAEKAAC6AAEoAACWAAAwAACIAACeAACMAqVJAoCBAmRdAlGDAkvNAAA2Ak9RAkyHAADEAk0fAACWAk2LAAA0Ak4hAABaAk8FAk7XAABoAACoAAC0AlFXAlAjAAFAAlCLAAA0AlEPAACYAAD8AAAUAlsFAlZHAlKNAAAwAlMRAADEAlOhAACuAlYXAlRjAAE0AlTLAAC2AlXPAlWlAAEoAAEOAAD8AAAUAlbNAAAwAldjAAE0AlrfAlgPAAC6AlqRAlnLAlkXAAC2AlmhAABaAACsAlphAABaAAFcAABCAAD4AmEHAlvRAADEAl9PAlyfAAC6Al0hAABOAl8jAl7ZAl4NAACMAl6XAAE-AAAUAAAWAABiAmDZAmCjAmBNAACMAAFgAAEEAACgAmQjAmPZAmINAACMAmOPAmLfAAC6AmNhAAC8AAAyAAFgAAAaAAB6AmxDAmUNAAA2AmifAmXRAAEsAmhlAmaZAAEcAmcHAAFaAmeLAAA0AmgPAACYAAAAAADsAmkLAAA0AmwRAmvhAmoHAADEAmuFAmtjAmslAAEwAADsAACcAAFeAAC-AAEGAnffAnOFAm1NAAAwAm5ZAm4lAAEcAADsAnBRAm8HAADEAnAlAm_jAAEwAAD0AADsAnJPAnIlAnHXAnGjAADuAAD0AAAUAADaAnNLAnMXAAC2AAAUAAAAAnSZAnRlAAEcAADsAnaPAnZHAnWRAACCAnYhAABOAADAAAAaAneRAndHAADEAAAaAACgAnvFAnkHAnjRAADEAAEGAnuhAnnNAAAwAntRAnslAnrjAAEwAAD4AADsAAEGAAAyAoBRAnyHAADEAoAhAn_jAn-lAn3NAAEOAn9LAn8PAn7ZAAFQAAAaAAFgAAAeAADsAAB6AAAyAAEGApedApLFApKHAoTNAoIDAAA4AoOhAoLPAACUAoNRAABaAACQAoSPAoRfAAC6AAECAAEAAorRAocPAoXfAAC6AoZDAABCAobhAABaAAECAoehAABaAomLAohlAABgAolXAokDAABoAAEAAACsAoqXAopDAABoAAEAAACmApJXAo0jAovfAADuAoxDAABoAozPAAE-AACQApIlAo9fAo4ZAAAgAo6DAABoAo8PAAC6AACQApHLApADAABoApGPApDZAAAgApFhAAC8AAECAACQAACcAAEOAAAUAAB8ApdZApcjApbXApQPAAE-ApSNAACMApUfAADuApaDApZhApYHAAE8AAB8AADCAAFgAABqAACEAABsAqUHAqFFApyDApjNAAA4ApnfApmlAAFaAADsApxRApwhApvlApsjAAB-ApuZAAAgAAD0AADsAAC-AAEGAqEfAqDhAp2NAAAuAp-jAp5ZAAEeAp7XAADUAp9RAADiAAAUAqCZAqBlAAAgAADsAAD0AADAAACWAqLfAqKjAqJZAAEeAABsAACEAqTDAqSjAqRhAqQXAAE8AABqAAC-AACEAACWAAB8AtBBAr6dArRHAqcfAqbRAACIAADqArQRArNLAq2NAqrDAqijAADQAqkFAAAeAqmlAAEoAqoPAABCAqqhAACuAADIAqzPAquFAAAmAqwjAADwAqyhAACuAADyAq1hAACuAADIArMXArBPAq6jAAFMAq8FAAFCAq-hAACuArADAABCAADyArHDArEjAAEmArGhAACuAADIArLFArKhAACuAADIAAFgAADYArPhAACuAADSAADqArnFArYDArVNAAA4ArXXAABoAADYArgfArfLArcNAACAAreXAAFOAADYAAD2ArmLArlPArkjAAE0AAD4AAD6AAD2ArtDArsjArrNAADgAADKAAB6Ar5RAr4NAr3jAr2ZArzfAAEeAr1lAADaAAFaAAAaAAB6AADKAADqAtARAs_hAsENAsDlAsAZAADaAsCjAAEOAAD0AADsAseZAsJfAsIjAAEeAACMAsRLAsQPAsPlAsOXAAAIAADYAADsAAC6AsdXAsYHAsXjAsWPAAFQAAC6AACMAscFAsbDAABoAAD2AADKAABuAs-LAsxHAswjAsvlAsoDAslFAAB-AsnXAAE8AADYAsqFAAB-AsuPAstXAAFKAADYAAFgAACOAACMAs9FAs8jAs7lAs2DAAEyAs6PAs5XAAFKAADYAABAAACOAACMAAAaAADGAADAAADqAuRHAtsFAtZDAtGNAAA4AtYRAtNfAtKlAAFaAtMXAABoAADYAtVLAtQPAABCAtUdAtTXAABoAADYAAC6AtXXAABoAABuAADqAtrRAtqLAtpPAteNAAAmAtgZAAFGAtkdAtjXAAFCAADYAtofAtnjAADiAACMAACWAACYAAA0AADqAuCDAuBNAuAjAtxhAACGAt1fAt0ZAAEeAABsAt_dAt-LAt9RAt6lAAEOAt8PAABCAADIAADqAADSAAC-AACEAAAwAuQRAuPLAuOPAuNjAuMZAuJfAAEeAuLhAAFQAAECAABsAACEAACYAAA0AADqAAB8A3-TA2NfAzQHAw7BAwcLAu5JAukdAubXAABuAuhNAueFAAAqAugDAAA0AABoAujRAACIAAAUAumDAAA0AuuFAupNAAAqAurXAABqAutRAADEAAAUAuyPAuxXAABuAABoAu4NAu1ZAADGAu3RAADEAACgAAA4AvLdAvGFAu9XAABqAu_NAACAAvBlAAEoAvDhAACeAvFRAACIAAAUAvIDAACWAvKXAAB2AABoAv3FAvilAvPZAAAgAvRjAAB-AvbPAvaNAvVDAAAeAvXhAAAoAvZRAAAmAABaAACMAvhhAveDAAAyAvgNAAC0AACMAABEAvqNAvnPAvmRAAAmAABgAvphAAC0AABEAv2RAvxPAvuXAABqAvwZAABsAACOAv1hAv0jAADiAACMAABEAABgAwBDAv6lAAFaAv8hAAAyAwAPAv_RAABCAABaAABEAwTPAwSXAwNlAwGZAAByAwMjAwJRAAB0AwLNAACcAAA4AAEWAwRNAwQRAAB0AABgAAA4AABoAwbNAwYRAwXjAACcAAEWAwajAACcAAEEAAA4Aw6RAwfJAADEAwhdAACIAw5lAwyFAwljAAB-AwnZAAAgAwtPAwqDAABCAwsXAABqAAESAwxhAwwXAABqAAESAABEAw0DAAFaAw4NAw3jAAEOAAEWAAAeAAEUAABIAx3DAxwLAxdNAxAlAAFaAxCFAAAeAxQJAxNdAxGXAABuAxIZAADGAxKPAAC6AxMhAAAyAABEAxPjAACcAAE0AxadAxTjAACcAxVhAAAyAxZPAxYRAABCAAEwAABEAxcjAACcAAE0AxflAAFaAxlRAxiPAABCAxkhAAAyAABEAxpJAxoXAABuAAAUAxvdAxujAxtXAAB2AAAUAAEOAABgAx2RAxzPAABCAx1hAAAyAABEAABIAzBFAywLAyfNAyGZAx9lAAAgAx_JAADGAyBdAAFYAyFPAyERAAAmAABgAACYAyIjAACcAycPAyTXAyMJAABuAyORAAAmAyQhAAAoAySdAAB2AABaAyVhAAAoAyXRAAAmAybJAyadAAC6AAFAAAFWAyehAAC0AABEAyvJAyiXAABuAymjAylRAADiAAAUAyudAypPAAC6AythAysRAABaAAAUAABEAADgAAA2AzAJAy_RAy0jAADiAy6dAy3PAAC6Ay5hAABaAABEAy-NAy9XAADYAAEmAADQAABIAAA0AzPNAzOjAzFLAACcAzNJAzMRAzJdAACMAzLXAADYAABoAABIAAA0AAEWAAA4A1MFAz_BAz-DAznLAzWNAAAeAzYXAABKAzmRAzbJAAA0AzjjAzelAABkAzgdAACWAziZAABsAACOAzldAACWAACMAAAUAz9RAzqJAAEsAzsdAACWAz8lAz1PAzwZAAASAzyjAABkAz0NAAFgAACMAz7hAz4jAABkAz6XAABqAAESAABEAAEUAABIAAD-A01JA0edA0TNA0KLA0FZAADGA0HXAABuA0JDAAAeAACwA0SRA0NlAABgA0PPAAC6A0RhAABaAABEAABIA0VPAAC6A0ZRA0YhAABaAABEA0dLA0cXAABuAAAUAABIA00DA0pNA0iLAAAeA0oRA0nlA0mjAABkAAEqAAEoAABIA0vRA0ulA0tjAABkAAEqAAEoA0zLA0yXAABuAAAUAABIAAD-A1LLA1KDA05NAAAeA1JRA1ElA09jAABkA1DXA1AZAAAKA1CdAAB2AACMAACqA1IdA1HXAAB2AACqAAEoAADEAAD-AAEaA2MDA1vBA1SLA1RXAABKAAEIA1gPA1VJAACYA1XdAACWA1flA1eNA1dRA1cjAAEOAAB6AABIAACaAAEUA1uNA1tRA1kJAAEsA1sjA1rZA1odAACWA1qlAADaAAEUAAAaAAB6AABIAACaA2FJA16dA15NA14ZA11LAADGA13jAACMAAB6AAAaAACaA2EjA2DNA2CZA1_LAACcA2BRAADoAABIAAAaAACaAAB6A2LLA2KNA2JjAACcAAB6AAAwAAEaAAD-A2vHA2ujA2tRA2slA2TFAAB-A2VNAAEOA2lBA2cPA2ZJAACCA2bDAABCAAA4A2khA2fdAACuA2jDA2iJAADEAAC6AAA4AABEA2rDA2qdA2pJAABgAAAwAAEuAAA4AAEkAAB4AAEgA39DA3iFA3NBA2-LA21JAAA0A29jA24dAAE0A28lA27RAAEyAAB4AAEkAAEgA3MjA3LRA3KlA3DPAAEKA3FJAAEwA3JhA3IdAAE0AAC6AABEAAEkAABIAAEgA3hdA3YJA3XjA3SNAACMA3WRA3VlAABgAAEkAAB4AAEgA3gLA3fRA3ejA3dlAAEyAAEkAAEgAAB4AAEaAAEiA38jA37NA3wLA3pBA3oZAABMAAAaA3vdA3sJAACMA3uZAAD0AAAaAAEiA36XA3zJAADYA35BA34RA33lAAEOAAEkAABIAAEaAAEIAACaAAB6AAD-A5iHA5DfA4oJA4RBA4KdA4FRAACIA4HhAACeA4JPAAC6AABEA4MRAADEA4QhA4PLAACkAABIAADAA4nDA4cFA4VlAAFaA4ZPA4YdAAC6AADsA4bhAAAyAABEA4idA4fPAAC6A4hhAAAyAABEA4mjA4lhAAAyAADAAACEAAA-A5CNA5BRA5ALA4_PA4uFAAAmA44lA4xZAAAGA43BA40dAACIA42jAACcAAD0AABsA48BA47dAACIAADsA4-DAABCAAA-AADMAABUAADqAADOA5hdA5QJA5JBA5IRAADEAAB4A5PjA5ORA5NlAABgAAEkAAB4AAEgA5gRA5fLA5ePA5dNA5WFAAAmA5cjA5ZBAADwA5blAAEOAAEkAAEgAADOAADMAABUAAB4AABYA6qBA6pDA6EJA55fA5odAACWA5wFA5rNAAAwA5tRAAEsA5vLAAA0AABIA5yPAACYA54hA51RAAEsA53LAAA0AABIAABEA6DdA5-FA59jAAE0AAEgA6CjA6BNAACMAACaAAB6AABYA6YdA6NFA6MLA6JfAACWA6LjAAE0AAEgAABUA6XNA6QfAACWA6WRA6VjA6ULAADQAABUAAB6AAB4AACaA6ofA6nNA6mPA6lLA6eFAAAeA6klA6jZA6iRAAAGAADqAAAaAADsAABUAADMAADOAABYAAD-AAB8"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 4, 8), (1, 4, 9), (1, 5, 8), (1, 5, 10), (2, 4, 8), (2, 4, 9), (2, 6, 9), (2, 6, 10), (3, 5, 8), (3, 5, 10), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

#print axioms checked_021
#print axioms checked_022

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13357
