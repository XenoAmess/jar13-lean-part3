module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[27, 54, 408, 45, 680, 645, 1224, 774, 7496, 6528, 12294, 12712, 13056, 21760, 1632, 20936, 20019, 691, 10291, 24672, 1235, 387, 10880, 26112, 19584, 18504, 1360, 18515, 11848, 20560, 6147, 12336, 6952, 21635, 25904, 25288, 19715, 25779, 1253, 6197, 10245, 6790, 22022, 437, 19973, 12931, 6168, 20555, 10280, 25419, 7376, 11488, 811, 21344, 22059, 10672, 19299, 20008, 11011, 6917, 11032, 797, 25424, 816, 19285, 18533, 19168, 24662, 25862, 21656, 25758, 1613, 1382, 13664, 430, 22064, 6832, 19736, 18896, 10270, 19998, 12677, 13539, 13645, 13525, 12317, 1355, 19758, 12952, 6190, 19765, 21685, 10630, 12331, 25899, 670, 25885, 22045, 11619, 11598, 25768, 24653, 20582, 13904, 18918, 1622, 20965, 25733, 7398, 7525, 25299, 25045, 7758, 13899, 21678, 19158, 21325, 7765, 11478, 11859, 21219, 21198, 25038]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 15) fixedMasks 152 0 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.leaf 2) (.pivot 9 (.pivot 5 (.leaf 4) (.pivot 6 (.pivot 10 (.leaf 6) (.pivot 14 (.pivot 13 (.leaf 35) (.pivot 1 (.pivot 11 (.leaf 25) (.pivot 0 (.leaf 0) (.pivot 2 (.leaf 95) (.leaf 40)))) (.pivot 12 (.leaf 29) (.pivot 2 (.pivot 0 (.leaf 5) (.pivot 11 (.leaf 25) (.leaf 30))) (.leaf 10))))) (.pivot 12 (.pivot 13 (.leaf 88) (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 2 (.leaf 95) (.pivot 11 (.leaf 46) (.leaf 40)))) (.pivot 2 (.pivot 0 (.leaf 5) (.pivot 11 (.leaf 46) (.leaf 36))) (.leaf 68)))) (.leaf 13)))) (.pivot 13 (.pivot 12 (.leaf 88) (.pivot 2 (.pivot 11 (.leaf 22) (.pivot 0 (.leaf 5) (.pivot 1 (.leaf 95) (.leaf 30)))) (.pivot 10 (.pivot 14 (.leaf 23) (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 11 (.leaf 22) (.leaf 65))) (.leaf 102))) (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 11 (.leaf 22) (.leaf 109))) (.leaf 72))))) (.pivot 2 (.pivot 1 (.leaf 95) (.pivot 14 (.pivot 10 (.pivot 0 (.leaf 5) (.pivot 11 (.leaf 24) (.pivot 12 (.leaf 69) (.leaf 30)))) (.pivot 0 (.leaf 5) (.pivot 11 (.pivot 12 (.leaf 46) (.leaf 73)) (.leaf 98)))) (.leaf 19))) (.pivot 14 (.pivot 10 (.pivot 12 (.leaf 69) (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 11 (.leaf 24) (.leaf 40))) (.leaf 10))) (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 11 (.pivot 12 (.leaf 46) (.leaf 73)) (.leaf 40))) (.leaf 72))) (.leaf 19)))))) (.pivot 12 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 11 (.leaf 46) (.pivot 2 (.pivot 5 (.leaf 1) (.pivot 6 (.pivot 14 (.leaf 29) (.pivot 10 (.leaf 6) (.pivot 13 (.leaf 10) (.leaf 23)))) (.pivot 10 (.pivot 13 (.leaf 10) (.pivot 14 (.leaf 69) (.leaf 19))) (.leaf 14)))) (.pivot 14 (.pivot 6 (.leaf 29) (.pivot 10 (.leaf 69) (.pivot 5 (.pivot 13 (.leaf 31) (.leaf 40)) (.leaf 14)))) (.pivot 10 (.pivot 6 (.leaf 6) (.pivot 5 (.pivot 13 (.leaf 31) (.leaf 40)) (.leaf 65))) (.leaf 44)))))) (.pivot 10 (.pivot 11 (.leaf 46) (.pivot 2 (.pivot 0 (.pivot 13 (.leaf 85) (.pivot 5 (.leaf 3) (.pivot 6 (.leaf 6) (.pivot 14 (.leaf 69) (.leaf 19))))) (.pivot 14 (.leaf 69) (.pivot 6 (.leaf 6) (.pivot 5 (.pivot 13 (.leaf 31) (.leaf 58)) (.leaf 56))))) (.leaf 7))) (.pivot 11 (.leaf 46) (.pivot 2 (.pivot 0 (.pivot 13 (.leaf 85) (.pivot 5 (.leaf 3) (.pivot 6 (.pivot 14 (.leaf 29) (.leaf 23)) (.leaf 14)))) (.pivot 13 (.pivot 5 (.leaf 31) (.pivot 6 (.pivot 14 (.leaf 29) (.leaf 36)) (.leaf 14))) (.leaf 58))) (.leaf 7))))) (.pivot 13 (.pivot 1 (.pivot 0 (.leaf 0) (.pivot 11 (.pivot 5 (.leaf 48) (.pivot 6 (.pivot 10 (.leaf 6) (.pivot 14 (.leaf 25) (.leaf 13))) (.pivot 10 (.pivot 14 (.leaf 24) (.leaf 53)) (.leaf 14)))) (.pivot 2 (.pivot 14 (.pivot 5 (.leaf 1) (.pivot 6 (.leaf 67) (.pivot 10 (.leaf 70) (.leaf 14)))) (.pivot 5 (.leaf 1) (.pivot 6 (.pivot 10 (.leaf 6) (.leaf 13)) (.leaf 53)))) (.leaf 59)))) (.pivot 2 (.pivot 14 (.pivot 0 (.pivot 5 (.leaf 3) (.pivot 6 (.leaf 101) (.pivot 10 (.leaf 107) (.leaf 14)))) (.pivot 11 (.pivot 5 (.leaf 48) (.pivot 6 (.leaf 25) (.pivot 10 (.leaf 24) (.leaf 14)))) (.leaf 30))) (.pivot 10 (.pivot 5 (.pivot 0 (.leaf 3) (.pivot 11 (.leaf 48) (.leaf 30))) (.pivot 6 (.leaf 6) (.leaf 53))) (.leaf 13))) (.leaf 7))) (.leaf 12))))) 152 0 (by decide +kernel)
theorem forces_000276 : MaskForcesClause (m := 15) fixedMasks 24 128 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 2 (.pivot 12 (.leaf 46) (.pivot 13 (.leaf 40) (.pivot 8 (.pivot 9 (.leaf 61) (.pivot 14 (.pivot 5 (.leaf 3) (.pivot 6 (.leaf 25) (.pivot 10 (.leaf 77) (.leaf 14)))) (.pivot 5 (.leaf 3) (.pivot 6 (.pivot 10 (.leaf 26) (.leaf 23)) (.leaf 19))))) (.pivot 14 (.pivot 5 (.leaf 3) (.pivot 6 (.leaf 25) (.pivot 9 (.pivot 10 (.leaf 44) (.leaf 73)) (.leaf 12)))) (.pivot 5 (.leaf 3) (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 71) (.leaf 13)) (.leaf 12)) (.leaf 19))))))) (.pivot 12 (.leaf 46) (.pivot 13 (.pivot 8 (.pivot 9 (.leaf 60) (.pivot 14 (.pivot 5 (.leaf 48) (.pivot 6 (.leaf 25) (.pivot 10 (.leaf 77) (.leaf 14)))) (.pivot 5 (.leaf 48) (.pivot 6 (.pivot 10 (.leaf 26) (.leaf 42)) (.leaf 102))))) (.pivot 14 (.pivot 5 (.leaf 48) (.pivot 6 (.leaf 25) (.pivot 9 (.pivot 10 (.leaf 23) (.leaf 72)) (.leaf 7)))) (.pivot 5 (.leaf 48) (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 28) (.leaf 13)) (.leaf 7)) (.leaf 102))))) (.leaf 10))))) (.pivot 12 (.leaf 46) (.pivot 13 (.pivot 14 (.pivot 9 (.pivot 8 (.leaf 60) (.pivot 6 (.leaf 25) (.pivot 1 (.pivot 2 (.leaf 79) (.pivot 5 (.leaf 48) (.pivot 10 (.leaf 23) (.leaf 38)))) (.leaf 21)))) (.pivot 2 (.pivot 1 (.leaf 79) (.pivot 5 (.leaf 48) (.pivot 6 (.leaf 25) (.pivot 8 (.pivot 10 (.leaf 77) (.leaf 14)) (.leaf 21))))) (.leaf 5))) (.pivot 8 (.pivot 9 (.leaf 60) (.pivot 2 (.pivot 1 (.leaf 79) (.pivot 5 (.leaf 48) (.pivot 6 (.pivot 10 (.leaf 26) (.leaf 33)) (.leaf 120)))) (.leaf 5))) (.pivot 1 (.pivot 2 (.leaf 79) (.pivot 5 (.leaf 48) (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 28) (.leaf 13)) (.leaf 5)) (.leaf 106)))) (.leaf 21)))) (.pivot 8 (.pivot 10 (.pivot 9 (.pivot 5 (.leaf 63) (.pivot 6 (.leaf 26) (.pivot 14 (.leaf 77) (.leaf 19)))) (.pivot 1 (.pivot 2 (.pivot 5 (.leaf 1) (.pivot 6 (.leaf 26) (.pivot 14 (.leaf 77) (.leaf 19)))) (.leaf 5)) (.leaf 45))) (.pivot 9 (.pivot 1 (.pivot 2 (.leaf 7) (.pivot 5 (.leaf 63) (.pivot 6 (.pivot 14 (.leaf 25) (.leaf 107)) (.leaf 38)))) (.pivot 14 (.pivot 5 (.leaf 63) (.pivot 6 (.leaf 25) (.leaf 82))) (.leaf 33))) (.pivot 14 (.pivot 1 (.pivot 2 (.pivot 5 (.leaf 1) (.pivot 6 (.leaf 25) (.leaf 14))) (.leaf 5)) (.leaf 45)) (.leaf 23)))) (.pivot 2 (.pivot 1 (.pivot 9 (.pivot 10 (.pivot 5 (.leaf 1) (.pivot 6 (.leaf 105) (.pivot 14 (.leaf 80) (.leaf 19)))) (.pivot 5 (.leaf 1) (.pivot 6 (.pivot 14 (.leaf 25) (.leaf 13)) (.leaf 73)))) (.leaf 12)) (.leaf 21)) (.leaf 81)))))) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 2 (.pivot 9 (.pivot 8 (.leaf 61) (.pivot 12 (.pivot 10 (.pivot 6 (.leaf 71) (.pivot 5 (.leaf 3) (.pivot 13 (.leaf 85) (.pivot 14 (.leaf 97) (.leaf 19))))) (.pivot 13 (.leaf 85) (.pivot 5 (.leaf 3) (.pivot 6 (.pivot 14 (.leaf 29) (.leaf 24)) (.leaf 51))))) (.leaf 9))) (.pivot 13 (.pivot 12 (.leaf 85) (.pivot 14 (.pivot 5 (.leaf 3) (.pivot 6 (.leaf 101) (.pivot 8 (.pivot 10 (.leaf 96) (.leaf 14)) (.leaf 9)))) (.pivot 5 (.leaf 3) (.pivot 6 (.pivot 8 (.pivot 10 (.leaf 26) (.leaf 24)) (.leaf 9)) (.leaf 66))))) (.leaf 22))) (.pivot 8 (.pivot 12 (.pivot 9 (.pivot 10 (.pivot 5 (.leaf 63) (.pivot 6 (.leaf 26) (.pivot 13 (.leaf 12) (.pivot 14 (.leaf 13) (.leaf 19))))) (.pivot 5 (.leaf 63) (.pivot 13 (.leaf 12) (.pivot 6 (.pivot 14 (.leaf 29) (.leaf 24)) (.leaf 51))))) (.pivot 10 (.pivot 6 (.leaf 26) (.pivot 13 (.pivot 5 (.leaf 31) (.pivot 14 (.leaf 13) (.leaf 66))) (.leaf 22))) (.pivot 13 (.pivot 5 (.leaf 31) (.pivot 6 (.pivot 14 (.leaf 29) (.leaf 24)) (.leaf 14))) (.leaf 22)))) (.pivot 9 (.pivot 5 (.leaf 63) (.pivot 6 (.pivot 10 (.leaf 26) (.pivot 13 (.pivot 14 (.leaf 62) (.leaf 24)) (.leaf 10))) (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 23) (.leaf 102)) (.leaf 10)) (.leaf 108)))) (.leaf 41))) (.pivot 12 (.pivot 13 (.pivot 5 (.leaf 31) (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 103) (.pivot 14 (.leaf 29) (.leaf 24))) (.leaf 7)) (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 23) (.leaf 104)) (.leaf 72)) (.leaf 7)))) (.leaf 92)) (.leaf 9))))) (.pivot 8 (.pivot 9 (.pivot 10 (.pivot 6 (.leaf 26) (.pivot 5 (.leaf 63) (.pivot 14 (.pivot 12 (.leaf 13) (.pivot 1 (.pivot 2 (.leaf 7) (.pivot 13 (.leaf 23) (.leaf 40))) (.leaf 30))) (.pivot 2 (.pivot 1 (.leaf 7) (.pivot 12 (.pivot 13 (.leaf 12) (.leaf 19)) (.leaf 30))) (.leaf 65))))) (.pivot 5 (.leaf 63) (.pivot 14 (.pivot 6 (.pivot 13 (.leaf 62) (.pivot 2 (.pivot 1 (.leaf 7) (.pivot 12 (.leaf 29) (.leaf 30))) (.leaf 40))) (.pivot 2 (.pivot 1 (.leaf 7) (.pivot 12 (.pivot 13 (.leaf 12) (.leaf 51)) (.leaf 30))) (.leaf 38))) (.leaf 24)))) (.pivot 13 (.pivot 2 (.pivot 14 (.pivot 1 (.pivot 5 (.leaf 1) (.pivot 6 (.leaf 67) (.pivot 10 (.leaf 68) (.leaf 14)))) (.pivot 12 (.pivot 5 (.leaf 31) (.pivot 6 (.leaf 29) (.pivot 10 (.leaf 13) (.leaf 14)))) (.leaf 30))) (.pivot 10 (.pivot 5 (.pivot 1 (.leaf 1) (.pivot 12 (.leaf 31) (.leaf 30))) (.pivot 6 (.leaf 26) (.leaf 66))) (.leaf 24))) (.leaf 5)) (.leaf 22))) (.pivot 12 (.pivot 1 (.pivot 2 (.pivot 13 (.leaf 10) (.pivot 14 (.pivot 5 (.leaf 1) (.pivot 6 (.leaf 29) (.pivot 9 (.pivot 10 (.leaf 42) (.leaf 51)) (.leaf 22)))) (.pivot 5 (.leaf 1) (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 105) (.leaf 24)) (.leaf 22)) (.leaf 19))))) (.pivot 13 (.pivot 14 (.pivot 5 (.leaf 31) (.pivot 6 (.leaf 29) (.pivot 9 (.pivot 10 (.leaf 23) (.leaf 38)) (.leaf 5)))) (.pivot 5 (.leaf 31) (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 103) (.leaf 24)) (.leaf 5)) (.leaf 65)))) (.leaf 40))) (.leaf 21)) (.leaf 9))))) 24 128 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 15) fixedMasks 24 0 := by
  exact mask_tree_join 7 forces_000003 forces_000276
theorem forces_000754 : MaskForcesClause (m := 15) fixedMasks 40 16 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 10 (.pivot 7 (.leaf 6) (.pivot 9 (.leaf 14) (.pivot 11 (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 8 (.leaf 86) (.pivot 12 (.leaf 30) (.pivot 13 (.leaf 48) (.leaf 12)))) (.pivot 13 (.leaf 48) (.pivot 8 (.pivot 12 (.leaf 8) (.leaf 10)) (.leaf 7))))) (.pivot 8 (.pivot 12 (.leaf 8) (.pivot 13 (.leaf 48) (.pivot 1 (.pivot 2 (.leaf 72) (.leaf 5)) (.leaf 45)))) (.pivot 13 (.leaf 48) (.pivot 1 (.pivot 2 (.pivot 12 (.leaf 89) (.leaf 12)) (.leaf 5)) (.leaf 21))))) (.pivot 13 (.pivot 0 (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 8 (.leaf 86) (.pivot 12 (.leaf 93) (.leaf 9))) (.pivot 8 (.pivot 12 (.leaf 73) (.leaf 41)) (.leaf 7)))) (.pivot 8 (.pivot 12 (.leaf 73) (.pivot 1 (.pivot 2 (.leaf 72) (.leaf 5)) (.leaf 30))) (.pivot 1 (.pivot 2 (.pivot 12 (.leaf 10) (.leaf 9)) (.leaf 5)) (.leaf 21)))) (.leaf 22))))) (.pivot 14 (.pivot 11 (.leaf 25) (.pivot 13 (.leaf 19) (.pivot 12 (.pivot 0 (.pivot 7 (.pivot 1 (.leaf 47) (.pivot 2 (.leaf 3) (.pivot 8 (.leaf 15) (.pivot 9 (.leaf 4) (.leaf 7))))) (.pivot 1 (.leaf 47) (.pivot 2 (.leaf 3) (.pivot 8 (.pivot 9 (.leaf 53) (.leaf 22)) (.leaf 92))))) (.pivot 7 (.pivot 2 (.pivot 1 (.leaf 102) (.pivot 8 (.leaf 15) (.pivot 9 (.leaf 4) (.leaf 58)))) (.leaf 40)) (.pivot 2 (.pivot 1 (.leaf 102) (.pivot 8 (.pivot 9 (.leaf 53) (.leaf 22)) (.leaf 21))) (.leaf 40)))) (.pivot 0 (.pivot 7 (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 8 (.leaf 21) (.pivot 9 (.leaf 4) (.leaf 12))) (.leaf 10))) (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 8 (.pivot 9 (.leaf 52) (.leaf 22)) (.leaf 9)) (.leaf 10)))) (.pivot 7 (.pivot 1 (.pivot 2 (.pivot 8 (.leaf 74) (.pivot 9 (.leaf 4) (.leaf 12))) (.leaf 40)) (.leaf 30)) (.pivot 1 (.pivot 2 (.pivot 8 (.pivot 9 (.leaf 7) (.leaf 22)) (.leaf 9)) (.leaf 40)) (.leaf 30))))))) (.pivot 7 (.pivot 9 (.leaf 4) (.pivot 13 (.pivot 2 (.pivot 8 (.pivot 1 (.leaf 74) (.pivot 0 (.leaf 3) (.pivot 11 (.leaf 48) (.pivot 12 (.leaf 11) (.leaf 30))))) (.pivot 0 (.leaf 3) (.pivot 11 (.leaf 48) (.pivot 1 (.pivot 12 (.leaf 10) (.leaf 13)) (.leaf 36))))) (.pivot 8 (.pivot 12 (.leaf 11) (.pivot 1 (.pivot 0 (.leaf 21) (.pivot 11 (.leaf 48) (.leaf 44))) (.leaf 42))) (.pivot 1 (.pivot 11 (.leaf 48) (.pivot 0 (.pivot 12 (.leaf 93) (.leaf 13)) (.leaf 44))) (.leaf 7)))) (.leaf 23))) (.pivot 11 (.pivot 13 (.leaf 48) (.pivot 0 (.pivot 12 (.pivot 1 (.leaf 30) (.pivot 2 (.leaf 3) (.pivot 8 (.pivot 9 (.leaf 32) (.leaf 23)) (.leaf 68)))) (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 8 (.pivot 9 (.leaf 52) (.leaf 23)) (.leaf 13)) (.leaf 10)))) (.pivot 2 (.pivot 12 (.pivot 1 (.leaf 89) (.pivot 8 (.pivot 9 (.leaf 32) (.leaf 23)) (.leaf 21))) (.pivot 1 (.pivot 8 (.pivot 9 (.leaf 7) (.leaf 23)) (.leaf 13)) (.leaf 33))) (.leaf 107)))) (.leaf 24))))) (.pivot 7 (.pivot 9 (.leaf 4) (.pivot 13 (.pivot 2 (.pivot 12 (.pivot 1 (.leaf 10) (.pivot 8 (.leaf 11) (.pivot 0 (.leaf 3) (.pivot 10 (.pivot 11 (.leaf 48) (.pivot 14 (.leaf 100) (.leaf 27))) (.leaf 26))))) (.pivot 14 (.pivot 10 (.leaf 100) (.pivot 0 (.leaf 3) (.pivot 8 (.pivot 1 (.leaf 74) (.pivot 11 (.leaf 48) (.leaf 30))) (.leaf 26)))) (.leaf 29))) (.pivot 8 (.pivot 12 (.leaf 11) (.pivot 14 (.pivot 10 (.leaf 100) (.pivot 1 (.pivot 0 (.leaf 21) (.pivot 11 (.leaf 48) (.leaf 117))) (.leaf 105))) (.leaf 29))) (.pivot 10 (.pivot 14 (.leaf 100) (.pivot 11 (.leaf 48) (.pivot 0 (.pivot 1 (.pivot 12 (.leaf 93) (.leaf 29)) (.leaf 7)) (.leaf 64)))) (.leaf 26)))) (.pivot 8 (.pivot 1 (.pivot 12 (.pivot 11 (.leaf 9) (.pivot 0 (.leaf 21) (.pivot 2 (.leaf 74) (.leaf 40)))) (.pivot 10 (.pivot 0 (.leaf 21) (.pivot 2 (.leaf 74) (.pivot 11 (.pivot 14 (.leaf 24) (.leaf 29)) (.leaf 40)))) (.leaf 103))) (.pivot 12 (.pivot 10 (.pivot 14 (.leaf 13) (.pivot 2 (.pivot 0 (.leaf 3) (.pivot 11 (.leaf 9) (.leaf 27))) (.leaf 67))) (.pivot 2 (.pivot 0 (.leaf 3) (.pivot 11 (.leaf 9) (.leaf 119))) (.leaf 105))) (.pivot 2 (.pivot 0 (.leaf 3) (.pivot 10 (.pivot 11 (.pivot 14 (.leaf 24) (.leaf 29)) (.leaf 30)) (.leaf 103))) (.leaf 10)))) (.pivot 14 (.pivot 10 (.pivot 12 (.pivot 1 (.pivot 0 (.leaf 33) (.pivot 2 (.leaf 114) (.pivot 11 (.leaf 24) (.leaf 40)))) (.pivot 2 (.pivot 0 (.leaf 3) (.pivot 11 (.leaf 24) (.leaf 58))) (.leaf 7))) (.leaf 12)) (.leaf 26)) (.leaf 62))))) (.pivot 11 (.pivot 0 (.pivot 13 (.leaf 48) (.pivot 12 (.pivot 1 (.leaf 30) (.pivot 2 (.leaf 3) (.pivot 8 (.pivot 9 (.leaf 32) (.pivot 10 (.pivot 14 (.leaf 13) (.leaf 67)) (.leaf 105))) (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 57) (.leaf 67)) (.leaf 26)) (.leaf 7))))) (.pivot 14 (.pivot 9 (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 8 (.leaf 52) (.pivot 10 (.leaf 57) (.leaf 26))) (.leaf 10))) (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 8 (.pivot 10 (.leaf 36) (.leaf 103)) (.leaf 12)) (.leaf 10)))) (.leaf 29)))) (.pivot 13 (.leaf 48) (.pivot 1 (.pivot 2 (.pivot 12 (.leaf 89) (.pivot 8 (.pivot 9 (.leaf 7) (.pivot 10 (.pivot 14 (.leaf 87) (.leaf 29)) (.leaf 103))) (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 57) (.leaf 29)) (.leaf 26)) (.leaf 12)))) (.pivot 9 (.pivot 8 (.pivot 12 (.leaf 32) (.pivot 10 (.pivot 14 (.leaf 57) (.leaf 29)) (.leaf 84))) (.pivot 10 (.pivot 14 (.leaf 57) (.leaf 111)) (.leaf 26))) (.leaf 5))) (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 57) (.pivot 2 (.pivot 8 (.pivot 12 (.leaf 32) (.leaf 29)) (.leaf 21)) (.leaf 67))) (.leaf 20)) (.pivot 2 (.pivot 10 (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 13) (.leaf 110)) (.leaf 45)) (.leaf 21)) (.leaf 20)) (.leaf 5)))))) (.pivot 0 (.pivot 8 (.pivot 9 (.pivot 1 (.leaf 52) (.pivot 12 (.pivot 13 (.leaf 12) (.pivot 2 (.leaf 3) (.pivot 10 (.pivot 14 (.leaf 13) (.leaf 67)) (.leaf 118)))) (.pivot 2 (.leaf 3) (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 23) (.leaf 29)) (.leaf 10)) (.leaf 50))))) (.pivot 10 (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 13 (.pivot 12 (.leaf 93) (.pivot 14 (.leaf 94) (.leaf 29))) (.leaf 22)) (.pivot 12 (.pivot 14 (.leaf 13) (.leaf 115)) (.leaf 41)))) (.pivot 12 (.pivot 13 (.pivot 1 (.leaf 93) (.pivot 2 (.leaf 3) (.leaf 105))) (.leaf 22)) (.leaf 50)))) (.pivot 12 (.pivot 2 (.leaf 3) (.pivot 1 (.pivot 14 (.pivot 10 (.pivot 9 (.leaf 54) (.pivot 13 (.leaf 93) (.leaf 22))) (.leaf 26)) (.leaf 78)) (.pivot 13 (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 23) (.leaf 78)) (.leaf 26)) (.leaf 7)) (.leaf 92)))) (.leaf 9))) (.pivot 1 (.pivot 8 (.pivot 2 (.pivot 12 (.pivot 9 (.leaf 7) (.pivot 13 (.leaf 10) (.leaf 22))) (.pivot 10 (.pivot 9 (.leaf 7) (.pivot 13 (.pivot 14 (.leaf 68) (.leaf 29)) (.leaf 22))) (.leaf 50))) (.pivot 9 (.pivot 13 (.pivot 12 (.leaf 12) (.pivot 10 (.pivot 14 (.leaf 23) (.leaf 29)) (.leaf 50))) (.leaf 40)) (.leaf 5))) (.pivot 12 (.pivot 14 (.pivot 2 (.pivot 10 (.pivot 9 (.leaf 42) (.pivot 13 (.leaf 10) (.leaf 22))) (.leaf 26)) (.pivot 9 (.pivot 10 (.pivot 13 (.leaf 23) (.leaf 40)) (.leaf 26)) (.leaf 5))) (.leaf 78)) (.leaf 9))) (.pivot 10 (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 13) (.leaf 27)) (.leaf 30)) (.leaf 21)) (.leaf 20))))))) 40 16 (by decide +kernel)
theorem forces_001361 : MaskForcesClause (m := 15) fixedMasks 8 48 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 8 (.pivot 12 (.pivot 1 (.pivot 0 (.pivot 10 (.leaf 86) (.pivot 7 (.leaf 21) (.pivot 11 (.leaf 30) (.pivot 14 (.leaf 47) (.leaf 24))))) (.pivot 7 (.pivot 11 (.leaf 9) (.pivot 14 (.leaf 15) (.pivot 2 (.pivot 9 (.leaf 7) (.pivot 10 (.leaf 6) (.pivot 13 (.leaf 10) (.leaf 23)))) (.pivot 10 (.leaf 6) (.pivot 9 (.pivot 13 (.leaf 12) (.leaf 40)) (.leaf 44)))))) (.pivot 2 (.pivot 9 (.leaf 7) (.pivot 13 (.leaf 10) (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 14 (.leaf 25) (.leaf 23))) (.leaf 22)))) (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 9 (.pivot 13 (.leaf 12) (.pivot 14 (.leaf 25) (.leaf 107))) (.leaf 5))) (.pivot 9 (.pivot 13 (.leaf 12) (.leaf 40)) (.leaf 5)))))) (.pivot 7 (.pivot 11 (.leaf 9) (.pivot 2 (.pivot 0 (.pivot 13 (.leaf 81) (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 6) (.pivot 14 (.leaf 15) (.leaf 23))))) (.pivot 14 (.leaf 15) (.pivot 10 (.leaf 6) (.pivot 9 (.pivot 13 (.leaf 12) (.leaf 18)) (.leaf 16))))) (.leaf 1))) (.pivot 9 (.pivot 10 (.pivot 11 (.leaf 8) (.pivot 13 (.leaf 12) (.pivot 0 (.pivot 2 (.leaf 71) (.leaf 1)) (.leaf 18)))) (.pivot 2 (.pivot 0 (.pivot 11 (.leaf 59) (.pivot 14 (.leaf 116) (.leaf 24))) (.pivot 13 (.leaf 12) (.pivot 11 (.pivot 14 (.leaf 25) (.leaf 37)) (.leaf 18)))) (.leaf 1))) (.pivot 0 (.pivot 11 (.pivot 2 (.pivot 10 (.leaf 8) (.pivot 13 (.leaf 40) (.pivot 14 (.leaf 25) (.leaf 23)))) (.leaf 1)) (.pivot 13 (.pivot 2 (.pivot 10 (.leaf 83) (.pivot 14 (.leaf 101) (.leaf 24))) (.leaf 1)) (.leaf 22))) (.leaf 17))))) (.pivot 1 (.pivot 13 (.pivot 0 (.pivot 9 (.pivot 2 (.leaf 7) (.pivot 10 (.leaf 86) (.pivot 7 (.leaf 21) (.pivot 11 (.leaf 58) (.pivot 14 (.leaf 49) (.leaf 24)))))) (.pivot 10 (.leaf 86) (.pivot 14 (.pivot 2 (.leaf 101) (.pivot 7 (.leaf 21) (.pivot 11 (.leaf 25) (.leaf 76)))) (.leaf 75)))) (.pivot 2 (.pivot 9 (.leaf 7) (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 14 (.leaf 122) (.leaf 75))) (.pivot 11 (.pivot 10 (.leaf 99) (.pivot 14 (.leaf 25) (.leaf 75))) (.leaf 76)))) (.pivot 11 (.pivot 7 (.pivot 9 (.leaf 22) (.pivot 10 (.leaf 6) (.pivot 14 (.leaf 25) (.leaf 75)))) (.pivot 9 (.pivot 10 (.leaf 28) (.pivot 14 (.leaf 25) (.leaf 91))) (.leaf 5))) (.leaf 39)))) (.leaf 31)) (.pivot 13 (.pivot 11 (.pivot 14 (.leaf 25) (.pivot 9 (.pivot 2 (.pivot 0 (.leaf 40) (.pivot 7 (.leaf 22) (.pivot 10 (.leaf 28) (.leaf 33)))) (.leaf 1)) (.pivot 2 (.pivot 0 (.leaf 40) (.pivot 7 (.pivot 10 (.leaf 6) (.leaf 75)) (.leaf 17))) (.leaf 1)))) (.pivot 0 (.pivot 2 (.pivot 7 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 6) (.pivot 14 (.leaf 101) (.leaf 75)))) (.pivot 9 (.pivot 10 (.leaf 71) (.pivot 14 (.leaf 101) (.leaf 24))) (.leaf 76))) (.leaf 1)) (.leaf 30))) (.leaf 31)))) (.pivot 9 (.pivot 13 (.pivot 7 (.pivot 14 (.leaf 35) (.pivot 10 (.leaf 6) (.pivot 11 (.leaf 22) (.pivot 0 (.pivot 2 (.leaf 5) (.pivot 1 (.pivot 12 (.leaf 45) (.leaf 13)) (.leaf 1))) (.pivot 1 (.pivot 2 (.pivot 12 (.leaf 10) (.leaf 13)) (.leaf 90)) (.leaf 36)))))) (.pivot 0 (.pivot 11 (.pivot 2 (.leaf 40) (.pivot 1 (.pivot 10 (.leaf 28) (.pivot 12 (.leaf 30) (.pivot 14 (.leaf 25) (.leaf 13)))) (.leaf 1))) (.pivot 10 (.pivot 2 (.leaf 71) (.pivot 1 (.pivot 12 (.leaf 113) (.leaf 9)) (.leaf 1))) (.pivot 14 (.pivot 2 (.leaf 101) (.pivot 1 (.pivot 12 (.leaf 47) (.leaf 9)) (.leaf 1))) (.leaf 24)))) (.pivot 11 (.pivot 10 (.leaf 28) (.pivot 1 (.pivot 2 (.pivot 12 (.leaf 10) (.pivot 14 (.leaf 25) (.leaf 13))) (.leaf 43)) (.leaf 21))) (.pivot 12 (.pivot 1 (.pivot 2 (.leaf 10) (.leaf 43)) (.leaf 21)) (.leaf 9))))) (.pivot 2 (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 14 (.pivot 12 (.pivot 1 (.leaf 121) (.pivot 0 (.leaf 5) (.pivot 11 (.leaf 25) (.leaf 18)))) (.leaf 31)) (.leaf 34))) (.pivot 11 (.pivot 14 (.leaf 25) (.pivot 10 (.pivot 0 (.leaf 71) (.pivot 1 (.pivot 12 (.leaf 112) (.leaf 31)) (.leaf 21))) (.leaf 34))) (.leaf 55))) (.pivot 11 (.pivot 14 (.leaf 25) (.pivot 10 (.pivot 1 (.pivot 7 (.leaf 6) (.pivot 0 (.pivot 12 (.leaf 30) (.leaf 31)) (.leaf 43))) (.leaf 1)) (.leaf 34))) (.pivot 0 (.pivot 7 (.pivot 1 (.pivot 10 (.leaf 6) (.pivot 12 (.pivot 14 (.leaf 47) (.leaf 34)) (.leaf 31))) (.leaf 1)) (.leaf 55)) (.leaf 40))))) (.leaf 63))) (.pivot 10 (.pivot 14 (.pivot 8 (.pivot 12 (.leaf 13) (.pivot 13 (.pivot 1 (.pivot 2 (.leaf 68) (.pivot 11 (.pivot 0 (.leaf 36) (.pivot 7 (.leaf 24) (.pivot 9 (.leaf 23) (.leaf 5)))) (.pivot 0 (.pivot 7 (.leaf 21) (.pivot 9 (.leaf 23) (.leaf 76))) (.leaf 39)))) (.pivot 11 (.pivot 2 (.pivot 0 (.leaf 40) (.pivot 7 (.leaf 24) (.pivot 9 (.leaf 23) (.leaf 17)))) (.leaf 1)) (.pivot 0 (.pivot 2 (.pivot 7 (.leaf 107) (.pivot 9 (.leaf 23) (.leaf 76))) (.leaf 1)) (.leaf 30)))) (.leaf 31))) (.pivot 9 (.pivot 13 (.leaf 23) (.pivot 2 (.pivot 7 (.pivot 0 (.leaf 5) (.pivot 11 (.leaf 24) (.pivot 1 (.pivot 12 (.leaf 42) (.leaf 31)) (.leaf 18)))) (.pivot 11 (.pivot 0 (.leaf 44) (.pivot 1 (.pivot 12 (.leaf 42) (.leaf 31)) (.leaf 21))) (.leaf 55))) (.pivot 7 (.pivot 1 (.pivot 11 (.leaf 24) (.pivot 0 (.pivot 12 (.leaf 33) (.leaf 31)) (.leaf 40))) (.leaf 1)) (.pivot 0 (.pivot 1 (.pivot 11 (.pivot 12 (.leaf 30) (.leaf 31)) (.leaf 55)) (.leaf 1)) (.leaf 43))))) (.leaf 63))) (.pivot 12 (.pivot 13 (.pivot 11 (.pivot 1 (.pivot 8 (.pivot 0 (.leaf 30) (.pivot 2 (.leaf 10) (.pivot 7 (.leaf 9) (.pivot 9 (.leaf 12) (.leaf 5))))) (.pivot 0 (.leaf 30) (.pivot 2 (.leaf 10) (.pivot 7 (.pivot 9 (.leaf 22) (.leaf 63)) (.leaf 43))))) (.pivot 8 (.pivot 2 (.pivot 0 (.leaf 40) (.pivot 7 (.leaf 9) (.pivot 9 (.leaf 12) (.leaf 17)))) (.leaf 1)) (.pivot 2 (.pivot 0 (.leaf 40) (.pivot 7 (.pivot 9 (.leaf 22) (.leaf 63)) (.leaf 21))) (.leaf 1)))) (.pivot 1 (.pivot 8 (.pivot 2 (.leaf 10) (.pivot 0 (.pivot 7 (.leaf 21) (.pivot 9 (.leaf 12) (.leaf 66))) (.leaf 65))) (.pivot 2 (.leaf 10) (.pivot 0 (.pivot 7 (.pivot 9 (.leaf 45) (.leaf 63)) (.leaf 78)) (.leaf 65)))) (.pivot 8 (.pivot 0 (.pivot 2 (.pivot 7 (.leaf 81) (.pivot 9 (.leaf 12) (.leaf 66))) (.leaf 1)) (.leaf 27)) (.pivot 0 (.pivot 2 (.pivot 7 (.pivot 9 (.leaf 5) (.leaf 63)) (.leaf 78)) (.leaf 1)) (.leaf 27))))) (.leaf 19)) (.leaf 29))) (.pivot 8 (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 12) (.pivot 1 (.pivot 7 (.pivot 0 (.leaf 21) (.pivot 2 (.leaf 7) (.pivot 11 (.leaf 9) (.leaf 40)))) (.pivot 11 (.pivot 0 (.leaf 30) (.pivot 2 (.leaf 7) (.leaf 38))) (.leaf 51))) (.pivot 2 (.pivot 0 (.pivot 7 (.leaf 5) (.pivot 11 (.leaf 59) (.leaf 51))) (.pivot 7 (.pivot 11 (.leaf 9) (.leaf 18)) (.leaf 20))) (.leaf 1)))) (.pivot 1 (.pivot 7 (.pivot 13 (.pivot 0 (.leaf 21) (.pivot 2 (.leaf 7) (.pivot 11 (.leaf 22) (.leaf 39)))) (.leaf 31)) (.pivot 11 (.pivot 13 (.pivot 0 (.leaf 58) (.pivot 2 (.leaf 7) (.leaf 38))) (.leaf 31)) (.leaf 50))) (.pivot 2 (.pivot 0 (.pivot 13 (.pivot 7 (.leaf 5) (.pivot 11 (.leaf 40) (.leaf 50))) (.leaf 31)) (.pivot 7 (.pivot 11 (.pivot 13 (.leaf 22) (.leaf 31)) (.leaf 30)) (.leaf 20))) (.leaf 1)))) (.leaf 14)) (.leaf 26)))) 8 48 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000276
#print axioms forces_000002
#print axioms forces_000754
#print axioms forces_001361

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000753 : MaskForcesClause (m := 15) fixedMasks 8 16 := by
  exact mask_tree_join 5 forces_000754 forces_001361
theorem forces_000001 : MaskForcesClause (m := 15) fixedMasks 8 0 := by
  exact mask_tree_join 4 forces_000002 forces_000753
theorem forces_001970 : MaskForcesClause (m := 15) fixedMasks 48 8 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 10 (.pivot 8 (.leaf 26) (.pivot 9 (.leaf 14) (.pivot 12 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 7 (.leaf 20) (.pivot 11 (.leaf 30) (.pivot 13 (.leaf 31) (.leaf 22)))) (.pivot 13 (.leaf 31) (.pivot 7 (.pivot 11 (.leaf 50) (.leaf 40)) (.leaf 5))))) (.pivot 7 (.pivot 11 (.leaf 50) (.pivot 13 (.leaf 31) (.pivot 0 (.pivot 2 (.leaf 38) (.leaf 7)) (.leaf 58)))) (.pivot 13 (.leaf 31) (.pivot 0 (.pivot 2 (.pivot 11 (.leaf 39) (.leaf 22)) (.leaf 7)) (.leaf 21))))) (.pivot 13 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 7 (.leaf 20) (.pivot 11 (.leaf 18) (.leaf 9))) (.pivot 7 (.pivot 11 (.leaf 51) (.leaf 59)) (.leaf 5)))) (.pivot 7 (.pivot 11 (.leaf 51) (.pivot 0 (.pivot 2 (.leaf 38) (.leaf 7)) (.leaf 30))) (.pivot 0 (.pivot 2 (.pivot 11 (.leaf 40) (.leaf 9)) (.leaf 7)) (.leaf 21)))) (.leaf 12))))) (.pivot 14 (.pivot 12 (.leaf 29) (.pivot 13 (.leaf 19) (.pivot 11 (.pivot 1 (.pivot 8 (.pivot 0 (.leaf 27) (.pivot 2 (.leaf 1) (.pivot 7 (.leaf 78) (.pivot 9 (.leaf 63) (.leaf 5))))) (.pivot 0 (.leaf 27) (.pivot 2 (.leaf 1) (.pivot 7 (.pivot 9 (.leaf 66) (.leaf 12)) (.leaf 81))))) (.pivot 8 (.pivot 2 (.pivot 0 (.leaf 65) (.pivot 7 (.leaf 78) (.pivot 9 (.leaf 63) (.leaf 45)))) (.leaf 10)) (.pivot 2 (.pivot 0 (.leaf 65) (.pivot 7 (.pivot 9 (.leaf 66) (.leaf 12)) (.leaf 21))) (.leaf 10)))) (.pivot 1 (.pivot 8 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 7 (.leaf 21) (.pivot 9 (.leaf 63) (.leaf 22))) (.leaf 40))) (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 7 (.pivot 9 (.leaf 17) (.leaf 12)) (.leaf 9)) (.leaf 40)))) (.pivot 8 (.pivot 0 (.pivot 2 (.pivot 7 (.leaf 43) (.pivot 9 (.leaf 63) (.leaf 22))) (.leaf 10)) (.leaf 30)) (.pivot 0 (.pivot 2 (.pivot 7 (.pivot 9 (.leaf 5) (.leaf 12)) (.leaf 9)) (.leaf 10)) (.leaf 30))))))) (.pivot 8 (.pivot 9 (.leaf 63) (.pivot 13 (.pivot 2 (.pivot 7 (.pivot 0 (.leaf 43) (.pivot 1 (.leaf 1) (.pivot 11 (.leaf 55) (.pivot 12 (.leaf 31) (.leaf 30))))) (.pivot 1 (.leaf 1) (.pivot 11 (.pivot 0 (.leaf 40) (.pivot 12 (.leaf 31) (.leaf 33))) (.leaf 24)))) (.pivot 7 (.pivot 11 (.leaf 55) (.pivot 0 (.pivot 1 (.leaf 21) (.pivot 12 (.leaf 31) (.leaf 42))) (.leaf 44))) (.pivot 0 (.pivot 11 (.pivot 1 (.leaf 18) (.pivot 12 (.leaf 31) (.leaf 42))) (.leaf 24)) (.leaf 5)))) (.leaf 23))) (.pivot 12 (.pivot 13 (.leaf 31) (.pivot 1 (.pivot 11 (.pivot 0 (.leaf 30) (.pivot 2 (.leaf 1) (.pivot 7 (.pivot 9 (.leaf 76) (.leaf 23)) (.leaf 107)))) (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 7 (.pivot 9 (.leaf 17) (.leaf 23)) (.leaf 24)) (.leaf 40)))) (.pivot 2 (.pivot 11 (.pivot 0 (.leaf 39) (.pivot 7 (.pivot 9 (.leaf 76) (.leaf 23)) (.leaf 21))) (.pivot 0 (.pivot 7 (.pivot 9 (.leaf 5) (.leaf 23)) (.leaf 24)) (.leaf 36))) (.leaf 68)))) (.leaf 13))))) (.pivot 8 (.pivot 9 (.leaf 63) (.pivot 13 (.pivot 2 (.pivot 11 (.pivot 0 (.leaf 40) (.pivot 7 (.leaf 55) (.pivot 1 (.leaf 1) (.pivot 10 (.pivot 12 (.leaf 31) (.pivot 14 (.leaf 34) (.leaf 47))) (.leaf 6))))) (.pivot 14 (.pivot 10 (.leaf 34) (.pivot 1 (.leaf 1) (.pivot 7 (.pivot 0 (.leaf 43) (.pivot 12 (.leaf 31) (.leaf 30))) (.leaf 6)))) (.leaf 25))) (.pivot 7 (.pivot 11 (.leaf 55) (.pivot 14 (.pivot 10 (.leaf 34) (.pivot 0 (.pivot 1 (.leaf 21) (.pivot 12 (.leaf 31) (.leaf 112))) (.leaf 71))) (.leaf 25))) (.pivot 10 (.pivot 14 (.leaf 34) (.pivot 12 (.leaf 31) (.pivot 1 (.pivot 0 (.pivot 11 (.leaf 18) (.leaf 25)) (.leaf 5)) (.leaf 121)))) (.leaf 6)))) (.pivot 7 (.pivot 0 (.pivot 11 (.pivot 12 (.leaf 9) (.pivot 1 (.leaf 21) (.pivot 2 (.leaf 43) (.leaf 10)))) (.pivot 10 (.pivot 1 (.leaf 21) (.pivot 2 (.leaf 43) (.pivot 12 (.pivot 14 (.leaf 13) (.leaf 25)) (.leaf 10)))) (.leaf 28))) (.pivot 11 (.pivot 10 (.pivot 14 (.leaf 24) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 12 (.leaf 9) (.leaf 47))) (.leaf 101))) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 12 (.leaf 9) (.leaf 113))) (.leaf 71))) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 10 (.pivot 12 (.pivot 14 (.leaf 13) (.leaf 25)) (.leaf 30)) (.leaf 28))) (.leaf 40)))) (.pivot 14 (.pivot 10 (.pivot 11 (.pivot 0 (.pivot 1 (.leaf 36) (.pivot 2 (.leaf 90) (.pivot 12 (.leaf 13) (.leaf 10)))) (.pivot 2 (.pivot 1 (.leaf 1) (.pivot 12 (.leaf 13) (.leaf 45))) (.leaf 5))) (.leaf 22)) (.leaf 6)) (.leaf 35))))) (.pivot 12 (.pivot 1 (.pivot 13 (.leaf 31) (.pivot 11 (.pivot 0 (.leaf 30) (.pivot 2 (.leaf 1) (.pivot 7 (.pivot 9 (.leaf 76) (.pivot 10 (.pivot 14 (.leaf 24) (.leaf 101)) (.leaf 71))) (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 75) (.leaf 101)) (.leaf 6)) (.leaf 5))))) (.pivot 14 (.pivot 9 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 7 (.leaf 17) (.pivot 10 (.leaf 75) (.leaf 6))) (.leaf 40))) (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 7 (.pivot 10 (.leaf 33) (.leaf 28)) (.leaf 22)) (.leaf 40)))) (.leaf 25)))) (.pivot 13 (.leaf 31) (.pivot 0 (.pivot 2 (.pivot 11 (.leaf 39) (.pivot 7 (.pivot 9 (.leaf 5) (.pivot 10 (.pivot 14 (.leaf 91) (.leaf 25)) (.leaf 28))) (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 75) (.leaf 25)) (.leaf 6)) (.leaf 22)))) (.pivot 9 (.pivot 7 (.pivot 11 (.leaf 76) (.pivot 10 (.pivot 14 (.leaf 75) (.leaf 25)) (.leaf 99))) (.pivot 10 (.pivot 14 (.leaf 75) (.leaf 122)) (.leaf 6))) (.leaf 7))) (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 75) (.pivot 2 (.pivot 7 (.pivot 11 (.leaf 76) (.leaf 25)) (.leaf 21)) (.leaf 101))) (.leaf 86)) (.pivot 2 (.pivot 10 (.pivot 7 (.pivot 11 (.pivot 14 (.leaf 24) (.leaf 49)) (.leaf 58)) (.leaf 21)) (.leaf 86)) (.leaf 7)))))) (.pivot 1 (.pivot 7 (.pivot 9 (.pivot 0 (.leaf 17) (.pivot 11 (.pivot 13 (.leaf 22) (.pivot 2 (.leaf 1) (.pivot 10 (.pivot 14 (.leaf 24) (.leaf 101)) (.leaf 83)))) (.pivot 2 (.leaf 1) (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 23) (.leaf 25)) (.leaf 40)) (.leaf 8))))) (.pivot 10 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 13 (.pivot 11 (.leaf 18) (.pivot 14 (.leaf 37) (.leaf 25))) (.leaf 12)) (.pivot 11 (.pivot 14 (.leaf 24) (.leaf 116)) (.leaf 59)))) (.pivot 11 (.pivot 13 (.pivot 0 (.leaf 18) (.pivot 2 (.leaf 1) (.leaf 71))) (.leaf 12)) (.leaf 8)))) (.pivot 11 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 14 (.pivot 10 (.pivot 9 (.leaf 16) (.pivot 13 (.leaf 18) (.leaf 12))) (.leaf 6)) (.leaf 15)) (.pivot 13 (.pivot 9 (.pivot 10 (.pivot 14 (.leaf 23) (.leaf 15)) (.leaf 6)) (.leaf 5)) (.leaf 81)))) (.leaf 9))) (.pivot 0 (.pivot 7 (.pivot 2 (.pivot 11 (.pivot 9 (.leaf 5) (.pivot 13 (.leaf 40) (.leaf 12))) (.pivot 10 (.pivot 9 (.leaf 5) (.pivot 13 (.pivot 14 (.leaf 107) (.leaf 25)) (.leaf 12))) (.leaf 8))) (.pivot 9 (.pivot 13 (.pivot 11 (.leaf 22) (.pivot 10 (.pivot 14 (.leaf 23) (.leaf 25)) (.leaf 8))) (.leaf 10)) (.leaf 7))) (.pivot 11 (.pivot 14 (.pivot 2 (.pivot 10 (.pivot 9 (.leaf 44) (.pivot 13 (.leaf 40) (.leaf 12))) (.leaf 6)) (.pivot 9 (.pivot 10 (.pivot 13 (.leaf 23) (.leaf 10)) (.leaf 6)) (.leaf 7))) (.leaf 15)) (.leaf 9))) (.pivot 10 (.pivot 7 (.pivot 11 (.pivot 14 (.leaf 24) (.leaf 47)) (.leaf 30)) (.leaf 21)) (.leaf 86))))))) 48 8 (by decide +kernel)
theorem forces_002577 : MaskForcesClause (m := 15) fixedMasks 16 40 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 7 (.pivot 11 (.pivot 0 (.pivot 1 (.pivot 10 (.leaf 20) (.pivot 8 (.leaf 21) (.pivot 12 (.leaf 30) (.pivot 14 (.leaf 27) (.leaf 13))))) (.pivot 8 (.pivot 12 (.leaf 9) (.pivot 14 (.leaf 78) (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 26) (.pivot 13 (.leaf 40) (.leaf 23)))) (.pivot 10 (.leaf 26) (.pivot 9 (.pivot 13 (.leaf 22) (.leaf 10)) (.leaf 42)))))) (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 13 (.leaf 40) (.pivot 12 (.pivot 10 (.leaf 50) (.pivot 14 (.leaf 29) (.leaf 23))) (.leaf 12)))) (.pivot 12 (.pivot 10 (.leaf 50) (.pivot 9 (.pivot 13 (.leaf 22) (.pivot 14 (.leaf 29) (.leaf 68))) (.leaf 7))) (.pivot 9 (.pivot 13 (.leaf 22) (.leaf 10)) (.leaf 7)))))) (.pivot 8 (.pivot 12 (.leaf 9) (.pivot 2 (.pivot 1 (.pivot 13 (.leaf 92) (.pivot 9 (.leaf 7) (.pivot 10 (.leaf 26) (.pivot 14 (.leaf 78) (.leaf 23))))) (.pivot 14 (.leaf 78) (.pivot 10 (.leaf 26) (.pivot 9 (.pivot 13 (.leaf 22) (.leaf 93)) (.leaf 54))))) (.leaf 3))) (.pivot 9 (.pivot 10 (.pivot 12 (.leaf 50) (.pivot 13 (.leaf 22) (.pivot 1 (.pivot 2 (.leaf 105) (.leaf 3)) (.leaf 93)))) (.pivot 2 (.pivot 1 (.pivot 12 (.leaf 41) (.pivot 14 (.leaf 115) (.leaf 13))) (.pivot 13 (.leaf 22) (.pivot 12 (.pivot 14 (.leaf 29) (.leaf 94)) (.leaf 93)))) (.leaf 3))) (.pivot 1 (.pivot 12 (.pivot 2 (.pivot 10 (.leaf 50) (.pivot 13 (.leaf 10) (.pivot 14 (.leaf 29) (.leaf 23)))) (.leaf 3)) (.pivot 13 (.pivot 2 (.pivot 10 (.leaf 118) (.pivot 14 (.leaf 67) (.leaf 13))) (.leaf 3)) (.leaf 12))) (.leaf 52))))) (.pivot 0 (.pivot 13 (.pivot 1 (.pivot 9 (.pivot 2 (.leaf 5) (.pivot 10 (.leaf 20) (.pivot 8 (.leaf 21) (.pivot 12 (.leaf 45) (.pivot 14 (.leaf 110) (.leaf 13)))))) (.pivot 10 (.leaf 20) (.pivot 14 (.pivot 2 (.leaf 67) (.pivot 8 (.leaf 21) (.pivot 12 (.leaf 29) (.leaf 32)))) (.leaf 57)))) (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 8 (.pivot 10 (.leaf 26) (.pivot 14 (.leaf 111) (.leaf 57))) (.pivot 12 (.pivot 10 (.leaf 84) (.pivot 14 (.leaf 29) (.leaf 57))) (.leaf 32)))) (.pivot 12 (.pivot 8 (.pivot 9 (.leaf 12) (.pivot 10 (.leaf 26) (.pivot 14 (.leaf 29) (.leaf 57)))) (.pivot 9 (.pivot 10 (.leaf 103) (.pivot 14 (.leaf 29) (.leaf 87))) (.leaf 7))) (.leaf 89)))) (.leaf 48)) (.pivot 13 (.pivot 12 (.pivot 14 (.leaf 29) (.pivot 9 (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 8 (.leaf 12) (.pivot 10 (.leaf 103) (.leaf 36)))) (.leaf 3)) (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 8 (.pivot 10 (.leaf 26) (.leaf 57)) (.leaf 52))) (.leaf 3)))) (.pivot 1 (.pivot 2 (.pivot 8 (.pivot 9 (.leaf 7) (.pivot 10 (.leaf 26) (.pivot 14 (.leaf 67) (.leaf 57)))) (.pivot 9 (.pivot 10 (.leaf 105) (.pivot 14 (.leaf 67) (.leaf 13))) (.leaf 32))) (.leaf 3)) (.leaf 30))) (.leaf 48)))) (.pivot 9 (.pivot 13 (.pivot 8 (.pivot 14 (.leaf 62) (.pivot 10 (.leaf 26) (.pivot 12 (.leaf 12) (.pivot 1 (.pivot 2 (.leaf 7) (.pivot 0 (.pivot 11 (.leaf 58) (.leaf 24)) (.leaf 3))) (.pivot 0 (.pivot 2 (.pivot 11 (.leaf 40) (.leaf 24)) (.leaf 114)) (.leaf 33)))))) (.pivot 1 (.pivot 12 (.pivot 2 (.leaf 10) (.pivot 0 (.pivot 10 (.leaf 103) (.pivot 11 (.leaf 30) (.pivot 14 (.leaf 29) (.leaf 24)))) (.leaf 3))) (.pivot 10 (.pivot 2 (.leaf 105) (.pivot 0 (.pivot 11 (.leaf 119) (.leaf 9)) (.leaf 3))) (.pivot 14 (.pivot 2 (.leaf 67) (.pivot 0 (.pivot 11 (.leaf 27) (.leaf 9)) (.leaf 3))) (.leaf 13)))) (.pivot 12 (.pivot 10 (.leaf 103) (.pivot 0 (.pivot 2 (.pivot 11 (.leaf 40) (.pivot 14 (.leaf 29) (.leaf 24))) (.leaf 74)) (.leaf 21))) (.pivot 11 (.pivot 0 (.pivot 2 (.leaf 40) (.leaf 74)) (.leaf 21)) (.leaf 9))))) (.pivot 2 (.pivot 8 (.pivot 10 (.leaf 26) (.pivot 14 (.pivot 11 (.pivot 0 (.leaf 64) (.pivot 1 (.leaf 7) (.pivot 12 (.leaf 29) (.leaf 93)))) (.leaf 48)) (.leaf 100))) (.pivot 12 (.pivot 14 (.leaf 29) (.pivot 10 (.pivot 1 (.leaf 105) (.pivot 0 (.pivot 11 (.leaf 117) (.leaf 48)) (.leaf 21))) (.leaf 100))) (.leaf 11))) (.pivot 12 (.pivot 14 (.leaf 29) (.pivot 10 (.pivot 0 (.pivot 8 (.leaf 26) (.pivot 1 (.pivot 11 (.leaf 30) (.leaf 48)) (.leaf 74))) (.leaf 3)) (.leaf 100))) (.pivot 1 (.pivot 8 (.pivot 0 (.pivot 10 (.leaf 26) (.pivot 11 (.pivot 14 (.leaf 27) (.leaf 100)) (.leaf 48))) (.leaf 3)) (.leaf 11)) (.leaf 10))))) (.leaf 4))) (.pivot 10 (.pivot 14 (.pivot 7 (.pivot 11 (.leaf 24) (.pivot 13 (.pivot 0 (.pivot 2 (.leaf 107) (.pivot 12 (.pivot 1 (.leaf 33) (.pivot 8 (.leaf 13) (.pivot 9 (.leaf 23) (.leaf 7)))) (.pivot 1 (.pivot 8 (.leaf 21) (.pivot 9 (.leaf 23) (.leaf 32))) (.leaf 89)))) (.pivot 12 (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 8 (.leaf 13) (.pivot 9 (.leaf 23) (.leaf 52)))) (.leaf 3)) (.pivot 1 (.pivot 2 (.pivot 8 (.leaf 68) (.pivot 9 (.leaf 23) (.leaf 32))) (.leaf 3)) (.leaf 30)))) (.leaf 48))) (.pivot 9 (.pivot 13 (.leaf 23) (.pivot 2 (.pivot 8 (.pivot 1 (.leaf 7) (.pivot 11 (.pivot 0 (.leaf 44) (.pivot 12 (.leaf 13) (.leaf 93))) (.leaf 48))) (.pivot 12 (.pivot 1 (.leaf 42) (.pivot 0 (.pivot 11 (.leaf 44) (.leaf 48)) (.leaf 21))) (.leaf 11))) (.pivot 8 (.pivot 0 (.pivot 11 (.pivot 1 (.leaf 36) (.pivot 12 (.leaf 13) (.leaf 10))) (.leaf 48)) (.leaf 3)) (.pivot 1 (.pivot 0 (.pivot 11 (.pivot 12 (.leaf 30) (.leaf 11)) (.leaf 48)) (.leaf 3)) (.leaf 74))))) (.leaf 4))) (.pivot 11 (.pivot 13 (.pivot 12 (.pivot 0 (.pivot 7 (.pivot 1 (.leaf 30) (.pivot 2 (.leaf 40) (.pivot 8 (.leaf 9) (.pivot 9 (.leaf 22) (.leaf 7))))) (.pivot 1 (.leaf 30) (.pivot 2 (.leaf 40) (.pivot 8 (.pivot 9 (.leaf 12) (.leaf 4)) (.leaf 74))))) (.pivot 7 (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 8 (.leaf 9) (.pivot 9 (.leaf 22) (.leaf 52)))) (.leaf 3)) (.pivot 2 (.pivot 1 (.leaf 10) (.pivot 8 (.pivot 9 (.leaf 12) (.leaf 4)) (.leaf 21))) (.leaf 3)))) (.pivot 0 (.pivot 7 (.pivot 2 (.leaf 40) (.pivot 1 (.pivot 8 (.leaf 21) (.pivot 9 (.leaf 22) (.leaf 53))) (.leaf 102))) (.pivot 2 (.leaf 40) (.pivot 1 (.pivot 8 (.pivot 9 (.leaf 58) (.leaf 4)) (.leaf 15)) (.leaf 102)))) (.pivot 7 (.pivot 1 (.pivot 2 (.pivot 8 (.leaf 92) (.pivot 9 (.leaf 22) (.leaf 53))) (.leaf 3)) (.leaf 47)) (.pivot 1 (.pivot 2 (.pivot 8 (.pivot 9 (.leaf 7) (.leaf 4)) (.leaf 15)) (.leaf 3)) (.leaf 47))))) (.leaf 19)) (.leaf 25))) (.pivot 7 (.pivot 9 (.pivot 11 (.pivot 13 (.leaf 22) (.pivot 0 (.pivot 8 (.pivot 1 (.leaf 21) (.pivot 2 (.leaf 5) (.pivot 12 (.leaf 9) (.leaf 10)))) (.pivot 12 (.pivot 1 (.leaf 30) (.pivot 2 (.leaf 5) (.leaf 72))) (.leaf 73))) (.pivot 2 (.pivot 1 (.pivot 8 (.leaf 7) (.pivot 12 (.leaf 41) (.leaf 73))) (.pivot 8 (.pivot 12 (.leaf 9) (.leaf 93)) (.leaf 86))) (.leaf 3)))) (.pivot 0 (.pivot 8 (.pivot 13 (.pivot 1 (.leaf 21) (.pivot 2 (.leaf 5) (.pivot 12 (.leaf 12) (.leaf 89)))) (.leaf 48)) (.pivot 12 (.pivot 13 (.pivot 1 (.leaf 45) (.pivot 2 (.leaf 5) (.leaf 72))) (.leaf 48)) (.leaf 8))) (.pivot 2 (.pivot 1 (.pivot 13 (.pivot 8 (.leaf 7) (.pivot 12 (.leaf 10) (.leaf 8))) (.leaf 48)) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 12) (.leaf 48)) (.leaf 30)) (.leaf 86))) (.leaf 3)))) (.leaf 14)) (.leaf 6)))) 16 40 (by decide +kernel)
theorem forces_001969 : MaskForcesClause (m := 15) fixedMasks 16 8 := by
  exact mask_tree_join 5 forces_001970 forces_002577

#print axioms forces_000753
#print axioms forces_000001
#print axioms forces_001970
#print axioms forces_002577
#print axioms forces_001969

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003185 : MaskForcesClause (m := 15) fixedMasks 128 24 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 0 (.pivot 8 (.pivot 12 (.leaf 9) (.pivot 1 (.leaf 21) (.pivot 2 (.pivot 13 (.leaf 40) (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 65) (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 24) (.leaf 103)))) (.leaf 31)) (.pivot 5 (.pivot 6 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 38) (.leaf 23))) (.leaf 29)) (.leaf 31)))) (.pivot 13 (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 19) (.pivot 9 (.leaf 22) (.pivot 10 (.leaf 24) (.leaf 105)))) (.leaf 1)) (.pivot 5 (.pivot 6 (.pivot 9 (.leaf 22) (.pivot 10 (.leaf 51) (.leaf 42))) (.leaf 29)) (.leaf 1))) (.leaf 10))))) (.pivot 9 (.pivot 13 (.leaf 22) (.pivot 2 (.leaf 5) (.pivot 14 (.pivot 10 (.leaf 24) (.pivot 5 (.pivot 6 (.leaf 66) (.leaf 26)) (.pivot 1 (.pivot 12 (.leaf 30) (.leaf 31)) (.leaf 1)))) (.pivot 1 (.pivot 12 (.leaf 30) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.leaf 13)) (.leaf 29)) (.leaf 31))) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.leaf 68)) (.leaf 67)) (.leaf 1)))))) (.pivot 10 (.pivot 5 (.pivot 14 (.leaf 24) (.pivot 6 (.pivot 2 (.leaf 38) (.pivot 1 (.pivot 12 (.leaf 30) (.pivot 13 (.leaf 51) (.leaf 12))) (.leaf 7))) (.pivot 13 (.pivot 2 (.leaf 40) (.pivot 1 (.pivot 12 (.leaf 30) (.leaf 29)) (.leaf 7))) (.leaf 62)))) (.leaf 63)) (.pivot 6 (.pivot 5 (.pivot 14 (.pivot 2 (.leaf 65) (.pivot 1 (.pivot 12 (.leaf 30) (.pivot 13 (.leaf 19) (.leaf 12))) (.leaf 7))) (.pivot 12 (.pivot 1 (.leaf 30) (.pivot 2 (.pivot 13 (.leaf 40) (.leaf 23)) (.leaf 7))) (.leaf 13))) (.leaf 63)) (.leaf 26))))) (.pivot 1 (.pivot 2 (.pivot 8 (.pivot 12 (.leaf 9) (.pivot 13 (.leaf 92) (.pivot 5 (.pivot 6 (.pivot 9 (.leaf 7) (.pivot 10 (.leaf 72) (.pivot 14 (.leaf 104) (.leaf 23)))) (.pivot 9 (.leaf 7) (.pivot 10 (.pivot 14 (.leaf 24) (.leaf 29)) (.leaf 103)))) (.leaf 31)))) (.pivot 12 (.pivot 9 (.leaf 41) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 108) (.pivot 13 (.leaf 10) (.pivot 14 (.leaf 102) (.leaf 23)))) (.pivot 10 (.pivot 13 (.leaf 10) (.pivot 14 (.leaf 24) (.leaf 62))) (.leaf 26))) (.leaf 63))) (.pivot 9 (.pivot 10 (.pivot 13 (.leaf 22) (.pivot 5 (.pivot 6 (.leaf 14) (.pivot 14 (.leaf 24) (.leaf 29))) (.leaf 31))) (.pivot 6 (.pivot 13 (.leaf 22) (.pivot 5 (.pivot 14 (.leaf 66) (.leaf 13)) (.leaf 31))) (.leaf 26))) (.pivot 10 (.pivot 5 (.pivot 13 (.pivot 6 (.leaf 51) (.pivot 14 (.leaf 24) (.leaf 29))) (.leaf 12)) (.leaf 63)) (.pivot 5 (.pivot 6 (.pivot 13 (.pivot 14 (.leaf 19) (.leaf 13)) (.leaf 12)) (.leaf 26)) (.leaf 63)))))) (.pivot 9 (.pivot 13 (.leaf 22) (.pivot 12 (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 66) (.pivot 8 (.leaf 9) (.pivot 10 (.leaf 24) (.leaf 26)))) (.leaf 3)) (.pivot 5 (.pivot 6 (.pivot 8 (.leaf 9) (.pivot 10 (.leaf 14) (.leaf 96))) (.leaf 101)) (.leaf 3))) (.leaf 85))) (.pivot 8 (.pivot 12 (.leaf 9) (.pivot 10 (.pivot 13 (.pivot 5 (.pivot 6 (.leaf 51) (.pivot 14 (.leaf 24) (.leaf 29))) (.leaf 3)) (.leaf 85)) (.pivot 6 (.pivot 5 (.pivot 13 (.pivot 14 (.leaf 19) (.leaf 97)) (.leaf 85)) (.leaf 3)) (.leaf 71)))) (.leaf 61)))) (.leaf 0))) (.pivot 0 (.pivot 12 (.pivot 13 (.pivot 8 (.pivot 2 (.leaf 81) (.pivot 1 (.leaf 21) (.pivot 9 (.leaf 12) (.pivot 10 (.pivot 5 (.pivot 6 (.leaf 73) (.pivot 14 (.leaf 13) (.leaf 25))) (.leaf 1)) (.pivot 5 (.pivot 6 (.pivot 14 (.leaf 19) (.leaf 80)) (.leaf 105)) (.leaf 1)))))) (.pivot 10 (.pivot 9 (.pivot 14 (.leaf 23) (.pivot 1 (.leaf 45) (.pivot 2 (.leaf 5) (.pivot 5 (.pivot 6 (.leaf 14) (.leaf 25)) (.leaf 1))))) (.pivot 1 (.pivot 14 (.leaf 33) (.pivot 5 (.pivot 6 (.leaf 82) (.leaf 25)) (.leaf 63))) (.pivot 2 (.pivot 5 (.pivot 6 (.leaf 38) (.pivot 14 (.leaf 107) (.leaf 25))) (.leaf 63)) (.leaf 7)))) (.pivot 9 (.pivot 1 (.leaf 45) (.pivot 2 (.leaf 5) (.pivot 5 (.pivot 6 (.pivot 14 (.leaf 19) (.leaf 77)) (.leaf 26)) (.leaf 1)))) (.pivot 5 (.pivot 6 (.pivot 14 (.leaf 19) (.leaf 77)) (.leaf 26)) (.leaf 63))))) (.pivot 14 (.pivot 8 (.pivot 1 (.leaf 21) (.pivot 2 (.pivot 5 (.pivot 6 (.leaf 106) (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 13) (.leaf 28)))) (.leaf 48)) (.leaf 79))) (.pivot 9 (.pivot 2 (.leaf 5) (.pivot 1 (.pivot 5 (.pivot 6 (.leaf 120) (.pivot 10 (.leaf 33) (.leaf 26))) (.leaf 48)) (.leaf 79))) (.leaf 60))) (.pivot 9 (.pivot 2 (.leaf 5) (.pivot 1 (.pivot 5 (.pivot 6 (.pivot 8 (.leaf 21) (.pivot 10 (.leaf 14) (.leaf 77))) (.leaf 25)) (.leaf 48)) (.leaf 79))) (.pivot 8 (.pivot 6 (.pivot 1 (.leaf 21) (.pivot 2 (.pivot 5 (.pivot 10 (.leaf 38) (.leaf 23)) (.leaf 48)) (.leaf 79))) (.leaf 25)) (.leaf 60))))) (.leaf 46)) (.pivot 1 (.pivot 2 (.pivot 12 (.pivot 13 (.leaf 10) (.pivot 8 (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 102) (.pivot 9 (.leaf 7) (.pivot 10 (.leaf 13) (.leaf 28)))) (.leaf 48)) (.pivot 5 (.pivot 6 (.pivot 9 (.leaf 7) (.pivot 10 (.leaf 72) (.leaf 23))) (.leaf 25)) (.leaf 48))) (.pivot 9 (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 102) (.pivot 10 (.leaf 42) (.leaf 26))) (.leaf 48)) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.leaf 77)) (.leaf 25)) (.leaf 48))) (.leaf 60)))) (.leaf 46)) (.pivot 12 (.pivot 13 (.pivot 8 (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 19) (.pivot 9 (.leaf 12) (.pivot 10 (.leaf 13) (.leaf 71)))) (.leaf 3)) (.pivot 5 (.pivot 6 (.pivot 9 (.leaf 12) (.pivot 10 (.leaf 73) (.leaf 44))) (.leaf 25)) (.leaf 3))) (.pivot 9 (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 19) (.pivot 10 (.leaf 23) (.leaf 26))) (.leaf 3)) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.leaf 77)) (.leaf 25)) (.leaf 3))) (.leaf 61))) (.leaf 40)) (.leaf 46))) (.leaf 0)))) 128 24 (by decide +kernel)
theorem forces_003662 : MaskForcesClause (m := 15) fixedMasks 0 152 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 12) (.pivot 1 (.pivot 2 (.leaf 7) (.pivot 14 (.pivot 10 (.leaf 13) (.pivot 5 (.pivot 6 (.leaf 53) (.leaf 6)) (.pivot 0 (.pivot 11 (.leaf 30) (.leaf 48)) (.leaf 3)))) (.pivot 0 (.pivot 11 (.leaf 30) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.leaf 24)) (.leaf 25)) (.leaf 48))) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.leaf 107)) (.leaf 101)) (.leaf 3))))) (.pivot 0 (.pivot 11 (.pivot 2 (.leaf 59) (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 53) (.pivot 10 (.leaf 13) (.leaf 6))) (.leaf 1)) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.leaf 70)) (.leaf 67)) (.leaf 1)))) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.pivot 14 (.leaf 53) (.leaf 24))) (.pivot 10 (.pivot 14 (.leaf 13) (.leaf 25)) (.leaf 6))) (.leaf 48))) (.leaf 0)))) (.pivot 1 (.pivot 10 (.pivot 11 (.pivot 2 (.leaf 7) (.pivot 0 (.pivot 13 (.leaf 58) (.pivot 5 (.pivot 6 (.leaf 14) (.pivot 14 (.leaf 36) (.leaf 29))) (.leaf 31))) (.pivot 13 (.pivot 5 (.pivot 6 (.leaf 14) (.pivot 14 (.leaf 23) (.leaf 29))) (.leaf 3)) (.leaf 85)))) (.leaf 46)) (.pivot 11 (.pivot 2 (.leaf 7) (.pivot 0 (.pivot 14 (.pivot 6 (.pivot 5 (.leaf 56) (.pivot 13 (.leaf 58) (.leaf 31))) (.leaf 6)) (.leaf 69)) (.pivot 13 (.pivot 5 (.pivot 6 (.pivot 14 (.leaf 19) (.leaf 69)) (.leaf 6)) (.leaf 3)) (.leaf 85)))) (.leaf 46))) (.pivot 0 (.pivot 11 (.pivot 2 (.pivot 14 (.pivot 10 (.leaf 44) (.pivot 6 (.pivot 5 (.leaf 65) (.pivot 13 (.leaf 40) (.leaf 31))) (.leaf 6))) (.pivot 6 (.pivot 10 (.pivot 5 (.leaf 14) (.pivot 13 (.leaf 40) (.leaf 31))) (.leaf 69)) (.leaf 29))) (.pivot 5 (.pivot 6 (.pivot 10 (.leaf 14) (.pivot 13 (.pivot 14 (.leaf 19) (.leaf 69)) (.leaf 10))) (.pivot 14 (.pivot 10 (.pivot 13 (.leaf 23) (.leaf 10)) (.leaf 6)) (.leaf 29))) (.leaf 1))) (.leaf 46)) (.leaf 0)))) (.pivot 5 (.pivot 6 (.pivot 13 (.pivot 2 (.pivot 14 (.leaf 19) (.pivot 10 (.pivot 1 (.leaf 72) (.pivot 0 (.pivot 11 (.leaf 40) (.pivot 12 (.leaf 73) (.leaf 46))) (.leaf 0))) (.pivot 12 (.pivot 1 (.leaf 10) (.pivot 0 (.pivot 11 (.leaf 40) (.leaf 24)) (.leaf 0))) (.leaf 69)))) (.pivot 1 (.pivot 14 (.leaf 19) (.pivot 10 (.pivot 0 (.pivot 11 (.leaf 98) (.pivot 12 (.leaf 73) (.leaf 46))) (.leaf 5)) (.pivot 0 (.pivot 11 (.pivot 12 (.leaf 30) (.leaf 69)) (.leaf 24)) (.leaf 5)))) (.leaf 95))) (.pivot 12 (.pivot 2 (.pivot 10 (.pivot 1 (.leaf 72) (.pivot 0 (.pivot 11 (.leaf 109) (.leaf 22)) (.leaf 0))) (.pivot 14 (.pivot 1 (.leaf 102) (.pivot 0 (.pivot 11 (.leaf 65) (.leaf 22)) (.leaf 0))) (.leaf 23))) (.pivot 11 (.pivot 0 (.pivot 1 (.leaf 30) (.leaf 95)) (.leaf 5)) (.leaf 22))) (.leaf 88))) (.pivot 10 (.pivot 14 (.pivot 12 (.leaf 13) (.pivot 13 (.pivot 1 (.pivot 2 (.leaf 68) (.pivot 0 (.pivot 11 (.leaf 36) (.leaf 46)) (.leaf 5))) (.pivot 0 (.pivot 2 (.pivot 11 (.leaf 40) (.leaf 46)) (.leaf 95)) (.leaf 0))) (.leaf 88))) (.pivot 13 (.pivot 1 (.pivot 12 (.pivot 2 (.leaf 10) (.pivot 0 (.pivot 11 (.leaf 30) (.leaf 25)) (.leaf 5))) (.leaf 29)) (.pivot 11 (.pivot 0 (.pivot 2 (.leaf 40) (.leaf 95)) (.leaf 0)) (.leaf 25))) (.leaf 35))) (.leaf 6))) (.leaf 4))) (.leaf 2)) 0 152 (by decide +kernel)
theorem forces_003184 : MaskForcesClause (m := 15) fixedMasks 0 24 := by
  exact mask_tree_join 7 forces_003185 forces_003662
theorem forces_001968 : MaskForcesClause (m := 15) fixedMasks 0 8 := by
  exact mask_tree_join 4 forces_001969 forces_003184
theorem forces_000000 : MaskForcesClause (m := 15) fixedMasks 0 0 := by
  exact mask_tree_join 3 forces_000001 forces_001968

#print axioms forces_003185
#print axioms forces_003662
#print axioms forces_003184
#print axioms forces_001968
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 7, 15, 15, 15]

def facets : List Nat := [17, 18, 20, 33, 34, 36, 40, 65, 66, 68, 72, 129, 130, 132, 136]

def originalOrder : StrictOrder 8 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[17], [18], [33], [65], [66], [36], [68], [34]]

def witnesses000 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨27, ⟨[(4,0), (4,1), (5,0), (5,1)], [17]⟩⟩,
  .edge ⟨54, ⟨[(4,1), (4,2), (5,1), (5,2)], [18]⟩⟩,
  .edge ⟨408, ⟨[(5,0), (5,1), (6,0), (6,1)], [33]⟩⟩,
  .edge ⟨45, ⟨[(4,0), (4,2), (5,0), (5,2)], [17]⟩⟩,
  .edge ⟨680, ⟨[(5,0), (5,2), (6,0), (6,2)], [33]⟩⟩,
  .edge ⟨645, ⟨[(4,0), (4,2), (6,0), (6,2)], [17]⟩⟩,
  .edge ⟨1224, ⟨[(5,0), (5,3), (6,0), (6,3)], [33]⟩⟩,
  .edge ⟨774, ⟨[(4,1), (4,2), (6,1), (6,2)], [18]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨7496, ⟨[(5,0), (5,3), (6,1), (6,3), (7,0), (7,1)], [33]⟩⟩,
  .edge ⟨6528, ⟨[(6,0), (6,1), (7,0), (7,1)], [65]⟩⟩,
  .edge ⟨12294, ⟨[(4,1), (4,2), (7,1), (7,2)], [18]⟩⟩,
  .edge ⟨12712, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [33]⟩⟩,
  .edge ⟨13056, ⟨[(6,1), (6,2), (7,1), (7,2)], [66]⟩⟩,
  .edge ⟨21760, ⟨[(6,1), (6,3), (7,1), (7,3)], [66]⟩⟩,
  .edge ⟨1632, ⟨[(5,2), (5,3), (6,2), (6,3)], [36]⟩⟩,
  .edge ⟨20936, ⟨[(5,0), (5,3), (6,0), (6,1), (7,1), (7,3)], [33]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨20019, ⟨[(4,0), (4,1), (5,1), (5,2), (6,2), (6,3), (7,0), (7,3)], [17]⟩⟩,
  .edge ⟨691, ⟨[(4,0), (4,1), (5,1), (5,2), (6,0), (6,2)], [17]⟩⟩,
  .edge ⟨10291, ⟨[(4,0), (4,1), (5,1), (5,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨24672, ⟨[(5,2), (5,3), (7,2), (7,3)], [36]⟩⟩,
  .edge ⟨1235, ⟨[(4,0), (4,1), (5,1), (5,3), (6,0), (6,3)], [17]⟩⟩,
  .edge ⟨387, ⟨[(4,0), (4,1), (6,0), (6,1)], [17]⟩⟩,
  .edge ⟨10880, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨26112, ⟨[(6,2), (6,3), (7,2), (7,3)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨19584, ⟨[(6,0), (6,3), (7,0), (7,3)], [65]⟩⟩,
  .edge ⟨18504, ⟨[(5,0), (5,3), (7,0), (7,3)], [33]⟩⟩,
  .edge ⟨1360, ⟨[(5,1), (5,3), (6,1), (6,3)], [34]⟩⟩,
  .edge ⟨18515, ⟨[(4,0), (4,1), (5,1), (5,3), (7,0), (7,3)], [17]⟩⟩,
  .edge ⟨11848, ⟨[(5,0), (5,3), (6,2), (6,3), (7,0), (7,2)], [33]⟩⟩,
  .edge ⟨20560, ⟨[(5,1), (5,3), (7,1), (7,3)], [34]⟩⟩,
  .edge ⟨6147, ⟨[(4,0), (4,1), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨12336, ⟨[(5,1), (5,2), (7,1), (7,2)], [34]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨6952, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [33]⟩⟩,
  .edge ⟨21635, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17]⟩⟩,
  .edge ⟨25904, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [34]⟩⟩,
  .edge ⟨25288, ⟨[(5,0), (5,3), (6,0), (6,2), (7,2), (7,3)], [33]⟩⟩,
  .edge ⟨19715, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17]⟩⟩,
  .edge ⟨25779, ⟨[(4,0), (4,1), (5,1), (5,2), (6,0), (6,3), (7,2), (7,3)], [17]⟩⟩,
  .edge ⟨1253, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,3)], [17]⟩⟩,
  .edge ⟨6197, ⟨[(4,0), (4,2), (5,1), (5,2), (7,0), (7,1)], [17]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨10245, ⟨[(4,0), (4,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨6790, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨22022, ⟨[(4,1), (4,2), (6,2), (6,3), (7,1), (7,3)], [18]⟩⟩,
  .edge ⟨437, ⟨[(4,0), (4,2), (5,1), (5,2), (6,0), (6,1)], [17]⟩⟩,
  .edge ⟨19973, ⟨[(4,0), (4,2), (6,2), (6,3), (7,0), (7,3)], [17]⟩⟩,
  .edge ⟨12931, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨6168, ⟨[(5,0), (5,1), (7,0), (7,1)], [33]⟩⟩,
  .edge ⟨20555, ⟨[(4,0), (4,1), (5,0), (5,3), (7,1), (7,3)], [17]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨10280, ⟨[(5,0), (5,2), (7,0), (7,2)], [33]⟩⟩,
  .edge ⟨25419, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,2), (7,2), (7,3)], [17]⟩⟩,
  .edge ⟨7376, ⟨[(5,1), (5,3), (6,0), (6,3), (7,0), (7,1)], [34]⟩⟩,
  .edge ⟨11488, ⟨[(5,2), (5,3), (6,0), (6,3), (7,0), (7,2)], [36]⟩⟩,
  .edge ⟨811, ⟨[(4,0), (4,1), (5,0), (5,2), (6,1), (6,2)], [17]⟩⟩,
  .edge ⟨21344, ⟨[(5,2), (5,3), (6,1), (6,2), (7,1), (7,3)], [36]⟩⟩,
  .edge ⟨22059, ⟨[(4,0), (4,1), (5,0), (5,2), (6,2), (6,3), (7,1), (7,3)], [17]⟩⟩,
  .edge ⟨10672, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [34]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨19299, ⟨[(4,0), (4,1), (5,2), (5,3), (6,1), (6,2), (7,0), (7,3)], [17]⟩⟩,
  .edge ⟨20008, ⟨[(5,0), (5,2), (6,2), (6,3), (7,0), (7,3)], [33]⟩⟩,
  .edge ⟨11011, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨6917, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨11032, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [33]⟩⟩,
  .edge ⟨797, ⟨[(4,0), (4,2), (5,0), (5,1), (6,1), (6,2)], [17]⟩⟩,
  .edge ⟨25424, ⟨[(5,1), (5,3), (6,1), (6,2), (7,2), (7,3)], [34]⟩⟩,
  .edge ⟨816, ⟨[(5,1), (5,2), (6,1), (6,2)], [34]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨19285, ⟨[(4,0), (4,2), (5,1), (5,3), (6,1), (6,2), (7,0), (7,3)], [17]⟩⟩,
  .edge ⟨18533, ⟨[(4,0), (4,2), (5,2), (5,3), (7,0), (7,3)], [17]⟩⟩,
  .edge ⟨19168, ⟨[(5,2), (5,3), (6,0), (6,2), (7,0), (7,3)], [36]⟩⟩,
  .edge ⟨24662, ⟨[(4,1), (4,2), (5,1), (5,3), (7,2), (7,3)], [18]⟩⟩,
  .edge ⟨25862, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18]⟩⟩,
  .edge ⟨21656, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [33]⟩⟩,
  .edge ⟨25758, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,3), (7,2), (7,3)], [18]⟩⟩,
  .edge ⟨1613, ⟨[(4,0), (4,2), (5,0), (5,3), (6,2), (6,3)], [17]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨1382, ⟨[(4,1), (4,2), (5,2), (5,3), (6,1), (6,3)], [18]⟩⟩,
  .edge ⟨13664, ⟨[(5,2), (5,3), (6,1), (6,3), (7,1), (7,2)], [36]⟩⟩,
  .edge ⟨430, ⟨[(4,1), (4,2), (5,0), (5,2), (6,0), (6,1)], [18]⟩⟩,
  .edge ⟨22064, ⟨[(5,1), (5,2), (6,2), (6,3), (7,1), (7,3)], [34]⟩⟩,
  .edge ⟨6832, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [34]⟩⟩,
  .edge ⟨19736, ⟨[(5,0), (5,1), (6,1), (6,3), (7,0), (7,3)], [33]⟩⟩,
  .edge ⟨18896, ⟨[(5,1), (5,3), (6,0), (6,1), (7,0), (7,3)], [34]⟩⟩,
  .edge ⟨10270, ⟨[(4,1), (4,2), (5,0), (5,1), (7,0), (7,2)], [18]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨19998, ⟨[(4,1), (4,2), (5,0), (5,1), (6,2), (6,3), (7,0), (7,3)], [18]⟩⟩,
  .edge ⟨12677, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨13539, ⟨[(4,0), (4,1), (5,2), (5,3), (6,0), (6,3), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨13645, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,3), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨13525, ⟨[(4,0), (4,2), (5,1), (5,3), (6,0), (6,3), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨12317, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨1355, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,3)], [17]⟩⟩,
  .edge ⟨19758, ⟨[(4,1), (4,2), (5,0), (5,2), (6,1), (6,3), (7,0), (7,3)], [18]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨12952, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [33]⟩⟩,
  .edge ⟨6190, ⟨[(4,1), (4,2), (5,0), (5,2), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨19765, ⟨[(4,0), (4,2), (5,1), (5,2), (6,1), (6,3), (7,0), (7,3)], [17]⟩⟩,
  .edge ⟨21685, ⟨[(4,0), (4,2), (5,1), (5,2), (6,0), (6,3), (7,1), (7,3)], [17]⟩⟩,
  .edge ⟨10630, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨12331, ⟨[(4,0), (4,1), (5,0), (5,2), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨25899, ⟨[(4,0), (4,1), (5,0), (5,2), (6,1), (6,3), (7,2), (7,3)], [17]⟩⟩,
  .edge ⟨670, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,2)], [18]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨25885, ⟨[(4,0), (4,2), (5,0), (5,1), (6,1), (6,3), (7,2), (7,3)], [17]⟩⟩,
  .edge ⟨22045, ⟨[(4,0), (4,2), (5,0), (5,1), (6,2), (6,3), (7,1), (7,3)], [17]⟩⟩,
  .edge ⟨11619, ⟨[(4,0), (4,1), (5,2), (5,3), (6,1), (6,3), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨11598, ⟨[(4,1), (4,2), (5,0), (5,3), (6,1), (6,3), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨25768, ⟨[(5,0), (5,2), (6,0), (6,3), (7,2), (7,3)], [33]⟩⟩,
  .edge ⟨24653, ⟨[(4,0), (4,2), (5,0), (5,3), (7,2), (7,3)], [17]⟩⟩,
  .edge ⟨20582, ⟨[(4,1), (4,2), (5,2), (5,3), (7,1), (7,3)], [18]⟩⟩,
  .edge ⟨13904, ⟨[(5,1), (5,3), (6,2), (6,3), (7,1), (7,2)], [34]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨18918, ⟨[(4,1), (4,2), (5,2), (5,3), (6,0), (6,1), (7,0), (7,3)], [18]⟩⟩,
  .edge ⟨1622, ⟨[(4,1), (4,2), (5,1), (5,3), (6,2), (6,3)], [18]⟩⟩,
  .edge ⟨20965, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,1), (7,1), (7,3)], [17]⟩⟩,
  .edge ⟨25733, ⟨[(4,0), (4,2), (6,0), (6,3), (7,2), (7,3)], [17]⟩⟩,
  .edge ⟨7398, ⟨[(4,1), (4,2), (5,2), (5,3), (6,0), (6,3), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨7525, ⟨[(4,0), (4,2), (5,2), (5,3), (6,1), (6,3), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨25299, ⟨[(4,0), (4,1), (5,1), (5,3), (6,0), (6,2), (7,2), (7,3)], [17]⟩⟩,
  .edge ⟨25045, ⟨[(4,0), (4,2), (5,1), (5,3), (6,0), (6,1), (7,2), (7,3)], [17]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨7758, ⟨[(4,1), (4,2), (5,0), (5,3), (6,2), (6,3), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨13899, ⟨[(4,0), (4,1), (5,0), (5,3), (6,2), (6,3), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨21678, ⟨[(4,1), (4,2), (5,0), (5,2), (6,0), (6,3), (7,1), (7,3)], [18]⟩⟩,
  .edge ⟨19158, ⟨[(4,1), (4,2), (5,1), (5,3), (6,0), (6,2), (7,0), (7,3)], [18]⟩⟩,
  .edge ⟨21325, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,2), (7,1), (7,3)], [17]⟩⟩,
  .edge ⟨7765, ⟨[(4,0), (4,2), (5,1), (5,3), (6,2), (6,3), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨11478, ⟨[(4,1), (4,2), (5,1), (5,3), (6,0), (6,3), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨11859, ⟨[(4,0), (4,1), (5,1), (5,3), (6,2), (6,3), (7,0), (7,2)], [17]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨21219, ⟨[(4,0), (4,1), (5,2), (5,3), (6,0), (6,2), (7,1), (7,3)], [17]⟩⟩,
  .edge ⟨21198, ⟨[(4,1), (4,2), (5,0), (5,3), (6,0), (6,2), (7,1), (7,3)], [18]⟩⟩,
  .edge ⟨25038, ⟨[(4,1), (4,2), (5,0), (5,3), (6,0), (6,1), (7,2), (7,3)], [18]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 8) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015

def cert : PackedFirstMixedCocycleCertificate 8 := ⟨facets, fixedBlockers.toArray, "AewHALxJAEUPAAFRAAAEAB3TAAILAAAIAAyNAALVAAAMAAfdAAObAABGAAWDAARXAAAyAATBAAAAAAVFAAC-AABQAAYZAAA6AAeFAAbBAAAKAAdXAAAyAAA8AAAUAAxZAAibAACwAAqDAAlBAAAAAAnFAAC-AApXAABcAABQAAwFAAtBAAAKAAvXAABcAABIAACIAAAaABObAA1ZAACwAA9FAA4XAAAsAA6BAAAKAA8DAAC-AAA8ABHVABAdAAAuABGDABDBAAAAABFXAAAsAACCAADMABNDABKBAAAAABMXAAAsAADaAACQABiFABRDAAC-ABhdABaVABVBAAAKABXXAAAwABZZAACKAAA8ABcBAAAKABgXABfZAABcAACSAADEAAAmAB2dABtVABmZAACKABsDABpBAAAAABrXAAAwAABQAAAUAB1DABwBAAAAAB0XABzZAABcAACSAABQAACQAAAmADRZACiDAB7BAAAAAB9XAABcACPFACALAAACACINACDdAAA6ACFVAAAMACHbAAAUAAAuACOVACLbAAAUACNdAACKAAAmAAAcACZdACSNAAA6ACUVAACKACYLACXbAAA-AABQAAAcAChVACcNAAAMACgLACfbAAA-AABQAACCAABYAC6VAClXAABcAC5FACwBACpbAACqACrLAAAGACtNAAAMACvdAACKAAAmACydAACKAC0NAAAMAC4LAC3bAAA-AAB0AABwAAAOAC8XAABcADQFADHBADAbAACqADCLAAAGADGNADFdAAA6AAAuAAAcADPbADKLAAA-ADONADNdAAA6AABIAAAcAAB0AAAOAETbAD0DADVBAAAAADjXADYLAABgADeNADbVAAAMADddAAAyAAAaADiVADhdAAAwAABqAAAcADzFADsdADnLAAACADpNAACGADrVAACMAAAcADuLAAACADyNADxVAAAMAAAaAABqAAB2AESFAEHdAD-BAD5LAAAGAD7NAADKAD9VAADWAAAcAEGXAEBLAABgAEDNAAAyAEFVAAAwAAAcAAA8AERVAEOLAELBAAAGAENXAABgAAA8AEQNAAAMAABqAAAaAAAOAAAYAHsXAFrBAEYDAAAAAFCFAEbZAABcAEdbAABQAEvRAEgTAAB6AEodAEjLAAAGAElNAAAyAEnVAACaAAAcAEqLAAAGAEuNAEtVAAA0AAAuAAAmAE5dAEyLAAAGAE0NAAAyAE4TAE3VAABYAACSAAAYAE7LAAAGAFBNAFATAE_VAACOAAAaAAAYAAAmAFEZAABcAFqbAFXRAFITAAB4AFQdAFLLAABgAFNNAAAyAFPVAACaAAAcAFSLAABgAFWNAFVVAAA0AABUAADMAFhdAFaLAABgAFcNAAAyAFgTAFfVAAAuAACQAAAOAFjLAABgAFpNAFoTAFnVAAA4AAAaAAAOAADMAAAUAFtZAABcAGlbAGKdAF9TAFyRAAB4AF0NAAAyAF8DAF3FAACeAF5LAABgAF7VAAAuAABMAAAqAGJFAGADAACeAGCLAABgAGENAAAyAGIRAGHVAACaAAAcAAAqAAAKAGYRAGNTAAB4AGXFAGQDAACeAGSLAABgAGWNAGVVAAA0AABCAADwAAAKAGkDAGbFAACeAGdLAABgAGjNAGiTAGhVAAA4AAAaAAAKAADUAAAqAHXRAG6VAGvTAGqLAAB-AGsNAAA0AGudAACaAAAmAG5DAG4FAGzLAAACAG1NAAA0AG3dAACaAAAmAAAKAABaAHMTAHFDAG-FAAAOAHALAAB-AHENAHDdAAAyAADWAABMAHLdAHILAAB-AHKNAAAyAACkAABCAHWdAHVDAHUFAHRLAAACAHTNAAAyAAAcAAAKAABaAAAuAHrFAHqDAHpTAHiVAHdLAAACAHfNAADSAHhdAACgAAAmAHkLAAACAHoNAHndAAAyAAAaAACSAAAYAAAqAACiAJwBAHvDAAAAAIfFAIITAHzRAAB6AIHZAH-VAH3NAACOAH5LAAAGAH7bAACqAH9dAADCAAAmAIAbAACqAICLAAAGAIGNAIFdAAA6AAAwAABmAAASAIebAILZAACqAIVdAIOLAAAGAIQNAADKAIURAITVAADAAAAcAAASAIXLAAAGAIdNAIcRAIbVAAA0AAAwAAASAACEAAAsAJbRAJIZAI1TAIsVAIlLAAB-AInNAAA0AIpbAAAYAIrdAAAaAAAmAIuLAAB-AIwbAAAYAI0NAIzdAAA6AAAwAABmAI_VAI4NAAA0AI-bAI7LAAA-AI9dAAAaAACEAAAsAJHbAJCLAAA-AJGNAJFdAAA6AAAwAAAcAAAsAJaTAJLLAAB-AJTNAJOVAAA0AJSbAJRdAAB8AAAwAAAUAJZVAJYbAJXdAAAuAADMAAAUAADYAABSAJvZAJubAJfLAAA-AJnNAJmTAJjVAADOAJldAAA6AAAwAAAOAJtTAJsVAJrdAAAuAADQAACQAAAOAAC4AAASALCRAKhTAKKVAJ1NAAA0AJ3LAAB-AKBdAJ6ZAAAaAKADAJ9FAAAOAJ_bAAAuAABQAAA8AKJFAKEDAAAOAKIZAKHbAAAYAAAmAAA8AACCAKMLAAB-AKgdAKXNAKQbAAB8AKWFAKTDAAAOAKVZAAA6AAA8AABQAKfFAKaDAAAOAKeZAKdbAAAYAABmAAA8AABMAAAwALBbALAFAK1dAKsDAKnLAAACAKpNAACGAKrVAACIAAAcAK0ZAKvLAAA-AKxNAAA6AKzVAAAaAAAcAAA8AK_VAK8LAK5DAAACAK7ZAAA-AAA8AK-NAAA0AACEAAAwAAAKAAAsALwZALvDALaFALHbAAAUALRdALKLAAACALMNAAA6ALQTALPVAABUAABmAAAsALTLAAACALZNALYTALXVAADSAAAwAAAsAAAmALubALldALeLAAA-ALgNAAA6ALkTALjVAAAuAABMAAAKALnLAAA-ALtNALsTALrVAADOAAAwAAAKAACCAABQAAAqAAASAVRLAPmNAM9VAL2PAAAMAL4TAAAcAMeXAMLBAL8FAAAGAMEDAL_RAACsAMBZAAA8AMDbAABgAAAYAMGbAABgAMKRAMJZAAAQAAAUAAAOAMVRAMOZAAAQAMQbAABgAMUDAMTFAACQAAAKAABaAMXbAABgAMdDAMcFAMbZAACyAAAYAAAKAAAqAM8bAMtBAMiFAAAGAMoDAMlRAACsAMnZAAC6AAASAMsRAMrZAACSAABSAAAOAM1RAMwZAACSAM0DAMzFAACQAAAKAAA8AM7DAM6FAM5ZAAAUAAASAAAKAAAqAAAsAORdANAXAAAyANCbAAAmANqZANXBANOPANHDAABeANJFAAAGANLRAAAeANNTAAAIAAAOANQDAABeANSFAAAGANWRANVTAABqAAAsAAC4ANhPANgFANbDAADMANdRAAAeANfTAAAIAAB0AABQANpFANkDAADMANoRANnTAABqAAAsAAAqAABQAN-BAN1PANuFAAAGAN0DANxRAAAqANzTAAAIAAAYAAAUAN3FAAAGAN9DAN8RAN7TAABoAAAsAAASAAAUAOIPAOHDAOGFAODRAACUAOFTAAAIAAAYAABQAAA8AOQDAOPFAOORAONTAAAOAAAsAAASAABQAAA8AO9PAOUTAAAIAO8bAOpFAOgRAOZDAACUAObBAAAGAOdXAABgAOfZAAAWAAA8AOiBAAAGAOkXAABgAOoDAOnZAAAUAAAaAABIAOzRAOsZAAAWAOyDAOvBAAAqAOxXAABgAABYAABUAO7DAO2XAABgAO6BAO5ZAAC6AAAaAABYAAAOAAAuAPlXAPAbAABgAPUBAPLZAPEDAAA8APGFAAAGAPKRAPJTAABAAAAuAACIAPNFAAAGAPTDAPSRAPRTAABoAAAuAAAaAAAUAPkFAPdZAPYDAACyAPcRAPbTAABAAAAuAAAqAPjDAPiRAPhTAAAOAAAuAAAaAABCAADWAAAwARoPAPpTAAAIAQhbAQGFAP5ZAPuDAAAUAPwRAAAWAPyBAAAGAP4VAP1XAABgAP3dAADIAAA2AAA0AQFdAP8VAADIAP-BAAAGAQERAQBDAACUAQDXAABgAAA8AAA0AAA6AQURAQJZAAAWAQTdAQMVAADIAQSDAQPBAAAqAQRXAABgAADqAADSAAA6AQgVAQXdAADIAQZXAABgAQfBAQeDAQdZAAC6AAA6AAAOAACAAAA0ARTRAQ2DAQrZAQmXAAASAQoBAAAqAQqFAACUAABQAQ1VAQuBAAAqAQwFAACUAQ0XAQzdAAAwAAA6AABQAADOARIZARBVAQ6dAAAaARAFAQ9BAAAGAQ_XAAASAAA2AACGARHFAREBAAAGARGXAAASAADuAADSARSFARLBAAAGARRVARQXARPdAAAwAAA6AAA8AADOAAAUARndARmVARlZAReDARZBAABCARbFAADkARdXAAAwAABQARkFARhBAAAGARjXAAAwAAB0AAAOAAAYAAA0AAB8ATQXASVBARsbAABgASAZARvDAAA8ARxFAAAGAR5RAR0TAABAAR4VAR3dAAAaAACGAADSAR_TAR-VAR9dAAByAACGAAA0AAAOASUdASLTASEFAAAGASKDASHRAABoASJVAAByAAA0AAAUASNFAAAGASTDASSRASRVAABIAADOAAAYAAAUAAA6ASXbAABgAS5DASqFASbZAACyASjRASeTAAAOASiVAShdAACuAAA6AADOASpTASoVASndAAByAAA6AAA0AAAYAS4TASzRASuZAABAASyVASxdAAByAAA6AACoAS3VAS2dAAByAADeAAA0AAAKATFTATEVAS9dAAByATDFATCRATBZAABAAAA6AAAqAACGAAAoATPFATOVATNRATMZATLdAAAaAADcAABaAAAqAAAoAAAKAUYBAUBRAToTATVDAABoATfZATYbAAAYATaFAAAGATeVATddAAAaAACGAADsAThFAAAGATnVATmbATldAAAuAAA6AAAUAABkAT4VATrFAAAGATzDATybATvZAAC6ATxdAAC8AAA6AAAsAT3ZAT2dAAAaAADmAABSAUAZAT_bAT8DAAC6AT-FAAAGAADSAAAsAABkAUXZAUEFAAAGAUODAUNdAUMVAUJTAABsAULbAAC6AAAsAAA0AACcAUWbAUVTAUUVAUTdAAAuAACcAAA0AAAOAAC4AAASAVIDAU1RAUqFAUhZAUeTAAAOAUgbAAAUAAAsAUpVAUkTAAAOAUobAUndAACIAAA6AAAsAABkAU0TAUzbAUuZAAAYAUyVAUxdAAAuAAA6AABkAABQAAAKAVHZAVGdAU_FAU-VAU7TAABUAU9bAAAUAAAsAAA0AVFTAVEVAVDbAAAuAABQAAA0AAAKAACcAAASAVQVAVPRAVOZAVNdAAAaAAA2AAA8AAAqAAAoAa9NAY8RAXVZAWODAVfBAVYVAACsAVaPAAAqAVcXAAA8AVedAABeAAAwAVzPAViXAAASAVkdAAAeAVsFAVnTAAAOAVpVAAAMAVrbAAAUAAAuAVuVAAAMAVyTAVxbAAAYAABQAABYAV_FAV2TAAAOAV4bAAAUAV-XAV7VAAAQAV9dAAAyAAAuAAAsAWJXAWCVAAAQAWITAWFbAAAYAWHdAAAyAADWAAAKAWNTAWMbAAAYAABQAAAKAWmPAWRXAAASAWlFAWcBAWVbAACiAWXTAAAKAWZVAAAMAWbdAAAeAAAuAWedAAAeAWgVAAAMAWkTAWjbAAAYAAAkAAAgAAACAXATAWxVAWqXAAAQAWsbAAAYAWwBAWvFAACOAAACAAAkAW_FAW4BAW1XAAB2AW3dAADoAAAwAW6bAAAYAW-XAW9dAAAyAABKAAAkAAACAXUBAXLXAXKFAXFVAAAQAXHbAABQAXJdAAAyAAAuAAACAXTbAXSFAXPVAACmAXRdAADKAAAwAAACAAAsAAAiAYRDAYQbAXvBAXkTAXbFAAAOAXdVAACsAXfPAAAqAXhXAAB0AXjdAABiAAAwAXmVAACsAXudAXpFAADKAXrPAAAqAXtXAAAyAACYAACWAX_FAXyTAAAOAX4PAX1VAAAMAX3dAAD0AACWAX-XAX7VAADGAX9dAAAyAACWAACYAYPXAYIPAYDTAAAsAYFVAAAMAYHdAAAyAACWAYOTAYLVAAA4AYNdAAAyAAC2AAAKAABOAAA-AY7bAYoXAYVdAAAyAYfTAYeFAYZBAABQAYbPAAAsAYdVAAA4AABCAAACAYnFAYiBAABQAYmPAYlVAAAMAACWAAAiAAACAY6BAY5FAYyPAYtTAAAKAYvVAAAMAYxdAADKAACWAY4TAY1VAACOAY3dAADKAAAwAACYAAACAAA8AAA-Aa8TAaFbAZUPAZBdAABGAZDVAAAMAZFXAAAsAZNBAZIFAAAKAZMDAZLZAABaAAAaAAACAZTDAZSFAZRZAAAUAAAaAAC0AABIAZyBAZhXAZYFAABQAZgDAZbVAAA4AZdZAAA8AZfdAAAyAAAaAAACAZpVAZkFAACOAZoDAZnZAADiAAASAAACAZxdAZsFAADKAZwDAZvZAABeAAASAAACAAAwAZ-XAZ1VAAA4AZ9DAZ8FAZ5ZAAAUAZ7dAAAyAAAaAABWAAAqAaEZAaDDAaCFAAAUAABWAAAqAAASAahFAaUPAaJVAAAMAaTdAaSZAaNDAADyAaPBAAAKAaRXAAAyAAAkAAA-AABEAagXAaXdAAAyAafVAaaBAACOAaeDAadZAADgAAA-AAAqAABEAABuAavXAakdAAAyAauVAatDAaoPAAAMAasBAarZAAA8AAA-AABWAAACAABEAa7BAa6PAa5DAa0VAAAMAa4ZAa3dAABeAABEAAA-AAACAABuAABQAAB-AdnVAcUdAbpRAbCZAAAaAbobAbVDAbGFAACIAbOXAbJBAABIAbLPAAAwAbNTAAAuAAAKAbUBAbRPAAAqAbTTAAAuAACYAABOAbfXAbeFAbZBAABQAbbPAAAwAbdTAAAuAAAiAAACAbnBAbmFAbjPAADWAblTAAAuAACYAAACAAA8AAA-AcTTAbsbAAAuAcAFAb3PAbwBAAAKAbyXAAAwAb2DAb1ZAABUAAA-AAAkAb_XAb6BAABYAb-DAb9ZAABUAAA-AAAqAABuAcKPAcJDAcEXAAAwAcIBAcHZAABCAAA-AABQAAACAcSBAcRDAcQXAcPZAAA8AAA-AABuAAACAABWAAB-AdmZAdlbAc-XAcrDAciRAcbBAAA8AcdFAAAUAcfPAAASAchTAAAYAAAKAckBAAA8AcmFAAAUAcqPAcpTAAAsAAB-AABWAc1RAc0FAcvBAABQAcxPAAASAczTAAAYAAAiAAACAc9FAc4BAABQAc8PAc7TAAAsAAB-AAAqAAACAdSDAdJRAdCFAAAUAdIBAdFPAAAqAdHTAAAYAACEAACCAdLFAAAUAdRBAdQPAdPTAABaAAB-AACcAACCAdcRAdbBAdaFAdXPAACiAdZTAAAYAACEAAACAAA2AdkBAdjFAdiPAdhTAAAKAAB-AACcAAACAAA2AAAmAAA6AevRAeuTAeJZAdsbAAAYAd8DAd1PAdwBAAAqAdyFAAAOAd0XAAASAABQAd7XAd4BAAA8Ad6FAAAOAABMAABmAeIFAeDBAeAPAAAKAeCXAAB2AABmAeHPAeGXAAASAAAkAAAoAAACAedDAeUPAeTbAeOBAAAqAeQFAAAOAeSXAAAsAABOAAA-AecXAebbAeYBAAB0AeaFAAAOAABMAAA-AABkAetFAemBAelbAeiPAAAKAekXAABQAABkAAA-AesPAerXAeqbAAAsAAA-AAA8AAAoAAACAAAcAAA0AxwJAoRLAimNAf9VAe2RAAA0Ae4TAAAcAfeZAfLDAe8FAAACAfEBAe_PAAAoAfBXAAA8AfDbAAA-AAAsAfGbAAA-AfKPAfJXAABkAABQAAAKAfVPAfOXAABkAfQbAAA-AfUBAfTFAABMAAAOAAB0AfXbAAA-AfdBAfcFAfbXAABOAAAsAAAOAAAqAf8bAftDAfiFAAACAfoBAflPAAAoAfnXAAAkAAASAfsPAfrXAABmAAB2AAAKAf1PAfwXAABmAf0BAfzFAABMAAAOAAA8Af7BAf6FAf5XAABQAAASAAAOAAAqAAAYAhRdAgAZAAA6AgCbAAAmAgqXAgXDAgORAgHBAAA2AgJFAAACAgLPAACcAgNTAAB-AAAKAgQBAAA2AgSFAAACAgWPAgVTAACEAAAYAACiAghRAggFAgbBAACCAgdPAACcAgfTAAB-AABaAAAUAgpFAgkBAACCAgoPAgnTAACEAAAYAAAqAAAUAg-DAg1RAguFAAACAg0BAgxPAAAqAgzTAAB-AAAsAABQAg3FAAACAg9BAg8PAg7TAAAiAAAYAAASAABQAhIRAhHBAhGFAhDPAABWAhFTAAB-AAAsAAAUAAA8AhQBAhPFAhOPAhNTAAAKAAAYAAASAAAUAAA8Ah9RAhUTAAB-Ah8bAhpFAhgPAhZBAABWAhbDAAACAhdXAABuAhfZAAA-AAA8AhiDAAACAhoXAhlBAABQAhnZAAA-AABCAAAwAhzPAhsXAABuAhyBAhvDAAAqAhxZAAA-AABUAABYAh7BAh6XAh3DAAAkAh5ZAAA-AABUAAAwAAAKAAAuAilZAiAbAAA-AiUDAiLXAiEBAAA8AiGFAAACAiKPAiJTAACYAAAuAADWAiNFAAACAiTBAiSPAiRTAAAiAAAuAAAwAABQAikFAidXAiYBAABOAicPAibTAACYAAAuAAAqAijBAiiPAihTAAAKAAAuAAAwAABIAACIAAAaAkoRAipTAAB-AjhbAjGFAi5XAiuBAABQAiwPAABuAiyDAAACAi4VAi1ZAAA-Ai3dAABEAABeAAAMAjFdAi8VAABEAi-DAAACAjEPAjBBAABWAjDZAAA-AAA8AAAMAAAyAjUPAjJXAABuAjTdAjMVAABEAjSBAjPDAAAqAjRZAAA-AADgAACOAAAyAjgVAjXdAABEAjZZAAA-AjfDAjeBAjdXAAAkAAAyAAAKAADyAAAMAkTPAj2BAjrXAjmZAAASAjoDAAAqAjqFAABWAAAUAj1VAjuDAAAqAjwFAABWAj0ZAjzdAAAaAAAyAAAUAAA4AkIXAkBVAj6dAAAwAkAFAj9DAAACAj_ZAAASAABeAADKAkHFAkEDAAACAkGZAAASAADiAACOAkSFAkLDAAACAkRVAkQZAkPdAAAaAAAyAAA8AAA4AABQAkndAkmVAklXAkeBAkZDAABIAkbFAAC0AkdZAAAaAAAUAkkFAkhDAAACAkjZAAAaAABaAAAKAAAsAAAMAABGAmQZAlVDAksbAAA-AlAXAkvBAAA8AkxFAAACAk5PAk0TAACYAk4VAk3dAAAwAADKAACOAk_TAk-VAk9dAACWAADKAAAMAAAKAlUdAlLTAlEFAAACAlKBAlHPAAAiAlJVAACWAAAMAABQAlNFAAACAlTBAlSPAlRVAABCAAA4AAAsAABQAAAyAlXbAAA-Al5BAlqFAlbXAABOAljPAleTAAAKAliVAlhdAAC2AAAyAAA4AlpTAloVAlndAACWAAAyAAAMAAAsAl4TAlzPAluXAACYAlyVAlxdAACWAAAyAADGAl3VAl2dAACWAAD0AAAMAAAOAmFTAmEVAl9dAACWAmDFAmCPAmBXAACYAAAyAAAqAADKAACsAmPFAmOVAmNPAmMXAmLdAAAwAABiAAB0AAAqAACsAAAOAnYDAnBPAmoTAmVBAAAiAmfXAmYbAAAsAmaFAAACAmeVAmddAAAwAADKAACmAmhFAAACAmnVAmmbAmldAAAuAAAyAABQAAAQAm4VAmrFAAACAmzBAmybAmvXAAAkAmxdAABKAAAyAAAYAm3XAm2dAAAwAADoAAB2AnAXAm_bAm8BAAAkAm-FAAACAACOAAAYAAAQAnXXAnEFAAACAnOBAnNdAnMVAnJTAAAgAnLbAAAkAAAYAAAMAAAeAnWbAnVTAnUVAnTdAAAuAAAeAAAMAAAKAACiAAASAoIBAn1PAnqFAnhXAneTAAAKAngbAABQAAAYAnpVAnkTAAAKAnobAnndAADWAAAyAAAYAAAQAn0TAnzbAnuXAAAsAnyVAnxdAAAuAAAyAAAQAAAUAAAOAoHXAoGdAn_FAn-VAn7TAABYAn9bAABQAAAYAAAMAoFTAoEVAoDbAAAuAAAUAAAMAAAOAAAeAAASAoQVAoPPAoOXAoNdAAAwAABeAAA8AAAqAACsAt9NAr8PAqVXApOBAofDAoYVAAAoAoaRAAAqAocZAAA8AoedAAA2AAAaAozRAoiZAAASAokdAACcAosFAonTAAAKAopVAAA0AorbAABQAAAuAouVAAA0AoyTAoxbAAAsAAAUAABUAo_FAo2TAAAKAo4bAABQAo-ZAo7VAABkAo9dAAA6AAAuAAAYApJZApCVAABkApITApFbAAAsApHdAAA6AACIAAAOApNTApMbAAAsAAAUAAAOApmRApRZAAASAplFApcDApVbAAC4ApXTAAAOApZVAAA0ApbdAACcAAAuApedAACcApgVAAA0ApkTApjbAAAsAAC6AABsAAAGAqATApxVApqZAABkApsbAAAsApwDApvFAADSAAAGAAC6Ap_FAp4DAp1ZAABSAp3dAADmAAAaAp6bAAAsAp-ZAp9dAAA6AAC8AAC6AAAGAqUDAqLZAqKFAqFVAABkAqHbAAAUAqJdAAA6AAAuAAAGAqTbAqSFAqPVAADsAqRdAACGAAAaAAAGAAAYAABoArRBArQbAqvDAqkTAqbFAAAKAqdVAAAoAqfRAAAqAqhZAABaAqjdAADcAAAaAqmVAAAoAqudAqpFAACGAqrRAAAqAqtZAAA6AABAAAByAq_FAqyTAAAKAq4RAq1VAAA0Aq3dAADeAAByAq-ZAq7VAACoAq9dAAA6AAByAABAArPZArIRArDTAAAYArFVAAA0ArHdAAA6AAByArOTArLVAADOArNdAAA6AACuAAAOAACyAABgAr7bAroZArVdAAA6ArfTAreFArZDAAAUArbRAAAYArdVAADOAABIAAAGArnFAriDAAAUArmRArlVAAA0AAByAABoAAAGAr6DAr5FAryRArtTAAAOArvVAAA0ArxdAACGAAByAr4TAr1VAADSAr3dAACGAAAaAABAAAAGAAA8AABgAt8TAtFbAsURAsBdAAB8AsDVAAA0AsFZAAAYAsNDAsIFAAAOAsMBAsLXAAB0AAAwAAAGAsTBAsSFAsRXAABQAAAwAADkAABCAsyDAshZAsYFAAAUAsgBAsbVAADOAsdXAAA8AsfdAAA6AAAwAAAGAspVAskFAADSAsoBAsnXAADuAAASAAAGAsxdAssFAACGAswBAsvXAAA2AAASAAAGAAAaAs-ZAs1VAADOAs9BAs8FAs5XAABQAs7dAAA6AAAwAACUAAAqAtEXAtDBAtCFAABQAACUAAAqAAASAthFAtURAtJVAAA0AtTdAtSXAtNBAACAAtPDAAAOAtRZAAA6AAC6AABgAADIAtgZAtXdAAA6AtfVAtaDAADSAteBAtdXAADqAABgAAAqAADIAAAWAtvZAtkdAAA6AtuVAttBAtoRAAA0AtsDAtrXAAA8AABgAACUAAAGAADIAt7DAt6RAt5BAt0VAAA0At4XAt3dAAA2AADIAABgAAAGAAAWAAAUAAAIAwnVAvUdAupPAuCXAAAwAuobAuVBAuGFAADWAuOZAuJDAABCAuLRAAAaAuNTAAAuAAAOAuUDAuRRAAAqAuTTAAAuAABAAACyAufZAueFAuZDAAAUAubRAAAaAudTAAAuAABoAAAGAunDAumFAujRAACIAulTAAAuAABAAAAGAAA8AABgAvTTAusbAAAuAvAFAu3RAuwDAAAOAu2XAuzBAABYAu1ZAAAaAAC6AABgAu_ZAu6DAABUAu-BAu9XAABYAABgAAAqAAAWAvKRAvJBAvIXAvFDAABIAvHZAAAaAAAUAABgAAAGAvSDAvRBAvQXAvPZAAA8AAAWAABgAAAGAACUAAAIAwmXAwlbAv-ZAvrBAviPAvbDAAA8AvdFAABQAvfRAAASAvhTAAAsAAAOAvkDAAA8AvmFAABQAvqRAvpTAAAYAAAIAACUAv1PAv0FAvvDAAAUAvxRAAASAvzTAAAsAABoAAAGAv9FAv4DAAAUAv8RAv7TAAAYAAAIAAAqAAAGAwSBAwJPAwCFAABQAwIDAwFRAAAqAwHTAAAsAABqAADMAwLFAABQAwRDAwQRAwPTAAB0AAAIAAAeAADMAwcPAwbDAwaFAwXRAAC4AwZTAAAsAABqAAAGAABeAwkDAwjFAwiRAwhTAAAOAAAIAAAeAAAGAABeAAAmAAAyAxvPAxuTAxJXAwsbAAAsAw8BAw1RAwwDAAAqAwyFAAAKAw0ZAAASAAAUAw7ZAw4DAAA8Aw6FAAAKAACQAACSAxIFAxDDAxARAAAOAxCZAABSAACSAxHRAxGZAAASAAC6AACsAAAGAxdBAxURAxTbAxODAAAqAxQFAAAKAxSZAAAYAACyAABgAxcZAxbbAxYDAABaAxaFAAAKAACQAABgAAAQAxtFAxmDAxlbAxiRAAAOAxkZAAAUAAAQAABgAxsRAxrZAxqbAAAYAABgAAA8AACsAAAGAAAcAAAMA5OPA13XAz0BAyjRAx2ZAAASAx4DAAAqAyOFAx7bAABQAyFdAyELAx_NAACCAyBTAAAKAyDVAAAwAADOAAA-AyNLAyMNAyJTAAAKAyLVAABMAAAuAAA6AAA-AyibAyZdAyYLAyTNAAAmAyVTAAAsAyXVAAAwAADSAAACAyhLAygNAydTAAAsAyfVAABmAABUAAA6AAACAAAUAzFTAymbAAAsAyoFAAAKAy0dAyrVAAAwAyvLAyuNAACEAAA0AyzDAyyZAAA8AAA-AAACAy-DAy3ZAAA8Ay9LAy8NAy7VAAAcAAAaAAA6AAA-AzELAzDNAzCVAAAcAACIAACGAAACAzdVAzcLAzJdAAAwAzTNAzMFAABMAzSDAzPZAAA8AzRbAABmAAAYAAAOAzbbAzWFAABQAzaDAzZZAAA8AAA6AAAOAAB8AAB-AzzNAzyLAzpdAziFAACCAzoDAzlZAAA8AznbAAAmAAAYAAAOAzxZAzsDAAA8AzwFAzvbAABQAAAuAAAOAAAaAAB-AAA0A12DA1HFA0MRAz5ZAAASAz7bAAC4A0LLA0ENAz_TAAAOA0BVAACQA0DdAADQAAAuA0GTAAAOA0KVA0JdAAAwAAA6AADOAAA-A0gZA0PTAABSA0fLA0YNA0TVAADYA0VbAAAUA0XdAADMAAAuA0eVA0bbAAAUA0ddAAAwAAB8AAA0AAB-A00TA0rVA0kbAAAsA0qLA0nNAAAcA0pdAAAwAAA6AAA-A0zNA0ubAAAsA0yLA0xdAACEAAAaAAA-AAA0A0-VA09LA08bA05NAABmA07dAAAwAAA6AAAYAAB-A1GLA1FNA1EbA1DdAAAmAAAaAAAYAAA0AAB-A1fTA1KbAAAsA1eZA1VdA1ULA1PNAACEA1RRAAASA1TVAAAwAAA0AAAGA1dLA1cNA1ZRAAASA1bVAAAcAADAAADKAAAGAACqA11RA1iZAAASA1sVA1rbA1qLA1nNAABmA1pdAAAwAAA6AAAGAACqA10NA1zLA1ybA1xdAAAmAADCAACqAAAGAACOAAB6AAAAA35BA34ZA3BbA2QRA19FAACiA1_DAAAqA2BTAAAYA2JVA2ILA2FNAACSA2HdAAAaAAAyAAACA2PLA2ONA2NdAAAmAACgAADSAAACA2uVA2dTA2UdAAAuA2WDAABaA2YFAAAKA2cLA2bNAAAcAAAyAAACA2lDA2gdAABCA2kLA2jNAACkAAAyAAB-A2tFA2sLA2pNAABMA2rdAADWAAAyAAB-AAAOA26TA2xDAABaA2zFAAAKA25LA24NA23dAAAmAACaAAA0AAACA3ALA2_NA2-dAAAmAACaAAA0AAB-A3ddA3QRA3FDAAAqA3PFA3OLA3JNAADUA3LTAAAKA3NVAAAaAAA4AABgAACeA3cTA3TFAAAKA3bDA3aLA3XNAADwA3ZVAABCAAA0AABgAACeAAB4A3rTA3gFAAAKA3qDA3pLA3oNA3lRAAAqA3nVAAAcAACaAAAyAABgAACeA33RA32NA3vDAAAqA31FA30LA3zVAABMAAAuAABgAACeAAAyAAB4AABcA5NDA4kFA4jZA3-bAAAUA4SRA4JdA4ILA4DNAADMA4FTAAAOA4HVAAAaAAA4AABgA4RLA4QNA4NTAAAOA4PVAACQAAAuAAAyAABgA4iTA4bdA4aLA4XNAADMA4ZVAABUAAA0AABgA4hLA4gNA4fVAAAcAACaAAAyAABgAAB4AABcA5MZA5LbA46RA4xdA4wLA4rNAAAmA4tTAAAYA4vVAAAaAACOAAAGA45LA44NA41TAAAYA43VAACSAABYAAAyAAAGA5KTA5DdA5CLA4_NAAAmA5BVAAAuAAA0AAAGA5JLA5INA5HVAAAcAACaAAAyAAAGAAB6AABQAABcAAAAA9eRA7tTA6UZA5TbAAAYA5zDA5WFAAAOA5idA5ZVAAAaA5dLA5cNAABqAAAMA5hBA5gXAAA8AABgAAAGA5sBA5lXAAA8A5rLA5qNA5pVAAAcAAAwAAAyAABgA5yLA5xNA5wVAAAcAADWAADKAAAGA6TBA6GXA53FAAB2A5_dA5-LA57NAABqA59VAAAaAAAMAAACA6FLA6ENA6DVAAAcAACMAACGAAACA6SLA6NNA6KVAAAcA6MdAABqAAAwA6RVA6QdAAAaAAAyAAAMAABgAAAAA7EDA6tVA6sXA6ZFAAAOA6jBA6cbAAB0A6iLA6fNAAAcA6hdAABIAAA6AAA-A6rbA6qLA6nNAAAcA6pdAAAuAAA6AAAGAACqAABcA7DXA6wFAAAOA66BA65dA64NA61LAABwA63bAAB0AAA-AAAMAACKA7CbA7BLA7ANA6_dAAAmAACKAAAMAAAGAACqAABcA7sBA7rXA7aFA7RdA7KVAABYA7QNA7NLAACCA7PbAABQAAA-AAAMA7ZNA7YVA7VLAAAcA7XbAABQAAA-AACKAAA6A7qLA7jNA7eVAAAcA7ibA7hdAAAmAACKAAAUA7pdA7oVA7nbAAAuAAAUAAAMAAA6AAACAABcAAAAA9dLA80NA8ZbA8GFA7zdAAAmA79VA72DAACQA78BA75XAABQA77ZAACSAABcAAAAA8FZA8ADAAAUA8EBA8DXAABQAAAwAAAAAACKA8YDA8JdAAAmA8RVA8QBA8NXAADEA8PZAACSAABcAAAKA8XBA8WXA8VZAAA8AACKAAAwAAAKAAC-A8zZA8sFA8jVA8eDAACQA8iBA8hXAADaAAAsAAAAA8rdA8mDAADMA8qBA8pXAACCAAAsAAAAAAAuA8yXA8xBA8wDAAA8AAC-AAAKAAAsAACwA9cVA9JdA84ZAAAaA9IbA9BDA88FAACIA9ABA8_XAABIAABcAAAKA9HBA9GFA9FXAABQAABcAAC-AAAAAACwA9bbA9UDA9TZA9OFAAAUA9SBA9RXAAA8AAAyAAAKAAA6A9aXA9ZBA9YFAABQAAC-AAAAAAAyAABGAAAMAAAIAAAE"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 8) := []

private theorem checkedTriangles : checkStrictTriangles 8 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 8 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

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

#print axioms checked_015

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 8 rows) :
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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor02
