module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[3086, 3082, 67594, 67718, 3283, 67795, 12422, 12499, 51, 12298, 12512, 102, 867, 149, 1632, 4704, 773, 4355, 841, 12992, 166, 4400, 3596, 72204, 12812, 89, 67688, 270440, 2572, 6355, 153, 3219, 132620, 528908, 49920, 147664, 164032, 50736, 2512, 848, 170, 3232, 2467, 1328, 67888, 81923, 98378, 1283, 81968, 99840, 49225, 106, 1610, 270640, 49232, 98400, 99075, 50691, 85, 1542, 82694, 98310, 1381, 50528, 4453, 270693, 49157, 82070, 4614, 68102, 786536, 2317, 8461, 557068, 295008, 998400, 84112, 559616, 270854, 2692, 49300, 296448, 163852, 8716, 294918, 2448, 303616, 299520, 164752, 295834, 557968, 8592, 4506, 132320, 166400, 9226, 67808, 1434, 3176, 99226, 82074, 916, 84224, 67843, 83200, 148416, 541572, 8836, 279302, 8776, 4682, 541512, 279370, 149760, 2632, 197571, 3129, 82762, 278576, 148528, 196622, 100364, 147514, 147465, 822, 148236, 132110, 1366, 132230, 3206, 67926, 196742, 132560, 51588, 132740, 83536, 3337, 150070, 99589, 278614, 148566, 196768, 149072, 150096, 82006, 132106, 196618, 540760, 83461, 83604, 2752, 8896, 49251, 197436, 67641, 196669, 1700, 82089, 278693, 540685, 4772, 132680, 83529, 540730, 53808, 57914, 51770, 279460, 82852, 82784, 278531, 148483, 557882, 8506, 295728, 2362, 164666, 99120, 58019, 53763, 540835, 51875, 132365, 49206, 147619, 557987, 83981, 132800, 53600, 57612, 132243, 1619, 68179, 99664, 150115, 132200, 1589, 50438, 68149, 53510]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 20) fixedMasks 518 0 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 10 (.leaf 59) (.pivot 6 (.pivot 5 (.leaf 11) (.pivot 11 (.leaf 28) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 16) (.pivot 7 (.pivot 4 (.leaf 39) (.pivot 13 (.leaf 83) (.pivot 15 (.leaf 34) (.pivot 16 (.leaf 60) (.pivot 12 (.leaf 68) (.pivot 17 (.leaf 105) (.pivot 18 (.leaf 108) (.pivot 19 (.leaf 106) (.leaf 75))))))))) (.leaf 41))) (.pivot 13 (.leaf 83) (.pivot 4 (.leaf 39) (.pivot 16 (.pivot 15 (.leaf 46) (.pivot 17 (.leaf 120) (.leaf 119))) (.leaf 48))))) (.pivot 4 (.pivot 14 (.pivot 0 (.leaf 25) (.pivot 13 (.leaf 83) (.pivot 16 (.leaf 144) (.pivot 15 (.leaf 54) (.pivot 12 (.leaf 68) (.pivot 7 (.pivot 17 (.leaf 35) (.pivot 18 (.leaf 139) (.pivot 19 (.leaf 147) (.leaf 75)))) (.leaf 41))))))) (.pivot 13 (.leaf 83) (.pivot 16 (.pivot 17 (.leaf 120) (.leaf 113)) (.leaf 102)))) (.leaf 43))))) (.pivot 7 (.pivot 8 (.pivot 4 (.leaf 101) (.pivot 14 (.pivot 16 (.leaf 60) (.pivot 15 (.leaf 34) (.pivot 5 (.leaf 20) (.leaf 55)))) (.pivot 11 (.leaf 28) (.pivot 5 (.leaf 20) (.pivot 13 (.leaf 83) (.pivot 15 (.pivot 16 (.leaf 61) (.leaf 48)) (.leaf 54))))))) (.pivot 16 (.pivot 11 (.leaf 2) (.pivot 5 (.leaf 20) (.pivot 15 (.leaf 61) (.pivot 14 (.pivot 4 (.leaf 67) (.leaf 43)) (.leaf 63))))) (.pivot 5 (.leaf 20) (.pivot 15 (.pivot 13 (.leaf 83) (.pivot 4 (.pivot 14 (.leaf 80) (.leaf 104)) (.leaf 43))) (.leaf 55))))) (.pivot 15 (.pivot 8 (.pivot 14 (.leaf 34) (.pivot 16 (.leaf 61) (.pivot 5 (.pivot 4 (.leaf 124) (.pivot 11 (.leaf 28) (.leaf 76))) (.pivot 11 (.leaf 28) (.leaf 41))))) (.pivot 11 (.leaf 28) (.pivot 4 (.pivot 14 (.pivot 5 (.leaf 183) (.leaf 41)) (.pivot 16 (.leaf 61) (.leaf 102))) (.leaf 38)))) (.pivot 5 (.pivot 4 (.pivot 8 (.leaf 124) (.pivot 16 (.pivot 11 (.leaf 2) (.pivot 17 (.leaf 120) (.leaf 36))) (.pivot 14 (.pivot 17 (.leaf 122) (.leaf 36)) (.leaf 104)))) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 16) (.pivot 16 (.leaf 60) (.pivot 12 (.leaf 68) (.pivot 17 (.leaf 125) (.leaf 36))))) (.leaf 54)) (.pivot 11 (.leaf 28) (.leaf 38)))) (.pivot 16 (.pivot 11 (.leaf 2) (.leaf 41)) (.leaf 55))))))) (.pivot 7 (.pivot 5 (.leaf 20) (.pivot 4 (.pivot 6 (.pivot 8 (.leaf 39) (.pivot 14 (.pivot 10 (.leaf 59) (.pivot 11 (.leaf 79) (.pivot 0 (.leaf 13) (.leaf 136)))) (.pivot 11 (.leaf 79) (.pivot 10 (.leaf 59) (.pivot 13 (.leaf 107) (.pivot 0 (.leaf 13) (.leaf 136))))))) (.pivot 15 (.pivot 8 (.leaf 101) (.pivot 10 (.leaf 59) (.pivot 11 (.leaf 79) (.leaf 98)))) (.pivot 10 (.leaf 59) (.pivot 8 (.leaf 101) (.pivot 11 (.leaf 79) (.leaf 98)))))) (.pivot 10 (.leaf 59) (.pivot 11 (.leaf 79) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 16) (.leaf 116)) (.pivot 6 (.pivot 0 (.leaf 16) (.leaf 116)) (.leaf 98))) (.leaf 43)))))) (.pivot 6 (.pivot 4 (.pivot 5 (.leaf 11) (.pivot 14 (.pivot 10 (.leaf 59) (.pivot 8 (.leaf 39) (.pivot 15 (.leaf 54) (.pivot 11 (.pivot 16 (.leaf 69) (.pivot 17 (.leaf 143) (.leaf 141))) (.leaf 41))))) (.pivot 0 (.leaf 58) (.pivot 16 (.pivot 15 (.leaf 61) (.pivot 11 (.leaf 69) (.pivot 10 (.leaf 59) (.leaf 41)))) (.leaf 157))))) (.pivot 5 (.leaf 11) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 16) (.leaf 30)) (.pivot 0 (.leaf 16) (.leaf 30))) (.pivot 11 (.pivot 16 (.leaf 69) (.pivot 14 (.pivot 15 (.pivot 18 (.leaf 84) (.pivot 0 (.leaf 66) (.leaf 30))) (.pivot 10 (.leaf 59) (.leaf 43))) (.leaf 48))) (.leaf 85))))) (.pivot 15 (.pivot 14 (.pivot 8 (.leaf 34) (.pivot 4 (.pivot 5 (.leaf 183) (.pivot 10 (.leaf 59) (.pivot 11 (.pivot 18 (.leaf 84) (.pivot 17 (.leaf 94) (.leaf 93))) (.leaf 41)))) (.pivot 0 (.leaf 66) (.leaf 25)))) (.pivot 4 (.pivot 5 (.pivot 8 (.leaf 124) (.pivot 10 (.leaf 59) (.pivot 11 (.pivot 16 (.leaf 61) (.leaf 104)) (.pivot 16 (.leaf 61) (.leaf 102))))) (.pivot 16 (.leaf 61) (.pivot 11 (.pivot 18 (.leaf 84) (.pivot 17 (.leaf 94) (.leaf 141))) (.leaf 26)))) (.pivot 16 (.leaf 61) (.pivot 5 (.pivot 8 (.pivot 0 (.leaf 16) (.leaf 25)) (.pivot 11 (.pivot 10 (.leaf 59) (.leaf 104)) (.leaf 38))) (.leaf 48))))) (.pivot 5 (.pivot 4 (.pivot 8 (.leaf 124) (.pivot 14 (.pivot 0 (.leaf 8) (.pivot 10 (.leaf 59) (.pivot 11 (.pivot 16 (.leaf 48) (.pivot 17 (.leaf 137) (.leaf 36))) (.leaf 136)))) (.pivot 0 (.leaf 8) (.leaf 50)))) (.pivot 0 (.pivot 8 (.leaf 16) (.pivot 14 (.pivot 10 (.leaf 59) (.pivot 11 (.pivot 16 (.leaf 45) (.leaf 193)) (.leaf 38))) (.leaf 54))) (.leaf 25))) (.pivot 16 (.pivot 14 (.pivot 8 (.leaf 60) (.pivot 10 (.leaf 59) (.pivot 4 (.pivot 11 (.leaf 69) (.leaf 41)) (.leaf 43)))) (.pivot 4 (.pivot 10 (.leaf 59) (.pivot 11 (.leaf 69) (.leaf 41))) (.leaf 54))) (.leaf 55))))))) 518 0 (by decide +kernel)
theorem forces_000394 : MaskForcesClause (m := 20) fixedMasks 516 2 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 0 (.pivot 6 (.pivot 8 (.leaf 16) (.pivot 11 (.leaf 28) (.pivot 4 (.leaf 25) (.pivot 5 (.pivot 7 (.pivot 10 (.leaf 14) (.pivot 13 (.leaf 83) (.pivot 14 (.pivot 15 (.leaf 50) (.pivot 12 (.leaf 15) (.pivot 16 (.leaf 157) (.pivot 18 (.leaf 158) (.pivot 17 (.leaf 123) (.pivot 19 (.leaf 159) (.leaf 75))))))) (.pivot 16 (.pivot 15 (.leaf 55) (.pivot 12 (.leaf 15) (.pivot 17 (.leaf 141) (.leaf 113)))) (.leaf 102))))) (.leaf 85)) (.pivot 14 (.pivot 13 (.leaf 83) (.pivot 10 (.pivot 17 (.leaf 32) (.pivot 16 (.leaf 148) (.leaf 44))) (.leaf 43))) (.pivot 13 (.leaf 83) (.pivot 10 (.pivot 17 (.leaf 32) (.leaf 113)) (.leaf 43)))))))) (.pivot 8 (.leaf 16) (.pivot 7 (.pivot 11 (.leaf 28) (.pivot 14 (.pivot 4 (.leaf 13) (.pivot 5 (.pivot 10 (.leaf 156) (.pivot 15 (.leaf 66) (.pivot 13 (.leaf 83) (.pivot 16 (.leaf 157) (.leaf 193))))) (.pivot 15 (.leaf 66) (.pivot 10 (.pivot 13 (.leaf 83) (.pivot 16 (.leaf 148) (.leaf 44))) (.leaf 43))))) (.pivot 4 (.leaf 13) (.pivot 5 (.pivot 10 (.leaf 156) (.pivot 16 (.pivot 13 (.leaf 83) (.pivot 17 (.leaf 141) (.leaf 113))) (.leaf 102))) (.pivot 15 (.pivot 10 (.pivot 16 (.leaf 49) (.leaf 44)) (.leaf 43)) (.leaf 54)))))) (.pivot 11 (.leaf 28) (.pivot 4 (.pivot 5 (.pivot 14 (.pivot 15 (.leaf 66) (.pivot 17 (.leaf 123) (.leaf 36))) (.pivot 17 (.pivot 10 (.leaf 32) (.pivot 16 (.leaf 155) (.leaf 102))) (.leaf 113))) (.pivot 15 (.pivot 10 (.pivot 14 (.leaf 66) (.pivot 16 (.leaf 49) (.leaf 96))) (.leaf 41)) (.pivot 16 (.pivot 10 (.pivot 14 (.leaf 148) (.pivot 17 (.leaf 32) (.leaf 36))) (.leaf 41)) (.leaf 55)))) (.leaf 38)))))) (.pivot 11 (.leaf 28) (.pivot 7 (.pivot 8 (.pivot 14 (.pivot 4 (.leaf 101) (.pivot 5 (.pivot 6 (.pivot 13 (.leaf 83) (.pivot 10 (.leaf 14) (.pivot 15 (.leaf 34) (.pivot 19 (.leaf 106) (.pivot 16 (.leaf 168) (.pivot 12 (.leaf 15) (.pivot 17 (.leaf 105) (.pivot 18 (.leaf 167) (.leaf 75))))))))) (.pivot 15 (.leaf 34) (.pivot 10 (.leaf 156) (.pivot 13 (.leaf 83) (.pivot 12 (.leaf 160) (.pivot 16 (.leaf 168) (.pivot 17 (.leaf 125) (.pivot 18 (.leaf 167) (.pivot 19 (.leaf 106) (.leaf 75)))))))))) (.leaf 8))) (.pivot 4 (.leaf 101) (.pivot 5 (.pivot 6 (.pivot 13 (.leaf 83) (.pivot 10 (.leaf 14) (.pivot 12 (.leaf 15) (.pivot 17 (.pivot 15 (.leaf 36) (.pivot 16 (.leaf 141) (.leaf 45))) (.leaf 171))))) (.pivot 10 (.leaf 156) (.pivot 13 (.leaf 83) (.pivot 15 (.pivot 17 (.leaf 82) (.leaf 171)) (.leaf 54))))) (.leaf 8)))) (.pivot 10 (.pivot 5 (.leaf 156) (.pivot 17 (.leaf 32) (.pivot 13 (.leaf 83) (.pivot 14 (.pivot 4 (.pivot 15 (.leaf 80) (.pivot 16 (.leaf 149) (.leaf 103))) (.leaf 8)) (.leaf 113))))) (.leaf 47))) (.pivot 8 (.pivot 5 (.pivot 6 (.pivot 14 (.pivot 4 (.leaf 39) (.pivot 10 (.leaf 14) (.leaf 31))) (.pivot 10 (.leaf 14) (.pivot 4 (.leaf 39) (.leaf 31)))) (.pivot 4 (.pivot 15 (.pivot 14 (.leaf 34) (.pivot 18 (.leaf 174) (.leaf 170))) (.pivot 14 (.pivot 17 (.leaf 125) (.leaf 36)) (.pivot 17 (.pivot 10 (.leaf 32) (.pivot 12 (.leaf 21) (.pivot 16 (.leaf 153) (.leaf 45)))) (.leaf 36)))) (.pivot 14 (.pivot 10 (.pivot 15 (.leaf 34) (.pivot 17 (.leaf 32) (.leaf 36))) (.leaf 4)) (.pivot 10 (.pivot 15 (.pivot 16 (.leaf 49) (.leaf 5)) (.leaf 54)) (.leaf 4))))) (.pivot 14 (.pivot 6 (.pivot 10 (.pivot 15 (.leaf 34) (.pivot 17 (.leaf 32) (.pivot 4 (.leaf 39) (.leaf 8)))) (.leaf 41)) (.pivot 15 (.leaf 34) (.pivot 10 (.pivot 16 (.leaf 104) (.leaf 55)) (.leaf 41)))) (.pivot 4 (.pivot 6 (.leaf 39) (.pivot 15 (.pivot 17 (.leaf 82) (.leaf 184)) (.leaf 152))) (.leaf 8)))) (.pivot 4 (.pivot 5 (.pivot 14 (.pivot 6 (.pivot 10 (.leaf 14) (.leaf 47)) (.pivot 15 (.pivot 10 (.leaf 37) (.leaf 47)) (.pivot 10 (.pivot 17 (.leaf 32) (.leaf 36)) (.leaf 47)))) (.pivot 10 (.pivot 6 (.leaf 14) (.pivot 16 (.pivot 15 (.leaf 49) (.pivot 17 (.leaf 32) (.leaf 36))) (.leaf 45))) (.leaf 47))) (.leaf 42)) (.leaf 85)))))) (.pivot 7 (.pivot 5 (.pivot 10 (.leaf 156) (.pivot 8 (.pivot 4 (.leaf 101) (.pivot 14 (.pivot 6 (.pivot 11 (.leaf 79) (.leaf 1)) (.pivot 11 (.leaf 79) (.leaf 1))) (.pivot 6 (.pivot 13 (.leaf 107) (.leaf 95)) (.pivot 0 (.leaf 16) (.leaf 25))))) (.pivot 11 (.leaf 79) (.leaf 1)))) (.pivot 4 (.pivot 6 (.pivot 8 (.leaf 39) (.pivot 10 (.pivot 14 (.pivot 17 (.leaf 35) (.pivot 16 (.leaf 135) (.leaf 146))) (.pivot 11 (.leaf 79) (.pivot 0 (.leaf 13) (.pivot 16 (.pivot 17 (.leaf 134) (.leaf 113)) (.leaf 2))))) (.pivot 11 (.leaf 79) (.leaf 1)))) (.leaf 51)) (.pivot 6 (.pivot 11 (.leaf 79) (.pivot 8 (.pivot 14 (.pivot 10 (.pivot 16 (.leaf 104) (.leaf 2)) (.leaf 1)) (.pivot 10 (.pivot 17 (.leaf 134) (.leaf 122)) (.leaf 1))) (.leaf 175))) (.leaf 51)))) (.pivot 5 (.pivot 4 (.pivot 10 (.pivot 8 (.leaf 43) (.pivot 14 (.pivot 15 (.leaf 37) (.pivot 6 (.leaf 14) (.pivot 16 (.leaf 48) (.leaf 46)))) (.pivot 0 (.leaf 196) (.pivot 16 (.pivot 15 (.leaf 49) (.pivot 6 (.leaf 14) (.leaf 50))) (.leaf 45))))) (.pivot 8 (.pivot 15 (.pivot 14 (.leaf 34) (.pivot 0 (.leaf 16) (.pivot 16 (.leaf 177) (.leaf 45)))) (.pivot 6 (.leaf 39) (.pivot 16 (.pivot 14 (.leaf 48) (.pivot 0 (.leaf 16) (.leaf 50))) (.leaf 46)))) (.pivot 0 (.pivot 16 (.pivot 15 (.pivot 14 (.leaf 48) (.pivot 11 (.leaf 198) (.leaf 1))) (.pivot 11 (.leaf 198) (.leaf 1))) (.pivot 11 (.pivot 15 (.pivot 14 (.leaf 66) (.leaf 104)) (.pivot 6 (.leaf 58) (.leaf 46))) (.leaf 1))) (.leaf 47)))) (.pivot 0 (.pivot 8 (.leaf 16) (.pivot 10 (.pivot 6 (.leaf 14) (.pivot 15 (.pivot 11 (.pivot 14 (.leaf 66) (.pivot 16 (.leaf 49) (.leaf 100))) (.leaf 38)) (.pivot 14 (.pivot 16 (.leaf 148) (.leaf 46)) (.leaf 54)))) (.leaf 97))) (.leaf 30))) (.leaf 40)))) 516 2 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 20) fixedMasks 516 0 := by
  exact mask_tree_join 1 forces_000003 forces_000394
theorem forces_000874 : MaskForcesClause (m := 20) fixedMasks 576 4 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 1 (.pivot 5 (.leaf 51) (.pivot 10 (.leaf 52) (.pivot 4 (.pivot 7 (.pivot 8 (.leaf 39) (.pivot 14 (.pivot 0 (.leaf 25) (.pivot 11 (.leaf 114) (.pivot 13 (.leaf 109) (.pivot 15 (.leaf 54) (.pivot 16 (.leaf 100) (.leaf 138)))))) (.pivot 11 (.leaf 114) (.pivot 13 (.leaf 109) (.pivot 16 (.pivot 0 (.leaf 25) (.pivot 15 (.leaf 46) (.leaf 66))) (.leaf 102)))))) (.pivot 14 (.pivot 0 (.leaf 25) (.pivot 11 (.leaf 114) (.leaf 41))) (.pivot 11 (.leaf 114) (.leaf 41)))) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 18) (.pivot 11 (.leaf 114) (.pivot 7 (.pivot 13 (.leaf 109) (.pivot 15 (.leaf 34) (.pivot 16 (.leaf 117) (.pivot 12 (.leaf 110) (.pivot 17 (.leaf 105) (.pivot 18 (.leaf 112) (.pivot 19 (.leaf 111) (.leaf 75)))))))) (.leaf 13)))) (.pivot 7 (.pivot 11 (.leaf 114) (.pivot 13 (.leaf 109) (.pivot 16 (.pivot 0 (.leaf 18) (.pivot 15 (.leaf 46) (.leaf 66))) (.leaf 48)))) (.pivot 16 (.pivot 0 (.leaf 18) (.leaf 13)) (.leaf 48)))) (.leaf 43))))) (.pivot 7 (.pivot 5 (.pivot 10 (.leaf 14) (.pivot 8 (.pivot 4 (.leaf 39) (.pivot 15 (.pivot 14 (.leaf 34) (.pivot 11 (.leaf 114) (.pivot 13 (.leaf 109) (.pivot 18 (.leaf 74) (.pivot 0 (.leaf 18) (.leaf 170)))))) (.pivot 16 (.pivot 11 (.leaf 26) (.pivot 14 (.leaf 169) (.pivot 13 (.leaf 109) (.pivot 0 (.leaf 18) (.leaf 66))))) (.leaf 61)))) (.pivot 15 (.pivot 11 (.leaf 114) (.pivot 14 (.pivot 0 (.leaf 50) (.leaf 47)) (.pivot 16 (.leaf 55) (.leaf 102)))) (.pivot 14 (.pivot 16 (.pivot 11 (.leaf 26) (.pivot 0 (.leaf 157) (.leaf 47))) (.leaf 61)) (.leaf 197))))) (.pivot 4 (.pivot 8 (.leaf 39) (.pivot 14 (.pivot 0 (.leaf 25) (.pivot 15 (.leaf 54) (.pivot 10 (.pivot 17 (.leaf 35) (.pivot 11 (.leaf 114) (.pivot 16 (.leaf 135) (.leaf 61)))) (.leaf 47)))) (.pivot 0 (.leaf 25) (.pivot 15 (.pivot 11 (.leaf 114) (.pivot 10 (.pivot 16 (.leaf 49) (.leaf 45)) (.leaf 47))) (.leaf 66))))) (.pivot 14 (.pivot 8 (.pivot 15 (.leaf 34) (.pivot 11 (.leaf 114) (.pivot 0 (.leaf 18) (.leaf 8)))) (.pivot 0 (.pivot 15 (.leaf 50) (.pivot 13 (.leaf 109) (.pivot 10 (.pivot 17 (.leaf 123) (.pivot 11 (.leaf 114) (.pivot 16 (.leaf 162) (.leaf 44)))) (.leaf 43)))) (.leaf 8))) (.pivot 15 (.pivot 11 (.leaf 114) (.pivot 8 (.pivot 0 (.leaf 18) (.leaf 8)) (.pivot 16 (.pivot 10 (.leaf 49) (.leaf 43)) (.leaf 44)))) (.leaf 183))))) (.pivot 5 (.pivot 10 (.leaf 14) (.pivot 15 (.pivot 4 (.pivot 14 (.leaf 54) (.pivot 8 (.leaf 39) (.pivot 11 (.leaf 114) (.leaf 129)))) (.pivot 11 (.leaf 114) (.leaf 129))) (.pivot 14 (.pivot 4 (.pivot 16 (.leaf 48) (.leaf 61)) (.pivot 11 (.leaf 114) (.leaf 129))) (.pivot 8 (.pivot 4 (.leaf 39) (.leaf 80)) (.leaf 197))))) (.leaf 20)))) (.pivot 1 (.pivot 0 (.pivot 15 (.pivot 5 (.pivot 14 (.leaf 152) (.pivot 8 (.leaf 12) (.pivot 7 (.pivot 10 (.leaf 14) (.pivot 11 (.leaf 150) (.pivot 16 (.leaf 55) (.leaf 102)))) (.pivot 10 (.leaf 14) (.pivot 11 (.pivot 16 (.leaf 55) (.leaf 104)) (.pivot 16 (.leaf 55) (.leaf 102))))))) (.pivot 4 (.pivot 7 (.pivot 8 (.leaf 39) (.pivot 10 (.leaf 191) (.pivot 11 (.leaf 150) (.pivot 14 (.leaf 54) (.pivot 13 (.leaf 151) (.pivot 16 (.pivot 17 (.leaf 36) (.leaf 113)) (.leaf 102))))))) (.pivot 14 (.leaf 54) (.pivot 8 (.leaf 39) (.pivot 10 (.leaf 191) (.pivot 11 (.pivot 16 (.leaf 192) (.leaf 104)) (.leaf 41)))))) (.pivot 8 (.pivot 14 (.leaf 34) (.pivot 16 (.leaf 56) (.leaf 48))) (.pivot 14 (.pivot 10 (.leaf 57) (.leaf 43)) (.pivot 11 (.pivot 10 (.pivot 18 (.leaf 81) (.leaf 118)) (.leaf 43)) (.pivot 16 (.pivot 10 (.leaf 49) (.leaf 43)) (.leaf 44))))))) (.pivot 7 (.pivot 4 (.pivot 11 (.leaf 150) (.pivot 8 (.leaf 39) (.pivot 14 (.pivot 17 (.leaf 35) (.leaf 82)) (.pivot 17 (.pivot 10 (.leaf 187) (.pivot 16 (.pivot 13 (.leaf 151) (.leaf 189)) (.leaf 102))) (.leaf 82))))) (.pivot 5 (.pivot 17 (.pivot 14 (.leaf 184) (.pivot 10 (.leaf 14) (.pivot 8 (.leaf 12) (.pivot 16 (.leaf 141) (.leaf 104))))) (.leaf 82)) (.pivot 8 (.pivot 14 (.pivot 17 (.leaf 105) (.leaf 82)) (.pivot 16 (.pivot 17 (.leaf 115) (.leaf 82)) (.leaf 48))) (.pivot 14 (.pivot 10 (.pivot 17 (.leaf 171) (.leaf 82)) (.leaf 43)) (.pivot 11 (.leaf 150) (.pivot 16 (.pivot 13 (.leaf 151) (.leaf 189)) (.leaf 44))))))) (.pivot 8 (.pivot 5 (.leaf 12) (.pivot 14 (.pivot 16 (.leaf 45) (.pivot 17 (.pivot 10 (.leaf 47) (.pivot 11 (.leaf 113) (.leaf 41))) (.leaf 82))) (.pivot 4 (.leaf 39) (.leaf 80)))) (.pivot 14 (.pivot 4 (.pivot 5 (.leaf 8) (.pivot 10 (.leaf 191) (.pivot 11 (.pivot 16 (.leaf 45) (.pivot 17 (.leaf 143) (.leaf 82))) (.leaf 41)))) (.pivot 5 (.pivot 11 (.pivot 17 (.leaf 194) (.leaf 82)) (.leaf 85)) (.pivot 11 (.pivot 17 (.pivot 10 (.leaf 171) (.leaf 43)) (.leaf 82)) (.leaf 85)))) (.pivot 4 (.pivot 11 (.pivot 5 (.leaf 8) (.pivot 16 (.leaf 192) (.pivot 10 (.leaf 191) (.leaf 104)))) (.leaf 133)) (.leaf 80)))))) (.pivot 15 (.pivot 4 (.pivot 8 (.leaf 39) (.pivot 14 (.leaf 54) (.pivot 11 (.pivot 7 (.leaf 150) (.pivot 5 (.pivot 10 (.leaf 14) (.pivot 17 (.leaf 94) (.leaf 123))) (.pivot 17 (.leaf 94) (.leaf 123)))) (.leaf 71)))) (.pivot 7 (.pivot 5 (.pivot 10 (.leaf 14) (.pivot 11 (.leaf 150) (.pivot 8 (.pivot 14 (.leaf 34) (.pivot 12 (.leaf 15) (.pivot 16 (.leaf 55) (.leaf 186)))) (.leaf 71)))) (.pivot 11 (.leaf 150) (.pivot 8 (.pivot 14 (.leaf 34) (.pivot 16 (.pivot 10 (.leaf 49) (.leaf 116)) (.leaf 48))) (.leaf 71)))) (.leaf 13))) (.pivot 14 (.pivot 4 (.pivot 8 (.leaf 39) (.pivot 10 (.pivot 17 (.leaf 142) (.leaf 82)) (.pivot 11 (.pivot 17 (.leaf 143) (.leaf 82)) (.leaf 71)))) (.pivot 7 (.pivot 5 (.pivot 11 (.leaf 150) (.pivot 8 (.pivot 17 (.leaf 105) (.leaf 82)) (.leaf 71))) (.pivot 8 (.pivot 11 (.leaf 150) (.pivot 16 (.pivot 10 (.leaf 104) (.leaf 116)) (.leaf 121))) (.pivot 11 (.leaf 150) (.leaf 71)))) (.leaf 13))) (.leaf 66)))) (.pivot 7 (.pivot 15 (.pivot 10 (.pivot 5 (.leaf 14) (.pivot 4 (.pivot 8 (.leaf 39) (.pivot 17 (.leaf 36) (.pivot 16 (.leaf 49) (.leaf 120)))) (.pivot 17 (.leaf 36) (.pivot 16 (.leaf 49) (.leaf 120))))) (.pivot 11 (.leaf 150) (.leaf 0))) (.pivot 10 (.pivot 17 (.leaf 187) (.leaf 82)) (.pivot 11 (.leaf 150) (.leaf 0)))) (.pivot 10 (.pivot 5 (.leaf 14) (.leaf 20)) (.pivot 11 (.pivot 17 (.pivot 15 (.leaf 94) (.pivot 14 (.pivot 8 (.leaf 113) (.pivot 4 (.leaf 143) (.leaf 97))) (.pivot 4 (.pivot 8 (.leaf 39) (.leaf 197)) (.leaf 80)))) (.leaf 126)) (.leaf 0)))))) 576 4 (by decide +kernel)
theorem forces_001412 : MaskForcesClause (m := 20) fixedMasks 514 68 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 0 (.pivot 14 (.pivot 5 (.pivot 4 (.leaf 8) (.pivot 8 (.leaf 34) (.pivot 7 (.pivot 10 (.leaf 57) (.pivot 17 (.leaf 184) (.pivot 18 (.leaf 170) (.pivot 3 (.leaf 40) (.pivot 11 (.leaf 181) (.pivot 12 (.leaf 179) (.pivot 13 (.leaf 178) (.pivot 16 (.leaf 45) (.pivot 19 (.leaf 180) (.leaf 75)))))))))) (.pivot 10 (.leaf 57) (.pivot 11 (.pivot 17 (.leaf 94) (.leaf 132)) (.leaf 38)))))) (.pivot 10 (.leaf 57) (.pivot 8 (.leaf 34) (.pivot 11 (.pivot 17 (.leaf 94) (.pivot 4 (.pivot 3 (.pivot 7 (.leaf 30) (.leaf 93)) (.leaf 195)) (.leaf 43))) (.pivot 7 (.pivot 3 (.pivot 4 (.leaf 30) (.leaf 43)) (.leaf 98)) (.leaf 41)))))) (.pivot 8 (.pivot 4 (.pivot 5 (.leaf 8) (.pivot 7 (.pivot 3 (.leaf 30) (.pivot 10 (.leaf 47) (.pivot 11 (.leaf 85) (.leaf 98)))) (.pivot 10 (.leaf 47) (.pivot 11 (.pivot 16 (.leaf 56) (.pivot 17 (.leaf 94) (.leaf 93))) (.leaf 41))))) (.pivot 10 (.leaf 47) (.pivot 5 (.pivot 11 (.pivot 16 (.leaf 56) (.pivot 7 (.leaf 42) (.pivot 17 (.leaf 94) (.leaf 35)))) (.pivot 7 (.pivot 3 (.leaf 40) (.pivot 19 (.leaf 185) (.leaf 147))) (.pivot 16 (.leaf 56) (.leaf 76)))) (.pivot 16 (.leaf 56) (.leaf 48))))) (.pivot 11 (.pivot 10 (.pivot 3 (.leaf 1) (.pivot 4 (.pivot 18 (.leaf 81) (.pivot 5 (.leaf 8) (.pivot 7 (.leaf 31) (.pivot 19 (.leaf 77) (.leaf 70))))) (.pivot 18 (.leaf 81) (.pivot 5 (.pivot 7 (.leaf 41) (.pivot 17 (.leaf 94) (.leaf 35))) (.leaf 118))))) (.pivot 4 (.pivot 3 (.pivot 16 (.leaf 2) (.leaf 104)) (.pivot 5 (.leaf 8) (.pivot 17 (.leaf 94) (.leaf 195)))) (.pivot 5 (.pivot 17 (.leaf 94) (.pivot 7 (.pivot 3 (.leaf 40) (.pivot 19 (.leaf 77) (.leaf 147))) (.leaf 35))) (.leaf 43)))) (.pivot 4 (.pivot 10 (.pivot 16 (.leaf 49) (.leaf 102)) (.pivot 5 (.leaf 8) (.pivot 16 (.pivot 3 (.pivot 7 (.leaf 30) (.leaf 41)) (.leaf 98)) (.leaf 102)))) (.pivot 5 (.pivot 7 (.pivot 16 (.pivot 3 (.leaf 40) (.pivot 17 (.leaf 141) (.leaf 113))) (.leaf 102)) (.leaf 38)) (.pivot 16 (.pivot 10 (.leaf 49) (.leaf 43)) (.leaf 44))))))) (.pivot 3 (.pivot 4 (.pivot 5 (.pivot 8 (.pivot 14 (.leaf 34) (.pivot 7 (.leaf 40) (.pivot 10 (.leaf 43) (.pivot 11 (.leaf 175) (.pivot 13 (.leaf 173) (.pivot 12 (.leaf 21) (.pivot 16 (.leaf 177) (.pivot 17 (.leaf 176) (.pivot 18 (.leaf 174) (.pivot 19 (.leaf 172) (.leaf 75))))))))))) (.pivot 14 (.pivot 10 (.leaf 37) (.pivot 16 (.leaf 48) (.pivot 11 (.leaf 166) (.pivot 12 (.leaf 164) (.pivot 13 (.leaf 165) (.pivot 17 (.leaf 122) (.pivot 18 (.leaf 118) (.pivot 19 (.leaf 163) (.leaf 75))))))))) (.pivot 10 (.pivot 11 (.leaf 1) (.pivot 16 (.leaf 49) (.leaf 102))) (.pivot 16 (.pivot 11 (.leaf 2) (.pivot 17 (.leaf 146) (.leaf 113))) (.leaf 104))))) (.pivot 8 (.pivot 7 (.pivot 10 (.leaf 97) (.pivot 11 (.leaf 85) (.pivot 12 (.leaf 92) (.pivot 16 (.leaf 99) (.pivot 13 (.leaf 91) (.pivot 17 (.leaf 88) (.pivot 18 (.leaf 89) (.pivot 19 (.leaf 90) (.leaf 75))))))))) (.pivot 10 (.pivot 16 (.leaf 49) (.pivot 11 (.leaf 1) (.leaf 96))) (.pivot 11 (.pivot 17 (.leaf 94) (.leaf 93)) (.leaf 41)))) (.pivot 10 (.pivot 11 (.leaf 1) (.pivot 16 (.leaf 49) (.pivot 13 (.leaf 95) (.pivot 18 (.leaf 81) (.leaf 65))))) (.leaf 62)))) (.leaf 58)) (.pivot 4 (.pivot 8 (.pivot 5 (.pivot 14 (.leaf 34) (.pivot 18 (.leaf 174) (.pivot 11 (.pivot 7 (.leaf 85) (.pivot 16 (.leaf 44) (.pivot 17 (.leaf 94) (.leaf 123)))) (.pivot 16 (.leaf 177) (.leaf 186))))) (.pivot 11 (.pivot 7 (.leaf 85) (.pivot 14 (.leaf 34) (.pivot 17 (.leaf 94) (.leaf 123)))) (.pivot 7 (.pivot 10 (.pivot 14 (.leaf 34) (.pivot 16 (.leaf 49) (.leaf 26))) (.leaf 98)) (.pivot 10 (.pivot 16 (.leaf 49) (.leaf 26)) (.leaf 41))))) (.pivot 5 (.pivot 14 (.pivot 10 (.leaf 37) (.pivot 11 (.pivot 17 (.leaf 94) (.leaf 182)) (.leaf 71))) (.pivot 11 (.pivot 17 (.leaf 94) (.leaf 123)) (.leaf 71))) (.pivot 11 (.pivot 10 (.pivot 18 (.leaf 81) (.pivot 13 (.pivot 19 (.leaf 77) (.leaf 70)) (.leaf 27))) (.leaf 62)) (.leaf 71)))) (.leaf 25)))) (.pivot 3 (.pivot 4 (.pivot 5 (.pivot 0 (.leaf 8) (.pivot 8 (.pivot 7 (.leaf 40) (.pivot 14 (.pivot 17 (.leaf 122) (.leaf 36)) (.leaf 66))) (.pivot 14 (.pivot 16 (.leaf 48) (.pivot 10 (.pivot 17 (.leaf 119) (.pivot 7 (.leaf 40) (.leaf 36))) (.leaf 138))) (.leaf 66)))) (.pivot 7 (.pivot 0 (.leaf 30) (.pivot 8 (.pivot 16 (.pivot 11 (.leaf 2) (.pivot 10 (.leaf 97) (.pivot 14 (.leaf 100) (.leaf 66)))) (.leaf 55)) (.pivot 10 (.pivot 16 (.pivot 14 (.leaf 100) (.leaf 66)) (.leaf 55)) (.leaf 62)))) (.pivot 10 (.pivot 16 (.pivot 17 (.leaf 145) (.leaf 36)) (.leaf 55)) (.pivot 16 (.pivot 17 (.leaf 146) (.leaf 36)) (.leaf 55))))) (.pivot 14 (.pivot 0 (.pivot 8 (.pivot 16 (.leaf 45) (.pivot 10 (.leaf 47) (.pivot 5 (.pivot 7 (.leaf 40) (.pivot 17 (.leaf 123) (.leaf 36))) (.leaf 55)))) (.pivot 5 (.pivot 7 (.leaf 40) (.pivot 17 (.leaf 123) (.leaf 36))) (.pivot 16 (.leaf 45) (.leaf 55)))) (.leaf 58)) (.leaf 54))) (.pivot 0 (.pivot 5 (.pivot 4 (.leaf 8) (.pivot 14 (.pivot 8 (.pivot 16 (.leaf 45) (.pivot 17 (.pivot 11 (.leaf 113) (.leaf 121)) (.leaf 82))) (.pivot 7 (.pivot 17 (.leaf 184) (.leaf 82)) (.pivot 17 (.pivot 11 (.pivot 10 (.leaf 171) (.pivot 16 (.leaf 45) (.leaf 193))) (.leaf 38)) (.leaf 36)))) (.leaf 54))) (.pivot 14 (.pivot 16 (.leaf 45) (.leaf 55)) (.pivot 4 (.pivot 8 (.pivot 11 (.pivot 7 (.leaf 85) (.pivot 17 (.pivot 16 (.leaf 103) (.leaf 55)) (.leaf 36))) (.pivot 16 (.pivot 10 (.leaf 47) (.leaf 98)) (.leaf 26))) (.pivot 11 (.pivot 10 (.pivot 7 (.leaf 31) (.pivot 17 (.pivot 13 (.pivot 18 (.pivot 12 (.pivot 16 (.pivot 19 (.leaf 75) (.leaf 73)) (.leaf 55)) (.leaf 188)) (.leaf 74)) (.leaf 189)) (.leaf 36))) (.leaf 63)) (.pivot 16 (.pivot 10 (.pivot 17 (.pivot 7 (.leaf 190) (.leaf 133)) (.leaf 82)) (.leaf 63)) (.leaf 26)))) (.leaf 54)))) (.pivot 14 (.pivot 4 (.pivot 5 (.pivot 8 (.pivot 16 (.leaf 48) (.pivot 17 (.pivot 11 (.leaf 113) (.leaf 121)) (.leaf 82))) (.pivot 17 (.pivot 16 (.leaf 48) (.pivot 10 (.leaf 119) (.leaf 138))) (.leaf 82))) (.pivot 8 (.pivot 11 (.pivot 17 (.leaf 113) (.leaf 82)) (.pivot 16 (.pivot 10 (.leaf 104) (.leaf 98)) (.leaf 26))) (.pivot 10 (.pivot 16 (.pivot 18 (.pivot 11 (.pivot 7 (.leaf 76) (.pivot 17 (.pivot 12 (.pivot 13 (.pivot 19 (.leaf 75) (.leaf 73)) (.leaf 72)) (.leaf 64)) (.leaf 36))) (.leaf 71)) (.leaf 74)) (.leaf 55)) (.leaf 62)))) (.leaf 25)) (.leaf 50))))) 514 68 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000394
#print axioms forces_000002
#print axioms forces_000874
#print axioms forces_001412

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001951 : MaskForcesClause (m := 20) fixedMasks 512 70 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 4 (.pivot 15 (.pivot 8 (.pivot 10 (.leaf 43) (.pivot 11 (.pivot 17 (.leaf 94) (.pivot 16 (.leaf 44) (.pivot 3 (.pivot 7 (.leaf 85) (.leaf 128)) (.leaf 120)))) (.pivot 3 (.pivot 7 (.pivot 14 (.leaf 34) (.pivot 18 (.leaf 174) (.pivot 0 (.leaf 30) (.leaf 170)))) (.leaf 129)) (.leaf 0)))) (.pivot 10 (.pivot 14 (.leaf 37) (.pivot 11 (.pivot 0 (.pivot 3 (.leaf 116) (.pivot 16 (.leaf 49) (.pivot 17 (.leaf 94) (.leaf 120)))) (.pivot 16 (.leaf 49) (.leaf 45))) (.pivot 16 (.leaf 49) (.leaf 102)))) (.pivot 3 (.pivot 14 (.pivot 0 (.pivot 7 (.leaf 30) (.pivot 11 (.pivot 17 (.leaf 94) (.leaf 128)) (.leaf 129))) (.leaf 47)) (.pivot 0 (.pivot 11 (.pivot 16 (.leaf 154) (.leaf 104)) (.pivot 7 (.leaf 30) (.leaf 129))) (.leaf 47))) (.pivot 11 (.pivot 17 (.leaf 94) (.leaf 126)) (.leaf 0))))) (.pivot 3 (.pivot 8 (.pivot 16 (.pivot 14 (.leaf 48) (.pivot 7 (.pivot 0 (.leaf 30) (.leaf 66)) (.pivot 10 (.leaf 43) (.pivot 0 (.pivot 11 (.leaf 44) (.leaf 129)) (.leaf 66))))) (.leaf 61)) (.pivot 14 (.pivot 16 (.leaf 48) (.leaf 61)) (.pivot 0 (.pivot 7 (.leaf 30) (.pivot 11 (.pivot 10 (.leaf 116) (.leaf 197)) (.leaf 133))) (.leaf 66)))) (.pivot 16 (.pivot 14 (.leaf 48) (.pivot 8 (.pivot 10 (.leaf 43) (.pivot 17 (.pivot 11 (.leaf 44) (.leaf 0)) (.leaf 82))) (.pivot 0 (.pivot 10 (.pivot 17 (.pivot 7 (.leaf 141) (.pivot 12 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 73)) (.leaf 84)) (.leaf 189)) (.leaf 133)) (.leaf 199))) (.leaf 82)) (.leaf 197)) (.leaf 50)))) (.leaf 46)))) (.pivot 7 (.pivot 15 (.pivot 10 (.pivot 16 (.leaf 49) (.pivot 11 (.leaf 41) (.pivot 14 (.pivot 3 (.pivot 8 (.leaf 34) (.leaf 130)) (.leaf 2)) (.leaf 144)))) (.pivot 3 (.pivot 14 (.pivot 8 (.leaf 34) (.leaf 127)) (.pivot 0 (.pivot 16 (.pivot 17 (.leaf 141) (.leaf 140)) (.leaf 144)) (.leaf 58))) (.pivot 17 (.pivot 11 (.leaf 94) (.leaf 0)) (.leaf 126)))) (.pivot 3 (.pivot 14 (.pivot 16 (.pivot 0 (.leaf 157) (.leaf 58)) (.leaf 61)) (.leaf 54)) (.pivot 16 (.pivot 14 (.pivot 10 (.pivot 0 (.pivot 17 (.leaf 141) (.leaf 82)) (.leaf 25)) (.pivot 17 (.leaf 141) (.leaf 82))) (.leaf 54)) (.leaf 46)))) (.pivot 0 (.pivot 15 (.pivot 10 (.pivot 16 (.leaf 49) (.pivot 14 (.pivot 11 (.pivot 17 (.leaf 94) (.leaf 131)) (.leaf 3)) (.leaf 67))) (.pivot 11 (.pivot 17 (.leaf 94) (.leaf 128)) (.leaf 129))) (.pivot 14 (.pivot 3 (.pivot 8 (.pivot 17 (.leaf 123) (.leaf 36)) (.pivot 11 (.pivot 17 (.leaf 123) (.leaf 36)) (.leaf 38))) (.pivot 16 (.pivot 10 (.pivot 8 (.leaf 104) (.pivot 11 (.pivot 12 (.pivot 17 (.pivot 13 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 73)) (.leaf 84)) (.leaf 91)) (.leaf 36)) (.leaf 92)) (.leaf 38))) (.pivot 17 (.pivot 8 (.pivot 11 (.leaf 102) (.leaf 0)) (.leaf 97)) (.leaf 36))) (.leaf 46))) (.leaf 54))) (.leaf 13)))) (.leaf 11)) 512 70 (by decide +kernel)
theorem forces_001411 : MaskForcesClause (m := 20) fixedMasks 512 68 := by
  exact mask_tree_join 1 forces_001412 forces_001951
theorem forces_000873 : MaskForcesClause (m := 20) fixedMasks 512 4 := by
  exact mask_tree_join 6 forces_000874 forces_001411
theorem forces_000001 : MaskForcesClause (m := 20) fixedMasks 512 0 := by
  exact mask_tree_join 2 forces_000002 forces_000873
theorem forces_002193 : MaskForcesClause (m := 20) fixedMasks 70 512 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.leaf 11) (.pivot 4 (.pivot 7 (.pivot 0 (.leaf 13) (.pivot 15 (.pivot 14 (.leaf 54) (.pivot 3 (.pivot 16 (.leaf 46) (.pivot 10 (.pivot 17 (.leaf 36) (.pivot 8 (.leaf 97) (.pivot 11 (.leaf 0) (.leaf 102)))) (.pivot 8 (.pivot 11 (.leaf 38) (.pivot 12 (.leaf 92) (.pivot 17 (.leaf 36) (.pivot 13 (.leaf 91) (.pivot 18 (.leaf 84) (.pivot 19 (.leaf 73) (.leaf 75))))))) (.leaf 104)))) (.pivot 8 (.pivot 11 (.leaf 38) (.pivot 17 (.leaf 36) (.leaf 123))) (.pivot 17 (.leaf 36) (.leaf 123))))) (.pivot 10 (.pivot 11 (.leaf 129) (.pivot 17 (.leaf 128) (.leaf 94))) (.pivot 16 (.pivot 14 (.leaf 67) (.pivot 11 (.leaf 3) (.pivot 17 (.leaf 131) (.leaf 94)))) (.leaf 49))))) (.pivot 15 (.pivot 3 (.pivot 16 (.leaf 46) (.pivot 14 (.leaf 54) (.pivot 10 (.pivot 17 (.leaf 82) (.leaf 141)) (.pivot 0 (.leaf 25) (.pivot 17 (.leaf 82) (.leaf 141)))))) (.pivot 14 (.leaf 54) (.pivot 16 (.leaf 61) (.pivot 0 (.leaf 58) (.leaf 157))))) (.pivot 10 (.pivot 3 (.pivot 17 (.leaf 126) (.pivot 11 (.leaf 0) (.leaf 94))) (.pivot 14 (.pivot 0 (.leaf 58) (.pivot 16 (.leaf 144) (.pivot 17 (.leaf 140) (.leaf 141)))) (.pivot 8 (.leaf 127) (.leaf 34)))) (.pivot 16 (.pivot 11 (.pivot 14 (.leaf 144) (.pivot 3 (.leaf 2) (.pivot 8 (.leaf 130) (.leaf 34)))) (.leaf 41)) (.leaf 49))))) (.pivot 15 (.pivot 3 (.pivot 16 (.leaf 46) (.pivot 14 (.pivot 8 (.pivot 0 (.leaf 50) (.pivot 10 (.leaf 197) (.pivot 17 (.leaf 82) (.pivot 7 (.pivot 12 (.leaf 199) (.pivot 11 (.leaf 133) (.pivot 13 (.leaf 189) (.pivot 18 (.leaf 84) (.pivot 19 (.leaf 73) (.leaf 75)))))) (.leaf 141))))) (.pivot 10 (.pivot 17 (.leaf 82) (.pivot 11 (.leaf 0) (.leaf 44))) (.leaf 43))) (.leaf 48))) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 66) (.pivot 7 (.pivot 11 (.leaf 133) (.pivot 10 (.leaf 197) (.leaf 116))) (.leaf 30))) (.pivot 16 (.leaf 61) (.leaf 48))) (.pivot 16 (.leaf 61) (.pivot 14 (.pivot 7 (.pivot 10 (.pivot 0 (.leaf 66) (.pivot 11 (.leaf 129) (.leaf 44))) (.leaf 43)) (.pivot 0 (.leaf 66) (.leaf 30))) (.leaf 48))))) (.pivot 8 (.pivot 10 (.pivot 3 (.pivot 11 (.leaf 0) (.pivot 17 (.leaf 126) (.leaf 94))) (.pivot 14 (.pivot 0 (.leaf 47) (.pivot 11 (.pivot 7 (.leaf 129) (.leaf 30)) (.pivot 16 (.leaf 104) (.leaf 154)))) (.pivot 0 (.leaf 47) (.pivot 7 (.pivot 11 (.leaf 129) (.pivot 17 (.leaf 128) (.leaf 94))) (.leaf 30))))) (.pivot 14 (.pivot 11 (.pivot 16 (.leaf 102) (.leaf 49)) (.pivot 0 (.pivot 16 (.leaf 45) (.leaf 49)) (.pivot 3 (.pivot 16 (.pivot 17 (.leaf 120) (.leaf 94)) (.leaf 49)) (.leaf 116)))) (.leaf 37))) (.pivot 10 (.pivot 11 (.pivot 3 (.leaf 0) (.pivot 7 (.leaf 129) (.pivot 14 (.pivot 18 (.pivot 0 (.leaf 170) (.leaf 30)) (.leaf 174)) (.leaf 34)))) (.pivot 17 (.pivot 16 (.pivot 3 (.leaf 120) (.pivot 7 (.leaf 128) (.leaf 85))) (.leaf 44)) (.leaf 94))) (.leaf 43)))))) 70 512 (by decide +kernel)

#print axioms forces_001951
#print axioms forces_001411
#print axioms forces_000873
#print axioms forces_000001
#print axioms forces_002193

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002432 : MaskForcesClause (m := 20) fixedMasks 68 514 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 3 (.pivot 0 (.pivot 14 (.leaf 50) (.pivot 4 (.leaf 25) (.pivot 5 (.pivot 8 (.pivot 10 (.leaf 62) (.pivot 16 (.leaf 55) (.pivot 18 (.leaf 74) (.pivot 11 (.leaf 71) (.pivot 7 (.pivot 17 (.leaf 36) (.pivot 12 (.leaf 64) (.pivot 13 (.leaf 72) (.pivot 19 (.leaf 73) (.leaf 75))))) (.leaf 76)))))) (.pivot 11 (.pivot 16 (.leaf 26) (.pivot 10 (.leaf 98) (.leaf 104))) (.pivot 17 (.leaf 82) (.leaf 113)))) (.pivot 8 (.pivot 17 (.leaf 82) (.pivot 16 (.pivot 10 (.leaf 138) (.leaf 119)) (.leaf 48))) (.pivot 16 (.pivot 17 (.leaf 82) (.pivot 11 (.leaf 121) (.leaf 113))) (.leaf 48)))))) (.pivot 5 (.pivot 14 (.pivot 4 (.leaf 54) (.pivot 8 (.pivot 11 (.pivot 16 (.leaf 26) (.pivot 10 (.leaf 63) (.pivot 17 (.leaf 82) (.pivot 7 (.leaf 133) (.leaf 190))))) (.pivot 10 (.leaf 63) (.pivot 7 (.pivot 17 (.leaf 36) (.pivot 13 (.leaf 189) (.pivot 18 (.leaf 74) (.pivot 12 (.leaf 188) (.pivot 16 (.leaf 55) (.pivot 19 (.leaf 73) (.leaf 75))))))) (.leaf 31)))) (.pivot 11 (.pivot 16 (.leaf 26) (.pivot 10 (.leaf 98) (.leaf 47))) (.pivot 7 (.pivot 17 (.leaf 36) (.pivot 16 (.leaf 55) (.leaf 103))) (.leaf 85))))) (.pivot 16 (.leaf 55) (.leaf 45))) (.pivot 4 (.pivot 14 (.leaf 54) (.pivot 8 (.pivot 7 (.pivot 17 (.leaf 36) (.pivot 11 (.leaf 38) (.pivot 10 (.pivot 16 (.leaf 193) (.leaf 45)) (.leaf 171)))) (.pivot 17 (.leaf 82) (.leaf 184))) (.pivot 16 (.pivot 17 (.leaf 82) (.pivot 11 (.leaf 121) (.leaf 113))) (.leaf 45)))) (.leaf 8)))) (.pivot 4 (.pivot 14 (.leaf 54) (.pivot 0 (.leaf 58) (.pivot 8 (.pivot 5 (.pivot 16 (.leaf 55) (.leaf 45)) (.pivot 7 (.pivot 17 (.leaf 36) (.leaf 123)) (.leaf 40))) (.pivot 16 (.pivot 10 (.pivot 5 (.leaf 55) (.pivot 7 (.pivot 17 (.leaf 36) (.leaf 123)) (.leaf 40))) (.leaf 47)) (.leaf 45))))) (.pivot 5 (.pivot 7 (.pivot 10 (.pivot 16 (.leaf 55) (.pivot 17 (.leaf 36) (.leaf 146))) (.pivot 16 (.leaf 55) (.pivot 17 (.leaf 36) (.leaf 145)))) (.pivot 0 (.pivot 8 (.pivot 10 (.leaf 62) (.pivot 16 (.leaf 55) (.pivot 14 (.leaf 66) (.leaf 100)))) (.pivot 16 (.leaf 55) (.pivot 11 (.pivot 10 (.pivot 14 (.leaf 66) (.leaf 100)) (.leaf 97)) (.leaf 2)))) (.leaf 30))) (.pivot 0 (.pivot 8 (.pivot 14 (.leaf 66) (.pivot 16 (.pivot 10 (.leaf 138) (.pivot 17 (.pivot 7 (.leaf 36) (.leaf 40)) (.leaf 119))) (.leaf 48))) (.pivot 7 (.pivot 14 (.leaf 66) (.pivot 17 (.leaf 36) (.leaf 122))) (.leaf 40))) (.leaf 8))))) (.pivot 0 (.pivot 3 (.pivot 4 (.leaf 25) (.pivot 8 (.pivot 5 (.pivot 11 (.leaf 71) (.pivot 10 (.leaf 62) (.pivot 18 (.pivot 13 (.leaf 27) (.pivot 19 (.leaf 70) (.leaf 77))) (.leaf 81)))) (.pivot 14 (.pivot 11 (.leaf 71) (.pivot 17 (.leaf 123) (.leaf 94))) (.pivot 10 (.pivot 11 (.leaf 71) (.pivot 17 (.leaf 182) (.leaf 94))) (.leaf 37)))) (.pivot 5 (.pivot 11 (.pivot 7 (.pivot 10 (.leaf 41) (.pivot 16 (.leaf 26) (.leaf 49))) (.pivot 10 (.leaf 98) (.pivot 14 (.pivot 16 (.leaf 26) (.leaf 49)) (.leaf 34)))) (.pivot 7 (.pivot 14 (.pivot 17 (.leaf 123) (.leaf 94)) (.leaf 34)) (.leaf 85))) (.pivot 14 (.pivot 18 (.pivot 11 (.pivot 16 (.leaf 186) (.leaf 177)) (.pivot 7 (.pivot 16 (.pivot 17 (.leaf 123) (.leaf 94)) (.leaf 44)) (.leaf 85))) (.leaf 174)) (.leaf 34))))) (.pivot 4 (.leaf 58) (.pivot 5 (.pivot 8 (.pivot 10 (.leaf 62) (.pivot 11 (.pivot 16 (.pivot 13 (.pivot 18 (.leaf 65) (.leaf 81)) (.leaf 95)) (.leaf 49)) (.leaf 1))) (.pivot 7 (.pivot 10 (.pivot 11 (.leaf 41) (.pivot 17 (.leaf 93) (.leaf 94))) (.pivot 16 (.pivot 11 (.leaf 96) (.leaf 1)) (.leaf 49))) (.pivot 10 (.pivot 11 (.pivot 12 (.pivot 16 (.pivot 13 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 90)) (.leaf 89)) (.leaf 88)) (.leaf 91)) (.leaf 99)) (.leaf 92)) (.leaf 85)) (.leaf 97)))) (.pivot 8 (.pivot 14 (.pivot 10 (.pivot 16 (.leaf 104) (.pivot 11 (.pivot 17 (.leaf 113) (.leaf 146)) (.leaf 2))) (.pivot 11 (.pivot 16 (.leaf 102) (.leaf 49)) (.leaf 1))) (.pivot 10 (.pivot 16 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 163)) (.leaf 118)) (.leaf 122)) (.leaf 165)) (.leaf 164)) (.leaf 166)) (.leaf 48)) (.leaf 37))) (.pivot 14 (.pivot 7 (.pivot 10 (.pivot 11 (.pivot 13 (.pivot 12 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 172)) (.leaf 174)) (.leaf 176)) (.leaf 177)) (.leaf 21)) (.leaf 173)) (.leaf 175)) (.leaf 43)) (.leaf 40)) (.leaf 34)))))) (.pivot 14 (.pivot 8 (.pivot 11 (.pivot 4 (.pivot 5 (.pivot 16 (.leaf 44) (.pivot 10 (.leaf 43) (.leaf 49))) (.pivot 7 (.leaf 38) (.pivot 16 (.leaf 102) (.pivot 3 (.pivot 17 (.leaf 113) (.leaf 141)) (.leaf 40))))) (.pivot 10 (.pivot 5 (.pivot 16 (.leaf 102) (.pivot 3 (.leaf 98) (.pivot 7 (.leaf 41) (.leaf 30)))) (.leaf 8)) (.pivot 16 (.leaf 102) (.leaf 49)))) (.pivot 10 (.pivot 4 (.pivot 5 (.leaf 43) (.pivot 17 (.pivot 7 (.leaf 35) (.pivot 3 (.pivot 19 (.leaf 147) (.leaf 77)) (.leaf 40))) (.leaf 94))) (.pivot 3 (.pivot 5 (.pivot 17 (.leaf 195) (.leaf 94)) (.leaf 8)) (.pivot 16 (.leaf 104) (.leaf 2)))) (.pivot 3 (.pivot 4 (.pivot 18 (.pivot 5 (.leaf 118) (.pivot 7 (.pivot 17 (.leaf 35) (.leaf 94)) (.leaf 41))) (.leaf 81)) (.pivot 18 (.pivot 5 (.pivot 7 (.pivot 19 (.leaf 70) (.leaf 77)) (.leaf 31)) (.leaf 8)) (.leaf 81))) (.leaf 1)))) (.pivot 4 (.pivot 10 (.pivot 5 (.pivot 16 (.leaf 48) (.leaf 56)) (.pivot 11 (.pivot 7 (.pivot 16 (.leaf 76) (.leaf 56)) (.pivot 3 (.pivot 19 (.leaf 147) (.leaf 185)) (.leaf 40))) (.pivot 16 (.pivot 7 (.pivot 17 (.leaf 35) (.leaf 94)) (.leaf 42)) (.leaf 56)))) (.leaf 47)) (.pivot 5 (.pivot 7 (.pivot 10 (.pivot 11 (.leaf 41) (.pivot 16 (.pivot 17 (.leaf 93) (.leaf 94)) (.leaf 56))) (.leaf 47)) (.pivot 3 (.pivot 10 (.pivot 11 (.leaf 98) (.leaf 85)) (.leaf 47)) (.leaf 30))) (.leaf 8)))) (.pivot 5 (.pivot 10 (.pivot 8 (.pivot 11 (.pivot 7 (.leaf 41) (.pivot 3 (.leaf 98) (.pivot 4 (.leaf 43) (.leaf 30)))) (.pivot 17 (.pivot 4 (.leaf 43) (.pivot 3 (.leaf 195) (.pivot 7 (.leaf 93) (.leaf 30)))) (.leaf 94))) (.leaf 34)) (.leaf 57)) (.pivot 4 (.pivot 8 (.pivot 7 (.pivot 10 (.pivot 11 (.leaf 38) (.pivot 17 (.leaf 132) (.leaf 94))) (.leaf 57)) (.pivot 10 (.pivot 17 (.pivot 18 (.pivot 3 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 16 (.pivot 19 (.leaf 75) (.leaf 180)) (.leaf 45)) (.leaf 178)) (.leaf 179)) (.leaf 181)) (.leaf 40)) (.leaf 170)) (.leaf 184)) (.leaf 57))) (.leaf 34)) (.leaf 8)))))) 68 514 (by decide +kernel)
theorem forces_002192 : MaskForcesClause (m := 20) fixedMasks 68 512 := by
  exact mask_tree_join 1 forces_002193 forces_002432
theorem forces_002971 : MaskForcesClause (m := 20) fixedMasks 4 576 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 1 (.pivot 7 (.pivot 10 (.pivot 11 (.leaf 0) (.pivot 17 (.leaf 126) (.pivot 15 (.pivot 14 (.pivot 4 (.leaf 80) (.pivot 8 (.leaf 197) (.leaf 39))) (.pivot 8 (.pivot 4 (.leaf 97) (.leaf 143)) (.leaf 113))) (.leaf 94)))) (.pivot 5 (.leaf 20) (.leaf 14))) (.pivot 15 (.pivot 10 (.pivot 11 (.leaf 0) (.leaf 150)) (.pivot 17 (.leaf 82) (.leaf 187))) (.pivot 10 (.pivot 11 (.leaf 0) (.leaf 150)) (.pivot 5 (.pivot 4 (.pivot 17 (.pivot 16 (.leaf 120) (.leaf 49)) (.leaf 36)) (.pivot 8 (.pivot 17 (.pivot 16 (.leaf 120) (.leaf 49)) (.leaf 36)) (.leaf 39))) (.leaf 14))))) (.pivot 0 (.pivot 15 (.pivot 14 (.leaf 66) (.pivot 4 (.pivot 7 (.leaf 13) (.pivot 5 (.pivot 8 (.pivot 11 (.leaf 71) (.leaf 150)) (.pivot 11 (.pivot 16 (.leaf 121) (.pivot 10 (.leaf 116) (.leaf 104))) (.leaf 150))) (.pivot 11 (.pivot 8 (.leaf 71) (.pivot 17 (.leaf 82) (.leaf 105))) (.leaf 150)))) (.pivot 8 (.pivot 10 (.pivot 11 (.leaf 71) (.pivot 17 (.leaf 82) (.leaf 143))) (.pivot 17 (.leaf 82) (.leaf 142))) (.leaf 39)))) (.pivot 4 (.pivot 7 (.leaf 13) (.pivot 5 (.pivot 11 (.pivot 8 (.leaf 71) (.pivot 14 (.pivot 16 (.leaf 48) (.pivot 10 (.leaf 116) (.leaf 49))) (.leaf 34))) (.leaf 150)) (.pivot 10 (.pivot 11 (.pivot 8 (.leaf 71) (.pivot 14 (.pivot 12 (.pivot 16 (.leaf 186) (.leaf 55)) (.leaf 15)) (.leaf 34))) (.leaf 150)) (.leaf 14)))) (.pivot 8 (.pivot 14 (.pivot 11 (.leaf 71) (.pivot 7 (.pivot 5 (.pivot 17 (.leaf 123) (.leaf 94)) (.pivot 10 (.pivot 17 (.leaf 123) (.leaf 94)) (.leaf 14))) (.leaf 150))) (.leaf 54)) (.leaf 39)))) (.pivot 15 (.pivot 7 (.pivot 8 (.pivot 14 (.pivot 4 (.leaf 80) (.pivot 11 (.leaf 133) (.pivot 5 (.pivot 16 (.pivot 10 (.leaf 104) (.leaf 191)) (.leaf 192)) (.leaf 8)))) (.pivot 4 (.pivot 5 (.pivot 11 (.leaf 85) (.pivot 17 (.leaf 82) (.pivot 10 (.leaf 43) (.leaf 171)))) (.pivot 11 (.leaf 85) (.pivot 17 (.leaf 82) (.leaf 194)))) (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 41) (.pivot 16 (.pivot 17 (.leaf 82) (.leaf 143)) (.leaf 45))) (.leaf 191)) (.leaf 8)))) (.pivot 5 (.pivot 14 (.pivot 4 (.leaf 80) (.leaf 39)) (.pivot 16 (.pivot 17 (.leaf 82) (.pivot 10 (.pivot 11 (.leaf 41) (.leaf 113)) (.leaf 47))) (.leaf 45))) (.leaf 12))) (.pivot 4 (.pivot 5 (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 16 (.leaf 44) (.pivot 13 (.leaf 189) (.leaf 151))) (.leaf 150)) (.pivot 10 (.leaf 43) (.pivot 17 (.leaf 82) (.leaf 171)))) (.pivot 14 (.pivot 16 (.leaf 48) (.pivot 17 (.leaf 82) (.leaf 115))) (.pivot 17 (.leaf 82) (.leaf 105)))) (.pivot 17 (.leaf 82) (.pivot 14 (.pivot 10 (.pivot 8 (.pivot 16 (.leaf 104) (.leaf 141)) (.leaf 12)) (.leaf 14)) (.leaf 184)))) (.pivot 11 (.pivot 8 (.pivot 14 (.pivot 17 (.leaf 82) (.pivot 10 (.pivot 16 (.leaf 102) (.pivot 13 (.leaf 189) (.leaf 151))) (.leaf 187))) (.pivot 17 (.leaf 82) (.leaf 35))) (.leaf 39)) (.leaf 150)))) (.pivot 5 (.pivot 4 (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 16 (.leaf 44) (.pivot 10 (.leaf 43) (.leaf 49))) (.pivot 10 (.leaf 43) (.pivot 18 (.leaf 118) (.leaf 81)))) (.pivot 10 (.leaf 43) (.leaf 57))) (.pivot 14 (.pivot 16 (.leaf 48) (.leaf 56)) (.leaf 34))) (.pivot 7 (.pivot 14 (.pivot 8 (.pivot 10 (.pivot 11 (.leaf 41) (.pivot 16 (.leaf 104) (.leaf 192))) (.leaf 191)) (.leaf 39)) (.leaf 54)) (.pivot 8 (.pivot 10 (.pivot 11 (.pivot 14 (.pivot 13 (.pivot 16 (.leaf 102) (.pivot 17 (.leaf 113) (.leaf 36))) (.leaf 151)) (.leaf 54)) (.leaf 150)) (.leaf 191)) (.leaf 39)))) (.pivot 14 (.pivot 8 (.pivot 7 (.pivot 10 (.pivot 11 (.pivot 16 (.leaf 102) (.leaf 55)) (.pivot 16 (.leaf 104) (.leaf 55))) (.leaf 14)) (.pivot 10 (.pivot 11 (.pivot 16 (.leaf 102) (.leaf 55)) (.leaf 150)) (.leaf 14))) (.leaf 12)) (.leaf 152)))))) (.pivot 1 (.pivot 7 (.pivot 5 (.leaf 20) (.pivot 10 (.pivot 15 (.pivot 14 (.pivot 8 (.leaf 197) (.pivot 4 (.leaf 80) (.leaf 39))) (.pivot 4 (.pivot 11 (.leaf 129) (.leaf 114)) (.pivot 16 (.leaf 61) (.leaf 48)))) (.pivot 4 (.pivot 11 (.leaf 129) (.leaf 114)) (.pivot 14 (.pivot 8 (.pivot 11 (.leaf 129) (.leaf 114)) (.leaf 39)) (.leaf 54)))) (.leaf 14))) (.pivot 5 (.pivot 4 (.pivot 14 (.pivot 15 (.leaf 183) (.pivot 11 (.pivot 8 (.pivot 16 (.leaf 44) (.pivot 10 (.leaf 43) (.leaf 49))) (.pivot 0 (.leaf 8) (.leaf 18))) (.leaf 114))) (.pivot 8 (.pivot 0 (.leaf 8) (.pivot 15 (.pivot 13 (.pivot 10 (.leaf 43) (.pivot 17 (.pivot 11 (.pivot 16 (.leaf 44) (.leaf 162)) (.leaf 114)) (.leaf 123))) (.leaf 109)) (.leaf 50))) (.pivot 15 (.pivot 11 (.pivot 0 (.leaf 8) (.leaf 18)) (.leaf 114)) (.leaf 34)))) (.pivot 8 (.pivot 14 (.pivot 0 (.pivot 15 (.leaf 66) (.pivot 11 (.pivot 10 (.leaf 47) (.pivot 16 (.leaf 45) (.leaf 49))) (.leaf 114))) (.leaf 25)) (.pivot 0 (.pivot 15 (.pivot 10 (.leaf 47) (.pivot 17 (.pivot 11 (.pivot 16 (.leaf 61) (.leaf 135)) (.leaf 114)) (.leaf 35))) (.leaf 54)) (.leaf 25))) (.leaf 39))) (.pivot 10 (.pivot 8 (.pivot 15 (.pivot 14 (.leaf 197) (.pivot 16 (.leaf 61) (.pivot 11 (.pivot 0 (.leaf 47) (.leaf 157)) (.leaf 26)))) (.pivot 11 (.pivot 14 (.pivot 16 (.leaf 102) (.leaf 55)) (.pivot 0 (.leaf 47) (.leaf 50))) (.leaf 114))) (.pivot 4 (.pivot 15 (.pivot 16 (.leaf 61) (.pivot 11 (.pivot 14 (.pivot 13 (.pivot 0 (.leaf 66) (.leaf 18)) (.leaf 109)) (.leaf 169)) (.leaf 26))) (.pivot 14 (.pivot 11 (.pivot 13 (.pivot 18 (.pivot 0 (.leaf 170) (.leaf 18)) (.leaf 74)) (.leaf 109)) (.leaf 114)) (.leaf 34))) (.leaf 39))) (.leaf 14)))) (.pivot 5 (.pivot 10 (.pivot 4 (.pivot 8 (.leaf 43) (.pivot 14 (.pivot 7 (.pivot 16 (.leaf 48) (.pivot 0 (.leaf 13) (.leaf 18))) (.pivot 11 (.pivot 13 (.pivot 16 (.leaf 48) (.pivot 0 (.pivot 15 (.leaf 66) (.leaf 46)) (.leaf 18))) (.leaf 109)) (.leaf 114))) (.pivot 0 (.pivot 11 (.pivot 7 (.leaf 13) (.pivot 13 (.pivot 15 (.pivot 16 (.pivot 12 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 111)) (.leaf 112)) (.leaf 105)) (.leaf 110)) (.leaf 117)) (.leaf 34)) (.leaf 109))) (.leaf 114)) (.leaf 18)))) (.pivot 7 (.pivot 14 (.pivot 11 (.leaf 41) (.leaf 114)) (.pivot 0 (.pivot 11 (.leaf 41) (.leaf 114)) (.leaf 25))) (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 13 (.pivot 16 (.leaf 102) (.pivot 0 (.pivot 15 (.leaf 66) (.leaf 46)) (.leaf 25))) (.leaf 109)) (.leaf 114)) (.pivot 0 (.pivot 11 (.pivot 13 (.pivot 15 (.pivot 16 (.leaf 138) (.leaf 100)) (.leaf 54)) (.leaf 109)) (.leaf 114)) (.leaf 25))) (.leaf 39)))) (.leaf 52)) (.leaf 51)))) 4 576 (by decide +kernel)
theorem forces_002191 : MaskForcesClause (m := 20) fixedMasks 4 512 := by
  exact mask_tree_join 6 forces_002192 forces_002971
theorem forces_003509 : MaskForcesClause (m := 20) fixedMasks 2 516 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 7 (.pivot 5 (.leaf 40) (.pivot 4 (.pivot 0 (.leaf 30) (.pivot 8 (.pivot 10 (.leaf 97) (.pivot 6 (.pivot 15 (.pivot 14 (.leaf 54) (.pivot 16 (.leaf 46) (.leaf 148))) (.pivot 11 (.leaf 38) (.pivot 14 (.pivot 16 (.leaf 100) (.leaf 49)) (.leaf 66)))) (.leaf 14))) (.leaf 16))) (.pivot 10 (.pivot 8 (.pivot 0 (.leaf 47) (.pivot 16 (.pivot 11 (.leaf 1) (.pivot 15 (.pivot 6 (.leaf 46) (.leaf 58)) (.pivot 14 (.leaf 104) (.leaf 66)))) (.pivot 15 (.pivot 11 (.leaf 1) (.leaf 198)) (.pivot 14 (.pivot 11 (.leaf 1) (.leaf 198)) (.leaf 48))))) (.pivot 15 (.pivot 6 (.pivot 16 (.leaf 46) (.pivot 14 (.pivot 0 (.leaf 50) (.leaf 16)) (.leaf 48))) (.leaf 39)) (.pivot 14 (.pivot 0 (.pivot 16 (.leaf 45) (.leaf 177)) (.leaf 16)) (.leaf 34)))) (.pivot 8 (.pivot 14 (.pivot 0 (.pivot 16 (.leaf 45) (.pivot 15 (.pivot 6 (.leaf 50) (.leaf 14)) (.leaf 49))) (.leaf 196)) (.pivot 15 (.pivot 6 (.pivot 16 (.leaf 46) (.leaf 48)) (.leaf 14)) (.leaf 37))) (.leaf 43))))) (.pivot 5 (.pivot 4 (.pivot 6 (.leaf 51) (.pivot 11 (.pivot 8 (.leaf 175) (.pivot 14 (.pivot 10 (.leaf 1) (.pivot 17 (.leaf 122) (.leaf 134))) (.pivot 10 (.leaf 1) (.pivot 16 (.leaf 2) (.leaf 104))))) (.leaf 79))) (.pivot 6 (.leaf 51) (.pivot 8 (.pivot 10 (.pivot 11 (.leaf 1) (.leaf 79)) (.pivot 14 (.pivot 11 (.pivot 0 (.pivot 16 (.leaf 2) (.pivot 17 (.leaf 113) (.leaf 134))) (.leaf 13)) (.leaf 79)) (.pivot 17 (.pivot 16 (.leaf 146) (.leaf 135)) (.leaf 35)))) (.leaf 39)))) (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 1) (.leaf 79)) (.pivot 4 (.pivot 14 (.pivot 6 (.pivot 0 (.leaf 25) (.leaf 16)) (.pivot 13 (.leaf 95) (.leaf 107))) (.pivot 6 (.pivot 11 (.leaf 1) (.leaf 79)) (.pivot 11 (.leaf 1) (.leaf 79)))) (.leaf 101))) (.leaf 156)))) (.pivot 0 (.pivot 11 (.pivot 7 (.pivot 8 (.pivot 4 (.leaf 85) (.pivot 5 (.leaf 42) (.pivot 14 (.pivot 10 (.leaf 47) (.pivot 6 (.pivot 16 (.leaf 45) (.pivot 15 (.pivot 17 (.leaf 36) (.leaf 32)) (.leaf 49))) (.leaf 14))) (.pivot 6 (.pivot 15 (.pivot 10 (.leaf 47) (.pivot 17 (.leaf 36) (.leaf 32))) (.pivot 10 (.leaf 47) (.leaf 37))) (.pivot 10 (.leaf 47) (.leaf 14)))))) (.pivot 5 (.pivot 14 (.pivot 4 (.leaf 8) (.pivot 6 (.pivot 15 (.leaf 152) (.pivot 17 (.leaf 184) (.leaf 82))) (.leaf 39))) (.pivot 6 (.pivot 15 (.pivot 10 (.leaf 41) (.pivot 16 (.leaf 55) (.leaf 104))) (.leaf 34)) (.pivot 10 (.leaf 41) (.pivot 15 (.pivot 17 (.pivot 4 (.leaf 8) (.leaf 39)) (.leaf 32)) (.leaf 34))))) (.pivot 6 (.pivot 4 (.pivot 14 (.pivot 10 (.leaf 4) (.pivot 15 (.leaf 54) (.pivot 16 (.leaf 5) (.leaf 49)))) (.pivot 10 (.leaf 4) (.pivot 15 (.pivot 17 (.leaf 36) (.leaf 32)) (.leaf 34)))) (.pivot 15 (.pivot 14 (.pivot 17 (.leaf 36) (.pivot 10 (.pivot 12 (.pivot 16 (.leaf 45) (.leaf 153)) (.leaf 21)) (.leaf 32))) (.pivot 17 (.leaf 36) (.leaf 125))) (.pivot 14 (.pivot 18 (.leaf 170) (.leaf 174)) (.leaf 34)))) (.pivot 14 (.pivot 10 (.pivot 4 (.leaf 31) (.leaf 39)) (.leaf 14)) (.pivot 4 (.pivot 10 (.leaf 31) (.leaf 14)) (.leaf 39)))))) (.pivot 8 (.pivot 10 (.leaf 47) (.pivot 5 (.pivot 17 (.pivot 13 (.pivot 14 (.leaf 113) (.pivot 4 (.leaf 8) (.pivot 15 (.pivot 16 (.leaf 103) (.leaf 149)) (.leaf 80)))) (.leaf 83)) (.leaf 32)) (.leaf 156))) (.pivot 14 (.pivot 4 (.pivot 5 (.leaf 8) (.pivot 6 (.pivot 10 (.pivot 13 (.pivot 15 (.leaf 54) (.pivot 17 (.leaf 171) (.leaf 82))) (.leaf 83)) (.leaf 156)) (.pivot 13 (.pivot 10 (.pivot 12 (.pivot 17 (.leaf 171) (.pivot 15 (.pivot 16 (.leaf 45) (.leaf 141)) (.leaf 36))) (.leaf 15)) (.leaf 14)) (.leaf 83)))) (.leaf 101)) (.pivot 4 (.pivot 5 (.leaf 8) (.pivot 6 (.pivot 15 (.pivot 10 (.pivot 13 (.pivot 12 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 106)) (.leaf 167)) (.leaf 125)) (.leaf 168)) (.leaf 160)) (.leaf 83)) (.leaf 156)) (.leaf 34)) (.pivot 13 (.pivot 10 (.pivot 15 (.pivot 19 (.pivot 16 (.pivot 12 (.pivot 17 (.pivot 18 (.leaf 75) (.leaf 167)) (.leaf 105)) (.leaf 15)) (.leaf 168)) (.leaf 106)) (.leaf 34)) (.leaf 14)) (.leaf 83)))) (.leaf 101))))) (.leaf 28)) (.pivot 6 (.pivot 8 (.pivot 7 (.pivot 11 (.pivot 4 (.leaf 38) (.pivot 5 (.pivot 15 (.pivot 16 (.leaf 55) (.pivot 10 (.leaf 41) (.pivot 14 (.pivot 17 (.leaf 36) (.leaf 32)) (.leaf 148)))) (.pivot 10 (.leaf 41) (.pivot 14 (.pivot 16 (.leaf 96) (.leaf 49)) (.leaf 66)))) (.pivot 14 (.pivot 17 (.leaf 113) (.pivot 10 (.pivot 16 (.leaf 102) (.leaf 155)) (.leaf 32))) (.pivot 15 (.pivot 17 (.leaf 36) (.leaf 123)) (.leaf 66))))) (.leaf 28)) (.pivot 11 (.pivot 14 (.pivot 4 (.pivot 5 (.pivot 15 (.leaf 54) (.pivot 10 (.leaf 43) (.pivot 16 (.leaf 44) (.leaf 49)))) (.pivot 10 (.pivot 16 (.leaf 102) (.pivot 13 (.pivot 17 (.leaf 113) (.leaf 141)) (.leaf 83))) (.leaf 156))) (.leaf 13)) (.pivot 4 (.pivot 5 (.pivot 15 (.pivot 10 (.leaf 43) (.pivot 13 (.pivot 16 (.leaf 44) (.leaf 148)) (.leaf 83))) (.leaf 66)) (.pivot 10 (.pivot 15 (.pivot 13 (.pivot 16 (.leaf 193) (.leaf 157)) (.leaf 83)) (.leaf 66)) (.leaf 156))) (.leaf 13))) (.leaf 28))) (.leaf 16)) (.pivot 8 (.pivot 11 (.pivot 4 (.pivot 5 (.pivot 14 (.pivot 13 (.pivot 10 (.leaf 43) (.pivot 17 (.leaf 113) (.leaf 32))) (.leaf 83)) (.pivot 13 (.pivot 10 (.leaf 43) (.pivot 17 (.pivot 16 (.leaf 44) (.leaf 148)) (.leaf 32))) (.leaf 83))) (.pivot 7 (.leaf 85) (.pivot 10 (.pivot 13 (.pivot 14 (.pivot 16 (.leaf 102) (.pivot 15 (.pivot 12 (.pivot 17 (.leaf 113) (.leaf 141)) (.leaf 15)) (.leaf 55))) (.pivot 15 (.pivot 12 (.pivot 16 (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 75) (.leaf 159)) (.leaf 123)) (.leaf 158)) (.leaf 157)) (.leaf 15)) (.leaf 50))) (.leaf 83)) (.leaf 14)))) (.leaf 25)) (.leaf 28)) (.leaf 16))))) 2 516 (by decide +kernel)

#print axioms forces_002432
#print axioms forces_002192
#print axioms forces_002971
#print axioms forces_002191
#print axioms forces_003509

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003988 : MaskForcesClause (m := 20) fixedMasks 0 518 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 7 (.pivot 6 (.pivot 15 (.pivot 5 (.pivot 16 (.leaf 55) (.pivot 14 (.pivot 4 (.leaf 54) (.pivot 10 (.pivot 11 (.leaf 41) (.leaf 69)) (.leaf 59))) (.pivot 8 (.pivot 10 (.pivot 4 (.leaf 43) (.pivot 11 (.leaf 41) (.leaf 69))) (.leaf 59)) (.leaf 60)))) (.pivot 4 (.pivot 0 (.leaf 25) (.pivot 8 (.pivot 14 (.leaf 54) (.pivot 10 (.pivot 11 (.leaf 38) (.pivot 16 (.leaf 193) (.leaf 45))) (.leaf 59))) (.leaf 16))) (.pivot 8 (.pivot 14 (.pivot 0 (.leaf 50) (.leaf 8)) (.pivot 0 (.pivot 10 (.pivot 11 (.leaf 136) (.pivot 16 (.pivot 17 (.leaf 36) (.leaf 137)) (.leaf 48))) (.leaf 59)) (.leaf 8))) (.leaf 124)))) (.pivot 14 (.pivot 4 (.pivot 16 (.pivot 5 (.leaf 48) (.pivot 8 (.pivot 11 (.leaf 38) (.pivot 10 (.leaf 104) (.leaf 59))) (.pivot 0 (.leaf 25) (.leaf 16)))) (.leaf 61)) (.pivot 5 (.pivot 16 (.pivot 11 (.leaf 26) (.pivot 18 (.pivot 17 (.leaf 141) (.leaf 94)) (.leaf 84))) (.leaf 61)) (.pivot 8 (.pivot 10 (.pivot 11 (.pivot 16 (.leaf 102) (.leaf 61)) (.pivot 16 (.leaf 104) (.leaf 61))) (.leaf 59)) (.leaf 124)))) (.pivot 8 (.pivot 4 (.pivot 0 (.leaf 25) (.leaf 66)) (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 41) (.pivot 18 (.pivot 17 (.leaf 93) (.leaf 94)) (.leaf 84))) (.leaf 59)) (.leaf 183))) (.leaf 34)))) (.pivot 4 (.pivot 5 (.pivot 8 (.pivot 11 (.leaf 85) (.pivot 16 (.pivot 14 (.leaf 48) (.pivot 15 (.pivot 10 (.leaf 43) (.leaf 59)) (.pivot 18 (.pivot 0 (.leaf 30) (.leaf 66)) (.leaf 84)))) (.leaf 69))) (.pivot 14 (.pivot 0 (.leaf 30) (.leaf 16)) (.pivot 0 (.leaf 30) (.leaf 16)))) (.leaf 11)) (.pivot 5 (.pivot 14 (.pivot 0 (.pivot 16 (.leaf 157) (.pivot 15 (.pivot 11 (.pivot 10 (.leaf 41) (.leaf 59)) (.leaf 69)) (.leaf 61))) (.leaf 58)) (.pivot 10 (.pivot 8 (.pivot 15 (.pivot 11 (.leaf 41) (.pivot 16 (.pivot 17 (.leaf 141) (.leaf 143)) (.leaf 69))) (.leaf 54)) (.leaf 39)) (.leaf 59))) (.leaf 11)))) (.pivot 5 (.pivot 4 (.pivot 10 (.pivot 11 (.pivot 8 (.leaf 43) (.pivot 14 (.pivot 6 (.leaf 98) (.pivot 0 (.leaf 116) (.leaf 16))) (.pivot 0 (.leaf 116) (.leaf 16)))) (.leaf 79)) (.leaf 59)) (.pivot 6 (.pivot 15 (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 98) (.leaf 79)) (.leaf 101)) (.leaf 59)) (.pivot 8 (.pivot 10 (.pivot 11 (.leaf 98) (.leaf 79)) (.leaf 59)) (.leaf 101))) (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 10 (.pivot 13 (.pivot 0 (.leaf 136) (.leaf 13)) (.leaf 107)) (.leaf 59)) (.leaf 79)) (.pivot 10 (.pivot 11 (.pivot 0 (.leaf 136) (.leaf 13)) (.leaf 79)) (.leaf 59))) (.leaf 39)))) (.leaf 20))) (.pivot 10 (.pivot 6 (.pivot 7 (.pivot 15 (.pivot 5 (.pivot 16 (.leaf 55) (.pivot 11 (.leaf 41) (.leaf 2))) (.pivot 4 (.pivot 8 (.pivot 11 (.leaf 38) (.leaf 28)) (.pivot 14 (.leaf 54) (.pivot 0 (.pivot 16 (.pivot 12 (.pivot 17 (.leaf 36) (.leaf 125)) (.leaf 68)) (.leaf 60)) (.leaf 16)))) (.pivot 8 (.pivot 16 (.pivot 14 (.leaf 104) (.pivot 17 (.leaf 36) (.leaf 122))) (.pivot 11 (.pivot 17 (.leaf 36) (.leaf 120)) (.leaf 2))) (.leaf 124)))) (.pivot 8 (.pivot 11 (.pivot 4 (.leaf 38) (.pivot 14 (.pivot 16 (.leaf 102) (.leaf 61)) (.pivot 5 (.leaf 41) (.leaf 183)))) (.leaf 28)) (.pivot 14 (.pivot 16 (.pivot 5 (.pivot 11 (.leaf 41) (.leaf 28)) (.pivot 4 (.pivot 11 (.leaf 76) (.leaf 28)) (.leaf 124))) (.leaf 61)) (.leaf 34)))) (.pivot 8 (.pivot 16 (.pivot 5 (.pivot 15 (.leaf 55) (.pivot 13 (.pivot 4 (.leaf 43) (.pivot 14 (.leaf 104) (.leaf 80))) (.leaf 83))) (.leaf 20)) (.pivot 11 (.pivot 5 (.pivot 15 (.pivot 14 (.leaf 63) (.pivot 4 (.leaf 43) (.leaf 67))) (.leaf 61)) (.leaf 20)) (.leaf 2))) (.pivot 4 (.pivot 14 (.pivot 11 (.pivot 5 (.pivot 13 (.pivot 15 (.leaf 54) (.pivot 16 (.leaf 48) (.leaf 61))) (.leaf 83)) (.leaf 20)) (.leaf 28)) (.pivot 16 (.pivot 15 (.pivot 5 (.leaf 55) (.leaf 20)) (.leaf 34)) (.leaf 60))) (.leaf 101)))) (.pivot 5 (.pivot 11 (.pivot 8 (.pivot 4 (.leaf 43) (.pivot 14 (.pivot 13 (.pivot 16 (.leaf 102) (.pivot 17 (.leaf 113) (.leaf 120))) (.leaf 83)) (.pivot 0 (.pivot 13 (.pivot 16 (.pivot 15 (.pivot 12 (.pivot 7 (.leaf 41) (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 147)) (.leaf 139)) (.leaf 35))) (.leaf 68)) (.leaf 54)) (.leaf 144)) (.leaf 83)) (.leaf 25)))) (.pivot 14 (.pivot 13 (.pivot 4 (.pivot 16 (.leaf 48) (.pivot 15 (.pivot 17 (.leaf 119) (.leaf 120)) (.leaf 46))) (.leaf 39)) (.leaf 83)) (.pivot 0 (.pivot 7 (.leaf 41) (.pivot 4 (.pivot 13 (.pivot 15 (.pivot 16 (.pivot 12 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 75) (.leaf 106)) (.leaf 108)) (.leaf 105)) (.leaf 68)) (.leaf 60)) (.leaf 34)) (.leaf 83)) (.leaf 39))) (.leaf 16)))) (.leaf 28)) (.leaf 11))) (.leaf 59))) 0 518 (by decide +kernel)
theorem forces_003508 : MaskForcesClause (m := 20) fixedMasks 0 516 := by
  exact mask_tree_join 1 forces_003509 forces_003988
theorem forces_002190 : MaskForcesClause (m := 20) fixedMasks 0 512 := by
  exact mask_tree_join 2 forces_002191 forces_003508
theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 9 forces_000001 forces_002190

#print axioms forces_003988
#print axioms forces_003508
#print axioms forces_002190
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1936, 2016, 2032, 384, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 132, 146, 152, 257, 260, 274, 280, 513, 514, 548, 552, 580, 584, 1025, 1026, 1060, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[18, 136, 144, 264, 272], [129], [130, 136, 144], [258, 264, 272], [257], [513], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3086, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨3082, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨67594, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨67718, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨3283, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (2,7), (0,8), (1,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨67795, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (2,7), (0,8), (1,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨12422, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨12499, ⟨[(1,4), (3,4), (2,6), (3,6), (0,7), (2,7), (0,8), (1,8)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨12298, ⟨[(2,6), (3,6), (2,7), (3,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨12512, ⟨[(1,4), (3,4), (2,6), (3,6), (1,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130, 136, 144]⟩⟩,
  .edge ⟨867, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨149, ⟨[(1,4), (3,4), (0,7), (1,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1632, ⟨[(1,8), (2,8), (1,9), (2,9)], [258, 264, 272]⟩⟩,
  .edge ⟨4704, ⟨[(1,8), (2,8), (1,9), (2,9)], [258, 264, 272]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨773, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨4355, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨841, ⟨[(1,4), (3,4), (0,7), (3,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12992, ⟨[(1,4), (3,4), (2,6), (3,6), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨166, ⟨[(1,4), (3,4), (1,7), (2,7), (2,8), (3,8)], [130, 136, 144]⟩⟩,
  .edge ⟨4400, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨3596, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨72204, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12812, ⟨[(1,4), (3,4), (2,6), (3,6), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨89, ⟨[(1,4), (3,4), (0,7), (3,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨67688, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨270440, ⟨[(1,4), (3,4), (2,6), (3,6), (1,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2572, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨6355, ⟨[(1,4), (3,4), (0,7), (2,7), (0,8), (1,8), (2,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨153, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3219, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨132620, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨528908, ⟨[(1,4), (3,4), (2,6), (3,6), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨147664, ⟨[(1,4), (3,4), (0,8), (1,8), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨164032, ⟨[(1,4), (3,4), (1,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨50736, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2512, ⟨[(1,4), (3,4), (0,8), (1,8), (0,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨848, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨170, ⟨[(2,7), (3,7), (2,8), (3,8)], [130, 136, 144]⟩⟩,
  .edge ⟨3232, ⟨[(2,5), (3,5), (2,8), (3,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2467, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1328, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨67888, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨81923, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨98378, ⟨[(1,4), (3,4), (2,7), (3,7), (1,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨1283, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨81968, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨99840, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨49225, ⟨[(1,4), (3,4), (0,7), (3,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨106, ⟨[(1,4), (3,4), (2,7), (3,7), (1,8), (2,8)], [130, 136, 144]⟩⟩,
  .edge ⟨1610, ⟨[(1,4), (3,4), (2,7), (3,7), (1,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨270640, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨49232, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨98400, ⟨[(1,8), (2,8), (1,10), (2,10)], [258, 264, 272]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99075, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨50691, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1542, ⟨[(1,7), (2,7), (1,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨82694, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨1381, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨50528, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258, 264, 272]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4453, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨270693, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨49157, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨82070, ⟨[(1,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨4614, ⟨[(1,7), (2,7), (1,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨68102, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [130, 136, 144]⟩⟩,
  .edge ⟨786536, ⟨[(1,4), (3,4), (2,6), (3,6), (1,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨2317, ⟨[(1,4), (3,4), (0,7), (1,7), (0,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8461, ⟨[(1,4), (3,4), (0,7), (1,7), (0,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨557068, ⟨[(1,4), (3,4), (1,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨295008, ⟨[(1,8), (2,8), (1,10), (2,10)], [258, 264, 272]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨998400, ⟨[(2,5,9), (3,5,9), (2,6,9), (3,6,9), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [548]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84112, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨559616, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨270854, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130, 136, 144]⟩⟩,
  .edge ⟨2692, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨49300, ⟨[(1,4), (3,4), (0,8), (3,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨296448, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨163852, ⟨[(1,4), (3,4), (1,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨8716, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨294918, ⟨[(1,7), (2,7), (1,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨2448, ⟨[(0,8), (3,8), (0,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨303616, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨299520, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨164752, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨295834, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨557968, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨8592, ⟨[(0,8), (3,8), (0,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4506, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨132320, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨166400, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨9226, ⟨[(2,7), (3,7), (2,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨67808, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1434, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨3176, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨99226, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [130, 136, 144]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82074, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨916, ⟨[(1,4), (3,4), (0,8), (3,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨84224, ⟨[(2,5), (3,5), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨67843, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨83200, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨148416, ⟨[(1,4), (3,4), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨541572, ⟨[(1,4), (3,4), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨8836, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279302, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨8776, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨4682, ⟨[(1,4), (3,4), (2,7), (3,7), (1,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨541512, ⟨[(1,4), (3,4), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨279370, ⟨[(1,4), (3,4), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨149760, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2632, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨197571, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (2,7), (0,9), (1,9)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3129, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨82762, ⟨[(1,4), (3,4), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨278576, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨148528, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨196622, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨100364, ⟨[(1,4), (3,4), (2,5), (3,5), (1,10), (2,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨147514, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨147465, ⟨[(0,7), (3,7), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨822, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130, 136, 144]⟩⟩,
  .edge ⟨148236, ⟨[(1,4), (3,4), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨132110, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1366, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨132230, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨3206, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨67926, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130, 136, 144]⟩⟩,
  .edge ⟨196742, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨132560, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (1,8), (0,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨51588, ⟨[(1,4), (3,4), (0,9), (3,9), (0,10), (1,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨132740, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨83536, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨3337, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨150070, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130, 136, 144]⟩⟩,
  .edge ⟨99589, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨278614, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130, 136, 144]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148566, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130, 136, 144]⟩⟩,
  .edge ⟨196768, ⟨[(2,5), (3,5), (2,8), (3,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨149072, ⟨[(2,5), (3,5), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨150096, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨82006, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨132106, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨196618, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨540760, ⟨[(1,4), (3,4), (0,8), (1,8), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83461, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨83604, ⟨[(1,4), (3,4), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2752, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨8896, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨49251, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨197436, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (2,8), (0,9), (1,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨67641, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨196669, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1700, ⟨[(1,4), (3,4), (2,8), (3,8), (1,9), (2,9)], [258, 264, 272]⟩⟩,
  .edge ⟨82089, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨278693, ⟨[(1,4), (3,4), (0,7), (1,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨540685, ⟨[(1,4), (3,4), (0,7), (1,7), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨4772, ⟨[(1,4), (3,4), (2,8), (3,8), (1,9), (2,9)], [258, 264, 272]⟩⟩,
  .edge ⟨132680, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨83529, ⟨[(1,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨540730, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53808, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨57914, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨51770, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨279460, ⟨[(1,4), (3,4), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [258, 264, 272]⟩⟩,
  .edge ⟨82852, ⟨[(1,4), (3,4), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [258, 264, 272]⟩⟩,
  .edge ⟨82784, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258, 264, 272]⟩⟩,
  .edge ⟨278531, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨148483, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557882, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨8506, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨295728, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2362, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨164666, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨99120, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨58019, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨53763, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540835, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨51875, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨132365, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨49206, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130, 136, 144]⟩⟩,
  .edge ⟨147619, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨557987, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨83981, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,10), (2,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨132800, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53600, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258, 264, 272]⟩⟩,
  .edge ⟨57612, ⟨[(1,4), (3,4), (0,9), (3,9), (0,10), (1,10)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨132243, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [18, 136, 144, 264, 272]⟩⟩,
  .edge ⟨1619, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨68179, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨99664, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨150115, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨132200, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 264, 272]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1589, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨50438, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130, 136, 144]⟩⟩,
  .edge ⟨68149, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨53510, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130, 136, 144]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AiOTANpFAGKDAC1HAAGVAAB2ABKNAAJLAAAWAALXAAA4AAtRAAidAAPBAAAgAAhPAASJAABOAAUbAACmAAWfAABEAAYhAAB4AAaZAACIAAcjAADSAAelAADYAAgnAADUAACWAABSAAkbAACmAAmJAABOAAshAApfAABcAArjAADwAADuAABgABJJABCdAAxBAAAyAAzbAACmAA1hAAEgAA3fAABsAA5ZAACIABBPAA8jAABGAA-lAAEWABAnAAEmAACWAABSABEbAACmABIhABHjAADwAADiAADMAABWAB4PABhRABOJAADKABWdABRhAAB4ABTfAABEABVLAAAoAABuABYXAAA4ABaLAAAoABcbAACmABgfABfhAAB6AABgAABsABthABkXAAAEABmLAAAoABofAAB6ABsdABrJAACGAABWAAB-ABvLAAAoAB3fABybAACmAB2JAB1dAACgAADQAABWAABuACSfACHRAB8dAABEAB-hAAB6ACELACBJAAD4ACDXAAA4AACYACGXAAA4AABSACJXAAA4ACRJACOdACNLAAFuAABSACQhAAB6AADMAABMACwLAChJACWRAAD4ACchACZXAAAEACbjAADwAABIACgdACfjAAD0AABIAADQACtRACsdAClBAAAgACnhAAB4ACpZAACIACrjAAD6AABIAABsACvXAAA4AABMAC0hACzXAAAEAABSAABuADrPAC4LAAAoADcJADNNAC8RAABOADEdAC_VAAB2ADBXAACeADDBAAAaAAEQADGXAACeADIVAAB2ADKbAADWADMBAAAaAAEQADVfADQRAADKADSVAAB2ADUXAACeAADEADXVAAB2ADZRAADKADbXAACeAADEADeVAAB2ADgXAACeADqRADldADkBAAAgAADoADpNADoBAAAgAADoAADEAABWAEhNAEIJADvLAAAWAD9dADyVAAB2AD0RAABOAD2fAABsAD8XAD5hAACKAD7jAAEeAAEaAABSAD_BAAB0AEHhAECfAAB6AEEXAACKAEGVAAB2AABSAAE6AEKLAAAWAESRAEPdAEOBAAAgAAA8AERBAAAgAAA8AEgXAEVhAACKAEfdAEcfAEZlAACoAEbBAACEAAA8AEeVAAB2AABWAABgAACqAFXfAE0dAElRAABEAExJAEoLAAFuAEqVAAB2AEwXAEtlAACoAEvjAAC8AAC6AABSAEzBAACEAAAyAFKJAFBLAE4RAAD4AE6VAAB2AE-XAE9hAAB6AADQAFAhAAB6AADMAFDhAAB6AFJXAFGlAACoAFIjAAC8AAEaAAA0AFMhAAB6AFWLAFRRAFQBAAAgAAAyAFVXAFUVAAB2AADQAABMAABgAF3LAFqJAFbRAAD4AFndAFeBAAAQAFgVAAB2AFmXAFjhAABgAFljAAESAABIAAEQAFpBAAAQAABkAF2BAFtRAAAgAF1dAFwVAAB2AF0XAFzhAABaAAGCAABMAABsAAAyAGJhAGCdAF7RAAB4AF9VAAB2AGBJAGAXAACKAABSAABWAGIJAGFVAAB2AGHXAACKAABSAABsAABuALUHAITBAHCNAGPRAAAgAGRXAAA4AGTJAAAyAGxLAGwPAGXVAAAcAGZbAACmAGndAGcfAABkAGeZAAAeAGghAAE6AGilAAE8AGkjAAD2AGmnAAE-AACWAGvhAGqfAABuAGsZAAAeAGujAAEaAADiAADMAACqAG7dAG0bAACmAG6VAG3jAABAAG5hAAEoAABYAABWAG9bAACmAHBVAHAjAABAAADiAABWAHERAAAgAHwPAHHXAAA4AHddAHKJAAAaAHULAHNVAAE4AHPfAACEAHRbAACmAHThAAE6AAGCAHWfAACEAHcVAHZbAACmAHbhAAEoAABYAABWAHfJAAAaAHpLAHiVAAE4AHohAHlbAACmAHnjAAEaAADiAADMAHvfAHuVAHthAABiAABYAABWAABsAHyXAAA4AISJAIBLAH6dAH3fAACEAH5jAAD2AABIAIAjAH9VAABAAH_hAAE2AADMAADiAIJfAIIVAIFdAACEAIHhAABiAADAAABSAIRhAIQVAINdAAEoAIPjAABAAABIAABSAABuAABMAIVXAAA4AJrPAJaRAI_dAIaJAADKAI-LAItNAIebAACmAIgVAAAcAIifAABEAIknAADUAImhAAFQAIoZAAAeAIqjAADSAIslAAFOAACWAIvfAABEAIxVAAE4AIzbAACmAI1ZAAFAAI3hAAFQAI5jAAD6AI7lAAFOAI9nAADUAACWAAAQAJBJAADKAJZLAJQNAJFbAACmAJHVAAAcAJJZAAAeAJPjAJMfAABIAJOhAAEaAABaAAFWAJSVAAE4AJUbAACmAJYfAJXjAACkAAFWAABsAAAQAJqVAJdLAAE4AJfjAABAAJhbAACmAJpdAJoJAJlfAACgAJnhAAEqAADOAAAQAADiAABeAK3RAKcLAJ5NAJ0dAJxJAABOAJzVAAAcAAA-AJ2VAAAcAJ4JAABOAAA-AKNJAKAfAJ9dAABEAJ_lAAFcAAFUAKEdAKDjAAD6AABIAKMjAKHVAABAAKJZAAAqAKLhAAEyAABaAABIAKVdAKUVAKRfAABEAKTjAABAAABIAAAIAKbVAKafAKZhAABiAAAKAABsAAAIAKudAKnNAKmVAKhfAABEAKjjAABAAKlJAABOAAAQAABSAKpfAABEAKtVAKshAADQAABuAABSAK2JAKxNAABOAK1fAK0jAACkAAFwAAEwAAAQALTJALSLALHdAK-NAK9VAAAcAABeALCfALBVAABKAABeALGVALFjAABAAABIAABeALRVALKNAAAcALQhALNfAABiALPjAABAAABIAABaAABeAABUAACqAMWPALtLALYVAAE4ALqRALbJAADKALjdALgNALfXAACeAAACALiXAACeAAACALnNALmbAADWAAC-ALpBAAAgAAAyALsXAACeAAACAMFJAMENALxRAABOAMBVAL4dAL1jAABGAL3hAAEOAAEkAL6XAACeAL8BAAAaAMAhAL_jAAEMAADiAAAEAMDXAACeAAACAABmAMVNAMIXAACeAMURAMPdAMOVAMNhAADQAAAEAAACAMTVAMSjAAEMAAD0AAACAAFeAABmANoLANTJAMsVAMbRAABWAMjdAMefAABKAMgNAAAcAMihAABgAABcAMlBAAGIAMrhAMofAABiAMqNAAAcAABkAABaAM-RAM1fAMwdAABEAMyBAAAgAM0hAAFiAABaAM3NAABOAM9hAM6dAABgAM8BAAAgAABkAABcANSBANJhANGfANDdAABgANFXAAGMAAACANIXAAGMAAACANRXANOfANNdAACEAADQANQNAAB0AABcAAACAABeANnBANWRAAAgANmVANZNAAAcANhfANgXANddAACEANfhAABiAADIAABMANldANkhAAEoAABcAABsAADCAAA8AABQAWDNARMHAO9DANuLAABmANwVAABoAOUJAOLPAN0RAABOAOAdAN3BAAAyAN5XAADkAN7bAADaAN9fAABsAN_hAADIAAEUAOCXAADkAOEbAADaAOKhAOHBAAAyAOJfAABcAACEAADMAORdAOOBAAAyAOQXAADkAABSAOTXAADkAABSAO8RAOrdAOYBAAAkAOaXAADkAOqPAOdbAADaAOffAABEAOhhAADqAOjZAADcAOljAADSAOnlAADgAOpnAADeAACWAAAaAO3PAOuXAADkAOwbAADaAO2hAOzBAAAkAO1fAABcAACEAABgAO7hAO6BAAAkAAAaAABgAABWAQvPAPuLAPBVAAAcAPbRAPEJAABOAPQfAPHdAABEAPJXAADkAPLbAADaAPNlAACUAPPBAAAkAAFUAPahAPTXAAA0APVdAAFSAPXbAADaAPZBAAAkAACEAAB6APlfAPeXAADkAPidAPhBAABkAABeAPkhAABuAADMAPtdAPshAPpXAAA0APrBAAE6AABeAAB6AAGKAQKJAPxRAABOAP_dAP0BAAAyAP2fAABsAP-VAP5jAABGAP7XAADkAP9hAAEOAAB6AABeAQBBAAAyAQJfAQEXAADkAQIVAQHhAABiAABaAABeAACEAQidAQTRAQOfAABEAQQXAADkAQSBAAAkAAAQAQhBAQWfAABkAQYbAADaAQgVAQbjAAD2AQdXAADkAQfhAAFEAABYAABWAAAQAQufAQlXAADkAQpRAQoBAAAkAAAQAQthAQsVAABiAABWAABYAAFuARLLAQyVAAAcAQ-fAQ7JAQ2dAABsAQ4RAABOAQ6XAADkAAECAQ9XAADkAAECARGdARDJARChAABgAAB6ARFXAADkAAECARKRARJJAABOAACgAAGKAAAoAVSDAUBBASWfARlLARSdAAEwARURAAAYARcPARXVAAAcARZXAAEsARbhAABuAADMAReVAAAcARiXARhhAABuAADQARkhAABuAADMASBJAR2PARpRAABOARrVAAF-ARtXAAEsARvdAABsARxbAAEuAR1hAR0jAABIAADiAADMAR4dAABsAR6RAABOAR8VAAF-ASAXAR_hAAGAAADQAABSASHRASEdAABEASGhAABwAABgASLdASKVAAByAABWASRXASQVASPlAACiAADsAABWASVhASUVAABiAABWAABYATMPASpJASaXAAEsAScRAABOASgdASfjAABGAACkASojASjVAAF2ASnhASmbAAEuAAF6AADMAACkAS1LAS0jAStdAAFwASvVAAAcASxRAAAYASzhAAEaAADQAACkAS_RAS6dAS5jAADSAACkAS-hAS9jAADmAACkAABgATFdATEVATDjAAFWAACkAABWATHXAAEsATLhATKbAAEuAAF6AABYATcRATPLAAAYATZdATShAABaATYjATVVAABeATXXAADiAABSAACkATbJAABOAACgAT2dATpJATgLAAAQATiVAAF-AToXATlhAABaATnjAAEeAACkAABSATvLATuXATtjAAGEAACkAACqAT1XAT0jATzVAAFWAABWAACkAACqAUAJAT_XAT6LAAAQAT8hAAGAAT-VAAF-AADQAAEKAACgAUvfAUUJAUFRAABOAUHdAABsAUTXAUKPAAEsAUQLAUNVAAAcAUPjAAC8AAD2AUSjAAC8AAD2AACOAUuPAUjLAUYVAAAcAUaXAAEsAUiRAUddAABEAUfZAAAeAUhhAABuAAF0AACOAUlXAAEsAUtRAUodAABEAUshAUrVAABiAADoAABgAACOAAAaAVRdAU8JAUzRAABOAU3VAU2jAAEcAACkAU7XAU6jAAEeAACkAACOAVQPAVFLAVAXAAEsAVERAVDjAADSAACkAACOAVNRAVIXAAEsAVMhAVLVAADQAADoAADyAVPXAAEsAACOAAAaAACEAVuPAVnfAVkVAVXLAAAcAVfJAVaRAABOAVcjAABIAVehAABiAADwAVhjAABIAVjhAABiAADwAVmXAAEsAAAAAVrVAVqjAAF2AACkAVtXAAEsAAAAAVyVAVxLAAAcAAAoAWCXAWBjAV2fAAC8AV8dAV5RAADiAV7JAAEeAADCAWAJAV_RAABOAAGKAACgAAD8AAAAAefDAbUfAYxBAW8dAWnLAWKJAAAQAWMRAABEAWgPAWPVAAByAWRjAAFwAWTlAAFUAWVHAABQAWXXAAFqAWZZAAFmAWbbAAFkAWdhAABaAWfnAAFoAACWAWiVAAByAWmXAWljAAC8AAEIAABMAWpVAAByAWrRAABEAW1XAWujAAC8AW0JAWzHAWyPAAA8AAC6AAGGAABWAW7PAW6HAW5JAAA8AABWAADEAABSAXoRAXRJAXALAAAQAXIPAXDHAAA8AXFVAABeAXHXAACqAADEAXKVAABeAXQXAXNhAABwAXPjAAC8AAC6AABSAXTVAABeAXlLAXcXAXXhAABwAXZPAABUAXbjAAC8AABGAXiPAXfHAABQAXhnAAFyAAEmAXkhAABwAACYAXnhAABwAABgAYUXAX_VAXsHAAACAX2JAXvlAACiAXxLAAAQAXzPAAA-AX1nAACaAACMAX4lAACiAX-LAX7PAABSAX9jAAC8AABGAADsAYJJAYEHAYDhAAAEAADQAYGLAAAQAYIjAAC8AAGGAYTLAYMjAAC8AYSPAYPHAABQAYRnAACaAAEmAABGAABWAYiJAYZVAYYhAABiAADMAYbLAAAQAYhhAYgHAYfPAAA8AABSAADEAADMAYsLAYrPAYqhAYnHAABQAYpjAAEaAADiAADMAABMAYwhAYvVAABiAABWAABYAaTHAaSJAZpLAZKRAY3dAABEAY5PAABQAY7VAABWAY9XAAFeAY_bAAFaAZBZAAAqAZDhAAFiAZFjAAFgAZHlAAFcAZJnAAFYAACWAZcdAZNVAABKAZPhAABgAZRXAAFMAZTZAAFIAZVbAAFKAZXjAAD0AZZlAADsAZbnAAFGAACWAZiVAZfXAAACAZhhAABiAADMAZohAZlXAAAEAZnjAAEkAADiAADQAaHRAZ8PAZtVAADCAZvXAACqAZxZAAC4AZzhAADGAZ1bAAC2AZ3jAACwAZ5lAACyAZ7nAAC0AACWAaCVAZ_hAABiAaBXAAACAADAAaGXAaFjAAC8AAC6AABSAaRVAaKXAAACAaMhAABiAaObAAC-AaQlAACiAACCAAB8AAB0AbTJAa6RAalLAaYdAABEAaalAAFcAaiXAadPAACqAafhAABYAahjAAC8AAD2AakhAAFiAAF0AatXAaoPAACqAaqdAABEAasjAAC8AAD2Aa1PAa0VAaxdAABEAazhAABiAAA0AADEAa5VAa4hAABiAAA0AABSAbILAbDdAa-VAABKAbCXAbBjAAC8AAFsAACOAbHXAbGjAAC8AAD2AACOAbSXAbRVAbMlAACiAbQbAbPnAACaAACMAAA2AAB8AACOAAAyAckHAcLJAbsLAbZBAAAQAbhRAbcPAABQAbgdAbfjAAD0AABIAACEAbrdAbkhAABgAbqVAbnjAADuAbpPAABQAABIAAEUAACEAcAPAbvBAAA8Ab5RAb4hAbzXAAAEAb1VAADCAb3dAADIAACEAABuAb_VAb-hAb9dAADIAACEAABuAAB8AcGVAcFhAcEjAAEiAABIAABuAcKhAcJjAAEkAABIAABuAcjdAciBAcZRAcQhAABaAcSVAABeAcYLAcVPAABQAcXjAAD2AABIAABuAcfLAccPAABQAcejAAD2AABIAchhAABaAABuAAB0AABsAduBAc_LAcoJAAAQAc-dAcxRAcshAABaAcwjAcvXAADiAADyAACkAc1PAc0jAAFwAACkAc9jAc8XAc5VAAFWAc7hAABaAAGCAABMAABIAABsAdDdAdChAABaAABuAdtJAdSRAdNXAdIPAACqAdMjAdLhAADOAABuAABIAdRhAdQVAABeAADEAAA0AdkXAdjVAdWPAAA-AdijAdhbAdglAdfZAdehAddnAACWAACSAABuAAF4AACUAAF6AABIAAB-AdshAdrVAdqjAdpPAAF8AAEKAACkAAB-AAA0AABsAeedAedJAeALAd5RAd0hAABgAd4jAd3XAADiAADyAACkAd_jAd8hAABgAd-VAADuAAEUAACkAeKRAeFXAeEjAADiAACkAeJhAeIVAADQAADEAAA0AecVAebhAealAeZXAeQPAACYAeYjAeXZAeWbAeVnAACWAACSAACQAACAAABIAACOAACUAABuAAB8AAAyAABkAiNLAgiJAflfAe6RAelVAABWAevXAeojAAC8AeqhAABYAeuHAetPAACqAAEAAADwAe5HAe4PAezdAABEAe1lAAFcAe3BAAA8AAFUAAECAAAAAfMVAe9dAABKAfJXAfGBAfBHAADoAfDhAABiAfFjAAC8AADwAfIhAABiAABaAfLhAABiAADMAfgHAfXdAfWBAfRPAAA8AfVXAfUjAAC8AAEAAAECAABeAffBAfcXAfbhAAE0AADQAfePAAA8AAECAABeAfkXAfjjAAC8AAD8AAAAAgDHAf2RAf1hAfqdAABgAfuPAftBAAA8AACEAfwVAABWAf0BAfzXAABYAAECAACEAAB6Af6dAf5hAABgAAB6AgCBAf9PAAA8AgBXAgAVAADoAAGKAAEKAACEAghhAgGdAABgAgORAgJVAABWAgNjAgMXAABYAAAAAACkAggBAgfVAgejAgTPAAEaAgdZAgcXAgbbAgalAgZnAACWAACSAACoAAF6AAEKAAGOAACkAAGKAABkAABcAhWPAhBfAgwVAgnhAABiAgpXAABSAgvdAguHAgtRAABEAAEEAAAEAAEgAg8HAg1dAg0RAABEAAD-Ag7BAg6hAg5jAAEaAAEYAAEgAAB0AhAjAg_XAAC8AAAAAAD8AhJHAhIdAhHhAhGBAAE6AAB0AAB6AABsAhVhAhUdAhRVAhQBAhPjAAEaAACkAAAyAhTjAAEaAACkAABsAABcAiMBAhnfAhiVAhbhAABiAhhdAhgXAhfjAAC8AAEGAAAGAACGAhmXAhljAAC8AAEAAAECAiLdAhyHAhtRAhsjAAD2AABIAhxXAhwjAAD2AABIAABMAiKhAiDVAh2RAADQAiCXAiBZAiAjAh_bAh-lAh9nAACWAACSAACoAAC2AABIAAC4AABMAiJjAiIRAiHXAADMAAAAAADCAABIAABcAABsAAAaAAAWA20FAubNAmADAiTLAAAWAj_JAjMPAiXBAAAaAi9fAiadAABsAi0HAidhAABcAilVAigjAABIAiiRAADCAikXAAAAAADMAizRAioXAABMAiqZAAC4AisjAABIAiubAAC2AiwlAACoAiynAACSAACWAADQAi6RAi3XAABMAi5jAABIAAD2Ai8jAABIAAD2AjDVAjAXAAECAjCjAAEAAAC8AjLhAjGdAACGAjIXAAAGAjKjAAEGAAC8AABiAjifAjbHAjQhAABcAjSdAABsAjWVAjVjAACkAAEaAjYBAAAyAjajAACkAAEaAjddAABsAjfhAAB6AjhBAAB0AAE6Aj0VAjpHAjmjAAD8AjoXAAAAAAC8AjxdAjsBAAB0AjuhAAEgAjwjAAEYAAEaAjzRAAD-AABEAj-hAj9XAj4dAAEgAj6HAAAEAj8RAAEEAABEAABSAABiAk9fAkgHAkDhAABcAkfdAkYRAkHBAABkAkJVAAGKAkLjAACkAkXPAkOZAAGOAkQXAAEKAkSbAAF6AkUlAACoAkWnAACSAACWAAEaAkeVAkbjAACkAkdXAAAAAABYAABWAABgAkuRAkrdAkkBAACEAkqPAknXAAEKAkpVAAGKAADoAAA8AkthAAB6AABgAkwhAAB6Ak8dAk5PAk4VAk1BAACEAk3XAAECAABYAABWAk7BAACEAAA8AABgAlpRAlYVAlFHAlCXAAAAAlEjAAD8AAC8AlPdAlIBAABeAlMXAlLPAAECAAA8AlOhAADQAAE0AlRBAABeAlXPAlUXAAECAlWjAAEAAAC8AAA8AlodAldXAlchAADMAABiAlhBAlghAABaAABiAlnHAlmhAlljAADwAAC8AABiAADoAABKAl_VAl2XAltHAAAAAlvPAAECAl1dAl0lAlzBAAFUAAA8AAFcAABEAl-jAl9hAl6HAADwAl8PAAEAAACqAABYAAC8AABWApMfAn9HAm0BAmFdAABkAmHJAAAyAmlLAmcRAmLVAAB8AmNhAABuAmPlAACUAmRXAACOAmbPAmUjAABIAmWZAACAAmYbAACQAmanAACSAACWAACYAmiXAmfhAAA0AmhVAADEAADQAmkjAACkAADiAmtRAmojAACkAmshAmrVAAEUAADuAABgAmzhAmwjAACkAmyXAADyAADiAABgAnkLAnhdAm4JAABsAnURAnDXAm8hAAA0Am-VAAB-AnAjAACkAnCPAAEKAAF8AnFVAAB-AnTPAnIjAABIAnKbAAF6AnMlAACUAnOZAAF4AnQhAABuAnSnAACSAACWAAA-AnaXAnXhAAA0AnZVAADEAABeAngPAndjAABIAnfhAABuAADOAACqAnjhAABuAABaAn8JAnndAABsAn1RAnyPAnrjAABIAntXAABMAnxVAnwhAAGCAABaAAFWAn0jAACkAAFwAn7hAn4jAACkAn6XAADyAADiAABaAAAQAoXJAoAdAABsAoCBAAB0AoMRAoHLAoGhAABuAABaAoLPAoKjAABIAAD2AABQAoWhAoVVAoQLAABuAoUPAoTjAABIAAD2AABQAABeAABaAo3LAokPAofVAochAABuAoejAABIAAEkAohhAABuAojjAABIAAEiAo2BAotRAooVAAB8AoqhAABuAosdAACEAADIAovhAABuAo1XAo0VAozdAACEAADIAADCAAAEAAA8ApLBApERAo7dAACEApDhAo-VAAEUApCjApBPAABIAABQAADuAABgApKPApHdAACEApJjAABIAAD0AABQAAAQArwBAqPHApQJAAAyApqRApdLApUXAACOApWVAAB8ApclApZbAAA2ApbnAACMAACaAACiApjdApgXAACOApijAAD2AAC8AppVApmXAACOApojAAFsAAC8AABKAqALAp5XApyPApvVAABSApxhAAA0AABiAp0VAADEAp4dAp3hAAA0AABiAABEAp_PAp-dAp9jAAD2AAC8AABEAACqAqOdAqNlAqGXAqFhAAF0AAFiAqMPAqLhAqKjAAD2AAC8AABYAACqAAFcAABEAqRJAAB0Aq7LAqeRAqVVAAB8AqdXAqchAqbbAqalAACCAACiAAC-AABiAAACAqqPAqlVAqiXAABSAqkjAAC6AAC8AqphAqoXAADAAAACAABiAq6VAq5XAq4ZAq3hAq2bAq1jAq0lAqznAACWAAC0AACyAACwAAC2AADGAAC4AACqAADCArbRArKdArFVArAhAADQArEXArDjAADiAAEkAAAEArJXArIhAADMAABiAAACAraVArZhArYXArXZArWbArVjArUlArTnAACWAAFGAADsAAD0AAFKAAFIAAFMAABgAABKArvdAruPArtVArsXArrbArqZArphArojArnlArmnAACWAAFYAAFcAAFgAAFiAAAqAAFaAAFeAABWAABQAABEAtmdAs7RAsQXAsDJAr6LAr3hAABYAr5VAABWAABiAr8PAABMAr-hAADMAsCHAsBjAADiAAEaAABQAsNVAsMLAsHhAADMAsJHAADEAsLPAABSAAA8AAAQAsPhAADMAABiAsmVAsdJAsULAABWAscjAsXPAABGAsbHAsanAAEmAACaAABQAAC8AsjHAsiLAshjAAGGAAC8AAAQAslhAADQAAAEAs6HAsxJAswlAsrLAADsAsvPAsujAABGAAC8AABSAACiAs5lAs4LAs3PAs2nAACMAACaAAA-AAAQAACiAAACAtTJAtSVAtBLAtAhAABgAABwAtLXAtGPAtFhAACYAABwAtKHAtJnAAEmAAFyAABQAtRhAtQPAtPjAABGAAC8AABUAABwAABeAtlLAtePAtdVAtYXAABSAtchAtbjAAC6AAC8AABwAABeAtkHAtjVAtiXAADEAACqAABeAAA8AAAQAt8LAt7VAt6RAtxXAtsPAABSAtuHAADEAtwJAABWAAA8At5jAt0JAABWAt2HAAGGAt4PAAC6AAA8AAC8AABEAAByAuaJAuZRAuGPAuFVAuCXAABMAuEjAAEIAAC8AAByAuYVAuXjAuWlAuVHAuUXAuTZAuSbAuRhAuQnAACWAAFoAABaAAFkAAFmAAFqAABQAAFUAAFwAAByAABEAAAQAzTHAvODAuzPAuwVAuhXAAAAAujjAAD8AuvfAuqdAunJAACgAupRAAGKAABOAuuRAutJAADCAAEeAADiAAC8AuyLAAAoAAAcAu7fAu4VAu3XAAAAAAEsAu6jAACkAAF2Au_VAu-XAAAAAAEsAvNLAvGJAvFjAvEhAADwAABiAABIAvMRAvLjAvKhAADwAABiAABIAABOAAAcAwgBAvzfAvSdAACEAvoJAvVPAAAaAvhLAvaRAvZXAACOAAEsAvgXAvdhAADyAvfVAADoAADQAAEsAvnXAvkRAACOAvmjAACkAADSAAEsAvyRAvvVAvsXAACOAvujAACkAAEeAvxjAACkAAEcAABOAwPJAv2PAAAaAwCLAwBXAv6RAACOAwAdAv9hAABgAv_VAADoAABiAABEAAEsAwOVAwNXAwGRAACOAwMdAwLZAwKhAAF0AABuAAAeAABEAAEsAAAcAwfRAwedAwTXAACOAwdPAwYLAwXjAAD2AAC8AwcVAwbjAAD2AAC8AAAcAAEsAABsAABOAyMfAxXPAxIRAwvdAwmJAACgAwoXAAEKAwuLAwthAwsVAADQAAF-AAGAAAAQAw9JAw4LAwzXAACqAw1jAACkAw3VAABWAAFWAw6XAACqAw8jAACkAAGEAxHLAxGVAxBXAABSAxFhAxEjAACkAAEeAABaAAF-AAAQAxWLAxNdAxMJAACgAABOAxVhAxQjAACkAxUVAxTXAABSAADiAABeAABaAAAYAx7JAxwLAxnRAxidAxhXAxehAABYAxgbAAF6AAEuAAEsAxkVAABWAxmjAACkAAFWAxtdAxqhAABgAxsjAACkAADmAxvjAACkAADSAxyjAACkAx6dAx5VAx4RAx3hAADQAAEaAAAYAAAcAAFwAyLXAyKRAyHdAyAjAACkAyGVAyDhAADMAyFbAAF6AAEuAAF2AyJjAACkAABGAABOAAEsAy-LAyjJAyeRAybdAyWXAyThAABYAyVVAABWAABiAyYVAABWAyalAADsAACiAydVAABWAAByAyidAyhhAABgAABwAABEAyvPAyudAytRAysVAypXAABSAyrhAADQAAGAAAF-AABOAABsAy9RAy8VAy7XAy6dAy5bAy2hAADMAy4jAADiAABIAAEuAABsAAEsAAF-AABOAzSdAzRRAzKPAzJVAzGXAzFhAADMAABuAzIhAADQAABuAAAcAzQVAzPXAzOhAADMAABuAAEsAAAcAAAYAAEwA1jDAzyPAzXLAAAoAzxVAzmfAzfdAzcRAAGKAzeJAACgAABOAzjJAziXAAECAADkAzlhAAB6AABgAzqJAzpXAAECAADkAzwdAzvRAzuXAAECAADkAABOAABsAAAcA00LA0ZJA0CdAz3fAAFuA0BXAz-RAz7hAABYAz9VAABWAABiA0ABAAAQAAAkAADkA0SRA0FBAAAQA0RfA0QbA0JVAABWA0PjA0OXA0NhAABYAAFEAADkAAD2AADaAABkA0YfA0XXA0WBAAAQAAAkAADkAABEA0zRA0mdA0lBA0efAACEA0kXA0hVAABeA0jhAABaAABiAADkAAAyA0yBA0xfA0qVAABeA0wjA0vXA0uhAAB6AAEOAADkAABGAABsAAAyAABOA1iVA1JRA1AfA05dAAGKA07hAAB6A0_XA0-BAABeAAE6AAA0A1IXA1FdA1EhAADMAABuA1HBAABeAABkAADkA1hJA1WfA1NhAAB6A1VXA1UdA1TbA1SBAACEAAAkAADaAAFSAAA0A1gdA1fXA1ebA1dlA1cBAAFUAAAkAACUAADaAADkAABEAABOAAAcA2zLA2yVA2PJA1oRAABWA16dA1vPA1shAABgA1uBAAAaAAAkA15XA14bA1zhAABgA13BA12fAACEAABcAAAkAADaAADkA2OBA2NXA1-PAAAaA2MbA2LfA2KhA2JZA2IjA2HlA2GnAACWAADeAADgAADSAADcAADqAABEAADaAADkAAAkA2ZPA2UdA2TXAABSAADkA2YBA2XXAABSAADkAAAyA2xRA2mdA2lXA2kbA2fhAADMA2jBA2ifAACEAABcAAAyAADaAADkA2wBA2vXA2ubA2tfA2shAAEUAADIAABsAADaAADkAAAyAABOAABoAABmA-UDA5LHA4KPA25LAABQA3PJA28BAAA8A3ORA2_VAADCA3NNA3GfA3DdAABsA3FhAABcAAEoA3IXAABMA3MdA3LhAADIAABiAACEAAAcAAAgA33VA3mRA3TBAABeA3dhA3WXAAACA3afA3ZNAABcAAB0A3cdAADQAACEA3hfA3gXAAACAAGMA3ldA3kXAAACAAGMAABgA3wfA3vNA3qhAABcA3udA3tBAABkAAAgAABgAABOA32dA31BA30hAABaAAFiAAAgAABEA4JRA4CdA4BBA38hAABaA4AfA3_NAABkAAAcAABiAAGIA4IfA4HNA4GhAABcAABgAAAcAABKAABWA40LA4dJA4ONAABmA4cXA4RRAAFeA4XdA4UVAAACA4WjAAD0AAEMA4ZVAAACA4bhAAAEAADQAACeA4fNAABmA4zRA4kVA4jXAAACAACeA4udA4tXA4sBA4phAAAEA4rjAADiAAEMAAAaAACeA4yjA4xhAAEkAAEOAABGAABOA5KVA45RA44XAAACAACeA5JJA5CdA4_NA4-BAAAyAAAgA5BbAAC-AADWA5GNA5FXAAACAACeA5IXAAACAACeAADKAAE4A8NBA8MXA63PA5sRA5RJAACqA5TLAABUA5fdA5WVAABeA5eNA5ZhAABaA5dfA5cjAABIAABAAABiAAAcA5pNA5mfA5jVAABeA5ljAABIAABAA5oVAABeAABKA5rVAABeAAAcA6ILA53dA5wJAAAQA52NA5zfAAEwA51jAAFwAACkAABOA5_NA5-fA57VAABSA59hAABuAADQAABEA6BVAABSA6HfA6GjA6FJAAAQAABOAABAAABEA6sNA6ZJA6SdA6NVAAAIA6PfAABsA6RhAAAKAABiA6UVAAAIA6YfA6XjAABIAABAAABEA6nfA6kdA6djAABIA6jVA6iZA6hhAABaAAEyAAAqAABAA6mjAABIAAD6A6rdA6qlAAFUAAFcAABEA6ydA6xVA6wJAAA-AABOAAAcA62JA61VAAA-AAAcAABOA7JRA66VAABeA7ILA7HjA7GbA6_dAADiA7BJAAAQA7FfA7EhAADOAAEqAACgAACmAABAAAE4A7ldA7kJA7NLAAAQA7XNA7WVA7VbA7SfAABsA7UjAAFWAACkAACmAAE4A7jbA7iVA7hZA7cjAAFWA7gfA7fhAABaAAEaAABIAAAeAAAcAACmAADKA8LJA7oLAAAQA76NA75fA74VA73bA72ZA71hA70jA7zlA7ynAACWAADUAAFOAAD6AAFQAAFAAACmAAE4AABEA8KbA8JVA8IfA8HnA8GhA8FZA8EjA8DlAACWAAFOAADSAAAeAAFQAADUAABEAAAcAACmAADKAAA4A9fNA9eRA8zPA8yXA8TJAABMA8lLA8efA8XhAABuA8ZVAABSA8ddA8cjAABIAABAAAEoA8gVAABSA8kdA8jhAADAAABiAACEA8tdA8ojAADiA8sVA8rhAADMAAE2AABAA8xfA8wjAABIAAD2AACEAAA4A9dXA9IdA9HJA8-LA85fAABsA87VAABWA89hAABYAABiA9GVA9BhAADMA9FbA9EjAADiAAEaAACmAAE4AAAaA9cJA9TLA9SfA9NVAABWA9RbA9QhAABYAAEoAACmAACEA9bVA9afA9ZbA9YhAAGCAAE6AACmAACEAAE4AAAaAAA4AAAgA-TRA-SXA-RJA90LA9rdA9qbA9nVAABWA9pjAADiAABAAACmA9zbA9uVAABWA9yjA9xhAABYAAEoAABAAACmA92PAACqA-QVA-PbA-CdA97hAADMA-BfA-AZA9_jAADiAAEaAAAeAABuA-OfA-NZA-MhA-LlA-KjA-JnAACWAAE-AAD2AAE8AAE6AAAeAABkAACmAAAcAAAyAAA4AAAgBBqHBA1PBAANA_LfA-sLA-bhAABuA-jdA-eJAABsA-iVA-hXAABSAACKAAB2A-rRA-qVA-nJAABWA-pXAABSAACKAAB2AAB4A-6JA-vBAAAyA-5RA-ydAABsA-4VA-1XAABMA-3hAAGCAABaAAB2AAAgA_KRA-_dA--BAABkAAAQA_JBA_IVA_DXAAEQA_HhA_GjAABIAAESAABgAAB2AAAQAAD4A_vdA_aJA_ZhA_QLAABgA_WRA_TXAABMA_VVAADQAAB2A_YBAAAyAAAgAAB6A_kLA_jhA_eXAAA0A_ilA_hjAAEaAAC8AACoAAB6A_uRA_tVA_qXA_phAADMAAB6A_shAADQAAB6AAB2AAD4A__RA_0JA_zBAAAyAACEA_-LA_9VA_4XAABSA_8lA_7jAAC6AAC8AACoAAB2AAFuAABEBAaJBAZLBASRBAFXAACqBARhBAIdAABgBAMfBALVAABWAAB2BAQlBAPBAAA8AACEAACoAACKBAWdBAVBAAA8AAAgBAYBAAA8AAAgAAAWBA0LBAndBAmBBAfhAAE6BAlfBAkXBAjVAABSAAB2AACKAAB6AAB0BAzVBAyRBAxfBAsXAABSBAwhBAvjAAEaAAEeAACKAABsAABOAAB2AAAWBBpLBBGJBBFVBBEXBA7RAABWBBBdBA-NAADEBBABAADoAAAgBBDBAADoAAAgAACeAAB2BBWNBBPfBBOVBBNRBBMXAADEAACeAADKAAB2BBVRBBUVBBTXAADEAACeAAB2AADKBBoRBBhdBBgXBBfVBBebBBdBAAEQAAAaAADWAAB2AACeBBnVBBmXBBlBAAEQAAAaAACeAAB2AABOAAAoBEaVBDXNBCqPBCRfBB0LBBxhAABuBBzXAABSAAAEBCEJBB5RBB4XAABMAAA4BB7dAABsBCDBBCChBCBZBCAjAABIAAD6AACIAAB4AAAgBCQRBCLhBCIdAADQBCKjAABIAAD0BCPXBCOjAABIAADwAAAEAAD4BCdRBCcXBCVJAABMBCZdBCYhAADMAAB6BCbLAABSAAFuAAA4BCpdBCohBCjLBCiXAABSAAA4BCnJBCmXAACYAAA4AAD4AAB6AABEBDCRBC3hBC2LBCvfAABuBC1bBCyJAABWBC0dAADQAACgAACmAAAoBDBXBDALBC_fBC8dAAB-BC-JAABWAACGAAB6AAAoAAAEBDWJBDPdBDOXBDNLBDMbBDJfAABsBDLhAABgAAB6AACmAAAoAAA4BDVhBDUfBDTLAABuAAAoAABEAAB4AADKBEZLBEYXBD3RBDcJAABWBDkdBDjbBDghAADMBDijAADiAADwAACmBD2BBD1bBD0hBDzfBDyZBDrPAABSBDxjBDwlBDvnAACWAAEmAAEWAABGAACIAABsAAEgAACmAAAyBEDdBECbBEBJBD8hAABgBEAfBD_jAADuAADwAABcAABOAACmBEXBBEGPAABSBEWJBEVbBEUfBEThBESZBERjBEQlBEPnAACWAADUAADYAADSAACIAAB4AABEAACmAABOAAAgAAA4AAAWAAB2"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 4, 7), (1, 4, 8), (2, 5, 9), (2, 5, 10), (2, 6, 9), (2, 6, 10), (3, 4, 7), (3, 4, 8), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10651
