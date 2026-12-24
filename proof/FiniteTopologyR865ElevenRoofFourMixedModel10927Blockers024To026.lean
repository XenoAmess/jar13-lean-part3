module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[3270, 35974, 166022, 198726, 101382, 231430, 133132, 3084, 12300, 3129, 133177, 12345, 68693, 12486, 77894, 83, 12512, 77920, 202, 68704, 9228, 172, 848, 3221, 102, 12437, 110598, 771, 163936, 53, 1542, 4614, 1632, 1285, 147461, 49920, 196704, 133344, 133728, 565382, 32906, 630790, 98314, 532492, 100864, 153, 1328, 147504, 1379, 147555, 3178, 32915, 3337, 149513, 36227, 3472, 869, 3594, 196620, 2512, 263225, 1052729, 1587, 133381, 163925, 166224, 3232, 163980, 49155, 82000, 81929, 263328, 280832, 84224, 2313, 278537, 101427, 82752, 101635, 969, 197445, 52490, 2752, 281168, 2649, 65644, 33680, 82021, 2533, 393228, 1572876, 822, 84997, 49206, 426118, 12394, 1052778, 4400, 532586, 1572970, 49232, 1366, 82085, 263632, 2668, 1085574, 34198, 50438, 1513, 148736, 65625, 147625, 32934, 149193, 133280, 1740, 393365, 133946, 83525, 263872, 81987, 532640, 922, 329280, 533306, 2570, 328774, 50693, 49289, 49253, 393376, 49317, 296576, 393273, 1981440, 540720, 1064969, 4659, 8714, 1065020, 278588, 53808, 57916, 196768, 197434, 1065738, 279306, 82064, 33673, 66377, 65610, 2448, 133683, 2707, 35203, 150019, 84483, 263827, 9376, 148995, 361984, 165376, 50736, 147612, 263690, 1706, 149146, 263568, 99132, 394134, 2364, 133638, 100611, 133269, 2469, 33701, 99081, 4357, 540677, 8457, 82854, 263433, 281142, 2726, 85040, 263619, 541446, 148230, 8508, 279600, 52745, 165200]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 21) fixedMasks 13 0 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 7 (.leaf 21) (.pivot 4 (.leaf 29) (.pivot 8 (.pivot 14 (.pivot 11 (.leaf 74) (.pivot 6 (.pivot 16 (.leaf 70) (.pivot 1 (.leaf 24) (.pivot 10 (.leaf 33) (.pivot 15 (.leaf 129) (.pivot 9 (.leaf 56) (.leaf 44)))))) (.pivot 9 (.pivot 1 (.leaf 27) (.pivot 10 (.leaf 33) (.pivot 13 (.leaf 179) (.pivot 17 (.leaf 34) (.pivot 19 (.leaf 178) (.pivot 15 (.leaf 35) (.pivot 12 (.leaf 177) (.pivot 18 (.leaf 75) (.pivot 20 (.leaf 136) (.leaf 134)))))))))) (.leaf 82)))) (.pivot 6 (.pivot 16 (.leaf 85) (.leaf 147)) (.pivot 11 (.leaf 74) (.pivot 9 (.pivot 16 (.pivot 1 (.leaf 27) (.pivot 10 (.leaf 33) (.pivot 13 (.leaf 179) (.pivot 15 (.leaf 176) (.leaf 100))))) (.leaf 69)) (.leaf 82))))) (.pivot 6 (.pivot 14 (.pivot 16 (.leaf 70) (.pivot 11 (.pivot 17 (.leaf 6) (.pivot 1 (.leaf 24) (.pivot 10 (.leaf 7) (.pivot 9 (.leaf 104) (.pivot 15 (.leaf 129) (.leaf 86)))))) (.leaf 151))) (.pivot 16 (.leaf 85) (.leaf 147))) (.pivot 14 (.pivot 11 (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 6) (.pivot 1 (.leaf 125) (.pivot 18 (.leaf 75) (.leaf 103))))) (.leaf 22)) (.leaf 59)) (.pivot 11 (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 6) (.leaf 109))) (.leaf 22)) (.leaf 59))))))) (.pivot 14 (.pivot 17 (.leaf 34) (.pivot 7 (.pivot 8 (.pivot 9 (.pivot 1 (.leaf 27) (.pivot 6 (.leaf 79) (.pivot 15 (.leaf 35) (.leaf 28)))) (.pivot 10 (.leaf 33) (.pivot 6 (.pivot 15 (.leaf 128) (.leaf 161)) (.leaf 32)))) (.pivot 6 (.pivot 1 (.leaf 18) (.pivot 4 (.leaf 45) (.pivot 10 (.pivot 9 (.leaf 115) (.pivot 13 (.leaf 20) (.pivot 11 (.leaf 7) (.pivot 15 (.leaf 128) (.pivot 16 (.leaf 70) (.leaf 44)))))) (.leaf 46)))) (.pivot 15 (.leaf 128) (.leaf 28)))) (.pivot 10 (.pivot 11 (.leaf 7) (.leaf 114)) (.pivot 6 (.pivot 16 (.leaf 70) (.leaf 143)) (.pivot 11 (.pivot 8 (.leaf 74) (.pivot 18 (.leaf 75) (.leaf 71))) (.leaf 37)))))) (.pivot 8 (.pivot 10 (.leaf 33) (.pivot 7 (.pivot 4 (.leaf 45) (.pivot 9 (.pivot 1 (.leaf 27) (.pivot 17 (.pivot 11 (.leaf 6) (.pivot 16 (.leaf 58) (.leaf 184))) (.leaf 47))) (.pivot 15 (.pivot 17 (.leaf 67) (.leaf 47)) (.leaf 162)))) (.pivot 17 (.pivot 11 (.leaf 6) (.leaf 66)) (.pivot 6 (.pivot 4 (.pivot 9 (.leaf 22) (.pivot 13 (.leaf 179) (.leaf 158))) (.leaf 47)) (.pivot 11 (.leaf 74) (.leaf 37)))))) (.pivot 4 (.pivot 7 (.leaf 45) (.pivot 17 (.pivot 11 (.leaf 6) (.pivot 16 (.leaf 58) (.leaf 73))) (.pivot 10 (.pivot 11 (.leaf 7) (.leaf 114)) (.leaf 109)))) (.pivot 10 (.pivot 11 (.leaf 7) (.pivot 7 (.pivot 6 (.pivot 1 (.leaf 18) (.pivot 9 (.leaf 115) (.pivot 15 (.pivot 17 (.leaf 67) (.leaf 47)) (.leaf 35)))) (.pivot 9 (.pivot 15 (.pivot 1 (.leaf 30) (.pivot 17 (.leaf 67) (.leaf 47))) (.leaf 100)) (.leaf 22))) (.leaf 151))) (.leaf 46)))))) 13 0 (by decide +kernel)
theorem forces_000238 : MaskForcesClause (m := 21) fixedMasks 12 1 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 5 (.pivot 7 (.leaf 21) (.pivot 6 (.leaf 24) (.pivot 9 (.pivot 4 (.pivot 8 (.leaf 91) (.pivot 14 (.pivot 10 (.leaf 30) (.pivot 17 (.leaf 47) (.pivot 15 (.leaf 93) (.pivot 13 (.leaf 138) (.pivot 11 (.leaf 125) (.pivot 19 (.leaf 135) (.pivot 12 (.leaf 31) (.pivot 18 (.leaf 140) (.pivot 20 (.leaf 139) (.leaf 134)))))))))) (.pivot 11 (.leaf 125) (.pivot 10 (.leaf 30) (.pivot 13 (.leaf 138) (.pivot 17 (.pivot 16 (.leaf 58) (.leaf 73)) (.leaf 109))))))) (.pivot 11 (.leaf 125) (.pivot 8 (.pivot 14 (.pivot 10 (.leaf 30) (.pivot 13 (.leaf 138) (.pivot 17 (.leaf 187) (.pivot 19 (.leaf 186) (.pivot 15 (.leaf 35) (.pivot 12 (.leaf 31) (.pivot 18 (.leaf 146) (.pivot 20 (.leaf 145) (.leaf 134))))))))) (.pivot 16 (.pivot 13 (.leaf 138) (.pivot 15 (.leaf 42) (.leaf 100))) (.leaf 69))) (.leaf 59)))) (.pivot 4 (.pivot 14 (.pivot 10 (.pivot 11 (.leaf 7) (.leaf 82)) (.pivot 18 (.leaf 140) (.leaf 119))) (.pivot 8 (.pivot 10 (.leaf 46) (.pivot 11 (.leaf 170) (.leaf 82))) (.pivot 16 (.pivot 15 (.leaf 42) (.leaf 35)) (.leaf 77)))) (.pivot 8 (.pivot 11 (.pivot 10 (.leaf 7) (.pivot 16 (.pivot 15 (.leaf 42) (.pivot 17 (.leaf 6) (.leaf 161))) (.pivot 18 (.pivot 14 (.leaf 72) (.leaf 69)) (.leaf 119)))) (.leaf 82)) (.leaf 22)))))) (.pivot 7 (.pivot 9 (.pivot 10 (.leaf 30) (.pivot 17 (.pivot 11 (.leaf 6) (.pivot 15 (.leaf 40) (.pivot 14 (.pivot 8 (.leaf 187) (.pivot 4 (.leaf 163) (.leaf 46))) (.pivot 4 (.pivot 6 (.leaf 18) (.pivot 16 (.leaf 58) (.leaf 19))) (.pivot 16 (.leaf 58) (.leaf 184)))))) (.pivot 6 (.leaf 18) (.pivot 15 (.leaf 40) (.leaf 28))))) (.pivot 15 (.leaf 40) (.pivot 6 (.leaf 18) (.pivot 17 (.pivot 4 (.pivot 10 (.pivot 11 (.leaf 6) (.pivot 14 (.leaf 163) (.pivot 16 (.leaf 58) (.leaf 44)))) (.leaf 32)) (.pivot 14 (.pivot 10 (.pivot 11 (.leaf 6) (.pivot 8 (.leaf 109) (.leaf 22))) (.leaf 32)) (.leaf 100))) (.leaf 28))))) (.pivot 10 (.pivot 9 (.leaf 30) (.pivot 17 (.pivot 11 (.leaf 6) (.pivot 16 (.leaf 58) (.pivot 8 (.pivot 13 (.leaf 20) (.pivot 6 (.pivot 4 (.leaf 101) (.pivot 14 (.leaf 109) (.leaf 147))) (.leaf 82))) (.pivot 4 (.pivot 13 (.leaf 20) (.pivot 6 (.pivot 14 (.pivot 15 (.leaf 100) (.leaf 44)) (.leaf 73)) (.leaf 82))) (.leaf 151))))) (.pivot 6 (.pivot 16 (.leaf 150) (.leaf 143)) (.pivot 11 (.leaf 7) (.leaf 37))))) (.pivot 17 (.pivot 11 (.leaf 6) (.leaf 66)) (.pivot 6 (.pivot 16 (.leaf 150) (.leaf 143)) (.pivot 9 (.pivot 11 (.leaf 125) (.leaf 37)) (.leaf 32))))))) (.pivot 5 (.pivot 7 (.leaf 21) (.pivot 4 (.pivot 14 (.pivot 8 (.pivot 10 (.leaf 46) (.pivot 6 (.pivot 16 (.leaf 69) (.pivot 9 (.leaf 22) (.pivot 15 (.leaf 100) (.pivot 18 (.leaf 140) (.leaf 132))))) (.pivot 9 (.pivot 11 (.leaf 170) (.pivot 13 (.leaf 188) (.pivot 17 (.leaf 47) (.pivot 15 (.leaf 35) (.pivot 19 (.leaf 135) (.pivot 12 (.leaf 97) (.pivot 18 (.leaf 140) (.pivot 20 (.leaf 139) (.leaf 134))))))))) (.pivot 18 (.leaf 140) (.leaf 119))))) (.pivot 6 (.pivot 16 (.leaf 69) (.pivot 15 (.leaf 100) (.pivot 11 (.pivot 9 (.leaf 104) (.leaf 27)) (.leaf 154)))) (.pivot 10 (.pivot 11 (.leaf 7) (.pivot 9 (.pivot 15 (.leaf 162) (.leaf 154)) (.leaf 27))) (.pivot 18 (.leaf 140) (.leaf 185))))) (.pivot 8 (.pivot 6 (.pivot 11 (.leaf 170) (.pivot 9 (.leaf 22) (.pivot 17 (.pivot 16 (.leaf 36) (.leaf 156)) (.leaf 155)))) (.pivot 11 (.leaf 170) (.pivot 9 (.pivot 13 (.leaf 188) (.pivot 16 (.pivot 15 (.leaf 168) (.leaf 68)) (.leaf 120))) (.leaf 82)))) (.pivot 11 (.pivot 9 (.pivot 6 (.leaf 104) (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 6) (.leaf 109)))) (.leaf 27)) (.pivot 16 (.pivot 17 (.leaf 58) (.pivot 9 (.pivot 10 (.pivot 6 (.leaf 32) (.pivot 15 (.pivot 13 (.leaf 20) (.pivot 18 (.leaf 160) (.leaf 72))) (.leaf 68))) (.leaf 109)) (.leaf 27))) (.leaf 73))))) (.pivot 6 (.pivot 11 (.pivot 9 (.leaf 104) (.pivot 10 (.leaf 7) (.pivot 17 (.leaf 6) (.pivot 15 (.pivot 8 (.pivot 14 (.pivot 16 (.leaf 73) (.pivot 18 (.leaf 72) (.leaf 157))) (.leaf 159)) (.leaf 27)) (.leaf 51))))) (.pivot 8 (.pivot 16 (.leaf 85) (.pivot 9 (.pivot 15 (.pivot 10 (.leaf 32) (.pivot 14 (.leaf 35) (.leaf 147))) (.leaf 51)) (.leaf 153))) (.leaf 151))) (.leaf 15)))) (.pivot 17 (.pivot 10 (.pivot 11 (.leaf 6) (.pivot 9 (.pivot 15 (.leaf 161) (.pivot 14 (.pivot 7 (.pivot 6 (.leaf 115) (.pivot 4 (.leaf 163) (.leaf 15))) (.pivot 8 (.leaf 109) (.leaf 154))) (.leaf 68))) (.pivot 4 (.pivot 14 (.pivot 7 (.leaf 163) (.pivot 8 (.leaf 109) (.leaf 27))) (.pivot 16 (.leaf 58) (.leaf 156))) (.pivot 8 (.pivot 14 (.leaf 109) (.pivot 16 (.leaf 58) (.leaf 156))) (.leaf 27))))) (.pivot 4 (.pivot 7 (.pivot 14 (.leaf 163) (.pivot 8 (.pivot 11 (.leaf 6) (.pivot 16 (.leaf 58) (.pivot 6 (.pivot 9 (.leaf 22) (.leaf 156)) (.leaf 19)))) (.pivot 16 (.leaf 58) (.pivot 11 (.leaf 6) (.leaf 73))))) (.pivot 11 (.leaf 6) (.leaf 66))) (.pivot 7 (.pivot 9 (.pivot 6 (.pivot 11 (.leaf 6) (.pivot 8 (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 16 (.leaf 58) (.leaf 76))) (.pivot 15 (.leaf 67) (.leaf 68))) (.leaf 46))) (.leaf 15)) (.leaf 62)) (.pivot 8 (.pivot 9 (.pivot 14 (.pivot 11 (.leaf 6) (.leaf 66)) (.pivot 16 (.leaf 58) (.leaf 147))) (.leaf 62)) (.leaf 46))))) (.pivot 10 (.pivot 6 (.pivot 7 (.pivot 9 (.leaf 115) (.pivot 4 (.pivot 8 (.pivot 11 (.leaf 7) (.pivot 14 (.pivot 16 (.leaf 69) (.pivot 13 (.leaf 20) (.pivot 15 (.leaf 100) (.leaf 44)))) (.leaf 155))) (.leaf 27)) (.pivot 14 (.pivot 11 (.leaf 7) (.leaf 152)) (.leaf 47)))) (.pivot 11 (.leaf 7) (.leaf 114))) (.pivot 11 (.leaf 7) (.pivot 7 (.pivot 14 (.pivot 9 (.pivot 15 (.pivot 4 (.pivot 16 (.leaf 147) (.leaf 36)) (.leaf 15)) (.leaf 28)) (.leaf 38)) (.leaf 49)) (.leaf 37)))) (.pivot 7 (.pivot 4 (.pivot 6 (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 22) (.pivot 11 (.leaf 59) (.pivot 15 (.leaf 100) (.leaf 161)))) (.pivot 16 (.leaf 69) (.pivot 15 (.leaf 100) (.pivot 9 (.pivot 11 (.leaf 82) (.leaf 78)) (.leaf 27))))) (.pivot 9 (.pivot 8 (.leaf 22) (.leaf 109)) (.leaf 159))) (.pivot 9 (.pivot 14 (.pivot 16 (.leaf 147) (.leaf 36)) (.leaf 49)) (.leaf 32))) (.pivot 14 (.pivot 9 (.pivot 6 (.pivot 8 (.pivot 11 (.leaf 82) (.pivot 15 (.leaf 35) (.pivot 16 (.leaf 77) (.leaf 76)))) (.leaf 46)) (.leaf 15)) (.leaf 62)) (.leaf 47))) (.pivot 4 (.pivot 6 (.pivot 11 (.pivot 14 (.pivot 18 (.pivot 9 (.leaf 83) (.pivot 8 (.leaf 72) (.leaf 27))) (.leaf 71)) (.pivot 9 (.pivot 13 (.pivot 8 (.leaf 22) (.leaf 109)) (.leaf 158)) (.leaf 159))) (.leaf 66)) (.pivot 11 (.pivot 9 (.pivot 16 (.pivot 8 (.pivot 14 (.leaf 73) (.leaf 49)) (.leaf 48)) (.leaf 36)) (.leaf 32)) (.leaf 37))) (.pivot 9 (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 16 (.leaf 73) (.leaf 143)) (.leaf 66)) (.leaf 47)) (.leaf 46)) (.leaf 62)))))))) 12 1 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 21) fixedMasks 12 0 := by
  exact mask_tree_join 0 forces_000003 forces_000238
theorem forces_000809 : MaskForcesClause (m := 21) fixedMasks 11 4 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 8 (.leaf 27) (.pivot 4 (.pivot 5 (.pivot 14 (.pivot 6 (.leaf 15) (.pivot 10 (.leaf 62) (.pivot 7 (.leaf 45) (.pivot 11 (.leaf 125) (.pivot 12 (.leaf 137) (.pivot 17 (.leaf 47) (.pivot 15 (.leaf 68) (.pivot 13 (.leaf 138) (.pivot 18 (.leaf 75) (.pivot 19 (.leaf 135) (.pivot 20 (.leaf 136) (.leaf 134)))))))))))) (.pivot 11 (.leaf 125) (.pivot 10 (.leaf 62) (.pivot 6 (.leaf 15) (.pivot 7 (.leaf 45) (.pivot 12 (.leaf 137) (.pivot 17 (.pivot 18 (.leaf 133) (.leaf 72)) (.leaf 109)))))))) (.pivot 7 (.leaf 45) (.pivot 11 (.leaf 125) (.pivot 6 (.leaf 15) (.pivot 17 (.pivot 10 (.pivot 14 (.leaf 159) (.pivot 13 (.leaf 138) (.pivot 16 (.pivot 15 (.leaf 42) (.pivot 18 (.leaf 164) (.leaf 72))) (.leaf 73)))) (.leaf 66)) (.leaf 37)))))) (.pivot 14 (.pivot 11 (.leaf 125) (.pivot 7 (.pivot 5 (.pivot 6 (.leaf 18) (.pivot 15 (.leaf 40) (.pivot 17 (.leaf 111) (.leaf 65)))) (.pivot 15 (.leaf 40) (.pivot 6 (.leaf 18) (.pivot 17 (.pivot 10 (.leaf 159) (.leaf 46)) (.leaf 28))))) (.leaf 151))) (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 18) (.pivot 11 (.leaf 125) (.leaf 151))) (.pivot 7 (.pivot 10 (.leaf 165) (.pivot 15 (.leaf 40) (.leaf 100))) (.pivot 11 (.leaf 125) (.leaf 59)))) (.pivot 10 (.pivot 11 (.leaf 57) (.pivot 7 (.pivot 6 (.leaf 18) (.pivot 15 (.leaf 40) (.leaf 100))) (.leaf 151))) (.leaf 46)))))) (.pivot 6 (.pivot 5 (.pivot 7 (.leaf 18) (.pivot 4 (.leaf 15) (.pivot 16 (.leaf 150) (.pivot 8 (.pivot 14 (.pivot 10 (.leaf 48) (.pivot 15 (.leaf 68) (.pivot 18 (.leaf 75) (.leaf 132)))) (.leaf 147)) (.pivot 14 (.pivot 15 (.leaf 68) (.leaf 86)) (.leaf 147)))))) (.pivot 7 (.leaf 18) (.pivot 14 (.pivot 16 (.leaf 70) (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 52) (.pivot 17 (.leaf 109) (.leaf 114))) (.pivot 4 (.leaf 15) (.pivot 11 (.pivot 17 (.leaf 53) (.leaf 143)) (.leaf 151)))) (.pivot 18 (.leaf 75) (.leaf 71)))) (.pivot 4 (.leaf 15) (.pivot 8 (.pivot 10 (.pivot 16 (.leaf 150) (.leaf 147)) (.pivot 16 (.leaf 150) (.leaf 147))) (.pivot 10 (.pivot 16 (.leaf 150) (.leaf 147)) (.leaf 46))))))) (.pivot 14 (.pivot 7 (.pivot 15 (.leaf 40) (.pivot 5 (.pivot 4 (.leaf 45) (.pivot 17 (.leaf 111) (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 52) (.pivot 18 (.leaf 71) (.pivot 13 (.leaf 158) (.pivot 16 (.leaf 70) (.leaf 44))))) (.leaf 22)) (.leaf 161)))) (.pivot 8 (.pivot 11 (.leaf 74) (.pivot 16 (.leaf 70) (.leaf 44))) (.pivot 4 (.leaf 45) (.leaf 22))))) (.pivot 11 (.pivot 8 (.leaf 74) (.pivot 5 (.pivot 4 (.pivot 10 (.leaf 9) (.pivot 17 (.leaf 10) (.pivot 15 (.leaf 68) (.leaf 161)))) (.leaf 22)) (.pivot 10 (.pivot 17 (.leaf 53) (.pivot 16 (.leaf 70) (.leaf 36))) (.leaf 32)))) (.leaf 82))) (.pivot 4 (.pivot 5 (.pivot 7 (.leaf 45) (.pivot 8 (.pivot 10 (.leaf 46) (.pivot 11 (.leaf 74) (.leaf 82))) (.pivot 11 (.pivot 10 (.leaf 9) (.pivot 17 (.leaf 10) (.leaf 109))) (.leaf 82)))) (.pivot 7 (.leaf 45) (.pivot 10 (.pivot 11 (.pivot 8 (.leaf 52) (.pivot 16 (.pivot 15 (.leaf 42) (.leaf 35)) (.leaf 77))) (.leaf 82)) (.leaf 32)))) (.pivot 8 (.pivot 5 (.pivot 11 (.leaf 74) (.pivot 7 (.pivot 15 (.leaf 40) (.leaf 100)) (.leaf 82))) (.pivot 10 (.pivot 11 (.leaf 52) (.pivot 17 (.pivot 15 (.pivot 7 (.leaf 40) (.leaf 82)) (.leaf 100)) (.leaf 38))) (.leaf 32))) (.leaf 22)))))) 11 4 (by decide +kernel)
theorem forces_001086 : MaskForcesClause (m := 21) fixedMasks 9 6 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 5 (.pivot 4 (.leaf 45) (.pivot 10 (.pivot 6 (.pivot 9 (.leaf 32) (.pivot 11 (.leaf 66) (.pivot 17 (.pivot 14 (.leaf 111) (.pivot 8 (.leaf 108) (.pivot 16 (.leaf 36) (.leaf 73)))) (.leaf 171)))) (.pivot 14 (.pivot 11 (.leaf 66) (.pivot 17 (.leaf 111) (.pivot 15 (.leaf 128) (.pivot 16 (.leaf 70) (.leaf 3))))) (.pivot 8 (.pivot 11 (.leaf 52) (.pivot 16 (.pivot 18 (.leaf 71) (.pivot 9 (.pivot 15 (.leaf 148) (.leaf 100)) (.leaf 83))) (.leaf 69))) (.pivot 9 (.pivot 11 (.leaf 66) (.pivot 16 (.pivot 18 (.leaf 71) (.leaf 72)) (.leaf 69))) (.leaf 22))))) (.pivot 14 (.pivot 17 (.leaf 111) (.pivot 9 (.pivot 8 (.pivot 16 (.leaf 70) (.pivot 15 (.leaf 35) (.pivot 11 (.leaf 74) (.leaf 4)))) (.pivot 6 (.pivot 16 (.leaf 70) (.pivot 15 (.leaf 128) (.pivot 11 (.leaf 82) (.leaf 4)))) (.leaf 101))) (.leaf 30))) (.pivot 8 (.pivot 9 (.pivot 6 (.leaf 79) (.pivot 16 (.pivot 15 (.leaf 148) (.leaf 100)) (.leaf 69))) (.leaf 30)) (.pivot 6 (.pivot 17 (.pivot 11 (.leaf 37) (.pivot 16 (.leaf 36) (.leaf 73))) (.leaf 109)) (.leaf 101)))))) (.pivot 8 (.pivot 9 (.pivot 6 (.leaf 79) (.leaf 24)) (.pivot 11 (.leaf 74) (.pivot 14 (.pivot 16 (.leaf 70) (.pivot 6 (.pivot 15 (.leaf 128) (.leaf 44)) (.leaf 24))) (.pivot 4 (.leaf 45) (.pivot 6 (.pivot 10 (.pivot 15 (.pivot 17 (.pivot 18 (.leaf 181) (.leaf 182)) (.leaf 47)) (.leaf 93)) (.leaf 30)) (.leaf 24)))))) (.pivot 14 (.pivot 6 (.pivot 4 (.leaf 45) (.pivot 9 (.pivot 10 (.pivot 15 (.leaf 128) (.pivot 18 (.leaf 75) (.pivot 11 (.leaf 82) (.pivot 16 (.leaf 70) (.pivot 17 (.leaf 113) (.leaf 5)))))) (.leaf 46)) (.leaf 91))) (.leaf 24)) (.pivot 4 (.leaf 45) (.pivot 9 (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 18 (.leaf 119) (.pivot 11 (.leaf 82) (.leaf 72))) (.leaf 93)) (.leaf 24)) (.leaf 46)) (.leaf 91)))))) (.pivot 5 (.pivot 4 (.pivot 10 (.pivot 14 (.pivot 11 (.leaf 9) (.pivot 17 (.leaf 47) (.pivot 15 (.pivot 9 (.leaf 162) (.leaf 171)) (.leaf 2)))) (.pivot 8 (.leaf 46) (.pivot 11 (.leaf 9) (.pivot 9 (.pivot 16 (.pivot 6 (.leaf 32) (.pivot 18 (.leaf 60) (.leaf 72))) (.leaf 73)) (.pivot 17 (.pivot 6 (.pivot 16 (.leaf 36) (.leaf 73)) (.leaf 82)) (.leaf 171)))))) (.pivot 9 (.pivot 14 (.pivot 6 (.pivot 16 (.leaf 69) (.pivot 11 (.leaf 84) (.pivot 15 (.leaf 100) (.leaf 1)))) (.pivot 11 (.pivot 8 (.leaf 74) (.pivot 17 (.leaf 10) (.pivot 12 (.pivot 15 (.leaf 141) (.pivot 18 (.leaf 75) (.leaf 94))) (.pivot 16 (.leaf 70) (.pivot 13 (.pivot 18 (.leaf 75) (.leaf 126)) (.leaf 13)))))) (.leaf 0))) (.pivot 11 (.pivot 6 (.leaf 84) (.pivot 8 (.leaf 74) (.pivot 17 (.leaf 10) (.leaf 109)))) (.pivot 15 (.pivot 6 (.pivot 8 (.leaf 22) (.pivot 17 (.leaf 28) (.leaf 109))) (.leaf 0)) (.leaf 1)))) (.leaf 30))) (.pivot 8 (.pivot 11 (.leaf 74) (.pivot 15 (.pivot 9 (.pivot 16 (.leaf 176) (.pivot 14 (.leaf 35) (.leaf 147))) (.pivot 6 (.pivot 17 (.leaf 28) (.leaf 171)) (.leaf 82))) (.pivot 16 (.pivot 6 (.pivot 9 (.leaf 149) (.pivot 17 (.leaf 36) (.leaf 2))) (.pivot 10 (.pivot 14 (.leaf 70) (.leaf 100)) (.leaf 0))) (.pivot 10 (.pivot 17 (.pivot 14 (.leaf 109) (.leaf 147)) (.leaf 2)) (.leaf 1))))) (.pivot 6 (.pivot 15 (.pivot 9 (.pivot 10 (.leaf 32) (.pivot 11 (.pivot 17 (.leaf 28) (.pivot 14 (.pivot 16 (.leaf 44) (.pivot 18 (.leaf 75) (.leaf 167))) (.leaf 109))) (.leaf 55))) (.pivot 14 (.pivot 17 (.leaf 28) (.pivot 11 (.pivot 18 (.leaf 75) (.leaf 169)) (.leaf 151))) (.pivot 17 (.leaf 28) (.leaf 187)))) (.pivot 10 (.pivot 9 (.leaf 32) (.leaf 86)) (.leaf 106))) (.pivot 10 (.pivot 14 (.pivot 11 (.pivot 9 (.pivot 15 (.leaf 190) (.pivot 13 (.pivot 17 (.leaf 53) (.pivot 18 (.leaf 75) (.leaf 94))) (.pivot 12 (.pivot 16 (.leaf 70) (.pivot 19 (.pivot 17 (.leaf 53) (.pivot 18 (.leaf 75) (.leaf 94))) (.leaf 39))) (.leaf 13)))) (.leaf 22)) (.leaf 59)) (.pivot 9 (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 44) (.leaf 69)) (.leaf 100)) (.leaf 59)) (.leaf 22))) (.leaf 101))))) (.pivot 11 (.pivot 8 (.leaf 74) (.pivot 14 (.pivot 6 (.pivot 4 (.pivot 16 (.leaf 69) (.pivot 15 (.leaf 100) (.leaf 112))) (.pivot 10 (.pivot 9 (.pivot 15 (.leaf 190) (.leaf 112)) (.leaf 91)) (.leaf 46))) (.leaf 24)) (.pivot 4 (.pivot 9 (.pivot 6 (.leaf 84) (.leaf 24)) (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 16 (.leaf 110) (.leaf 180)) (.leaf 35)) (.leaf 24)) (.leaf 30))) (.pivot 10 (.pivot 9 (.pivot 15 (.pivot 16 (.leaf 44) (.leaf 147)) (.leaf 93)) (.leaf 91)) (.leaf 46))))) (.pivot 10 (.pivot 17 (.pivot 9 (.pivot 8 (.pivot 15 (.leaf 161) (.leaf 112)) (.pivot 14 (.pivot 6 (.pivot 15 (.leaf 161) (.leaf 112)) (.leaf 24)) (.pivot 4 (.pivot 15 (.leaf 161) (.leaf 112)) (.leaf 151)))) (.leaf 183)) (.leaf 114)) (.leaf 66))))) 9 6 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000238
#print axioms forces_000002
#print axioms forces_000809
#print axioms forces_001086

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000808 : MaskForcesClause (m := 21) fixedMasks 9 4 := by
  exact mask_tree_join 1 forces_000809 forces_001086
theorem forces_001483 : MaskForcesClause (m := 21) fixedMasks 8 5 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 18) (.pivot 4 (.pivot 14 (.pivot 9 (.pivot 8 (.leaf 22) (.pivot 10 (.leaf 32) (.leaf 33))) (.pivot 16 (.leaf 69) (.pivot 10 (.pivot 8 (.leaf 46) (.pivot 11 (.leaf 50) (.pivot 15 (.leaf 100) (.leaf 44)))) (.pivot 15 (.leaf 100) (.pivot 8 (.pivot 18 (.pivot 11 (.leaf 72) (.leaf 44)) (.leaf 132)) (.leaf 33)))))) (.pivot 8 (.pivot 9 (.leaf 22) (.pivot 10 (.leaf 46) (.pivot 15 (.pivot 16 (.leaf 42) (.pivot 17 (.leaf 28) (.leaf 34))) (.leaf 127)))) (.pivot 10 (.pivot 9 (.leaf 32) (.pivot 16 (.leaf 150) (.pivot 11 (.leaf 50) (.leaf 73)))) (.leaf 33)))) (.pivot 11 (.pivot 9 (.leaf 125) (.pivot 16 (.leaf 150) (.pivot 10 (.leaf 50) (.pivot 8 (.pivot 14 (.pivot 18 (.leaf 72) (.pivot 15 (.pivot 17 (.leaf 28) (.leaf 116)) (.leaf 132))) (.leaf 147)) (.leaf 33))))) (.pivot 8 (.pivot 16 (.leaf 150) (.pivot 14 (.pivot 9 (.pivot 10 (.leaf 32) (.leaf 23)) (.pivot 17 (.pivot 10 (.leaf 109) (.leaf 23)) (.leaf 173))) (.leaf 147))) (.leaf 151))))) (.pivot 9 (.pivot 10 (.pivot 7 (.leaf 165) (.pivot 4 (.pivot 14 (.pivot 8 (.leaf 46) (.pivot 11 (.leaf 57) (.pivot 15 (.leaf 162) (.pivot 17 (.leaf 47) (.leaf 63))))) (.pivot 8 (.leaf 46) (.pivot 11 (.leaf 57) (.pivot 17 (.pivot 18 (.leaf 164) (.leaf 72)) (.leaf 34))))) (.pivot 11 (.leaf 57) (.pivot 8 (.pivot 14 (.pivot 17 (.leaf 109) (.leaf 173)) (.pivot 17 (.pivot 15 (.leaf 161) (.leaf 100)) (.leaf 34))) (.leaf 59))))) (.pivot 8 (.pivot 4 (.pivot 14 (.pivot 7 (.leaf 122) (.pivot 11 (.leaf 125) (.pivot 15 (.leaf 35) (.pivot 13 (.leaf 138) (.pivot 17 (.leaf 47) (.pivot 12 (.leaf 97) (.pivot 18 (.leaf 146) (.pivot 19 (.leaf 135) (.pivot 20 (.leaf 145) (.leaf 134)))))))))) (.pivot 7 (.leaf 122) (.pivot 11 (.leaf 125) (.pivot 16 (.pivot 17 (.leaf 144) (.leaf 34)) (.leaf 92))))) (.pivot 14 (.pivot 11 (.leaf 125) (.pivot 7 (.pivot 15 (.leaf 35) (.pivot 17 (.pivot 16 (.leaf 143) (.leaf 12)) (.leaf 64))) (.leaf 23))) (.pivot 16 (.pivot 15 (.leaf 42) (.leaf 100)) (.leaf 69)))) (.leaf 33))) (.pivot 7 (.pivot 10 (.pivot 8 (.pivot 4 (.leaf 46) (.pivot 14 (.pivot 11 (.leaf 66) (.pivot 15 (.leaf 40) (.pivot 17 (.leaf 109) (.leaf 64)))) (.pivot 15 (.leaf 40) (.leaf 100)))) (.pivot 14 (.pivot 4 (.pivot 17 (.leaf 47) (.pivot 16 (.leaf 147) (.leaf 80))) (.leaf 22)) (.pivot 17 (.pivot 16 (.leaf 143) (.leaf 77)) (.leaf 34)))) (.pivot 14 (.pivot 8 (.pivot 16 (.pivot 17 (.leaf 143) (.pivot 15 (.leaf 40) (.leaf 161))) (.pivot 4 (.pivot 11 (.leaf 151) (.pivot 15 (.leaf 40) (.leaf 44))) (.pivot 15 (.leaf 40) (.pivot 11 (.pivot 17 (.leaf 114) (.leaf 64)) (.leaf 12))))) (.leaf 33)) (.pivot 16 (.pivot 15 (.leaf 40) (.leaf 127)) (.leaf 118)))) (.pivot 4 (.pivot 14 (.pivot 10 (.pivot 8 (.leaf 46) (.pivot 11 (.pivot 16 (.leaf 184) (.pivot 17 (.leaf 47) (.leaf 80))) (.leaf 82))) (.pivot 8 (.pivot 18 (.pivot 11 (.leaf 72) (.leaf 82)) (.leaf 119)) (.leaf 33))) (.pivot 8 (.pivot 10 (.leaf 46) (.pivot 15 (.pivot 16 (.leaf 42) (.leaf 118)) (.leaf 127))) (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 15 (.leaf 42) (.leaf 35)) (.leaf 77)) (.leaf 82)) (.leaf 33)))) (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 18 (.leaf 72) (.pivot 10 (.pivot 17 (.leaf 109) (.leaf 116)) (.leaf 119))) (.leaf 82)) (.pivot 16 (.pivot 15 (.leaf 42) (.leaf 100)) (.leaf 69))) (.leaf 22)))))) (.pivot 7 (.pivot 6 (.leaf 18) (.pivot 9 (.pivot 14 (.pivot 8 (.pivot 15 (.leaf 35) (.pivot 4 (.leaf 122) (.leaf 29))) (.pivot 10 (.pivot 15 (.leaf 40) (.pivot 17 (.pivot 4 (.leaf 166) (.leaf 29)) (.leaf 28))) (.leaf 33))) (.pivot 4 (.pivot 8 (.leaf 122) (.pivot 15 (.leaf 40) (.leaf 129))) (.leaf 29))) (.pivot 14 (.pivot 8 (.pivot 10 (.pivot 11 (.pivot 4 (.leaf 55) (.leaf 29)) (.pivot 17 (.leaf 109) (.leaf 38))) (.leaf 32)) (.leaf 56)) (.pivot 4 (.pivot 8 (.pivot 10 (.pivot 15 (.leaf 40) (.leaf 129)) (.leaf 32)) (.leaf 56)) (.leaf 29))))) (.pivot 11 (.pivot 14 (.pivot 9 (.leaf 125) (.pivot 8 (.pivot 10 (.pivot 17 (.leaf 109) (.pivot 16 (.leaf 73) (.leaf 143))) (.pivot 18 (.leaf 72) (.leaf 71))) (.pivot 6 (.pivot 4 (.pivot 15 (.leaf 100) (.leaf 175)) (.leaf 29)) (.leaf 56)))) (.pivot 4 (.pivot 9 (.leaf 125) (.pivot 6 (.pivot 15 (.pivot 16 (.leaf 42) (.leaf 102)) (.leaf 131)) (.pivot 16 (.pivot 15 (.leaf 42) (.leaf 129)) (.leaf 87)))) (.leaf 29))) (.pivot 8 (.pivot 14 (.pivot 17 (.pivot 10 (.leaf 109) (.leaf 66)) (.leaf 114)) (.pivot 4 (.pivot 6 (.pivot 16 (.leaf 150) (.leaf 102)) (.pivot 17 (.pivot 10 (.pivot 15 (.pivot 16 (.leaf 42) (.leaf 87)) (.leaf 129)) (.leaf 66)) (.leaf 34))) (.leaf 29))) (.leaf 174))))) (.pivot 5 (.pivot 10 (.pivot 7 (.pivot 17 (.pivot 6 (.pivot 11 (.leaf 37) (.pivot 9 (.leaf 32) (.pivot 8 (.pivot 4 (.leaf 46) (.pivot 16 (.leaf 36) (.pivot 14 (.leaf 109) (.leaf 156)))) (.leaf 27)))) (.pivot 4 (.pivot 14 (.leaf 47) (.pivot 8 (.leaf 46) (.pivot 9 (.pivot 16 (.leaf 143) (.leaf 120)) (.leaf 27)))) (.leaf 15))) (.pivot 14 (.pivot 4 (.pivot 8 (.leaf 46) (.pivot 9 (.pivot 6 (.leaf 32) (.pivot 11 (.leaf 66) (.leaf 63))) (.leaf 27))) (.pivot 6 (.pivot 9 (.leaf 32) (.pivot 11 (.leaf 66) (.leaf 171))) (.leaf 15))) (.leaf 34))) (.pivot 4 (.pivot 14 (.pivot 8 (.leaf 46) (.pivot 9 (.pivot 15 (.leaf 162) (.pivot 11 (.pivot 6 (.leaf 32) (.pivot 12 (.pivot 19 (.leaf 135) (.pivot 13 (.pivot 17 (.leaf 47) (.pivot 18 (.leaf 189) (.leaf 94))) (.leaf 39))) (.leaf 177))) (.leaf 154))) (.leaf 27))) (.pivot 8 (.leaf 46) (.pivot 9 (.pivot 15 (.pivot 17 (.leaf 161) (.leaf 34)) (.leaf 68)) (.leaf 27)))) (.pivot 6 (.pivot 9 (.leaf 32) (.pivot 11 (.pivot 8 (.pivot 14 (.pivot 16 (.leaf 19) (.pivot 15 (.pivot 17 (.leaf 28) (.pivot 18 (.leaf 72) (.leaf 116))) (.leaf 51))) (.pivot 15 (.pivot 17 (.leaf 28) (.leaf 34)) (.leaf 51))) (.leaf 27)) (.leaf 153))) (.leaf 15)))) (.pivot 8 (.pivot 9 (.pivot 6 (.pivot 4 (.leaf 22) (.pivot 7 (.pivot 17 (.pivot 11 (.leaf 37) (.pivot 16 (.leaf 36) (.pivot 15 (.leaf 28) (.leaf 4)))) (.pivot 14 (.pivot 11 (.leaf 82) (.pivot 16 (.leaf 77) (.pivot 15 (.leaf 35) (.leaf 4)))) (.leaf 34))) (.pivot 15 (.pivot 14 (.leaf 35) (.pivot 17 (.leaf 28) (.leaf 34))) (.leaf 51)))) (.pivot 4 (.pivot 14 (.pivot 7 (.pivot 16 (.leaf 147) (.pivot 15 (.leaf 35) (.pivot 11 (.leaf 151) (.leaf 4)))) (.pivot 15 (.leaf 35) (.pivot 11 (.pivot 12 (.leaf 97) (.pivot 13 (.pivot 18 (.leaf 72) (.pivot 16 (.leaf 73) (.leaf 126))) (.leaf 13))) (.leaf 0)))) (.pivot 16 (.pivot 7 (.pivot 17 (.leaf 143) (.leaf 34)) (.pivot 15 (.pivot 11 (.leaf 44) (.leaf 0)) (.leaf 68))) (.leaf 120))) (.leaf 15))) (.leaf 30)) (.leaf 33))) (.pivot 7 (.pivot 6 (.pivot 4 (.pivot 8 (.pivot 9 (.leaf 22) (.pivot 11 (.leaf 59) (.pivot 14 (.pivot 10 (.pivot 16 (.leaf 69) (.pivot 15 (.leaf 100) (.leaf 44))) (.leaf 30)) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 191) (.leaf 68)) (.leaf 34)) (.leaf 30))))) (.pivot 14 (.pivot 9 (.pivot 16 (.leaf 69) (.pivot 11 (.leaf 82) (.pivot 15 (.leaf 100) (.leaf 172)))) (.leaf 27)) (.pivot 9 (.pivot 10 (.pivot 11 (.leaf 82) (.pivot 15 (.pivot 18 (.leaf 119) (.leaf 72)) (.leaf 68))) (.leaf 33)) (.leaf 27)))) (.leaf 29)) (.leaf 24)) (.pivot 4 (.pivot 6 (.pivot 15 (.pivot 9 (.pivot 14 (.leaf 100) (.pivot 17 (.pivot 10 (.leaf 161) (.pivot 8 (.leaf 22) (.leaf 33))) (.leaf 34))) (.pivot 14 (.leaf 100) (.pivot 17 (.pivot 8 (.pivot 10 (.leaf 191) (.leaf 30)) (.leaf 27)) (.leaf 34)))) (.leaf 112)) (.leaf 24)) (.leaf 29))))) 8 5 (by decide +kernel)
theorem forces_000807 : MaskForcesClause (m := 21) fixedMasks 8 4 := by
  exact mask_tree_join 0 forces_000808 forces_001483
theorem forces_000001 : MaskForcesClause (m := 21) fixedMasks 8 0 := by
  exact mask_tree_join 2 forces_000002 forces_000807
theorem forces_002114 : MaskForcesClause (m := 21) fixedMasks 5 8 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 5 (.pivot 7 (.pivot 4 (.leaf 29) (.pivot 6 (.leaf 24) (.pivot 15 (.leaf 112) (.pivot 9 (.pivot 14 (.pivot 17 (.leaf 34) (.pivot 8 (.leaf 27) (.pivot 10 (.leaf 30) (.leaf 191)))) (.leaf 100)) (.pivot 14 (.pivot 17 (.leaf 34) (.pivot 10 (.pivot 8 (.leaf 33) (.leaf 22)) (.leaf 161))) (.leaf 100)))))) (.pivot 6 (.leaf 24) (.pivot 4 (.leaf 29) (.pivot 8 (.pivot 14 (.pivot 9 (.leaf 27) (.pivot 10 (.leaf 33) (.pivot 11 (.pivot 15 (.leaf 68) (.pivot 18 (.leaf 72) (.leaf 119))) (.leaf 82)))) (.pivot 9 (.leaf 27) (.pivot 16 (.pivot 11 (.pivot 15 (.leaf 172) (.leaf 100)) (.leaf 82)) (.leaf 69)))) (.pivot 9 (.pivot 11 (.pivot 14 (.pivot 10 (.leaf 30) (.pivot 17 (.leaf 34) (.pivot 15 (.leaf 68) (.leaf 191)))) (.pivot 10 (.leaf 30) (.pivot 16 (.pivot 15 (.leaf 44) (.leaf 100)) (.leaf 69)))) (.leaf 59)) (.leaf 22)))))) (.pivot 10 (.pivot 8 (.leaf 33) (.pivot 9 (.leaf 30) (.pivot 6 (.pivot 4 (.leaf 15) (.pivot 14 (.pivot 16 (.leaf 120) (.pivot 7 (.pivot 15 (.leaf 68) (.pivot 11 (.leaf 0) (.leaf 44))) (.pivot 17 (.leaf 34) (.leaf 143)))) (.pivot 7 (.pivot 15 (.pivot 11 (.leaf 0) (.pivot 12 (.pivot 13 (.leaf 13) (.pivot 18 (.pivot 16 (.leaf 126) (.leaf 73)) (.leaf 72))) (.leaf 97))) (.leaf 35)) (.pivot 16 (.pivot 15 (.pivot 11 (.leaf 4) (.leaf 151)) (.leaf 35)) (.leaf 147))))) (.pivot 4 (.pivot 7 (.pivot 15 (.leaf 51) (.pivot 14 (.pivot 17 (.leaf 34) (.leaf 28)) (.leaf 35))) (.pivot 17 (.pivot 14 (.leaf 34) (.pivot 11 (.pivot 16 (.pivot 15 (.leaf 4) (.leaf 35)) (.leaf 77)) (.leaf 82))) (.pivot 11 (.pivot 16 (.pivot 15 (.leaf 4) (.leaf 28)) (.leaf 36)) (.leaf 37)))) (.leaf 22))))) (.pivot 7 (.pivot 4 (.pivot 6 (.leaf 15) (.pivot 9 (.pivot 11 (.leaf 153) (.pivot 8 (.leaf 27) (.pivot 14 (.pivot 15 (.leaf 51) (.pivot 17 (.leaf 34) (.leaf 28))) (.pivot 16 (.pivot 15 (.leaf 51) (.pivot 17 (.pivot 18 (.leaf 116) (.leaf 72)) (.leaf 28))) (.leaf 19))))) (.leaf 32))) (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 27) (.pivot 15 (.leaf 68) (.pivot 17 (.leaf 34) (.leaf 161)))) (.leaf 46)) (.pivot 8 (.pivot 9 (.leaf 27) (.pivot 15 (.pivot 11 (.leaf 154) (.pivot 6 (.pivot 12 (.leaf 177) (.pivot 19 (.pivot 13 (.leaf 39) (.pivot 17 (.pivot 18 (.leaf 94) (.leaf 189)) (.leaf 47))) (.leaf 135))) (.leaf 32))) (.leaf 162))) (.leaf 46)))) (.pivot 17 (.pivot 14 (.leaf 34) (.pivot 4 (.pivot 6 (.leaf 15) (.pivot 9 (.pivot 11 (.leaf 171) (.leaf 66)) (.leaf 32))) (.pivot 8 (.pivot 9 (.leaf 27) (.pivot 6 (.pivot 11 (.leaf 63) (.leaf 66)) (.leaf 32))) (.leaf 46)))) (.pivot 6 (.pivot 4 (.leaf 15) (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 27) (.pivot 16 (.leaf 120) (.leaf 143))) (.leaf 46)) (.leaf 47))) (.pivot 11 (.pivot 9 (.pivot 8 (.leaf 27) (.pivot 4 (.pivot 16 (.pivot 14 (.leaf 156) (.leaf 109)) (.leaf 36)) (.leaf 46))) (.leaf 32)) (.leaf 37))))))) (.pivot 5 (.pivot 7 (.pivot 11 (.pivot 8 (.leaf 174) (.pivot 14 (.pivot 4 (.leaf 29) (.pivot 6 (.pivot 17 (.leaf 34) (.pivot 10 (.leaf 66) (.pivot 15 (.leaf 129) (.pivot 16 (.leaf 87) (.leaf 42))))) (.pivot 16 (.leaf 102) (.leaf 150)))) (.pivot 17 (.leaf 114) (.pivot 10 (.leaf 66) (.leaf 109))))) (.pivot 14 (.pivot 4 (.leaf 29) (.pivot 9 (.pivot 6 (.pivot 16 (.leaf 87) (.pivot 15 (.leaf 129) (.leaf 42))) (.pivot 15 (.leaf 131) (.pivot 16 (.leaf 102) (.leaf 42)))) (.leaf 125))) (.pivot 9 (.pivot 8 (.pivot 6 (.leaf 56) (.pivot 4 (.leaf 29) (.pivot 15 (.leaf 175) (.leaf 100)))) (.pivot 10 (.pivot 18 (.leaf 71) (.leaf 72)) (.pivot 17 (.pivot 16 (.leaf 143) (.leaf 73)) (.leaf 109)))) (.leaf 125)))) (.pivot 6 (.pivot 9 (.pivot 14 (.pivot 4 (.leaf 29) (.pivot 8 (.leaf 56) (.pivot 10 (.leaf 32) (.pivot 15 (.leaf 129) (.leaf 40))))) (.pivot 8 (.leaf 56) (.pivot 10 (.leaf 32) (.pivot 11 (.pivot 17 (.leaf 38) (.leaf 109)) (.pivot 4 (.leaf 29) (.leaf 55)))))) (.pivot 14 (.pivot 4 (.leaf 29) (.pivot 8 (.pivot 15 (.leaf 129) (.leaf 40)) (.leaf 122))) (.pivot 8 (.pivot 10 (.leaf 33) (.pivot 15 (.pivot 17 (.leaf 28) (.pivot 4 (.leaf 29) (.leaf 166))) (.leaf 40))) (.pivot 15 (.pivot 4 (.leaf 29) (.leaf 122)) (.leaf 35))))) (.leaf 18))) (.pivot 6 (.pivot 9 (.pivot 7 (.pivot 4 (.pivot 8 (.leaf 22) (.pivot 14 (.pivot 16 (.leaf 69) (.pivot 15 (.leaf 100) (.leaf 42))) (.pivot 11 (.leaf 82) (.pivot 18 (.pivot 10 (.leaf 119) (.pivot 17 (.leaf 116) (.leaf 109))) (.leaf 72))))) (.pivot 14 (.pivot 8 (.pivot 10 (.leaf 33) (.pivot 11 (.leaf 82) (.pivot 16 (.leaf 77) (.pivot 15 (.leaf 35) (.leaf 42))))) (.pivot 10 (.pivot 15 (.leaf 127) (.pivot 16 (.leaf 118) (.leaf 42))) (.leaf 46))) (.pivot 10 (.pivot 8 (.leaf 33) (.pivot 18 (.leaf 119) (.pivot 11 (.leaf 82) (.leaf 72)))) (.pivot 8 (.pivot 11 (.leaf 82) (.pivot 16 (.pivot 17 (.leaf 80) (.leaf 47)) (.leaf 184))) (.leaf 46))))) (.pivot 10 (.pivot 14 (.pivot 16 (.leaf 118) (.pivot 15 (.leaf 127) (.leaf 40))) (.pivot 8 (.leaf 33) (.pivot 16 (.pivot 4 (.pivot 15 (.pivot 11 (.leaf 12) (.pivot 17 (.leaf 64) (.leaf 114))) (.leaf 40)) (.pivot 11 (.pivot 15 (.leaf 44) (.leaf 40)) (.leaf 151))) (.pivot 17 (.pivot 15 (.leaf 161) (.leaf 40)) (.leaf 143))))) (.pivot 8 (.pivot 14 (.pivot 17 (.leaf 34) (.pivot 16 (.leaf 77) (.leaf 143))) (.pivot 4 (.leaf 22) (.pivot 17 (.pivot 16 (.leaf 80) (.leaf 147)) (.leaf 47)))) (.pivot 4 (.pivot 14 (.pivot 15 (.leaf 100) (.leaf 40)) (.pivot 11 (.pivot 15 (.pivot 17 (.leaf 64) (.leaf 109)) (.leaf 40)) (.leaf 66))) (.leaf 46))))) (.pivot 10 (.pivot 8 (.leaf 33) (.pivot 4 (.pivot 14 (.pivot 16 (.leaf 69) (.pivot 15 (.leaf 100) (.leaf 42))) (.pivot 11 (.pivot 7 (.leaf 23) (.pivot 15 (.pivot 17 (.leaf 64) (.pivot 16 (.leaf 12) (.leaf 143))) (.leaf 35))) (.leaf 125))) (.pivot 14 (.pivot 7 (.pivot 11 (.pivot 16 (.leaf 92) (.pivot 17 (.leaf 34) (.leaf 144))) (.leaf 125)) (.leaf 122)) (.pivot 7 (.pivot 11 (.pivot 15 (.pivot 13 (.pivot 17 (.pivot 12 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 134) (.leaf 145)) (.leaf 135)) (.leaf 146)) (.leaf 97)) (.leaf 47)) (.leaf 138)) (.leaf 35)) (.leaf 125)) (.leaf 122))))) (.pivot 7 (.pivot 4 (.pivot 11 (.pivot 8 (.leaf 59) (.pivot 14 (.pivot 17 (.leaf 34) (.pivot 15 (.leaf 100) (.leaf 161))) (.pivot 17 (.leaf 173) (.leaf 109)))) (.leaf 57)) (.pivot 14 (.pivot 8 (.pivot 11 (.pivot 17 (.leaf 34) (.pivot 18 (.leaf 72) (.leaf 164))) (.leaf 57)) (.leaf 46)) (.pivot 8 (.pivot 11 (.pivot 15 (.pivot 17 (.leaf 63) (.leaf 47)) (.leaf 162)) (.leaf 57)) (.leaf 46)))) (.leaf 165)))) (.pivot 7 (.pivot 4 (.pivot 11 (.pivot 8 (.leaf 151) (.pivot 16 (.pivot 14 (.leaf 147) (.pivot 9 (.pivot 17 (.leaf 173) (.pivot 10 (.leaf 23) (.leaf 109))) (.pivot 10 (.leaf 23) (.leaf 32)))) (.leaf 150))) (.pivot 9 (.pivot 16 (.pivot 10 (.pivot 8 (.leaf 33) (.pivot 14 (.leaf 147) (.pivot 18 (.pivot 15 (.leaf 132) (.pivot 17 (.leaf 116) (.leaf 28))) (.leaf 72)))) (.leaf 50)) (.leaf 150)) (.leaf 125))) (.pivot 14 (.pivot 8 (.pivot 10 (.leaf 33) (.pivot 9 (.pivot 16 (.pivot 11 (.leaf 73) (.leaf 50)) (.leaf 150)) (.leaf 32))) (.pivot 9 (.pivot 10 (.pivot 15 (.leaf 127) (.pivot 16 (.pivot 17 (.leaf 34) (.leaf 28)) (.leaf 42))) (.leaf 46)) (.leaf 22))) (.pivot 9 (.pivot 16 (.pivot 10 (.pivot 15 (.pivot 8 (.leaf 33) (.pivot 18 (.leaf 132) (.pivot 11 (.leaf 44) (.leaf 72)))) (.leaf 100)) (.pivot 8 (.pivot 11 (.pivot 15 (.leaf 44) (.leaf 100)) (.leaf 50)) (.leaf 46))) (.leaf 69)) (.pivot 8 (.pivot 10 (.leaf 33) (.leaf 32)) (.leaf 22))))) (.leaf 18))))) 5 8 (by decide +kernel)

#print axioms forces_000808
#print axioms forces_001483
#print axioms forces_000807
#print axioms forces_000001
#print axioms forces_002114

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002744 : MaskForcesClause (m := 21) fixedMasks 6 9 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 5 (.pivot 11 (.pivot 10 (.leaf 66) (.pivot 17 (.leaf 114) (.pivot 9 (.leaf 183) (.pivot 8 (.pivot 14 (.pivot 4 (.leaf 151) (.pivot 15 (.leaf 112) (.leaf 161))) (.pivot 6 (.leaf 24) (.pivot 15 (.leaf 112) (.leaf 161)))) (.pivot 15 (.leaf 112) (.leaf 161)))))) (.pivot 8 (.pivot 14 (.pivot 4 (.pivot 10 (.leaf 46) (.pivot 9 (.leaf 91) (.pivot 15 (.leaf 93) (.pivot 16 (.leaf 147) (.leaf 44))))) (.pivot 9 (.pivot 10 (.leaf 30) (.pivot 6 (.leaf 24) (.pivot 15 (.leaf 35) (.pivot 16 (.leaf 180) (.leaf 110))))) (.pivot 6 (.leaf 24) (.leaf 84)))) (.pivot 6 (.leaf 24) (.pivot 4 (.pivot 10 (.leaf 46) (.pivot 9 (.leaf 91) (.pivot 15 (.leaf 112) (.leaf 190)))) (.pivot 16 (.pivot 15 (.leaf 112) (.leaf 100)) (.leaf 69))))) (.leaf 74))) (.pivot 4 (.pivot 8 (.pivot 6 (.pivot 10 (.leaf 101) (.pivot 14 (.pivot 9 (.leaf 22) (.pivot 11 (.leaf 59) (.pivot 15 (.leaf 100) (.pivot 16 (.leaf 69) (.leaf 44))))) (.pivot 11 (.leaf 59) (.pivot 9 (.leaf 22) (.pivot 15 (.pivot 13 (.pivot 12 (.leaf 13) (.pivot 16 (.pivot 19 (.leaf 39) (.pivot 17 (.pivot 18 (.leaf 94) (.leaf 75)) (.leaf 53))) (.leaf 70))) (.pivot 17 (.pivot 18 (.leaf 94) (.leaf 75)) (.leaf 53))) (.leaf 190)))))) (.pivot 15 (.pivot 10 (.leaf 106) (.pivot 9 (.leaf 86) (.leaf 32))) (.pivot 9 (.pivot 14 (.pivot 17 (.leaf 187) (.leaf 28)) (.pivot 17 (.pivot 11 (.leaf 151) (.pivot 18 (.leaf 169) (.leaf 75))) (.leaf 28))) (.pivot 10 (.pivot 11 (.leaf 55) (.pivot 17 (.pivot 14 (.leaf 109) (.pivot 16 (.pivot 18 (.leaf 167) (.leaf 75)) (.leaf 44))) (.leaf 28))) (.leaf 32))))) (.pivot 11 (.pivot 15 (.pivot 16 (.pivot 10 (.leaf 1) (.pivot 17 (.leaf 2) (.pivot 14 (.leaf 147) (.leaf 109)))) (.pivot 6 (.pivot 10 (.leaf 0) (.pivot 14 (.leaf 100) (.leaf 70))) (.pivot 9 (.pivot 17 (.leaf 2) (.leaf 36)) (.leaf 149)))) (.pivot 9 (.pivot 6 (.leaf 82) (.pivot 17 (.leaf 171) (.leaf 28))) (.pivot 16 (.pivot 14 (.leaf 147) (.leaf 35)) (.leaf 176)))) (.leaf 74))) (.pivot 10 (.pivot 9 (.leaf 30) (.pivot 14 (.pivot 11 (.pivot 15 (.leaf 1) (.pivot 6 (.leaf 0) (.pivot 8 (.pivot 17 (.leaf 109) (.leaf 28)) (.leaf 22)))) (.pivot 6 (.pivot 8 (.pivot 17 (.leaf 109) (.leaf 10)) (.leaf 74)) (.leaf 84))) (.pivot 6 (.pivot 11 (.leaf 0) (.pivot 8 (.pivot 17 (.pivot 12 (.pivot 16 (.pivot 13 (.leaf 13) (.pivot 18 (.leaf 126) (.leaf 75))) (.leaf 70)) (.pivot 15 (.pivot 18 (.leaf 94) (.leaf 75)) (.leaf 141))) (.leaf 10)) (.leaf 74))) (.pivot 16 (.pivot 11 (.pivot 15 (.leaf 1) (.leaf 100)) (.leaf 84)) (.leaf 69))))) (.pivot 14 (.pivot 8 (.pivot 11 (.pivot 9 (.pivot 17 (.leaf 171) (.pivot 6 (.leaf 82) (.pivot 16 (.leaf 73) (.leaf 36)))) (.pivot 16 (.leaf 73) (.pivot 6 (.pivot 18 (.leaf 72) (.leaf 60)) (.leaf 32)))) (.leaf 9)) (.leaf 46)) (.pivot 11 (.pivot 17 (.pivot 15 (.leaf 2) (.pivot 9 (.leaf 171) (.leaf 162))) (.leaf 47)) (.leaf 9)))))) (.pivot 5 (.pivot 8 (.pivot 14 (.pivot 4 (.pivot 9 (.leaf 91) (.pivot 10 (.leaf 46) (.pivot 6 (.leaf 24) (.pivot 15 (.leaf 93) (.pivot 18 (.pivot 11 (.leaf 72) (.leaf 82)) (.leaf 119)))))) (.leaf 45)) (.pivot 6 (.leaf 24) (.pivot 4 (.pivot 9 (.leaf 91) (.pivot 10 (.leaf 46) (.pivot 15 (.pivot 18 (.pivot 11 (.pivot 16 (.pivot 17 (.leaf 5) (.leaf 113)) (.leaf 70)) (.leaf 82)) (.leaf 75)) (.leaf 128)))) (.leaf 45)))) (.pivot 9 (.pivot 11 (.pivot 14 (.pivot 4 (.pivot 6 (.leaf 24) (.pivot 10 (.leaf 30) (.pivot 15 (.leaf 93) (.pivot 17 (.leaf 47) (.pivot 18 (.leaf 182) (.leaf 181)))))) (.leaf 45)) (.pivot 16 (.pivot 6 (.leaf 24) (.pivot 15 (.leaf 44) (.leaf 128))) (.leaf 70))) (.leaf 74)) (.pivot 6 (.leaf 24) (.leaf 79)))) (.pivot 4 (.pivot 10 (.pivot 14 (.pivot 8 (.pivot 6 (.leaf 101) (.pivot 17 (.leaf 109) (.pivot 11 (.pivot 16 (.leaf 73) (.leaf 36)) (.leaf 37)))) (.pivot 9 (.leaf 30) (.pivot 6 (.pivot 16 (.leaf 69) (.pivot 15 (.leaf 100) (.leaf 148))) (.leaf 79)))) (.pivot 17 (.pivot 9 (.leaf 30) (.pivot 8 (.pivot 6 (.leaf 101) (.pivot 16 (.pivot 15 (.pivot 11 (.leaf 4) (.leaf 82)) (.leaf 128)) (.leaf 70))) (.pivot 16 (.pivot 15 (.pivot 11 (.leaf 4) (.leaf 74)) (.leaf 35)) (.leaf 70)))) (.leaf 111))) (.pivot 6 (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 22) (.pivot 11 (.pivot 16 (.leaf 69) (.pivot 18 (.leaf 72) (.leaf 71))) (.leaf 66))) (.pivot 11 (.pivot 16 (.leaf 69) (.pivot 18 (.pivot 9 (.leaf 83) (.pivot 15 (.leaf 100) (.leaf 148))) (.leaf 71))) (.leaf 52))) (.pivot 11 (.pivot 17 (.pivot 15 (.pivot 16 (.leaf 3) (.leaf 70)) (.leaf 128)) (.leaf 111)) (.leaf 66))) (.pivot 9 (.pivot 11 (.pivot 17 (.leaf 171) (.pivot 14 (.pivot 8 (.pivot 16 (.leaf 73) (.leaf 36)) (.leaf 108)) (.leaf 111))) (.leaf 66)) (.leaf 32)))) (.leaf 45)))) 6 9 (by decide +kernel)
theorem forces_003141 : MaskForcesClause (m := 21) fixedMasks 4 11 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 6 (.pivot 14 (.pivot 4 (.pivot 8 (.leaf 22) (.pivot 5 (.pivot 10 (.leaf 32) (.pivot 11 (.pivot 17 (.leaf 38) (.pivot 15 (.leaf 100) (.pivot 7 (.leaf 82) (.leaf 40)))) (.leaf 52))) (.pivot 11 (.pivot 7 (.leaf 82) (.pivot 15 (.leaf 100) (.leaf 40))) (.leaf 74)))) (.pivot 5 (.pivot 7 (.pivot 10 (.leaf 32) (.pivot 11 (.leaf 82) (.pivot 8 (.pivot 16 (.leaf 77) (.pivot 15 (.leaf 35) (.leaf 42))) (.leaf 52)))) (.leaf 45)) (.pivot 7 (.pivot 8 (.pivot 11 (.leaf 82) (.pivot 10 (.pivot 17 (.leaf 109) (.leaf 10)) (.leaf 9))) (.pivot 10 (.pivot 11 (.leaf 82) (.leaf 74)) (.leaf 46))) (.leaf 45)))) (.pivot 7 (.pivot 11 (.leaf 82) (.pivot 8 (.pivot 5 (.pivot 10 (.leaf 32) (.pivot 17 (.pivot 16 (.leaf 36) (.leaf 70)) (.leaf 53))) (.pivot 4 (.leaf 22) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 161) (.leaf 68)) (.leaf 10)) (.leaf 9)))) (.leaf 74))) (.pivot 15 (.pivot 5 (.pivot 8 (.pivot 4 (.leaf 22) (.leaf 45)) (.pivot 11 (.pivot 16 (.leaf 44) (.leaf 70)) (.leaf 74))) (.pivot 4 (.pivot 17 (.pivot 10 (.leaf 161) (.pivot 8 (.leaf 22) (.pivot 11 (.pivot 18 (.pivot 13 (.pivot 16 (.leaf 44) (.leaf 70)) (.leaf 158)) (.leaf 71)) (.leaf 52)))) (.leaf 111)) (.leaf 45))) (.leaf 40)))) (.pivot 5 (.pivot 7 (.pivot 14 (.pivot 4 (.pivot 8 (.pivot 10 (.leaf 46) (.pivot 16 (.leaf 147) (.leaf 150))) (.pivot 10 (.pivot 16 (.leaf 147) (.leaf 150)) (.pivot 16 (.leaf 147) (.leaf 150)))) (.leaf 15)) (.pivot 16 (.pivot 10 (.pivot 18 (.leaf 71) (.leaf 75)) (.pivot 8 (.pivot 4 (.pivot 11 (.leaf 151) (.pivot 17 (.leaf 143) (.leaf 53))) (.leaf 15)) (.pivot 11 (.pivot 17 (.leaf 114) (.leaf 109)) (.leaf 52)))) (.leaf 70))) (.leaf 18)) (.pivot 7 (.pivot 4 (.pivot 16 (.pivot 8 (.pivot 14 (.leaf 147) (.pivot 15 (.leaf 86) (.leaf 68))) (.pivot 14 (.leaf 147) (.pivot 10 (.pivot 15 (.pivot 18 (.leaf 132) (.leaf 75)) (.leaf 68)) (.leaf 48)))) (.leaf 150)) (.leaf 15)) (.leaf 18)))) (.pivot 8 (.pivot 4 (.pivot 14 (.pivot 5 (.pivot 10 (.leaf 46) (.pivot 11 (.pivot 7 (.leaf 151) (.pivot 6 (.pivot 15 (.leaf 100) (.leaf 40)) (.leaf 18))) (.leaf 57))) (.pivot 6 (.pivot 7 (.pivot 11 (.leaf 59) (.leaf 125)) (.pivot 10 (.pivot 15 (.leaf 100) (.leaf 40)) (.leaf 165))) (.pivot 7 (.pivot 11 (.leaf 151) (.leaf 125)) (.leaf 18)))) (.pivot 11 (.pivot 7 (.leaf 151) (.pivot 5 (.pivot 15 (.pivot 6 (.pivot 17 (.leaf 28) (.pivot 10 (.leaf 46) (.leaf 159))) (.leaf 18)) (.leaf 40)) (.pivot 6 (.pivot 15 (.pivot 17 (.leaf 65) (.leaf 111)) (.leaf 40)) (.leaf 18)))) (.leaf 125))) (.pivot 5 (.pivot 7 (.pivot 11 (.pivot 6 (.pivot 17 (.leaf 37) (.pivot 10 (.leaf 66) (.pivot 14 (.pivot 13 (.pivot 16 (.leaf 73) (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 164)) (.leaf 42))) (.leaf 138)) (.leaf 159)))) (.leaf 15)) (.leaf 125)) (.leaf 45)) (.pivot 14 (.pivot 11 (.pivot 10 (.pivot 6 (.pivot 7 (.pivot 12 (.pivot 17 (.leaf 109) (.pivot 18 (.leaf 72) (.leaf 133))) (.leaf 137)) (.leaf 45)) (.leaf 15)) (.leaf 62)) (.leaf 125)) (.pivot 6 (.pivot 10 (.pivot 7 (.pivot 11 (.pivot 12 (.pivot 17 (.pivot 15 (.pivot 13 (.pivot 18 (.pivot 19 (.pivot 20 (.leaf 134) (.leaf 136)) (.leaf 135)) (.leaf 75)) (.leaf 138)) (.leaf 68)) (.leaf 47)) (.leaf 137)) (.leaf 125)) (.leaf 45)) (.leaf 62)) (.leaf 15))))) (.leaf 27))) 4 11 (by decide +kernel)
theorem forces_002743 : MaskForcesClause (m := 21) fixedMasks 4 9 := by
  exact mask_tree_join 1 forces_002744 forces_003141
theorem forces_002113 : MaskForcesClause (m := 21) fixedMasks 4 8 := by
  exact mask_tree_join 0 forces_002114 forces_002743
theorem forces_003419 : MaskForcesClause (m := 21) fixedMasks 1 12 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 5 (.pivot 17 (.pivot 10 (.pivot 7 (.pivot 4 (.pivot 9 (.leaf 62) (.pivot 8 (.leaf 46) (.pivot 14 (.leaf 47) (.pivot 11 (.leaf 66) (.pivot 16 (.leaf 143) (.leaf 73)))))) (.pivot 6 (.pivot 11 (.leaf 37) (.pivot 9 (.leaf 32) (.pivot 16 (.leaf 36) (.pivot 8 (.leaf 48) (.pivot 14 (.leaf 49) (.leaf 73)))))) (.pivot 11 (.leaf 66) (.pivot 14 (.pivot 9 (.leaf 159) (.pivot 13 (.leaf 158) (.pivot 8 (.leaf 109) (.leaf 22)))) (.pivot 18 (.leaf 71) (.pivot 9 (.pivot 8 (.leaf 27) (.leaf 72)) (.leaf 83))))))) (.pivot 4 (.pivot 14 (.leaf 47) (.pivot 9 (.leaf 62) (.pivot 6 (.leaf 15) (.pivot 8 (.leaf 46) (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 76) (.leaf 77)) (.leaf 35)) (.leaf 82)))))) (.pivot 6 (.pivot 9 (.leaf 32) (.pivot 14 (.leaf 49) (.pivot 16 (.leaf 36) (.leaf 147)))) (.pivot 14 (.pivot 9 (.leaf 159) (.pivot 8 (.leaf 109) (.leaf 22))) (.pivot 8 (.pivot 16 (.pivot 15 (.pivot 9 (.leaf 27) (.pivot 11 (.leaf 78) (.leaf 82))) (.leaf 100)) (.leaf 69)) (.pivot 9 (.pivot 11 (.pivot 15 (.leaf 161) (.leaf 100)) (.leaf 59)) (.leaf 22))))))) (.pivot 6 (.pivot 11 (.pivot 7 (.leaf 37) (.pivot 14 (.leaf 49) (.pivot 9 (.leaf 38) (.pivot 15 (.leaf 28) (.pivot 4 (.leaf 15) (.pivot 16 (.leaf 36) (.leaf 147))))))) (.leaf 7)) (.pivot 7 (.pivot 11 (.leaf 114) (.leaf 7)) (.pivot 9 (.pivot 4 (.pivot 14 (.leaf 47) (.pivot 11 (.leaf 152) (.leaf 7))) (.pivot 8 (.leaf 27) (.pivot 11 (.pivot 14 (.leaf 155) (.pivot 16 (.pivot 13 (.pivot 15 (.leaf 44) (.leaf 100)) (.leaf 20)) (.leaf 69))) (.leaf 7)))) (.leaf 115))))) (.pivot 10 (.pivot 4 (.pivot 7 (.pivot 8 (.leaf 46) (.pivot 9 (.leaf 62) (.pivot 14 (.pivot 16 (.leaf 147) (.leaf 58)) (.pivot 11 (.leaf 66) (.leaf 6))))) (.pivot 9 (.leaf 62) (.pivot 6 (.leaf 15) (.pivot 11 (.pivot 8 (.leaf 46) (.pivot 14 (.pivot 15 (.leaf 68) (.leaf 67)) (.pivot 15 (.pivot 16 (.leaf 76) (.leaf 58)) (.leaf 35)))) (.leaf 6))))) (.pivot 7 (.pivot 11 (.leaf 66) (.leaf 6)) (.pivot 14 (.pivot 8 (.pivot 16 (.pivot 11 (.leaf 73) (.leaf 6)) (.leaf 58)) (.pivot 11 (.pivot 16 (.pivot 6 (.leaf 19) (.pivot 9 (.leaf 156) (.leaf 22))) (.leaf 58)) (.leaf 6))) (.leaf 163)))) (.pivot 11 (.pivot 9 (.pivot 4 (.pivot 8 (.leaf 27) (.pivot 14 (.pivot 16 (.leaf 156) (.leaf 58)) (.leaf 109))) (.pivot 14 (.pivot 16 (.leaf 156) (.leaf 58)) (.pivot 7 (.pivot 8 (.leaf 27) (.leaf 109)) (.leaf 163)))) (.pivot 15 (.pivot 14 (.leaf 68) (.pivot 7 (.pivot 8 (.leaf 154) (.leaf 109)) (.pivot 6 (.pivot 4 (.leaf 15) (.leaf 163)) (.leaf 115)))) (.leaf 161))) (.leaf 6)))) (.pivot 7 (.pivot 4 (.pivot 6 (.leaf 15) (.pivot 11 (.pivot 8 (.leaf 151) (.pivot 16 (.pivot 9 (.leaf 153) (.pivot 15 (.leaf 51) (.pivot 10 (.pivot 14 (.leaf 147) (.leaf 35)) (.leaf 32)))) (.leaf 85))) (.pivot 9 (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 51) (.pivot 8 (.leaf 27) (.pivot 14 (.leaf 159) (.pivot 16 (.pivot 18 (.leaf 157) (.leaf 72)) (.leaf 73))))) (.leaf 6)) (.leaf 7)) (.leaf 104)))) (.pivot 14 (.pivot 8 (.pivot 11 (.pivot 16 (.leaf 73) (.pivot 17 (.pivot 9 (.leaf 27) (.pivot 10 (.leaf 109) (.pivot 6 (.pivot 15 (.leaf 68) (.pivot 13 (.pivot 18 (.leaf 72) (.leaf 160)) (.leaf 20))) (.leaf 32)))) (.leaf 58))) (.pivot 9 (.leaf 27) (.pivot 6 (.pivot 10 (.pivot 17 (.leaf 109) (.leaf 6)) (.leaf 7)) (.leaf 104)))) (.pivot 6 (.pivot 11 (.pivot 9 (.leaf 82) (.pivot 13 (.pivot 16 (.leaf 120) (.pivot 15 (.leaf 68) (.leaf 168))) (.leaf 188))) (.leaf 170)) (.pivot 11 (.pivot 9 (.pivot 17 (.leaf 155) (.pivot 16 (.leaf 156) (.leaf 36))) (.leaf 22)) (.leaf 170)))) (.pivot 8 (.pivot 6 (.pivot 10 (.pivot 18 (.leaf 185) (.leaf 140)) (.pivot 11 (.pivot 9 (.leaf 27) (.pivot 15 (.leaf 154) (.leaf 162))) (.leaf 7))) (.pivot 16 (.pivot 15 (.pivot 11 (.leaf 154) (.pivot 9 (.leaf 27) (.leaf 104))) (.leaf 100)) (.leaf 69))) (.pivot 10 (.pivot 6 (.pivot 9 (.pivot 18 (.leaf 119) (.leaf 140)) (.pivot 11 (.pivot 13 (.pivot 17 (.pivot 15 (.pivot 19 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 134) (.leaf 139)) (.leaf 140)) (.leaf 97)) (.leaf 135)) (.leaf 35)) (.leaf 47)) (.leaf 188)) (.leaf 170))) (.pivot 16 (.pivot 9 (.pivot 15 (.pivot 18 (.leaf 132) (.leaf 140)) (.leaf 100)) (.leaf 22)) (.leaf 69))) (.leaf 46))))) (.leaf 21))) (.pivot 5 (.pivot 7 (.pivot 10 (.pivot 17 (.pivot 6 (.pivot 9 (.leaf 32) (.pivot 11 (.leaf 37) (.leaf 125))) (.pivot 16 (.leaf 143) (.leaf 150))) (.pivot 11 (.leaf 66) (.leaf 6))) (.pivot 9 (.pivot 17 (.pivot 6 (.pivot 11 (.leaf 37) (.leaf 7)) (.pivot 16 (.leaf 143) (.leaf 150))) (.pivot 11 (.pivot 16 (.pivot 8 (.pivot 4 (.leaf 151) (.pivot 13 (.pivot 6 (.leaf 82) (.pivot 14 (.leaf 73) (.pivot 15 (.leaf 44) (.leaf 100)))) (.leaf 20))) (.pivot 13 (.pivot 6 (.leaf 82) (.pivot 4 (.pivot 14 (.leaf 147) (.leaf 109)) (.leaf 101))) (.leaf 20))) (.leaf 58)) (.leaf 6))) (.leaf 30))) (.pivot 9 (.pivot 15 (.pivot 6 (.pivot 17 (.leaf 28) (.pivot 4 (.pivot 14 (.leaf 100) (.pivot 10 (.leaf 32) (.pivot 11 (.pivot 8 (.leaf 22) (.leaf 109)) (.leaf 6)))) (.pivot 10 (.leaf 32) (.pivot 11 (.pivot 14 (.pivot 16 (.leaf 44) (.leaf 58)) (.leaf 163)) (.leaf 6))))) (.leaf 18)) (.leaf 40)) (.pivot 10 (.pivot 17 (.pivot 6 (.pivot 15 (.leaf 28) (.leaf 40)) (.leaf 18)) (.pivot 11 (.pivot 15 (.pivot 14 (.pivot 4 (.pivot 16 (.leaf 184) (.leaf 58)) (.pivot 6 (.pivot 16 (.leaf 19) (.leaf 58)) (.leaf 18))) (.pivot 8 (.pivot 4 (.leaf 46) (.leaf 163)) (.leaf 187))) (.leaf 40)) (.leaf 6))) (.leaf 30)))) (.pivot 7 (.pivot 6 (.pivot 9 (.pivot 4 (.pivot 8 (.leaf 22) (.pivot 11 (.leaf 82) (.pivot 10 (.pivot 16 (.pivot 18 (.leaf 119) (.pivot 14 (.leaf 69) (.leaf 72))) (.pivot 15 (.pivot 17 (.leaf 161) (.leaf 6)) (.leaf 42))) (.leaf 7)))) (.pivot 14 (.pivot 8 (.pivot 16 (.leaf 77) (.pivot 15 (.leaf 35) (.leaf 42))) (.pivot 10 (.pivot 11 (.leaf 82) (.leaf 170)) (.leaf 46))) (.pivot 10 (.pivot 18 (.leaf 119) (.leaf 140)) (.pivot 11 (.leaf 82) (.leaf 7))))) (.pivot 4 (.pivot 11 (.pivot 8 (.leaf 59) (.pivot 14 (.pivot 16 (.leaf 69) (.pivot 13 (.pivot 15 (.leaf 100) (.leaf 42)) (.leaf 138))) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 19 (.pivot 15 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 134) (.leaf 145)) (.leaf 146)) (.leaf 31)) (.leaf 35)) (.leaf 186)) (.leaf 187)) (.leaf 138)) (.leaf 30)))) (.leaf 125)) (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 10 (.pivot 13 (.pivot 17 (.leaf 109) (.pivot 16 (.leaf 73) (.leaf 58))) (.leaf 138)) (.leaf 30)) (.leaf 125)) (.pivot 10 (.pivot 17 (.pivot 15 (.pivot 13 (.pivot 11 (.pivot 19 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 134) (.leaf 139)) (.leaf 140)) (.leaf 31)) (.leaf 135)) (.leaf 125)) (.leaf 138)) (.leaf 93)) (.leaf 47)) (.leaf 30))) (.leaf 91)))) (.leaf 24)) (.leaf 21)))) 1 12 (by decide +kernel)

#print axioms forces_002744
#print axioms forces_003141
#print axioms forces_002743
#print axioms forces_002113
#print axioms forces_003419

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003988 : MaskForcesClause (m := 21) fixedMasks 0 13 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 14 (.pivot 8 (.pivot 4 (.pivot 10 (.leaf 46) (.pivot 11 (.pivot 7 (.leaf 151) (.pivot 6 (.pivot 9 (.leaf 22) (.pivot 15 (.leaf 100) (.pivot 1 (.pivot 17 (.leaf 47) (.leaf 67)) (.leaf 30)))) (.pivot 1 (.pivot 9 (.pivot 15 (.leaf 35) (.pivot 17 (.leaf 47) (.leaf 67))) (.leaf 115)) (.leaf 18)))) (.leaf 7))) (.pivot 7 (.pivot 17 (.pivot 10 (.leaf 109) (.pivot 11 (.leaf 114) (.leaf 7))) (.pivot 11 (.pivot 16 (.leaf 73) (.leaf 58)) (.leaf 6))) (.leaf 45))) (.pivot 10 (.pivot 7 (.pivot 17 (.pivot 6 (.pivot 11 (.leaf 37) (.leaf 74)) (.pivot 4 (.leaf 47) (.pivot 9 (.pivot 13 (.leaf 158) (.leaf 179)) (.leaf 22)))) (.pivot 11 (.leaf 66) (.leaf 6))) (.pivot 4 (.pivot 9 (.pivot 15 (.leaf 162) (.pivot 17 (.leaf 47) (.leaf 67))) (.pivot 1 (.pivot 17 (.leaf 47) (.pivot 11 (.pivot 16 (.leaf 184) (.leaf 58)) (.leaf 6))) (.leaf 27))) (.leaf 45))) (.leaf 33))) (.pivot 17 (.pivot 7 (.pivot 10 (.pivot 6 (.pivot 11 (.leaf 37) (.pivot 8 (.pivot 18 (.leaf 71) (.leaf 75)) (.leaf 74))) (.pivot 16 (.leaf 143) (.leaf 70))) (.pivot 11 (.leaf 114) (.leaf 7))) (.pivot 8 (.pivot 6 (.pivot 15 (.leaf 28) (.leaf 128)) (.pivot 1 (.pivot 4 (.pivot 10 (.leaf 46) (.pivot 9 (.pivot 13 (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 44) (.leaf 70)) (.leaf 128)) (.leaf 7)) (.leaf 20)) (.leaf 115))) (.leaf 45)) (.leaf 18))) (.pivot 9 (.pivot 10 (.pivot 6 (.leaf 32) (.pivot 15 (.leaf 161) (.leaf 128))) (.leaf 33)) (.pivot 1 (.pivot 6 (.pivot 15 (.leaf 28) (.leaf 35)) (.leaf 79)) (.leaf 27))))) (.leaf 34))) (.pivot 7 (.pivot 4 (.pivot 8 (.pivot 6 (.pivot 14 (.pivot 11 (.leaf 59) (.pivot 9 (.leaf 22) (.pivot 10 (.pivot 17 (.leaf 109) (.leaf 6)) (.leaf 7)))) (.pivot 11 (.leaf 59) (.pivot 9 (.leaf 22) (.pivot 10 (.pivot 17 (.pivot 1 (.pivot 18 (.leaf 103) (.leaf 75)) (.leaf 125)) (.leaf 6)) (.leaf 7))))) (.pivot 14 (.pivot 16 (.leaf 147) (.leaf 85)) (.pivot 16 (.pivot 11 (.leaf 151) (.pivot 17 (.pivot 1 (.pivot 10 (.pivot 9 (.pivot 15 (.leaf 86) (.leaf 129)) (.leaf 104)) (.leaf 7)) (.leaf 24)) (.leaf 6))) (.leaf 70)))) (.pivot 14 (.pivot 6 (.pivot 11 (.pivot 9 (.leaf 82) (.pivot 16 (.leaf 69) (.pivot 1 (.pivot 10 (.pivot 13 (.pivot 15 (.leaf 100) (.leaf 176)) (.leaf 179)) (.leaf 33)) (.leaf 27)))) (.leaf 74)) (.pivot 16 (.leaf 147) (.leaf 85))) (.pivot 11 (.pivot 6 (.pivot 9 (.leaf 82) (.pivot 1 (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 19 (.pivot 15 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 134) (.leaf 136)) (.leaf 75)) (.leaf 177)) (.leaf 35)) (.leaf 178)) (.leaf 34)) (.leaf 179)) (.leaf 33)) (.leaf 27))) (.pivot 16 (.pivot 1 (.pivot 10 (.pivot 15 (.pivot 9 (.leaf 44) (.leaf 56)) (.leaf 129)) (.leaf 33)) (.leaf 24)) (.leaf 70))) (.leaf 74)))) (.leaf 29)) (.leaf 21))) 0 13 (by decide +kernel)
theorem forces_003418 : MaskForcesClause (m := 21) fixedMasks 0 12 := by
  exact mask_tree_join 0 forces_003419 forces_003988
theorem forces_002112 : MaskForcesClause (m := 21) fixedMasks 0 8 := by
  exact mask_tree_join 2 forces_002113 forces_003418
theorem forces_000000 : MaskForcesClause (m := 21) fixedMasks 0 0 := by
  exact mask_tree_join 3 forces_000001 forces_002112

#print axioms forces_003988
#print axioms forces_003418
#print axioms forces_002112
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1936, 2016, 2032, 1280, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 257, 260, 274, 280, 513, 514, 548, 552, 580, 584, 1025, 1042, 1048, 1060, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[18, 264, 272, 1028, 1032, 1040, 1056, 1088], [36, 72, 520, 544, 1028, 1088], [129], [257], [130], [258, 264, 272], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3270, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨35974, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨166022, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198726, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101382, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨231430, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133132, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨3084, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 520, 544, 1028, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12300, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨3129, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨133177, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨12345, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨68693, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (2,7), (0,8), (1,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12486, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨77894, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨83, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12512, ⟨[(1,4), (3,4), (2,6), (3,6), (1,8), (2,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨77920, ⟨[(1,4), (3,4), (2,6), (3,6), (1,8), (2,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨202, ⟨[(1,4), (3,4), (1,7), (3,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨68704, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9228, ⟨[(2,7), (3,7), (2,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨172, ⟨[(2,7), (3,7), (2,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨848, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨3221, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12437, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨110598, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨163936, ⟨[(1,8), (2,8), (1,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1542, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨4614, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1632, ⟨[(1,8), (2,8), (1,9), (2,9)], [258, 264, 272]⟩⟩,
  .edge ⟨1285, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨147461, ⟨[(0,7), (2,7), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨196704, ⟨[(1,4), (3,4), (1,8), (2,8), (2,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133344, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133728, ⟨[(2,5), (3,5), (1,8), (2,8), (1,9), (3,9)], [258, 264, 272]⟩⟩,
  .edge ⟨565382, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨32906, ⟨[(1,4), (3,4), (1,7), (3,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨630790, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98314, ⟨[(1,4), (3,4), (1,7), (3,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532492, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨100864, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153, ⟨[(0,7), (3,7), (0,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1328, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨147504, ⟨[(0,8), (2,8), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1379, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨147555, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3178, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨32915, ⟨[(1,4), (3,4), (0,7), (1,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3337, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨149513, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨36227, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3472, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨869, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3594, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨196620, ⟨[(2,7), (3,7), (2,10), (3,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨2512, ⟨[(1,4), (3,4), (0,8), (1,8), (0,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263225, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨1052729, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨1587, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨133381, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163925, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨166224, ⟨[(2,5), (3,5), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3232, ⟨[(2,5), (3,5), (2,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163980, ⟨[(1,4), (3,4), (2,7), (3,7), (1,10), (2,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨82000, ⟨[(1,4), (3,4), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨81929, ⟨[(0,7), (3,7), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263328, ⟨[(2,5), (3,5), (2,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨280832, ⟨[(0,9), (3,9), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨84224, ⟨[(0,9), (3,9), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2313, ⟨[(0,7), (3,7), (0,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨278537, ⟨[(0,7), (3,7), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101427, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82752, ⟨[(1,4), (3,4), (0,9), (1,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨101635, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨969, ⟨[(1,4), (3,4), (0,7), (3,7), (0,9), (1,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197445, ⟨[(1,4), (3,4), (0,7), (2,7), (0,9), (1,9), (2,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨52490, ⟨[(2,5), (3,5), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨2752, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨281168, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2649, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨65644, ⟨[(1,4), (3,4), (2,7), (3,7), (1,8), (2,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33680, ⟨[(1,4), (3,4), (0,8), (3,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨82021, ⟨[(1,4), (3,4), (0,7), (2,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2533, ⟨[(1,4), (3,4), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393228, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨1572876, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨822, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨84997, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49206, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨426118, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12394, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052778, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨4400, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨532586, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨1572970, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨49232, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1366, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨82085, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨263632, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (1,8), (0,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2668, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨1085574, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34198, ⟨[(1,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨50438, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1513, ⟨[(1,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨148736, ⟨[(0,9), (2,9), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨65625, ⟨[(1,4), (3,4), (0,7), (3,7), (0,8), (1,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨147625, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨32934, ⟨[(1,4), (3,4), (1,7), (2,7), (2,8), (3,8)], [130]⟩⟩,
  .edge ⟨149193, ⟨[(1,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨133280, ⟨[(2,5), (3,5), (2,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1740, ⟨[(1,4), (3,4), (2,7), (3,7), (1,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393365, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133946, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨83525, ⟨[(1,4), (3,4), (0,7), (2,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨263872, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨81987, ⟨[(1,4), (3,4), (0,7), (1,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨532640, ⟨[(2,6), (3,6), (2,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨922, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329280, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨533306, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨2570, ⟨[(1,7), (3,7), (1,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨328774, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50693, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49289, ⟨[(1,4), (3,4), (0,7), (3,7), (0,10), (1,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49253, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨393376, ⟨[(2,5), (3,5), (2,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49317, ⟨[(1,4), (3,4), (0,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨296576, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393273, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [36, 72, 520, 544, 1028, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(2,5,9), (3,5,9), (2,6,9), (3,6,9), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [548]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540720, ⟨[(0,8), (2,8), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1064969, ⟨[(0,7), (3,7), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4659, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨8714, ⟨[(1,7), (3,7), (1,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨1065020, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨278588, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53808, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨57916, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196768, ⟨[(2,8), (3,8), (2,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197434, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨1065738, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨279306, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82064, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨33673, ⟨[(1,4), (3,4), (0,7), (3,7), (0,9), (1,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨66377, ⟨[(1,4), (3,4), (0,7), (3,7), (0,9), (1,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨65610, ⟨[(1,4), (3,4), (1,7), (3,7)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2448, ⟨[(0,8), (3,8), (0,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133683, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨2707, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨35203, ⟨[(1,4), (3,4), (0,7), (1,7), (0,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨150019, ⟨[(2,5), (3,5), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨84483, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263827, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9376, ⟨[(2,8), (3,8), (2,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148995, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨361984, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165376, ⟨[(1,9), (2,9), (1,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50736, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨147612, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨263690, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨1706, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨149146, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263568, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99132, ⟨[(1,4), (3,4), (2,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨394134, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2364, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨133638, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨100611, ⟨[(1,4), (3,4), (0,7), (1,7), (0,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133269, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2469, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33701, ⟨[(1,4), (3,4), (0,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨99081, ⟨[(1,4), (3,4), (0,7), (3,7), (0,9), (1,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4357, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨540677, ⟨[(0,7), (2,7), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8457, ⟨[(0,7), (3,7), (0,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨82854, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨263433, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨281142, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2726, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨85040, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263619, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,9), (2,9)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541446, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨148230, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8508, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [36, 72, 520, 544, 1028, 1088]⟩⟩,
  .edge ⟨279600, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨52745, ⟨[(2,5), (3,5), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [36, 72, 520, 544, 1028, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165200, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [18, 264, 272, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AhAHAMnFADuBABrLAAGPAAAqAAIJAAA6ABARAAtdAAMXAACUAAYNAAPhAACMAARDAAAwAATVAABCAAVfAAECAAXTAABwAABYAAsTAAbDAAA2AAdVAABCAAfbAAFmAAhjAABEAAjnAAFkAAlfAABGAAnZAAFiAAplAACWAArpAAEQAAEMAACkAAxNAAwhAACqAAEmAAzXAACUAA_TAA-hAA3DAAA2AA5VAABCAA7bAAFmAA9fAAFgAADIAACKAACkABUNABRdABEhAACMABQXABHjAAAMABJDAAAwABLVAAAOABNTAADQABPfAAECAACsAAEuABThAACqAAEmABidABhXABgTABZVAAAOABbjAAAMABdDAAD6ABflAACWAADOAAAsAAB2ABqXABpTABmVAAAOABojAAAMAADaAAAsAAB2ACjdABujAABEACUPAB_RAB4TABzDAAA2AB1NAACeAB3fAABGAAA4AB6VAABCAB-NAB9fAAEAAAFCAABAACRNACCDAAAkACEJAABaACQVACHTAADmACJbAAAoACLXAAAOACNfAAEAACPhAACMAABYAABcACTfAAEAAAA4ACYVACXXAAAOAADkACcNACbhAACMAAEeACiXACfRAACUAChlAACWAACOAABKADHRACmVAABCAC4PACpJAABaACzTACsDAAA2ACyjACvXAAAMACxhAAB0AAFwAABeAC3fAC2jAACGAABeAAFEAC8jAC7XAAAMAACEADENADDJADATAAAsADCbAAFmAAE8AABeADGXAACUAABKADVJADKPAABaADQjADNXAAAMADPhAAB0AACSADUVADTXAAAOAADkAADaADtVADYXAAAOADsPADjNADcDAAAkADeTAADmADifADhjAACGAABeAABGADrTADqfADnDAAA8ADpjAACGAABeAADIAAAsAAEuAABcAHADAFZLADyPAAAqAD0NAAAwAE0TAEXJAD4RAAC2AEMdAD7VAAA8AD9jAABeAD_fAAC6AEBbAAEUAEDXAAD6AEFnAAEOAEHZAAA-AEJlAAEYAELpAAEWAAEMAEOXAAD6AEQVAAA8AESbAAEUAEWjAEVhAAB0AACSAADaAEZXAAD6AEzRAEsdAEdVAAA8AEfbAAEUAEhjAAF2AEjnAAF0AElfAABGAEnZAAA-AEplAAEkAErpAAEiAAEMAEyhAEvbAAEUAExfAABUAADIAACKAAB2AFIJAE9dAE6VAE5XAAAOAACkAE8lAAEYAADuAFDRAFAVAABcAFCXAAFUAACkAFHhAFGfAABUAABGAACaAFYRAFXXAFMVAAAOAFShAFPfAABUAFRjAAAMAAFCAFWlAFVdAACQAACKAADuAACkAAAsAGPPAF2TAFdVAAA8AFxjAFgXAAAMAFifAABQAFodAFlRAAF2AFnJAAFGAABcAFuJAFrNAAAkAFthAAB0AAAmAFwhAAB0AAFwAFzNAAAkAF1fAABQAAA4AF4fAABQAF6NAAAkAGOjAGFJAGEVAF_XAAAMAGBdAAFGAGDhAAB0AABYAABAAGNdAGMVAGJXAAAMAGLRAADaAAAsAABAAADIAAA4AGzVAGSTAAA8AGsjAGVXAAAMAGXhAAB0AGhRAGabAAAoAGgNAGdJAADKAGfdAADaAAEmAACkAGrJAGkbAAAoAGqNAGpdAGofAADIAABYAACSAACkAAEuAGwNAGvhAAEsAAEeAGyXAAAOAABKAG3jAG2XAAAMAACEAG7NAG6hAAEsAAEeAG_TAG-XAAD6AABKAABAAJOLAHDPAAAqAItJAH8dAHnRAHIVAABcAHSNAHLhAACKAHNTAAAsAHPfAADIAHRlAAEYAAEIAHkTAHVXAAFUAHXbAAF4AHZjAABeAHbfAABGAHdnAAEOAHfZAADCAHhlAAEYAHjpAAEWAAEMAHmlAAEYAADuAHxNAHqhAACKAHsfAADIAHwXAHvTAADQAAA2AAE0AH5VAH0XAAAOAH4TAH3fAAFEAAE0AAA2AH7lAAEYAAFyAISRAIHNAIAXAAFUAICTAAAsAIGjAIFhAABIAAE4AAE2AIJXAAFUAIRTAIMbAAF4AIQhAIPfAAFQAACIAADwAACkAIcXAIbTAIWNAADQAIYVAAAOAIajAAAMAADaAAA2AIshAIfjAAB0AIrTAIqVAIjNAABAAIpfAImbAAAoAIolAAFAAACQAACIAADaAAA2AACSAJNNAJAXAIxTAADQAIzVAAAOAI1jAAAMAI_fAI-RAI9dAI6hAACSAI8lAACQAAE6AAE-AAA2AABmAJMRAJDhAACqAJLTAJKfAJHVAABAAJJdAABGAAEmAABmAAEyAAEuAAAeAKkjAJxVAJSXAAAMAJgTAJVfAAFCAJfdAJcPAJZNAADmAJbJAAFGAAAeAJeRAADaAAE0AACIAJqJAJndAJkPAAFGAJmRAADaAAA2AJphAAB0AAE4AJwRAJtdAADaAJvhAAB0AAE4AAA2AKHJAKEPAJ1dAAFGAJ_RAJ4XAAAMAJ6hAAB0AJ-NAJ9TAAAsAAE4AAAmAKBhAAB0AKDXAAAMAACSAKGXAAAMAACEAKZPAKYTAKXNAKMXAAAMAKWRAKTdAKQfAABGAKShAAB0AACYAKVfAACGAACIAABcAAAeAAB8AKjRAKiTAKfdAKeXAAAMAACEAKhhAAB0AAEmAAB8AABcALOVAK_NAK8PAKpTAADmAK3JAK2RAKtXAAAOAK1dAKwhAACKAKybAAAoAK0fAADIAABYAAE2AAA2AK7dAK6XAAAOAAEwAABeAK-XAAAOAADkALBXAAAOALNPALMdALLTALKfALJJALIhAAEmAABIAAAeAAA4AABMAABiAABKAL-PALvJALoNALjdALaRALVTAAAsALXXAAB2ALZfAADIAAFCALchAACKALefAADIALiTALhXAACkAACcAAA2ALnTALmRAAAsAADaAAE-ALuTALtdALshAAEmAABIAABiAABAAL9dAL8TAL7NAL6RAL1XAACkAL3fAABGAL5hAACaAACYAABcAAAeAAB8AABeAMcJAMRNAMQXAMJdAMIlAMFTAACmAMHRAACQAAA2AACOAMPTAMObAMNRAAAsAADaAAE8AAE-AACEAMbXAMaTAMZhAMYRAMXdAACSAABiAABgAABIAABAAABKAMmTAMlRAMkdAMjXAMihAACSAAEeAACEAABeAABcAAB8AXLBAQ-DAObTAMsRAAA2ANqJANVLANGdAMxNAAAeAMzVAAB8AM1PAABaAM3XAAD6AM5ZAAESAM7jAABeAM9fAACIAM_bAAEUANBlAACWANDnAAEOANFpAAEQAAEMANIXAAD6ANKVAAB8ANMNAAAeANOPAABaANQZAAESANUjANTlAAEKAACQAADaANXPAABaANZXAAD6ANbNAAAeANpjANoVANfdAAE-ANhbAAEUANnhANkfAABUANmlAAFIAACQAACSAACEAABKAOAdANtXAAD6AN_PAN2LANxNAAAkANzfAABQAN1jAADeAACCAN4fAABQAN6NAAAkAN-jAN9VAAE-AABcAAA4AAEuAOQLAOHNAOEPAAAkAOGXAAD6AAEuAONPAOKVAAFKAOMfAABQAADIAOPXAAD6AAB2AOaVAOTXAAByAOZPAOWNAAAkAOYfAABQAADIAAEuAABcAPXNAOyLAOfPAAAkAOhJAAAeAOjhAAEsAOtRAOsdAOnVAABgAOpfAACIAOrlAACWAAEIAAEmAOxdAOwfAACIAACsAAEmAO0PAAAkAPIdAO3hAACMAPFVAO-RAO7XAABoAO9jAADaAADkAPAJAAAeAPEXAPDjAABqAAEeAAEuAPHlAACWAACOAPKJAAAeAPSRAPPVAPOhAAEsAAEmAPRhAAEsAAEmAPWVAPVhAAEsAAEmAABcAQLdAP2PAPbfAABQAPtLAPeJAABaAPgjAADeAPsVAPrRAPkXAABoAPmlAACOAPobAAE8APqhAACMAABYAAAsAAFCAPzRAPwXAACUAPyhAACMAABYAP1JAABaAAAsAQKXAP5RAACUAQDLAQCJAP9VAAASAP_jAAAUAQBfAACIAAFCAAAsAQJVAQGjAABqAQIhAACMAABIAABAAACkAQpJAQcLAQPPAABaAQVRAQSVAABcAQUXAACUAACkAQbXAQYVAAASAQajAAAUAADaAACkAQePAABaAQoVAQnXAQiRAABoAQmhAQlfAABUAABGAACaAACkAABAAQ9RAQyLAQtXAACUAQxPAQwfAABQAADIAACkAQ8VAQ1XAABoAQ7jAQ6fAQ5PAABQAACkAADIAABMAABAAAAsATYPASZLARCJAABaARwVARRNARGTAABAARIXAACEARQjARLdAADeARNRAADYARPhAABIAACSAAFWARbdARUXAACEARWjAADeARYfAAEAARahAACMAAAGARnRAReXAABoARmhARhlAACOARlTARkfAAEoAADIAACmAACKARvTARqXAACEARuhARtlAACOAACQAACKAAAsASGdARzjAADeASFTAR8RAR3hAACMAR5fAABGAR7XAACUAAAIASENAR_hAACMASBfAAEAASDXAACkAAAIAADKAAA8ASQRASPTASKNAACeASOhASNfAAEoAADIAACKAAA8ASYNASXjASUXAABKASWhAABIAACSAADaAADKAS1RASeTASdNAACeAAAwASgXAACUASodASjhAACMASnNASmfAAEAAABYAAAwASqJAABaAS0NASzVASyfASxjASwlAAFqAAFsAABeAAC6AAA8AAAwATJdATINAS5JAABaATHTATGVAS9fAAEAAS_lAACWATBXAACkATDhAACMATFjAADiAAAKAABcAAC2AAAwATLJAABaATXTATWVATVNATUfATRlAADuATTXAACkAACQAAC6AAAwAABcAAC2AWMLAUnJAT4VATldATeXAAASATgjAABeATkfATjTAAFEAAFWAAAEATnRAABcATpXAAASATxTATwhATtNAABAATvlAAB4AACQAACSAT3jAT2NAT1hAABIAACSAACkAAFWAUmTAUVdAUCNAT9hAACKAT_XAACoAUBfAADIAAACAUUXAUFRAACUAUHjAAAUAUNZAUKfAAEaAUMlAACWAAC8AUPhAACMAUTbAUSlAACWAAD8AAAaAAAAAUdXAUYNAACoAUaRAACUAUcjAAAUAADaAUlfAUkNAUhRAAAsAUjjAAA4AADaAAAAAAACAAA8AVJRAUqXAACUAU2fAUxTAUuhAAFgAUwdAABGAAEmAU1NAU0jAAA4AAFWAACkAVChAU9NAU6TAAEqAU8jAABIAAAEAVBVAVAdAACMAADIAAAAAVIVAVHjAVGdAADaAAEmAAAEAAACAVpNAVkfAVZTAVOVAABAAVYXAVRjAAA4AVXdAVUhAABYAVWlAACWAAFOAADaAABuAVhdAVcjAAA4AVgXAVflAACWAAFSAAEuAVjjAAA4AAF2AVoVAVnTAABAAACsAADUAWLVAWCdAWBXAWATAVvfAAF8AV1bAVyjAABqAV0lAACWAAC8AV_ZAV4hAACMAV-nAV7jAABqAV9lAACWAAC8AABOAAAaAAAsAAB2AWKTAWJXAWIfAWHhAABYAACKAADIAAB2AAAsAADKAW2XAWPRAACUAWfdAWeNAWXJAWUhAACKAWWfAADIAADgAWdVAWcTAWbfAAF8AADgAAC2AABcAAAwAWtJAWkTAWjNAACoAAAwAWsVAWrNAWqfAWphAADcAAFoAABGAAAwAAA8AW1VAW0TAWzfAWyhAABYAAEmAAC6AAC2AABcAXKVAXJjAXITAW9RAW8fAAFCAADgAXDdAXCNAXBfAAFCAADgAAAwAXHJAXGfAAFCAADgAAEuAAFuAADkAACEAdPDAbkLAYhNAXQPAAAkAYAJAXrdAXYTAXVRAAAsAXXVAABAAABCAXahAACKAXiVAXdRAABcAXfXAABkAXhfAADIAABYAXkfAADIAXqRAXplAXoXAACQAABYAAEIAABCAX3RAXuTAAAsAXwVAABcAX2fAXzhAABUAX1jAAA4AABEAAD-AX_VAX6TAABAAX8hAAEsAX-XAABkAACSAABCAYSXAYDTAAD6AYFhAAEsAYHVAABkAYRRAYQdAYLlAACQAYPfAYOjAAA4AADoAAEIAAEmAABCAYgRAYVhAAEsAYfdAYaTAYZVAABAAAAuAYejAYdVAADaAAAuAAFaAAEmAAEuAZ3TAZGVAYlPAAFKAY5JAYwdAYpRAABcAYrXAAByAYtfAAFEAYvjAABeAAB-AYyRAABcAY0XAAByAY4jAY3lAAFIAACQAABEAY7XAAByAZFRAZAdAY_jAADaAAFaAZEjAZDfAAFCAADIAABEAAB2AZ2RAZlJAZcdAZLPAAD0AZNXAAD6AZPfAABGAZRbAAEUAZTjAABeAZVZAADCAZXlAAEkAZZnAAEOAZbpAAEiAAEMAZePAAD0AZgXAAD6AZkhAZjjAAEgAABEAAC4AZxdAZoXAAD6AZwPAZrfAABGAZvjAZuhAAEeAAAYAACAAAAuAZ1hAZ0fAABUAADIAACKAABCAavPAaUVAaHRAZ8JAABcAaEdAZ_XAACEAaBfAABQAaDjAADaAACAAaGfAABQAADIAaPdAaOJAaLjAABeAaNhAAEmAACgAAAsAaTjAaShAAEeAACaAABEAaqdAapRAachAaZjAAEeAabfAABQAAFCAaiJAafXAAEuAahfAABQAABYAakfAABQAaoXAanjAADkAACAAAAYAABCAauhAatfAABQAAD-AADsAbTJAbCdAa7VAa0RAABcAa6XAa3hAAFwAa5jAABeAACgAACkAbBRAbAlAa_XAACQAACkAADuAABCAbKRAbFVAABcAbJfAbIhAABUAADsAAD-AbSVAbRXAbQhAbPfAABUAABGAACaAACkAABCAbjRAbedAbdXAbYlAACQAbcVAbbjAADaAADoAADuAACkAbihAbhfAABUAADIAACKAAAsAcUPAbnNAAAkAb_TAb4dAbvRAbsfAABGAbuJAAD0AAA6Ab3VAbyfAABQAb2jAb1JAAFMAAA6AAA4AABCAb-JAb7RAAD0Ab9fAABQAAECAAA6AcLdAcKRAcJVAcGXAcFJAABuAAA6AcIjAADaAABMAABAAABwAcTJAcSRAcRVAcQfAABQAAECAABAAABwAAA6Ac4XAcpdAcYTAAD6AciRAcfVAccjAADaAcehAACSAAEeAchlAACQAACOAcoNAcnJAcmfAADIAAFeAAA6AABwAc3JAcsTAAD6AcyNAcxfAcwhAABUAADMAAEGAc2hAc1fAABUAAECAACuAAA6AdORAc_dAc-jAc9VAADaAACEAADkAdNJAdENAdDhAAEsAADMAdMjAdLVAdKfAdJhAABUAACuAAECAACEAABEAAA6AAFcAf5LAe2VAd_PAdsjAdhNAdWXAABKAdYTAABAAdgRAdbJAABcAddhAABIAdfdAADaAAE4AAA2AdrJAdkdAABeAdmRAABcAdqTAdphAAEeAADwAAA2AAAeAd-dAd3JAdwRAABcAd2TAdzNAABAAd1XAACEAAB-AAA2Ad9NAd6TAABAAd8XAACEAAFWAAAeAABEAefJAeWdAeDRAABcAeVTAeGfAAFEAeUXAeJNAABAAeTZAeMnAAEOAeSbAePjAABeAeRlAAF6AAC8AABOAAFiAAE0AAA2AeYRAABcAeeTAedfAecjAAFCAABEAACIAAA2Ae1NAeiTAABAAe0XAezRAeudAenhAAAmAetfAeqjAAA4AeslAACQAADoAABmAeyfAexjAAA4AABEAABmAAA2AAEyAAAeAf4RAf3TAfUNAe7JAAAsAfNPAfEjAe_XAABKAfBhAABIAfDfAAA4AAAIAfMdAfHXAACkAfJhAACaAfLfAABGAAAIAABEAfTfAfQdAABGAfSjAAA4AABEAABmAf2JAfrdAfePAfZhAAEmAfbfAABGAfdXAAEuAAAIAfgfAABGAfqXAfjZAADCAfpbAfmlAACQAfohAACSAAD8AAAaAAAAAf1hAfwPAfvjAAEeAABEAf0fAfzXAABYAAAAAACIAADwAAAeAAA8AABCAgnPAgmNAglJAgQRAf_TAAAsAgBXAAB2AgJdAgIVAgFhAACKAgHfAADIAABYAAA8AgPVAgOjAgNfAAF-AACIAABEAAA8AgadAgZTAgUhAACKAgWXAACkAgYfAADIAAFYAAA2AgkTAgjVAgeXAACkAgifAghlAADuAACQAACIAABCAAA2AAA6AAAwAg_JAg-NAg9fAg0TAgtdAADIAgzjAgwVAAFCAgyRAAAsAABCAABEAg2dAADIAg8jAg7RAg6VAAF-AAA8AAA2AABEAADgAAAwAAA6A1aFAq3BAk0DAiLLAhePAhHJAAA6AhJNAAAwAhLfAADgAhVTAhUdAhPjAABEAhRRAAA2AhTVAAA8AAF-AADIAhddAhYjAABEAhcVAhbRAABCAAAsAAFCAADIAhgNAAAwAhiJAAA6Ah4RAhvdAhmTAAA2AhoVAABCAhuXAhrfAACIAhtlAACQAADuAACkAhxTAAA2Ah3hAh2XAh1fAAFYAADIAACkAACKAiKTAiJXAiCdAh9VAAA8Ah_jAABEAiBfAACIAAF-AiEVAAA8AiIhAiHfAABYAADIAACKAAB2AAAsAjPVAiORAABCAiQTAAA8Ai0NAiTJAAAeAifdAiWhAADwAicPAiZfAACIAibXAAAAAABYAiejAABEAAEeAitPAisfAijXAAAAAirZAimbAAAaAiqlAiphAAD8AACSAACQAADCAABGAizhAiyfAixXAAAIAAEuAABGAAEmAjOJAi9PAi4fAABmAi8dAi7jAABEAAA4AABGAjHjAjAdAABEAjGXAjFhAjEfAAAIAABGAACaAACkAjNXAjMhAjLfAAAIAAA4AABIAABKAAAsAkHPAjoJAjTNAAAeAjnTAjWXAAEyAjYRAAA2AjedAjbfAABmAjdjAABEAAA4AjmhAjhfAABmAjljAjklAADoAACQAAA4AAAmAABAAjydAjxRAjsTAAA2AjufAACIAjwjAABEAAFCAABcAkGRAj1TAAA2AkFfAj4XAAE0AkENAj7ZAAFiAkDnAj-bAABOAkCjAkBlAAC8AAF6AABeAAEOAABAAAFEAABcAkbjAkKdAABEAkSJAkNNAAAeAkRTAkQXAAFWAACEAABAAkaRAkVTAAA2AkZNAkYXAAB-AACEAABAAABcAknNAkeJAAAeAkmdAklRAkiTAAA2AkkhAADwAAEeAABcAABeAkzXAkyTAkrRAAA2AkxJAkwhAkvdAAE4AADaAABIAABcAABAAABKAmgLAlxPAlOXAk5RAAFcAlJdAk8JAAA6AlGNAk_jAABEAlBVAACEAlDfAAECAlFhAACuAABUAlIhAADMAAEsAlLjAADkAlNVAACEAADaAledAlRJAAA6AldTAlYNAlVhAACuAlXfAAECAABUAlafAAEGAlchAADMAABUAAD6AlwTAlnRAliNAABwAlkJAAA6AlmfAAFeAADIAlrVAlqlAACOAACQAlvjAluhAAEeAACSAADaAAD6AmfNAmITAl9dAl2JAAA6Al4RAABwAl6VAABAAl8fAAECAABQAl_RAABwAmBVAABAAmFXAmEjAABMAADaAmHJAAA6AABuAmQdAmLJAAA6AmPRAmOfAAECAABQAAD0AmaRAmTVAABCAmZfAmWjAAA4AmYJAAA6AAFMAABQAmefAmdJAAA6AAD0AABGAAAkApkNAoPTAnYPAm1JAmmRAAAsAmsdAmphAACKAmrfAADIAABUAmuXAACkAm0lAmxVAADuAmzjAADoAADaAACQAnHdAnARAm5VAABCAm7XAACkAm9hAACaAm_fAABGAABUAnGVAnDfAAD-AnFhAADsAABUAABcAnPVAnKRAABCAnMlAADuAnOXAACkAACQAnXRAnSXAACkAnWhAnVjAACgAABeAAFwAABcAn0VAnfdAnchAADsAnefAAD-AABQAnhRAABCAnvhAnqJAnpfAnmXAAAYAnojAACAAADkAABQAnuXAntfAABYAABQAAEuAnzjAnyfAAFCAABQAAEeAoCRAn7dAn4jAABEAn6hAACaAAEeAn9JAAAsAoBjAoAhAACgAAEmAABeAoOJAoHdAoGfAADIAABQAoNXAoMfAoLjAACAAADaAABQAACEAABcApBVAoSRAABCAokJAoZdAoWhAACKAoYfAADIAABUAojXAocPAAAuAoifAofjAACAAohhAAAYAAEeAABGAAD6AoudAotPAosXAophAAC4AorjAABEAAEgAAD6AAD0ApAPAo_XAo-fAo9bAo8jAo7ZAo6lAo5nAo4pAAEMAAEiAAEOAAEkAADCAABeAAEUAABGAAD6AAD0ApjPApQJApPXApGRAAB2ApMdApJjAABEApLfAADIAAFCApOjAAFaAADaAAByApadApZRApYXApVjAABEApXlAACQAAFIAAByAABcApiRAphXApgfApfjAAB-AABeAAFEAAByAABcAAFKAq2PAqHJAp2XAppRAAEuAp1hApsdAAEmApyTApvjAAFaApxVAAAuAADaAp0VAAAuAABAAAEsAqGTAqFhAqEVAp7RAABCAp9dAAEmAqDlAqAfAAEIAqCjAADoAAA4AACQAABkAAEsAAD6AqddAqSRAqLVAABCAqRTAqQhAqPXAACSAABkAAEsAABAAqcTAqbVAqWfAAD-AqahAqZjAABEAAA4AABUAABcAAAsAqxTAqwhAqpVAqofAqjRAABCAqllAAEIAqnXAABYAACQAADIAqvRAquXAqtfAABYAADIAABkAABcAACKAq1RAq0VAABCAABAAAAsAAAkAxFDAusPAr5LArQXAq9VAACEAq_jAADkArBTAAFuArNRArIdArFJAAEuArHfAADgAAFCArKNAAAwArMfAADgAAFCArPfAADgAAFCAr4RArpdArcJArVVAABcArXTAAC2ArZfAAC6ArbhAAEmAABYArmTArfVAAA8ArhNAAAwArjfAABGArlhAAFoAADcAroNAAAwAACoArrNAAAwArzJAruVAABcArwTAAC2AryfAADgAAF8Ar3hAr2fAADgAADIAACKAACUAtfJAs-RAsfNAr-VAADKAsIdAsBTAAAsAsDXAAB2AsFfAADIAsHhAACKAABYAsKXAAB2AsMTAAAsAsefAsZbAsQZAAAaAsYhAsTnAABOAsXjAsWlAAC8AACWAABqAACMAsdjAsclAAC8AACWAABqAAF8AslfAsiVAADUAskTAACsAABAAsxTAsqdAspjAAF2AAA4AswjAstXAAEuAsvlAAFSAACWAAA4As9VAs0XAABuAs8jAs3dAADaAs7hAs6lAAFOAACWAABYAAA4AABAAteXAtTfAtIhAtDVAAACAtFjAAAEAtHdAAEmAADaAtONAtLVAAAAAtNdAADIAACMAtSTAtRjAAAEAABIAAEqAtZTAtWNAACkAtYjAAFWAAA4AtdhAtcdAAEmAABGAAFgAACUAuPVAtiTAAA8At0dAttXAtmfAAACAtoNAAAAAtsRAtrjAADaAAA4AAAsAtzNAtyRAtxjAADaAAAUAACUAACoAuINAt3XAAAAAuHRAuGjAuBZAuAhAt9bAAAaAt_lAAD8AACWAACMAuFfAuElAAC8AACWAAEaAAAUAACUAuOhAuNXAuMfAAACAADIAACoAACKAujdAuiRAuhXAuaTAuVjAAFWAuXNAACkAuZhAACSAABIAuchAACSAugNAuflAACQAAB4AABAAAASAABcAurXAuqjAunfAAAEAupTAAFWAAFEAABeAAASAvsLAvRRAu-dAu9JAuyTAAC2Au0VAABcAu2NAAAwAu4fAAC6Au8lAu7XAACQAACkAADuAABaAvANAAAwAvQJAvDTAAC2AvFVAABcAvPfAvOlAvNXAvMhAvLjAAAKAADiAACMAACkAACWAAEAAABaAvpTAvoXAvhdAvgJAvXNAAAwAvZVAAA8AvbfAAC6AvdjAABeAvflAAFsAAFqAABaAvnhAvkNAAAwAvmfAABYAAEAAACMAACUAvrNAAAwAACeAxEJAwXVAwCdAv5RAvyNAADKAv0jAADaAv4XAv3hAACSAABIAABKAv7TAAA8AwBNAv-hAACKAwAfAADIAAEoAACeAwWjAwFTAAA8AwPRAwINAADKAwOhAwNfAwMXAAAIAACkAAEAAACMAwVhAwUfAwTXAAAIAACUAABGAACMAADeAw3NAwudAwjRAwcTAAAsAwiXAwfhAACKAwhlAACQAACOAACEAwtXAwmhAACKAwslAwpTAACmAwrfAADIAAEoAACOAABoAw2XAw1jAw0fAwzhAAAGAACMAAEAAADeAACEAxDTAxCXAw7jAAFWAxBdAxARAw_hAACSAABIAADYAADeAACEAABAAABaAzpTAyuNAx7dAxeJAxLRAAAsAxXLAxOVAABAAxWXAxRjAABMAxTfAADIAxVPAACkAABQAABoAxdXAxaPAACkAxcfAADIAABQAACUAxsLAxrPAxiVAABAAxkXAACkAxqRAxnhAACaAxpfAABGAABUAABoAABaAx6PAx1RAxwXAACkAx0VAxzjAADaAAAUAAASAx5VAx4XAACkAACUAABcAABaAyRPAx-XAACkAyQRAyHLAyCVAABAAyGjAyFhAABIAACMAABqAyJJAAAsAyPVAyOjAyNfAAFCAACIAAAUAAASAACUAytfAycLAyXRAyWJAAAsAABaAybXAyahAABYAACMAACUAysJAyrjAygVAAFCAyiRAAAsAyqXAyplAyobAynhAABYAACMAAE8AACOAABoAADeAABaAABQAzULAzTPAzAdAy_JAy4RAy1VAABcAy3hAAEmAAEsAy8VAy7hAAEmAAEsAy-hAAEmAAEsAAAeAzShAzFVAzElAACOAACWAzNRAzMJAzJXAAEuAzLjAAEeAABqAAAeAzRXAzQjAADkAADaAABoAACMAAAkAzoPAznJAzmhAzdRAzadAAEmAzcfAACsAACIAzfdAAEmAzlVAzkfAzjlAAEIAACWAACIAABgAAEsAAAeAAAkA1ZRA0cJA0HdAz4LAzvVAABcAz3XAzyPAAEuAz2NAz1fAADIAABQAAAkAAByA0CNAz9PAz8XAAB2AAD6A0BVA0AfAADIAABQAAFKA0GPA0FXAAEuAAD6AAAkA0bXA0KPAAEuA0ULA0TfA0SNA0PjAAA4A0RVAABcAAE-AAAkAABQA0aNA0ZfA0YjAACCAADeAABQAAAkAAD6A0yLA0xPA0wXA0vNA0ijAABKA0kVAACEA0udA0tbA0ohAACSA0sfA0rlAACQAAFIAABUAAEUAAE-AAAeAAD6AABaA1CdA1BXA1AVA0_NA0-PA09ZA06jAADaA08lAACQAAEKAAESAABaAAAeAAB8AAD6A1YNA1XVA1WPA1VXA1UZA1TjA1SfA1RbA1QlA1PnA1OpAAEMAAEQAAEOAACWAAEUAACIAABeAAESAAD6AABaAAB8AAAeAAA2A-UBA7DDA42LA3hjA24VA2JPA1sJA1jTAAB8A1lRAABcA1ndAABeA1pXAACEA1rhAAEeAACSA14NA1vXAABKA1xTAABAA1zhAABIA11RAABgA13dAABiAACSA16XAACEA2CdA19TAAE-A1_bAAE8A2BRAADaAAAsA2ElAACOA2ITA2HRAAA2AACQAACmA2ZJA2MdAABeA2OTAAB8A2QNAAAeA2SRAABcA2YXA2XfA2WhAACYAACaAABGAACkA2hNA2cTAABAA2edAABiA2ghAABIAAEmA2ndA2kTAAE-A2mRAADaAAAsA2xRA2whA2vfA2sTAAA2A2uXAACcAACkAADIAACKA23TA22XA21fAAFCAADIAAB2AAAsA3INA3HXA28PAABKA2-dAABiA3ATAABMA3CfAAA4A3EJAAAeA3GhAABIAAEmAAAOA3MPA3LXAADkAAAOA3gTA3TJA3QdAABeA3SXAAEwAAAOA3VRAAA2A3fXA3YdAAE2A3ehA3dbA3cfAABYAADIAAAoAACKAAAOAADmA4VVA4AJA3vPA3mRAABcA3oTAAB8A3sdA3rhAAEmAAB0A3uXAACEAAAMA3xTAAB8A3zNAAAeA3_XA32RAABcA36dA35fAACIAACGA3-fA39hAACYAAB0AABGAAAMA4EPA4DXAACEAAAMA4UdA4LRA4KhA4JXAACSAAAMAAB0A4TXA4ShA4PNAAAmA4RTAAE4AAAsAAB0AAAMAAFGA41XA4oTA4fJA4aRAAA2A4edA4dhAAE4AAB0AADaA4jdA4ihAAE4AAB0A4nPA4mRAAA2AADaAAFGA40fA4rdAACIA4vPA4uRAAE0AADaA4zNA4yJAAAeAAFGAADmAAFCAAAMA7CPA5ZJA46NAAAeA5IXA49RAAEuA5HhA5ATAAEyA5CfAABmA5GVA5FdAAEmAABGAABAAACqA5YTA5XVA5WjA5NfAABmA5PRAAA2A5RdAAE-A5VhA5UlAAE6AACQAACSAAAMAAAOAADQA6LdA52RA5tXA5ehAACSA5sjA5hTAAA2A5jVAADaA5rNA5mfAACIA5qbA5plAACQAAFAAAAoAABAAAB0A5vTAAA2A51NA50VA5zjAADaAAAMAAAOAADQA6CNA6BXA56TAACkA6AbA59hAADwA5_fAACIAAFQAAF4AAFUA6KXA6JTA6GjAAE2A6IhAAE4AABIAAAsAAFUA6hRA6YNA6RVA6QlAAFyAAEYA6XXA6UTAAA2A6WfAAE0AAFEAAAOA6ghA6ffA6cXAAE0A6eTAAA2AADQAADIAACKA7BVA64NA6nTA6mlAADuAAEYA63XA62bA61jA60fA6znA6yZA6xlA6wpAAEMAAEWAAEYAADCAAEOAABGAABeAAF4AAFUA7AhA6_TA6-fA69lAAEIAAEYAADIAAAsAACKAABcAAAqA8rLA72PA7TVA7QjA7NNA7KTAABAA7MXAABKAAD6A7PhAAEeAAEsA7SXAACEAAAMA71TA7cjA7ZNA7YXAABKAAAOA7bhAAEeAAEsA70XA7zhA7qRA7hJAAEuA7pbA7kNAACkA7mdAACSA7ofAABYAADIAAAoA7ybA7tNAACkA7xJA7wdAAEmAADaAADKAAAoAAB0AAAMAAA8A8QTA8PfA8ONA77jAAA4A8FJA7-dAADIA8AVAABAA8EXA8DRAAAsAADaAAAMA8HVAABAA8NXA8MdA8LhAABYAAB0AAFGAAAMAAAkAABQA8qVA8XjA8WNA8VfAAA4AABQAAAkA8pXA8ofA8jdA8eJA8dhAAFwAAB0A8iNA8hhAAAmAAB0AAAkA8nRA8mJAABcAAFGAAF2AABQAAAMAAA8A-TPA-SNA9TTA9AJA8xRAAAsA8zXAACkA8_VA86hA83lAADuA85dAACKAACQA8-fA89jAAFCAAAMAABUAAAOA9MdA9HRA9EhAACaA9GfAABGAABUA9LVA9KXAACkAAFUAABcA9QVA9PlAADuAAEYA9SXAACkAAAOA9xJA9wXA9XRAAB2A9fdA9ahAACKA9ebA9dfAADIAABUAAEUA9vVA9ubA9tjA9snA9rfA9qZA9plA9opAAEMAAEiAAEkAAA-AABGAAF0AAF2AAEUAAA8AAD6A-RRA9-dA99XA98VA97bA94jAADaA96hAACSAAB0AAEUAAA8AAD6A-QVA-PjA-OfA-NbA-MXA-LnA-KZA-JlA-IpAAEMAAEWAAEYAAA-AAEOAAD6AAEUAAC6AABeAAA8AAC2AAAwAAAqBAYLA_hdA--RA-xJA-aVAABcA-wXA-dPAAEuA-nNA-gTAAAsA-ifAADIA-mDA-ljAABeAACGAAA8A-vDA-uTA-rfAABGA-tjAABeAACGAADmAAAkAAAOA-9PA-4jA-1VAADaA-3XAADkAAAOA-8XA-7hAACSAAB0AAAMAABaA_gVA_PPA_MjA_FNA_EXAABKAACUA_HJAABeA_LTA_KbAAE8AAFmAAAsA_OXAACEAAAMA_fJA_WTA_TfAAFEA_VjAABeAACGA_eDA_ZjAABeA_dXA_chAAFwAAB0AAAMAAA2AABaAABCBAXjA_yPA_vVA_sNA_nXAABKA_rRA_qlAACOAACWAACUA_uhAAEeAACMA_xXAADkAAAOBAIRA_3NA_2fAAA4AAEABAHDBAGJA_7VAABcBAFTBAEbBADXBACfBABhAABYAACMAAEAAAAOAAAoAADmAABaAAAkBAQTBAPVBAMNAABABAOfAAFCAAEAAABCBAWDBAVNBAUfAAA4AABGAACeAAA2AABEBB-PBB9JBBGRBAzNBAmdBAfXAAB2BAhTAAAsBAlVBAkjAADaAAAMAAAOBAoXAAB2BAqTAAAsBAyVBAxjBAwDBAvlAADOAACWAAD6AAAMAAAOBA3dBA2hAAEmAACqBBFhBA6XAAEuBBEjBBDDBBCVBBBTBBAfAACsAAECAADQAAAOAAAwAAAMAACMBBadBBXNBBWXBBLTAACkBBNhAACKBBVDBBUVBBTbBBSfAADIAAFgAAFmAABCAAA2AACUBBZhAAEmAACqBB8XBBxNBBeTAACkBBwDBBvVBBubBBtjBBsnBBrfBBqZBBplBBopAAEMAAEQAACWAAFiAABGAAFkAABEAAFmAABCAAA2BB7hBB6DBB5VBB4fBB3TAABYAABwAAECAABCAAAwAACMAACUAAA6AAAq"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 4, 8), (1, 4, 10), (2, 5, 9), (2, 5, 10), (2, 6, 9), (2, 6, 10), (3, 4, 8), (3, 4, 10), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927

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

#print axioms checked_024
#print axioms checked_025

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10927
