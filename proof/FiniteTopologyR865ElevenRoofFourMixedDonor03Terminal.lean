module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[27, 54, 216, 45, 360, 325, 1728, 390, 3456, 1539, 1560, 2565, 195, 2880, 13824, 3416, 350, 12312, 3078, 12614, 2611, 432, 12334, 12291, 24619, 15232, 2600, 23040, 24960, 27139, 20888, 24582, 413, 14854, 2590, 27160, 20485, 12677, 20867, 12480, 24773, 245, 20720, 24624, 20520, 238, 20678, 14896, 427, 27328, 2968, 20800, 2800, 2758, 2947, 24899, 24808, 12712, 12341, 24605, 12656, 24920, 20510, 371, 20531, 27648, 1960, 3120, 22400, 1925, 1904, 22064, 3115, 23555, 3395, 23576, 23744, 26152, 15400, 3304, 26432, 15680, 1589, 1862, 15365, 3101, 3269, 22022, 1582, 26117]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 15) fixedMasks 7 0 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 4 (.leaf 0) (.pivot 5 (.leaf 3) (.pivot 7 (.pivot 6 (.leaf 12) (.pivot 8 (.leaf 7) (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 9) (.pivot 11 (.leaf 11) (.leaf 67))) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 51)) (.leaf 60))) (.pivot 12 (.pivot 10 (.pivot 11 (.leaf 18) (.leaf 13)) (.leaf 70)) (.pivot 10 (.pivot 11 (.leaf 18) (.leaf 13)) (.leaf 70)))))) (.pivot 10 (.pivot 13 (.pivot 9 (.leaf 9) (.pivot 11 (.leaf 18) (.pivot 6 (.pivot 8 (.leaf 5) (.leaf 21)) (.leaf 52)))) (.pivot 8 (.pivot 6 (.leaf 5) (.pivot 9 (.leaf 9) (.pivot 11 (.leaf 18) (.leaf 52)))) (.leaf 21))) (.pivot 13 (.pivot 8 (.pivot 6 (.leaf 5) (.pivot 9 (.pivot 11 (.leaf 11) (.leaf 67)) (.leaf 6))) (.leaf 21)) (.pivot 8 (.pivot 6 (.leaf 5) (.pivot 9 (.pivot 11 (.leaf 11) (.leaf 67)) (.leaf 6))) (.leaf 21))))))) (.pivot 6 (.pivot 7 (.leaf 12) (.pivot 8 (.leaf 5) (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 9) (.pivot 11 (.leaf 11) (.leaf 8))) (.pivot 10 (.leaf 9) (.pivot 11 (.leaf 11) (.leaf 8)))) (.pivot 12 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 36) (.leaf 28))) (.pivot 4 (.pivot 5 (.leaf 1) (.pivot 10 (.pivot 11 (.leaf 18) (.leaf 26)) (.leaf 66))) (.pivot 11 (.pivot 10 (.leaf 18) (.leaf 10)) (.leaf 50))))))) (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 9) (.pivot 11 (.leaf 11) (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 36) (.leaf 65))))) (.pivot 10 (.leaf 9) (.pivot 11 (.leaf 11) (.pivot 4 (.pivot 5 (.leaf 1) (.pivot 7 (.pivot 8 (.leaf 7) (.leaf 4)) (.leaf 79))) (.pivot 8 (.pivot 7 (.leaf 7) (.leaf 2)) (.leaf 15)))))) (.pivot 12 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 36) (.pivot 4 (.pivot 5 (.leaf 1) (.pivot 7 (.pivot 8 (.leaf 7) (.leaf 4)) (.leaf 56))) (.pivot 8 (.pivot 7 (.leaf 7) (.leaf 2)) (.leaf 61))))) (.pivot 4 (.pivot 5 (.leaf 1) (.pivot 8 (.pivot 7 (.leaf 7) (.pivot 10 (.pivot 11 (.leaf 18) (.leaf 26)) (.leaf 6))) (.leaf 4))) (.pivot 7 (.pivot 8 (.leaf 7) (.pivot 10 (.pivot 11 (.leaf 18) (.leaf 13)) (.leaf 10))) (.leaf 2))))))) 7 0 (by decide +kernel)
theorem forces_000179 : MaskForcesClause (m := 15) fixedMasks 11 4 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.leaf 0) (.pivot 5 (.pivot 7 (.pivot 8 (.leaf 48) (.pivot 6 (.leaf 12) (.pivot 11 (.pivot 14 (.pivot 10 (.leaf 72) (.pivot 9 (.leaf 26) (.pivot 12 (.leaf 44) (.pivot 13 (.leaf 24) (.leaf 14))))) (.pivot 10 (.leaf 72) (.pivot 9 (.leaf 26) (.pivot 12 (.pivot 13 (.leaf 23) (.leaf 80)) (.leaf 51))))) (.pivot 14 (.pivot 13 (.leaf 24) (.pivot 9 (.pivot 10 (.leaf 9) (.pivot 12 (.leaf 44) (.leaf 81))) (.leaf 13))) (.pivot 9 (.pivot 10 (.leaf 9) (.pivot 12 (.pivot 13 (.leaf 23) (.leaf 65)) (.leaf 51))) (.leaf 13)))))) (.pivot 10 (.pivot 11 (.leaf 72) (.pivot 13 (.pivot 14 (.leaf 24) (.pivot 9 (.leaf 9) (.pivot 12 (.leaf 23) (.leaf 27)))) (.pivot 9 (.leaf 9) (.pivot 6 (.pivot 8 (.leaf 4) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 28)) (.leaf 25))) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 49)) (.leaf 39)))))) (.pivot 13 (.pivot 14 (.leaf 24) (.pivot 12 (.leaf 23) (.pivot 6 (.pivot 8 (.leaf 4) (.pivot 9 (.pivot 11 (.leaf 26) (.leaf 8)) (.leaf 68))) (.pivot 9 (.pivot 11 (.leaf 26) (.leaf 76)) (.leaf 6))))) (.pivot 6 (.pivot 8 (.leaf 4) (.pivot 11 (.pivot 9 (.leaf 26) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 28)) (.leaf 14))) (.leaf 8))) (.pivot 9 (.pivot 11 (.leaf 26) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 65)) (.leaf 39))) (.leaf 6)))))) (.pivot 7 (.pivot 6 (.leaf 12) (.pivot 8 (.pivot 11 (.pivot 14 (.pivot 9 (.leaf 54) (.pivot 10 (.leaf 8) (.pivot 12 (.leaf 38) (.pivot 13 (.leaf 28) (.leaf 14))))) (.pivot 9 (.leaf 54) (.pivot 10 (.leaf 8) (.pivot 12 (.pivot 13 (.leaf 23) (.leaf 43)) (.leaf 71))))) (.pivot 14 (.pivot 12 (.leaf 38) (.pivot 10 (.pivot 9 (.leaf 9) (.pivot 13 (.leaf 28) (.leaf 47))) (.leaf 67))) (.pivot 10 (.pivot 9 (.leaf 9) (.pivot 12 (.pivot 13 (.leaf 23) (.leaf 43)) (.leaf 27))) (.leaf 67)))) (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 9) (.pivot 11 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 27) (.leaf 43))) (.leaf 67))) (.pivot 13 (.pivot 10 (.leaf 9) (.pivot 11 (.pivot 14 (.leaf 29) (.leaf 51)) (.leaf 67))) (.leaf 60))) (.pivot 12 (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 73) (.leaf 43))) (.leaf 13)) (.leaf 70)) (.pivot 10 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 51)) (.leaf 60)) (.leaf 13)) (.leaf 70)))))) (.pivot 8 (.pivot 6 (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 74) (.pivot 9 (.leaf 9) (.pivot 12 (.leaf 23) (.pivot 14 (.leaf 55) (.leaf 27))))) (.pivot 11 (.leaf 74) (.pivot 9 (.leaf 9) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 43)) (.leaf 47))))) (.pivot 13 (.pivot 14 (.leaf 55) (.pivot 11 (.pivot 9 (.leaf 13) (.pivot 12 (.leaf 23) (.leaf 71))) (.leaf 67))) (.pivot 11 (.pivot 9 (.leaf 13) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 43)) (.leaf 14))) (.leaf 67)))) (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 9) (.pivot 11 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 27) (.leaf 43))) (.leaf 67))) (.pivot 14 (.pivot 10 (.leaf 9) (.pivot 11 (.pivot 13 (.leaf 29) (.leaf 39)) (.leaf 67))) (.leaf 42))) (.pivot 12 (.pivot 11 (.pivot 10 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 73) (.leaf 43))) (.leaf 6)) (.leaf 52)) (.pivot 11 (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 42)) (.leaf 39)) (.leaf 6)) (.leaf 52))))) (.leaf 21))))) 11 4 (by decide +kernel)
theorem forces_000454 : MaskForcesClause (m := 15) fixedMasks 3 12 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 9 (.pivot 7 (.leaf 12) (.pivot 8 (.pivot 10 (.leaf 9) (.pivot 11 (.leaf 13) (.pivot 12 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 51) (.leaf 65))) (.pivot 4 (.pivot 5 (.leaf 63) (.pivot 13 (.pivot 14 (.leaf 55) (.leaf 44)) (.leaf 78))) (.pivot 13 (.pivot 14 (.leaf 55) (.leaf 75)) (.leaf 17)))))) (.pivot 12 (.pivot 10 (.leaf 9) (.pivot 11 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 27) (.leaf 28))) (.leaf 8))) (.pivot 4 (.pivot 5 (.pivot 11 (.leaf 20) (.pivot 10 (.leaf 9) (.leaf 8))) (.pivot 13 (.pivot 10 (.leaf 9) (.pivot 11 (.pivot 14 (.leaf 29) (.leaf 44)) (.leaf 8))) (.leaf 57))) (.pivot 14 (.pivot 13 (.pivot 10 (.leaf 9) (.pivot 11 (.leaf 29) (.leaf 8))) (.leaf 17)) (.leaf 30)))))) (.pivot 12 (.pivot 7 (.leaf 12) (.pivot 8 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 51) (.pivot 4 (.pivot 5 (.leaf 63) (.pivot 10 (.pivot 11 (.leaf 74) (.leaf 26)) (.leaf 77))) (.pivot 10 (.pivot 11 (.leaf 74) (.leaf 35)) (.leaf 10))))) (.pivot 4 (.pivot 5 (.pivot 14 (.leaf 64) (.pivot 13 (.leaf 23) (.leaf 28))) (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 73) (.leaf 28))) (.leaf 26)) (.leaf 66))) (.pivot 11 (.pivot 10 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 73) (.leaf 28))) (.leaf 10)) (.leaf 50))))) (.pivot 4 (.pivot 5 (.pivot 8 (.leaf 63) (.pivot 7 (.leaf 12) (.pivot 10 (.pivot 11 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 27)) (.leaf 25))) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 68)) (.leaf 14))))) (.pivot 11 (.pivot 10 (.pivot 8 (.leaf 74) (.pivot 7 (.leaf 12) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 44)) (.leaf 57)))) (.pivot 7 (.leaf 12) (.pivot 8 (.pivot 13 (.pivot 14 (.leaf 55) (.leaf 44)) (.leaf 14)) (.leaf 66)))) (.leaf 26))) (.pivot 10 (.pivot 11 (.pivot 8 (.leaf 74) (.pivot 7 (.leaf 12) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 30)) (.leaf 17)))) (.pivot 13 (.pivot 14 (.pivot 7 (.leaf 12) (.pivot 8 (.leaf 55) (.leaf 50))) (.leaf 27)) (.leaf 17))) (.leaf 10))))) (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 9) (.pivot 11 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 27) (.pivot 4 (.pivot 5 (.leaf 20) (.pivot 7 (.pivot 8 (.leaf 54) (.leaf 4)) (.leaf 56))) (.pivot 7 (.pivot 8 (.leaf 54) (.leaf 61)) (.leaf 2))))) (.pivot 4 (.pivot 5 (.pivot 14 (.leaf 64) (.pivot 13 (.leaf 23) (.leaf 65))) (.pivot 7 (.pivot 8 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 38) (.leaf 65))) (.leaf 4)) (.leaf 79))) (.pivot 8 (.pivot 7 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 38) (.leaf 65))) (.leaf 2)) (.leaf 15))))) (.pivot 4 (.pivot 5 (.pivot 11 (.leaf 20) (.pivot 10 (.leaf 9) (.pivot 7 (.pivot 8 (.leaf 21) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 51)) (.leaf 81))) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 76)) (.leaf 39))))) (.pivot 8 (.pivot 7 (.pivot 11 (.leaf 54) (.pivot 10 (.leaf 9) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 44)) (.leaf 78)))) (.pivot 10 (.leaf 9) (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 44)) (.leaf 39)) (.leaf 79)))) (.leaf 4))) (.pivot 7 (.pivot 8 (.pivot 11 (.leaf 54) (.pivot 10 (.leaf 9) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 75)) (.leaf 17)))) (.pivot 13 (.pivot 14 (.pivot 10 (.leaf 9) (.pivot 11 (.leaf 29) (.leaf 15))) (.leaf 51)) (.leaf 17))) (.leaf 2)))) (.pivot 12 (.pivot 4 (.pivot 5 (.pivot 14 (.leaf 64) (.pivot 13 (.leaf 23) (.pivot 7 (.pivot 8 (.leaf 21) (.pivot 10 (.pivot 11 (.leaf 67) (.leaf 13)) (.leaf 80))) (.pivot 10 (.pivot 11 (.leaf 67) (.leaf 49)) (.leaf 6))))) (.pivot 8 (.pivot 7 (.pivot 14 (.leaf 38) (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 13 (.leaf 23) (.leaf 77))) (.leaf 26))) (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 73) (.leaf 56))) (.leaf 26)) (.leaf 6))) (.leaf 4))) (.pivot 7 (.pivot 8 (.pivot 14 (.leaf 38) (.pivot 13 (.leaf 23) (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 35)) (.leaf 10)))) (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 73) (.leaf 61))) (.leaf 13)) (.leaf 10))) (.leaf 2))) (.pivot 4 (.pivot 5 (.pivot 7 (.pivot 8 (.leaf 21) (.pivot 11 (.pivot 10 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 51)) (.leaf 14))) (.leaf 13))) (.pivot 10 (.pivot 11 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 27)) (.leaf 39))) (.leaf 6))) (.pivot 8 (.pivot 11 (.pivot 7 (.pivot 10 (.leaf 8) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 44)) (.leaf 14))) (.pivot 13 (.pivot 10 (.pivot 14 (.leaf 65) (.leaf 44)) (.leaf 6)) (.leaf 39))) (.leaf 26)) (.leaf 4))) (.pivot 5 (.pivot 7 (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 8) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 27)) (.leaf 17))) (.pivot 14 (.pivot 11 (.pivot 13 (.leaf 65) (.leaf 17)) (.leaf 13)) (.leaf 51))) (.leaf 10)) (.leaf 2)) (.pivot 7 (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 8) (.leaf 26)) (.leaf 4)) (.leaf 10)) (.leaf 2))))))) 3 12 (by decide +kernel)
theorem forces_000178 : MaskForcesClause (m := 15) fixedMasks 3 4 := by
  exact mask_tree_join 3 forces_000179 forces_000454
theorem forces_000002 : MaskForcesClause (m := 15) fixedMasks 3 0 := by
  exact mask_tree_join 2 forces_000003 forces_000178

#print axioms forces_000003
#print axioms forces_000179
#print axioms forces_000454
#print axioms forces_000178
#print axioms forces_000002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000867 : MaskForcesClause (m := 15) fixedMasks 13 2 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.leaf 3) (.pivot 4 (.pivot 7 (.pivot 8 (.leaf 32) (.pivot 6 (.leaf 2) (.pivot 11 (.pivot 14 (.pivot 10 (.leaf 85) (.pivot 9 (.leaf 11) (.pivot 12 (.leaf 36) (.pivot 13 (.leaf 59) (.leaf 14))))) (.pivot 10 (.leaf 85) (.pivot 9 (.leaf 11) (.pivot 12 (.pivot 13 (.leaf 17) (.leaf 80)) (.leaf 51))))) (.pivot 14 (.pivot 13 (.leaf 59) (.pivot 9 (.pivot 10 (.leaf 10) (.pivot 12 (.leaf 36) (.leaf 81))) (.leaf 13))) (.pivot 9 (.pivot 10 (.leaf 10) (.pivot 12 (.pivot 13 (.leaf 17) (.leaf 65)) (.leaf 51))) (.leaf 13)))))) (.pivot 10 (.pivot 11 (.leaf 85) (.pivot 13 (.pivot 14 (.leaf 59) (.pivot 9 (.leaf 10) (.pivot 12 (.leaf 17) (.leaf 27)))) (.pivot 9 (.leaf 10) (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 12 (.pivot 14 (.leaf 36) (.leaf 28)) (.leaf 25))) (.pivot 12 (.pivot 14 (.leaf 36) (.leaf 49)) (.leaf 39)))))) (.pivot 13 (.pivot 14 (.leaf 59) (.pivot 12 (.leaf 17) (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 9 (.pivot 11 (.leaf 11) (.leaf 8)) (.leaf 68))) (.pivot 9 (.pivot 11 (.leaf 11) (.leaf 76)) (.leaf 6))))) (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 12 (.pivot 14 (.leaf 36) (.leaf 28)) (.leaf 14))) (.leaf 8))) (.pivot 9 (.pivot 11 (.leaf 11) (.pivot 12 (.pivot 14 (.leaf 36) (.leaf 65)) (.leaf 39))) (.leaf 6)))))) (.pivot 8 (.pivot 6 (.leaf 5) (.pivot 7 (.pivot 10 (.pivot 13 (.pivot 9 (.leaf 69) (.pivot 11 (.leaf 8) (.pivot 12 (.leaf 37) (.pivot 14 (.leaf 28) (.leaf 27))))) (.pivot 9 (.leaf 69) (.pivot 11 (.leaf 8) (.pivot 12 (.pivot 14 (.leaf 36) (.leaf 43)) (.leaf 47))))) (.pivot 13 (.pivot 12 (.leaf 37) (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 14 (.leaf 28) (.leaf 71))) (.leaf 67))) (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 12 (.pivot 14 (.leaf 36) (.leaf 43)) (.leaf 14))) (.leaf 67)))) (.pivot 9 (.pivot 12 (.pivot 11 (.leaf 11) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 36) (.leaf 43))) (.leaf 67))) (.pivot 14 (.pivot 11 (.leaf 11) (.pivot 10 (.pivot 13 (.leaf 89) (.leaf 39)) (.leaf 67))) (.leaf 42))) (.pivot 12 (.pivot 11 (.pivot 10 (.pivot 13 (.leaf 84) (.pivot 14 (.leaf 36) (.leaf 43))) (.leaf 6)) (.leaf 52)) (.pivot 11 (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 42)) (.leaf 39)) (.leaf 6)) (.leaf 52)))))) (.pivot 7 (.pivot 6 (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 86) (.pivot 9 (.leaf 6) (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 40) (.leaf 27))))) (.pivot 11 (.leaf 86) (.pivot 9 (.leaf 6) (.pivot 12 (.pivot 14 (.leaf 36) (.leaf 43)) (.leaf 47))))) (.pivot 13 (.pivot 14 (.leaf 40) (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 12 (.leaf 39) (.leaf 71))) (.leaf 67))) (.pivot 11 (.pivot 9 (.leaf 11) (.pivot 12 (.pivot 14 (.leaf 36) (.leaf 43)) (.leaf 14))) (.leaf 67)))) (.pivot 9 (.pivot 12 (.pivot 11 (.leaf 11) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 36) (.leaf 43))) (.leaf 67))) (.pivot 13 (.pivot 11 (.leaf 11) (.pivot 10 (.pivot 14 (.leaf 89) (.leaf 51)) (.leaf 67))) (.leaf 60))) (.pivot 12 (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 84) (.pivot 14 (.leaf 36) (.leaf 43))) (.leaf 13)) (.leaf 70)) (.pivot 10 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 51)) (.leaf 60)) (.leaf 13)) (.leaf 70))))) (.leaf 21))))) 13 2 (by decide +kernel)
theorem forces_001142 : MaskForcesClause (m := 15) fixedMasks 5 10 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 9 (.pivot 8 (.leaf 5) (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.leaf 11) (.pivot 12 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 36) (.leaf 65))) (.pivot 4 (.pivot 5 (.leaf 41) (.pivot 13 (.pivot 14 (.leaf 40) (.leaf 44)) (.leaf 78))) (.pivot 13 (.pivot 14 (.leaf 40) (.leaf 75)) (.leaf 17)))))) (.pivot 12 (.pivot 11 (.leaf 11) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 36) (.leaf 28))) (.leaf 8))) (.pivot 4 (.pivot 5 (.pivot 10 (.leaf 82) (.pivot 11 (.leaf 11) (.leaf 8))) (.pivot 13 (.pivot 11 (.leaf 11) (.pivot 10 (.pivot 14 (.leaf 89) (.leaf 44)) (.leaf 8))) (.leaf 57))) (.pivot 14 (.pivot 13 (.pivot 10 (.leaf 89) (.pivot 11 (.leaf 11) (.leaf 8))) (.leaf 17)) (.leaf 30)))))) (.pivot 12 (.pivot 8 (.leaf 5) (.pivot 7 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 36) (.pivot 4 (.pivot 5 (.leaf 41) (.pivot 10 (.pivot 11 (.leaf 86) (.leaf 26)) (.leaf 77))) (.pivot 10 (.pivot 11 (.leaf 86) (.leaf 35)) (.leaf 10))))) (.pivot 4 (.pivot 5 (.pivot 13 (.leaf 58) (.pivot 14 (.leaf 36) (.leaf 28))) (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 84) (.pivot 14 (.leaf 36) (.leaf 28))) (.leaf 26)) (.leaf 66))) (.pivot 11 (.pivot 10 (.pivot 13 (.leaf 84) (.pivot 14 (.leaf 36) (.leaf 28))) (.leaf 10)) (.leaf 50))))) (.pivot 4 (.pivot 5 (.pivot 7 (.leaf 41) (.pivot 8 (.leaf 5) (.pivot 10 (.pivot 11 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 27)) (.leaf 25))) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 68)) (.leaf 14))))) (.pivot 11 (.pivot 10 (.pivot 7 (.leaf 86) (.pivot 8 (.leaf 5) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 44)) (.leaf 57)))) (.pivot 8 (.leaf 5) (.pivot 7 (.pivot 13 (.pivot 14 (.leaf 40) (.leaf 44)) (.leaf 14)) (.leaf 66)))) (.leaf 26))) (.pivot 10 (.pivot 11 (.pivot 7 (.leaf 86) (.pivot 8 (.leaf 5) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 30)) (.leaf 17)))) (.pivot 13 (.pivot 14 (.pivot 7 (.leaf 40) (.pivot 8 (.leaf 5) (.leaf 50))) (.leaf 27)) (.leaf 17))) (.leaf 10))))) (.pivot 9 (.pivot 12 (.pivot 11 (.leaf 11) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 36) (.pivot 4 (.pivot 5 (.leaf 82) (.pivot 7 (.pivot 8 (.leaf 69) (.leaf 4)) (.leaf 56))) (.pivot 7 (.pivot 8 (.leaf 69) (.leaf 61)) (.leaf 2))))) (.pivot 4 (.pivot 5 (.pivot 13 (.leaf 58) (.pivot 14 (.leaf 36) (.leaf 65))) (.pivot 7 (.pivot 8 (.pivot 13 (.leaf 37) (.pivot 14 (.leaf 36) (.leaf 65))) (.leaf 4)) (.leaf 79))) (.pivot 8 (.pivot 7 (.pivot 13 (.leaf 37) (.pivot 14 (.leaf 36) (.leaf 65))) (.leaf 2)) (.leaf 15))))) (.pivot 4 (.pivot 5 (.pivot 10 (.leaf 82) (.pivot 11 (.leaf 11) (.pivot 7 (.pivot 8 (.leaf 21) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 51)) (.leaf 81))) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 76)) (.leaf 39))))) (.pivot 8 (.pivot 7 (.pivot 10 (.leaf 69) (.pivot 11 (.leaf 11) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 44)) (.leaf 78)))) (.pivot 11 (.leaf 11) (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 89) (.leaf 44)) (.leaf 39)) (.leaf 79)))) (.leaf 4))) (.pivot 7 (.pivot 8 (.pivot 10 (.leaf 69) (.pivot 11 (.leaf 11) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 75)) (.leaf 17)))) (.pivot 13 (.pivot 14 (.pivot 10 (.leaf 89) (.pivot 11 (.leaf 11) (.leaf 15))) (.leaf 51)) (.leaf 17))) (.leaf 2)))) (.pivot 12 (.pivot 4 (.pivot 5 (.pivot 13 (.leaf 58) (.pivot 14 (.leaf 36) (.pivot 7 (.pivot 8 (.leaf 21) (.pivot 10 (.pivot 11 (.leaf 67) (.leaf 13)) (.leaf 80))) (.pivot 10 (.pivot 11 (.leaf 67) (.leaf 49)) (.leaf 6))))) (.pivot 8 (.pivot 7 (.pivot 13 (.leaf 37) (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 14 (.leaf 36) (.leaf 77))) (.leaf 26))) (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 84) (.pivot 14 (.leaf 36) (.leaf 56))) (.leaf 26)) (.leaf 6))) (.leaf 4))) (.pivot 7 (.pivot 8 (.pivot 13 (.leaf 37) (.pivot 14 (.leaf 36) (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 35)) (.leaf 10)))) (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 84) (.pivot 14 (.leaf 36) (.leaf 61))) (.leaf 13)) (.leaf 10))) (.leaf 2))) (.pivot 4 (.pivot 5 (.pivot 7 (.pivot 8 (.leaf 21) (.pivot 11 (.pivot 10 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 51)) (.leaf 14))) (.leaf 13))) (.pivot 10 (.pivot 11 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 27)) (.leaf 39))) (.leaf 6))) (.pivot 8 (.pivot 11 (.pivot 7 (.pivot 10 (.leaf 8) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 44)) (.leaf 14))) (.pivot 13 (.pivot 10 (.pivot 14 (.leaf 65) (.leaf 44)) (.leaf 6)) (.leaf 39))) (.leaf 26)) (.leaf 4))) (.pivot 5 (.pivot 7 (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 8) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 27)) (.leaf 17))) (.pivot 14 (.pivot 11 (.pivot 13 (.leaf 65) (.leaf 17)) (.leaf 13)) (.leaf 51))) (.leaf 10)) (.leaf 2)) (.pivot 7 (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 8) (.leaf 26)) (.leaf 4)) (.leaf 10)) (.leaf 2))))))) 5 10 (by decide +kernel)
theorem forces_000866 : MaskForcesClause (m := 15) fixedMasks 5 2 := by
  exact mask_tree_join 3 forces_000867 forces_001142
theorem forces_001554 : MaskForcesClause (m := 15) fixedMasks 17 6 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 10 (.pivot 13 (.pivot 3 (.pivot 5 (.pivot 6 (.leaf 2) (.pivot 9 (.leaf 10) (.pivot 8 (.leaf 21) (.pivot 11 (.leaf 67) (.leaf 13))))) (.pivot 6 (.leaf 2) (.pivot 9 (.leaf 10) (.pivot 8 (.pivot 14 (.leaf 28) (.pivot 11 (.leaf 8) (.pivot 12 (.leaf 17) (.leaf 27)))) (.pivot 11 (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 65) (.leaf 51))) (.leaf 13)))))) (.pivot 5 (.pivot 8 (.leaf 21) (.pivot 11 (.leaf 67) (.pivot 6 (.pivot 12 (.leaf 39) (.pivot 9 (.leaf 6) (.pivot 14 (.leaf 43) (.leaf 27)))) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 43) (.leaf 51))) (.leaf 13))))) (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 65) (.leaf 44))) (.leaf 26))) (.pivot 8 (.pivot 11 (.leaf 8) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 28) (.leaf 44))) (.leaf 26))) (.leaf 4))))) (.pivot 3 (.pivot 6 (.leaf 2) (.pivot 8 (.pivot 9 (.leaf 10) (.pivot 11 (.leaf 8) (.pivot 12 (.pivot 14 (.leaf 30) (.leaf 31)) (.leaf 33)))) (.pivot 12 (.pivot 14 (.pivot 9 (.leaf 10) (.pivot 11 (.leaf 75) (.leaf 13))) (.leaf 31)) (.leaf 19)))) (.pivot 5 (.pivot 8 (.leaf 21) (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.leaf 67) (.pivot 12 (.pivot 14 (.leaf 42) (.leaf 31)) (.leaf 33)))) (.pivot 12 (.pivot 11 (.leaf 67) (.pivot 9 (.pivot 14 (.leaf 71) (.leaf 31)) (.leaf 13))) (.leaf 19)))) (.pivot 12 (.pivot 14 (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.leaf 76) (.leaf 26))) (.pivot 8 (.pivot 9 (.leaf 68) (.pivot 11 (.leaf 8) (.leaf 26))) (.leaf 4))) (.leaf 31)) (.leaf 22))))) (.pivot 13 (.pivot 3 (.pivot 6 (.leaf 2) (.pivot 8 (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 28) (.pivot 9 (.pivot 11 (.leaf 50) (.leaf 18)) (.leaf 87)))) (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 35) (.leaf 51))) (.leaf 18)) (.leaf 83)))) (.pivot 5 (.pivot 8 (.leaf 21) (.pivot 6 (.pivot 11 (.pivot 9 (.leaf 52) (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 43) (.leaf 87)))) (.leaf 18)) (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 47) (.pivot 14 (.leaf 43) (.leaf 51))) (.leaf 18)) (.leaf 83)))) (.pivot 9 (.pivot 11 (.pivot 6 (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 49) (.leaf 44))) (.pivot 8 (.pivot 12 (.leaf 25) (.pivot 14 (.leaf 28) (.leaf 44))) (.leaf 4))) (.leaf 18)) (.leaf 88)))) (.pivot 11 (.pivot 9 (.pivot 3 (.pivot 8 (.leaf 50) (.pivot 6 (.leaf 2) (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 31)) (.leaf 19)))) (.pivot 5 (.pivot 6 (.leaf 52) (.pivot 8 (.leaf 21) (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 31)) (.leaf 19)))) (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 31)) (.leaf 22)))) (.pivot 12 (.pivot 14 (.pivot 3 (.pivot 6 (.leaf 2) (.pivot 8 (.leaf 30) (.leaf 83))) (.pivot 5 (.pivot 6 (.leaf 42) (.pivot 8 (.leaf 21) (.leaf 83))) (.leaf 88))) (.leaf 31)) (.leaf 14))) (.leaf 18)))) (.pivot 10 (.pivot 13 (.pivot 3 (.pivot 9 (.leaf 10) (.pivot 11 (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 65) (.pivot 6 (.pivot 8 (.leaf 15) (.leaf 7)) (.leaf 46)))) (.pivot 6 (.pivot 8 (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 61) (.leaf 27))) (.leaf 7)) (.leaf 53)))) (.pivot 5 (.pivot 11 (.leaf 67) (.pivot 9 (.pivot 8 (.pivot 6 (.leaf 70) (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 43) (.leaf 46)))) (.leaf 7)) (.pivot 6 (.pivot 8 (.pivot 12 (.leaf 60) (.pivot 14 (.leaf 43) (.leaf 27))) (.leaf 7)) (.leaf 53)))) (.pivot 6 (.pivot 8 (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 80) (.leaf 44))) (.pivot 11 (.pivot 12 (.leaf 81) (.pivot 14 (.leaf 65) (.leaf 44))) (.leaf 26))) (.leaf 7)) (.leaf 45)))) (.pivot 8 (.pivot 6 (.pivot 3 (.pivot 11 (.leaf 15) (.pivot 9 (.leaf 10) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 31)) (.leaf 33)))) (.pivot 5 (.pivot 9 (.leaf 70) (.pivot 11 (.leaf 67) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 31)) (.leaf 33)))) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 31)) (.leaf 22)))) (.pivot 12 (.pivot 14 (.pivot 3 (.pivot 9 (.leaf 10) (.pivot 11 (.leaf 75) (.leaf 53))) (.pivot 5 (.pivot 9 (.leaf 71) (.pivot 11 (.leaf 67) (.leaf 53))) (.leaf 45))) (.leaf 31)) (.leaf 39))) (.leaf 7))) (.pivot 8 (.pivot 6 (.pivot 13 (.pivot 3 (.pivot 14 (.leaf 61) (.pivot 12 (.leaf 17) (.pivot 9 (.pivot 11 (.leaf 13) (.leaf 18)) (.leaf 87)))) (.pivot 5 (.pivot 12 (.leaf 60) (.pivot 11 (.pivot 9 (.leaf 13) (.pivot 14 (.leaf 43) (.leaf 87))) (.leaf 18))) (.pivot 9 (.pivot 11 (.leaf 13) (.leaf 18)) (.leaf 88)))) (.pivot 11 (.pivot 9 (.leaf 13) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 31)) (.leaf 14))) (.leaf 18))) (.pivot 9 (.pivot 11 (.pivot 12 (.pivot 14 (.leaf 27) (.pivot 13 (.pivot 3 (.leaf 17) (.pivot 5 (.leaf 47) (.leaf 45))) (.leaf 31))) (.pivot 13 (.pivot 14 (.pivot 3 (.leaf 35) (.pivot 5 (.leaf 43) (.leaf 45))) (.leaf 46)) (.leaf 39))) (.leaf 18)) (.leaf 6))) (.leaf 7)))) 17 6 (by decide +kernel)
theorem forces_001965 : MaskForcesClause (m := 15) fixedMasks 1 22 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 3 (.pivot 8 (.pivot 6 (.leaf 4) (.pivot 7 (.pivot 10 (.pivot 13 (.pivot 9 (.leaf 66) (.pivot 11 (.leaf 8) (.pivot 12 (.leaf 57) (.pivot 14 (.leaf 28) (.leaf 27))))) (.pivot 9 (.leaf 66) (.pivot 11 (.leaf 8) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 31)) (.leaf 33))))) (.pivot 13 (.pivot 12 (.leaf 57) (.pivot 11 (.pivot 9 (.leaf 26) (.pivot 14 (.leaf 28) (.leaf 87))) (.leaf 18))) (.pivot 11 (.pivot 9 (.leaf 26) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 31)) (.leaf 14))) (.leaf 18)))) (.pivot 9 (.pivot 12 (.pivot 11 (.leaf 26) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 44) (.leaf 31))) (.leaf 18))) (.pivot 14 (.pivot 11 (.leaf 26) (.pivot 10 (.pivot 13 (.leaf 77) (.leaf 39)) (.leaf 18))) (.leaf 46))) (.pivot 12 (.pivot 11 (.pivot 10 (.pivot 13 (.leaf 78) (.pivot 14 (.leaf 44) (.leaf 31))) (.leaf 6)) (.leaf 53)) (.pivot 11 (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 46)) (.leaf 39)) (.leaf 6)) (.leaf 53)))))) (.pivot 7 (.pivot 6 (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 79) (.pivot 9 (.leaf 6) (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 56) (.leaf 27))))) (.pivot 11 (.leaf 79) (.pivot 9 (.leaf 6) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 31)) (.leaf 33))))) (.pivot 13 (.pivot 14 (.leaf 56) (.pivot 11 (.pivot 9 (.leaf 26) (.pivot 12 (.leaf 39) (.leaf 87))) (.leaf 18))) (.pivot 11 (.pivot 9 (.leaf 26) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 31)) (.leaf 14))) (.leaf 18)))) (.pivot 9 (.pivot 12 (.pivot 11 (.leaf 26) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 44) (.leaf 31))) (.leaf 18))) (.pivot 13 (.pivot 11 (.leaf 26) (.pivot 10 (.pivot 14 (.leaf 77) (.leaf 51)) (.leaf 18))) (.leaf 19))) (.pivot 12 (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 78) (.pivot 14 (.leaf 44) (.leaf 31))) (.leaf 13)) (.leaf 83)) (.pivot 10 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 51)) (.leaf 19)) (.leaf 13)) (.leaf 83))))) (.leaf 7))) (.pivot 6 (.pivot 9 (.pivot 12 (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 27) (.leaf 31))) (.leaf 18))) (.pivot 8 (.pivot 11 (.leaf 13) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 51) (.leaf 31))) (.leaf 18))) (.leaf 7))) (.pivot 14 (.pivot 13 (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.leaf 49) (.leaf 18))) (.pivot 8 (.pivot 10 (.leaf 80) (.pivot 11 (.leaf 13) (.leaf 18))) (.leaf 7))) (.leaf 17)) (.leaf 62))) (.pivot 11 (.pivot 12 (.pivot 10 (.pivot 7 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 76) (.leaf 31))) (.pivot 8 (.pivot 13 (.leaf 81) (.pivot 14 (.leaf 51) (.leaf 31))) (.leaf 7))) (.leaf 10)) (.pivot 14 (.pivot 10 (.pivot 13 (.leaf 65) (.leaf 17)) (.leaf 10)) (.leaf 62))) (.leaf 34))) (.pivot 8 (.pivot 7 (.pivot 11 (.pivot 14 (.pivot 10 (.leaf 8) (.pivot 9 (.pivot 12 (.leaf 27) (.pivot 13 (.leaf 28) (.leaf 17))) (.leaf 10))) (.pivot 12 (.pivot 10 (.leaf 8) (.pivot 9 (.pivot 13 (.leaf 25) (.leaf 31)) (.leaf 10))) (.leaf 62))) (.pivot 14 (.pivot 9 (.pivot 10 (.pivot 12 (.leaf 68) (.pivot 13 (.leaf 28) (.leaf 17))) (.leaf 18)) (.leaf 34)) (.pivot 9 (.pivot 10 (.pivot 12 (.pivot 13 (.leaf 14) (.leaf 31)) (.leaf 62)) (.leaf 18)) (.leaf 34)))) (.leaf 2)) (.leaf 16)))) (.leaf 1)) 1 22 (by decide +kernel)

#print axioms forces_000867
#print axioms forces_001142
#print axioms forces_000866
#print axioms forces_001554
#print axioms forces_001965

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_001553 : MaskForcesClause (m := 15) fixedMasks 1 6 := by
  exact mask_tree_join 4 forces_001554 forces_001965
theorem forces_000865 : MaskForcesClause (m := 15) fixedMasks 1 2 := by
  exact mask_tree_join 2 forces_000866 forces_001553
theorem forces_000001 : MaskForcesClause (m := 15) fixedMasks 1 0 := by
  exact mask_tree_join 1 forces_000002 forces_000865
theorem forces_002243 : MaskForcesClause (m := 15) fixedMasks 22 1 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.leaf 1) (.pivot 3 (.pivot 6 (.pivot 8 (.leaf 16) (.pivot 7 (.leaf 2) (.pivot 11 (.pivot 14 (.pivot 9 (.leaf 34) (.pivot 10 (.leaf 18) (.pivot 12 (.leaf 62) (.pivot 13 (.leaf 31) (.leaf 14))))) (.pivot 9 (.leaf 34) (.pivot 10 (.leaf 18) (.pivot 12 (.pivot 13 (.leaf 17) (.leaf 28)) (.leaf 68))))) (.pivot 14 (.pivot 12 (.leaf 62) (.pivot 10 (.pivot 9 (.leaf 10) (.pivot 13 (.leaf 31) (.leaf 25))) (.leaf 8))) (.pivot 10 (.pivot 9 (.leaf 10) (.pivot 12 (.pivot 13 (.leaf 17) (.leaf 28)) (.leaf 27))) (.leaf 8)))))) (.pivot 9 (.pivot 11 (.leaf 34) (.pivot 12 (.pivot 14 (.leaf 62) (.pivot 10 (.leaf 10) (.pivot 13 (.leaf 17) (.leaf 65)))) (.pivot 10 (.leaf 10) (.pivot 7 (.pivot 8 (.leaf 7) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 51)) (.leaf 81))) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 76)) (.leaf 39)))))) (.pivot 12 (.pivot 14 (.leaf 62) (.pivot 13 (.leaf 17) (.pivot 7 (.pivot 8 (.leaf 7) (.pivot 10 (.pivot 11 (.leaf 18) (.leaf 13)) (.leaf 80))) (.pivot 10 (.pivot 11 (.leaf 18) (.leaf 49)) (.leaf 6))))) (.pivot 7 (.pivot 8 (.leaf 7) (.pivot 11 (.pivot 10 (.leaf 18) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 51)) (.leaf 14))) (.leaf 13))) (.pivot 10 (.pivot 11 (.leaf 18) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 27)) (.leaf 39))) (.leaf 6)))))) (.pivot 8 (.pivot 7 (.leaf 7) (.pivot 6 (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 83) (.pivot 11 (.leaf 13) (.pivot 13 (.leaf 19) (.pivot 14 (.leaf 51) (.leaf 65))))) (.pivot 10 (.leaf 83) (.pivot 11 (.leaf 13) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 44)) (.leaf 78))))) (.pivot 12 (.pivot 13 (.leaf 19) (.pivot 11 (.pivot 10 (.leaf 18) (.pivot 14 (.leaf 51) (.leaf 77))) (.leaf 26))) (.pivot 11 (.pivot 10 (.leaf 18) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 44)) (.leaf 14))) (.leaf 26)))) (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 18) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 31) (.leaf 44))) (.leaf 26))) (.pivot 14 (.pivot 11 (.leaf 18) (.pivot 9 (.pivot 12 (.leaf 87) (.leaf 39)) (.leaf 26))) (.leaf 56))) (.pivot 13 (.pivot 11 (.pivot 9 (.pivot 12 (.leaf 33) (.pivot 14 (.leaf 31) (.leaf 44))) (.leaf 6)) (.leaf 79)) (.pivot 11 (.pivot 9 (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 56)) (.leaf 39)) (.leaf 6)) (.leaf 79)))))) (.pivot 6 (.pivot 7 (.pivot 9 (.pivot 12 (.pivot 11 (.leaf 53) (.pivot 10 (.leaf 6) (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 46) (.leaf 65))))) (.pivot 11 (.leaf 53) (.pivot 10 (.leaf 6) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 44)) (.leaf 78))))) (.pivot 12 (.pivot 14 (.leaf 46) (.pivot 11 (.pivot 10 (.leaf 18) (.pivot 13 (.leaf 39) (.leaf 77))) (.leaf 26))) (.pivot 11 (.pivot 10 (.leaf 18) (.pivot 13 (.pivot 14 (.leaf 31) (.leaf 44)) (.leaf 14))) (.leaf 26)))) (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 18) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 31) (.leaf 44))) (.leaf 26))) (.pivot 12 (.pivot 11 (.leaf 18) (.pivot 9 (.pivot 14 (.leaf 87) (.leaf 28)) (.leaf 26))) (.leaf 57))) (.pivot 13 (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 33) (.pivot 14 (.leaf 31) (.leaf 44))) (.leaf 8)) (.leaf 66)) (.pivot 9 (.pivot 11 (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 28)) (.leaf 57)) (.leaf 8)) (.leaf 66))))) (.leaf 4))))) 22 1 (by decide +kernel)
theorem forces_002518 : MaskForcesClause (m := 15) fixedMasks 6 17 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 10 (.pivot 8 (.leaf 7) (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.leaf 18) (.pivot 12 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 46) (.pivot 3 (.pivot 5 (.leaf 45) (.leaf 43)) (.leaf 35)))) (.pivot 14 (.pivot 13 (.leaf 31) (.pivot 3 (.pivot 5 (.leaf 45) (.leaf 47)) (.leaf 17))) (.leaf 27))))) (.pivot 13 (.pivot 11 (.leaf 18) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 31) (.leaf 51))) (.leaf 13))) (.pivot 3 (.pivot 5 (.pivot 9 (.leaf 88) (.pivot 11 (.leaf 18) (.leaf 13))) (.pivot 12 (.pivot 11 (.leaf 18) (.pivot 9 (.pivot 14 (.leaf 87) (.leaf 43)) (.leaf 13))) (.leaf 60))) (.pivot 14 (.pivot 12 (.pivot 9 (.leaf 87) (.pivot 11 (.leaf 18) (.leaf 13))) (.leaf 17)) (.leaf 61)))))) (.pivot 13 (.pivot 8 (.leaf 7) (.pivot 6 (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 31) (.pivot 3 (.pivot 5 (.leaf 45) (.pivot 9 (.pivot 11 (.leaf 53) (.leaf 67)) (.leaf 71))) (.pivot 9 (.pivot 11 (.leaf 53) (.leaf 75)) (.leaf 10))))) (.pivot 3 (.pivot 5 (.pivot 12 (.leaf 22) (.pivot 14 (.leaf 31) (.leaf 51))) (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 33) (.pivot 14 (.leaf 31) (.leaf 51))) (.leaf 67)) (.leaf 70))) (.pivot 11 (.pivot 9 (.pivot 12 (.leaf 33) (.pivot 14 (.leaf 31) (.leaf 51))) (.leaf 10)) (.leaf 15))))) (.pivot 3 (.pivot 5 (.pivot 6 (.leaf 45) (.pivot 8 (.leaf 7) (.pivot 9 (.pivot 11 (.leaf 26) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 65)) (.leaf 81))) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 80)) (.leaf 14))))) (.pivot 11 (.pivot 9 (.pivot 6 (.leaf 53) (.pivot 8 (.leaf 7) (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 43)) (.leaf 60)))) (.pivot 8 (.leaf 7) (.pivot 6 (.pivot 12 (.pivot 14 (.leaf 46) (.leaf 43)) (.leaf 14)) (.leaf 70)))) (.leaf 67))) (.pivot 9 (.pivot 11 (.pivot 6 (.leaf 53) (.pivot 8 (.leaf 7) (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 61)) (.leaf 17)))) (.pivot 12 (.pivot 14 (.pivot 6 (.leaf 46) (.pivot 8 (.leaf 7) (.leaf 15))) (.leaf 65)) (.leaf 17))) (.leaf 10))))) (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 18) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 31) (.pivot 3 (.pivot 5 (.leaf 88) (.pivot 6 (.pivot 8 (.leaf 83) (.leaf 21)) (.leaf 42))) (.pivot 6 (.pivot 8 (.leaf 83) (.leaf 30)) (.leaf 2))))) (.pivot 3 (.pivot 5 (.pivot 12 (.leaf 22) (.pivot 14 (.leaf 31) (.leaf 27))) (.pivot 6 (.pivot 8 (.pivot 12 (.leaf 19) (.pivot 14 (.leaf 31) (.leaf 27))) (.leaf 21)) (.leaf 52))) (.pivot 8 (.pivot 6 (.pivot 12 (.leaf 19) (.pivot 14 (.leaf 31) (.leaf 27))) (.leaf 2)) (.leaf 50))))) (.pivot 3 (.pivot 5 (.pivot 9 (.leaf 88) (.pivot 11 (.leaf 18) (.pivot 6 (.pivot 8 (.leaf 4) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 28)) (.leaf 25))) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 49)) (.leaf 39))))) (.pivot 8 (.pivot 6 (.pivot 9 (.leaf 83) (.pivot 11 (.leaf 18) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 43)) (.leaf 47)))) (.pivot 11 (.leaf 18) (.pivot 9 (.pivot 12 (.pivot 14 (.leaf 87) (.leaf 43)) (.leaf 39)) (.leaf 52)))) (.leaf 21))) (.pivot 6 (.pivot 8 (.pivot 9 (.leaf 83) (.pivot 11 (.leaf 18) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 35)) (.leaf 17)))) (.pivot 12 (.pivot 14 (.pivot 9 (.leaf 87) (.pivot 11 (.leaf 18) (.leaf 50))) (.leaf 28)) (.leaf 17))) (.leaf 2)))) (.pivot 13 (.pivot 3 (.pivot 5 (.pivot 12 (.leaf 22) (.pivot 14 (.leaf 31) (.pivot 6 (.pivot 8 (.leaf 4) (.pivot 9 (.pivot 11 (.leaf 26) (.leaf 8)) (.leaf 68))) (.pivot 9 (.pivot 11 (.leaf 26) (.leaf 76)) (.leaf 6))))) (.pivot 8 (.pivot 6 (.pivot 12 (.leaf 19) (.pivot 11 (.pivot 9 (.leaf 13) (.pivot 14 (.leaf 31) (.leaf 71))) (.leaf 67))) (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 33) (.pivot 14 (.leaf 31) (.leaf 42))) (.leaf 67)) (.leaf 6))) (.leaf 21))) (.pivot 6 (.pivot 8 (.pivot 12 (.leaf 19) (.pivot 14 (.leaf 31) (.pivot 9 (.pivot 11 (.leaf 13) (.leaf 75)) (.leaf 10)))) (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 33) (.pivot 14 (.leaf 31) (.leaf 30))) (.leaf 8)) (.leaf 10))) (.leaf 2))) (.pivot 3 (.pivot 5 (.pivot 6 (.pivot 8 (.leaf 4) (.pivot 11 (.pivot 9 (.leaf 26) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 28)) (.leaf 14))) (.leaf 8))) (.pivot 9 (.pivot 11 (.leaf 26) (.pivot 12 (.pivot 14 (.leaf 44) (.leaf 65)) (.leaf 39))) (.leaf 6))) (.pivot 8 (.pivot 11 (.pivot 6 (.pivot 9 (.leaf 13) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 43)) (.leaf 14))) (.pivot 12 (.pivot 9 (.pivot 14 (.leaf 27) (.leaf 43)) (.leaf 6)) (.leaf 39))) (.leaf 67)) (.leaf 21))) (.pivot 5 (.pivot 6 (.pivot 9 (.pivot 8 (.pivot 11 (.leaf 13) (.pivot 12 (.pivot 14 (.leaf 51) (.leaf 65)) (.leaf 17))) (.pivot 14 (.pivot 11 (.pivot 12 (.leaf 27) (.leaf 17)) (.leaf 8)) (.leaf 28))) (.leaf 10)) (.leaf 2)) (.pivot 6 (.pivot 9 (.pivot 8 (.pivot 11 (.leaf 13) (.leaf 67)) (.leaf 21)) (.leaf 10)) (.leaf 2))))))) 6 17 (by decide +kernel)

#print axioms forces_001553
#print axioms forces_000865
#print axioms forces_000001
#print axioms forces_002243
#print axioms forces_002518

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002242 : MaskForcesClause (m := 15) fixedMasks 6 1 := by
  exact mask_tree_join 4 forces_002243 forces_002518
theorem forces_002930 : MaskForcesClause (m := 15) fixedMasks 10 5 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 9 (.pivot 12 (.pivot 4 (.pivot 5 (.pivot 7 (.leaf 2) (.pivot 10 (.leaf 10) (.pivot 8 (.leaf 4) (.pivot 11 (.leaf 26) (.leaf 8))))) (.pivot 7 (.leaf 2) (.pivot 10 (.leaf 10) (.pivot 8 (.pivot 14 (.leaf 51) (.pivot 11 (.leaf 13) (.pivot 13 (.leaf 17) (.leaf 65)))) (.pivot 11 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 27) (.leaf 28))) (.leaf 8)))))) (.pivot 5 (.pivot 8 (.leaf 4) (.pivot 11 (.leaf 26) (.pivot 7 (.pivot 13 (.leaf 39) (.pivot 10 (.leaf 6) (.pivot 14 (.leaf 44) (.leaf 65)))) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 44) (.leaf 28))) (.leaf 8))))) (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 27) (.leaf 43))) (.leaf 67))) (.pivot 8 (.pivot 11 (.leaf 13) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 51) (.leaf 43))) (.leaf 67))) (.leaf 21))))) (.pivot 4 (.pivot 7 (.leaf 2) (.pivot 8 (.pivot 10 (.leaf 10) (.pivot 11 (.leaf 13) (.pivot 13 (.pivot 14 (.leaf 61) (.leaf 36)) (.leaf 84)))) (.pivot 13 (.pivot 14 (.pivot 10 (.leaf 10) (.pivot 11 (.leaf 35) (.leaf 8))) (.leaf 36)) (.leaf 37)))) (.pivot 5 (.pivot 8 (.leaf 4) (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.leaf 26) (.pivot 13 (.pivot 14 (.leaf 56) (.leaf 36)) (.leaf 84)))) (.pivot 13 (.pivot 11 (.leaf 26) (.pivot 10 (.pivot 14 (.leaf 77) (.leaf 36)) (.leaf 8))) (.leaf 37)))) (.pivot 13 (.pivot 14 (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.leaf 49) (.leaf 67))) (.pivot 8 (.pivot 10 (.leaf 80) (.pivot 11 (.leaf 13) (.leaf 67))) (.leaf 21))) (.leaf 36)) (.leaf 58))))) (.pivot 12 (.pivot 4 (.pivot 7 (.leaf 2) (.pivot 8 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 51) (.pivot 10 (.pivot 11 (.leaf 15) (.leaf 11)) (.leaf 89)))) (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 75) (.leaf 28))) (.leaf 11)) (.leaf 69)))) (.pivot 5 (.pivot 8 (.leaf 4) (.pivot 7 (.pivot 11 (.pivot 10 (.leaf 79) (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 44) (.leaf 89)))) (.leaf 11)) (.pivot 10 (.pivot 11 (.pivot 13 (.leaf 78) (.pivot 14 (.leaf 44) (.leaf 28))) (.leaf 11)) (.leaf 69)))) (.pivot 10 (.pivot 11 (.pivot 7 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 76) (.leaf 43))) (.pivot 8 (.pivot 13 (.leaf 81) (.pivot 14 (.leaf 51) (.leaf 43))) (.leaf 21))) (.leaf 11)) (.leaf 82)))) (.pivot 11 (.pivot 10 (.pivot 4 (.pivot 8 (.leaf 15) (.pivot 7 (.leaf 2) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 36)) (.leaf 37)))) (.pivot 5 (.pivot 7 (.leaf 79) (.pivot 8 (.leaf 4) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 36)) (.leaf 37)))) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 36)) (.leaf 58)))) (.pivot 13 (.pivot 14 (.pivot 4 (.pivot 7 (.leaf 2) (.pivot 8 (.leaf 61) (.leaf 69))) (.pivot 5 (.pivot 7 (.leaf 56) (.pivot 8 (.leaf 4) (.leaf 69))) (.leaf 82))) (.leaf 36)) (.leaf 14))) (.leaf 11)))) (.pivot 9 (.pivot 12 (.pivot 4 (.pivot 10 (.leaf 10) (.pivot 11 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 27) (.pivot 7 (.pivot 8 (.leaf 50) (.leaf 5)) (.leaf 40)))) (.pivot 7 (.pivot 8 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 30) (.leaf 65))) (.leaf 5)) (.leaf 86)))) (.pivot 5 (.pivot 11 (.leaf 26) (.pivot 10 (.pivot 8 (.pivot 7 (.leaf 66) (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 44) (.leaf 40)))) (.leaf 5)) (.pivot 7 (.pivot 8 (.pivot 13 (.leaf 57) (.pivot 14 (.leaf 44) (.leaf 65))) (.leaf 5)) (.leaf 86)))) (.pivot 7 (.pivot 8 (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 68) (.leaf 43))) (.pivot 11 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 27) (.leaf 43))) (.leaf 67))) (.leaf 5)) (.leaf 41)))) (.pivot 8 (.pivot 7 (.pivot 4 (.pivot 11 (.leaf 50) (.pivot 10 (.leaf 10) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 36)) (.leaf 84)))) (.pivot 5 (.pivot 10 (.leaf 66) (.pivot 11 (.leaf 26) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 36)) (.leaf 84)))) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 36)) (.leaf 58)))) (.pivot 13 (.pivot 14 (.pivot 4 (.pivot 10 (.leaf 10) (.pivot 11 (.leaf 35) (.leaf 86))) (.pivot 5 (.pivot 10 (.leaf 77) (.pivot 11 (.leaf 26) (.leaf 86))) (.leaf 41))) (.leaf 36)) (.leaf 39))) (.leaf 5))) (.pivot 8 (.pivot 7 (.pivot 12 (.pivot 4 (.pivot 14 (.leaf 30) (.pivot 13 (.leaf 17) (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 11)) (.leaf 89)))) (.pivot 5 (.pivot 13 (.leaf 57) (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 14 (.leaf 44) (.leaf 89))) (.leaf 11))) (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 11)) (.leaf 82)))) (.pivot 11 (.pivot 10 (.leaf 8) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 36)) (.leaf 14))) (.leaf 11))) (.pivot 10 (.pivot 11 (.pivot 12 (.pivot 4 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 75) (.leaf 40))) (.pivot 5 (.pivot 13 (.leaf 78) (.pivot 14 (.leaf 44) (.leaf 40))) (.leaf 41))) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 36)) (.leaf 39))) (.leaf 11)) (.leaf 6))) (.leaf 5)))) 10 5 (by decide +kernel)
theorem forces_003341 : MaskForcesClause (m := 15) fixedMasks 2 13 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 4 (.pivot 8 (.pivot 7 (.leaf 21) (.pivot 6 (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 70) (.pivot 11 (.leaf 13) (.pivot 13 (.leaf 60) (.pivot 14 (.leaf 51) (.leaf 65))))) (.pivot 10 (.leaf 70) (.pivot 11 (.leaf 13) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 36)) (.leaf 84))))) (.pivot 12 (.pivot 13 (.leaf 60) (.pivot 11 (.pivot 10 (.leaf 67) (.pivot 14 (.leaf 51) (.leaf 89))) (.leaf 11))) (.pivot 11 (.pivot 10 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 36)) (.leaf 14))) (.leaf 11)))) (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 67) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 43) (.leaf 36))) (.leaf 11))) (.pivot 14 (.pivot 11 (.leaf 67) (.pivot 9 (.pivot 12 (.leaf 71) (.leaf 39)) (.leaf 11))) (.leaf 40))) (.pivot 13 (.pivot 11 (.pivot 9 (.pivot 12 (.leaf 47) (.pivot 14 (.leaf 43) (.leaf 36))) (.leaf 6)) (.leaf 86)) (.pivot 11 (.pivot 9 (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 40)) (.leaf 39)) (.leaf 6)) (.leaf 86)))))) (.pivot 6 (.pivot 7 (.pivot 9 (.pivot 12 (.pivot 11 (.leaf 52) (.pivot 10 (.leaf 6) (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 42) (.leaf 65))))) (.pivot 11 (.leaf 52) (.pivot 10 (.leaf 6) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 36)) (.leaf 84))))) (.pivot 12 (.pivot 14 (.leaf 42) (.pivot 11 (.pivot 10 (.leaf 67) (.pivot 13 (.leaf 39) (.leaf 89))) (.leaf 11))) (.pivot 11 (.pivot 10 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 36)) (.leaf 14))) (.leaf 11)))) (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 67) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 43) (.leaf 36))) (.leaf 11))) (.pivot 12 (.pivot 11 (.leaf 67) (.pivot 9 (.pivot 14 (.leaf 71) (.leaf 28)) (.leaf 11))) (.leaf 37))) (.pivot 13 (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 47) (.pivot 14 (.leaf 43) (.leaf 36))) (.leaf 8)) (.leaf 69)) (.pivot 9 (.pivot 11 (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 28)) (.leaf 37)) (.leaf 8)) (.leaf 69))))) (.leaf 5))) (.pivot 7 (.pivot 10 (.pivot 13 (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 65) (.leaf 36))) (.leaf 11))) (.pivot 8 (.pivot 11 (.leaf 8) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 28) (.leaf 36))) (.leaf 11))) (.leaf 5))) (.pivot 14 (.pivot 12 (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.leaf 76) (.leaf 11))) (.pivot 8 (.pivot 9 (.leaf 68) (.pivot 11 (.leaf 8) (.leaf 11))) (.leaf 5))) (.leaf 17)) (.leaf 59))) (.pivot 11 (.pivot 13 (.pivot 9 (.pivot 6 (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 49) (.leaf 36))) (.pivot 8 (.pivot 12 (.leaf 25) (.pivot 14 (.leaf 28) (.leaf 36))) (.leaf 5))) (.leaf 10)) (.pivot 14 (.pivot 9 (.pivot 12 (.leaf 27) (.leaf 17)) (.leaf 10)) (.leaf 59))) (.leaf 85))) (.pivot 8 (.pivot 6 (.pivot 11 (.pivot 14 (.pivot 9 (.leaf 13) (.pivot 10 (.pivot 12 (.leaf 51) (.pivot 13 (.leaf 65) (.leaf 17))) (.leaf 10))) (.pivot 13 (.pivot 9 (.leaf 13) (.pivot 10 (.pivot 12 (.leaf 81) (.leaf 36)) (.leaf 10))) (.leaf 59))) (.pivot 14 (.pivot 10 (.pivot 9 (.pivot 12 (.leaf 51) (.pivot 13 (.leaf 80) (.leaf 17))) (.leaf 11)) (.leaf 85)) (.pivot 10 (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 14) (.leaf 59)) (.leaf 36)) (.leaf 11)) (.leaf 85)))) (.leaf 2)) (.leaf 32)))) (.leaf 3)) 2 13 (by decide +kernel)
theorem forces_002929 : MaskForcesClause (m := 15) fixedMasks 2 5 := by
  exact mask_tree_join 3 forces_002930 forces_003341
theorem forces_002241 : MaskForcesClause (m := 15) fixedMasks 2 1 := by
  exact mask_tree_join 2 forces_002242 forces_002929

#print axioms forces_002242
#print axioms forces_002930
#print axioms forces_003341
#print axioms forces_002929
#print axioms forces_002241

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003618 : MaskForcesClause (m := 15) fixedMasks 12 3 := by
  exact ColourTree.checkMasks_sound (.pivot 6 (.pivot 9 (.pivot 12 (.pivot 4 (.pivot 5 (.pivot 7 (.leaf 2) (.pivot 10 (.leaf 10) (.pivot 8 (.leaf 4) (.pivot 11 (.leaf 26) (.leaf 8))))) (.pivot 7 (.leaf 2) (.pivot 10 (.leaf 10) (.pivot 8 (.pivot 14 (.leaf 51) (.pivot 11 (.leaf 13) (.pivot 13 (.leaf 17) (.leaf 65)))) (.pivot 11 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 27) (.leaf 28))) (.leaf 8)))))) (.pivot 5 (.pivot 8 (.leaf 4) (.pivot 11 (.leaf 26) (.pivot 7 (.pivot 13 (.leaf 39) (.pivot 10 (.leaf 6) (.pivot 14 (.leaf 44) (.leaf 65)))) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 44) (.leaf 28))) (.leaf 8))))) (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 27) (.leaf 43))) (.leaf 67))) (.pivot 8 (.pivot 11 (.leaf 13) (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 51) (.leaf 43))) (.leaf 67))) (.leaf 21))))) (.pivot 4 (.pivot 7 (.leaf 2) (.pivot 8 (.pivot 10 (.leaf 10) (.pivot 11 (.leaf 13) (.pivot 13 (.pivot 14 (.leaf 61) (.leaf 73)) (.leaf 23)))) (.pivot 14 (.pivot 13 (.pivot 10 (.leaf 10) (.pivot 11 (.leaf 35) (.leaf 8))) (.leaf 23)) (.leaf 38)))) (.pivot 5 (.pivot 8 (.leaf 4) (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.leaf 26) (.pivot 13 (.pivot 14 (.leaf 56) (.leaf 73)) (.leaf 23)))) (.pivot 14 (.pivot 11 (.leaf 26) (.pivot 10 (.pivot 13 (.leaf 77) (.leaf 23)) (.leaf 8))) (.leaf 38)))) (.pivot 14 (.pivot 13 (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.leaf 49) (.leaf 67))) (.pivot 8 (.pivot 10 (.leaf 80) (.pivot 11 (.leaf 13) (.leaf 67))) (.leaf 21))) (.leaf 23)) (.leaf 64))))) (.pivot 12 (.pivot 4 (.pivot 7 (.leaf 2) (.pivot 8 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 51) (.pivot 10 (.pivot 11 (.leaf 15) (.leaf 29)) (.leaf 9)))) (.pivot 11 (.pivot 10 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 75) (.leaf 28))) (.leaf 9)) (.leaf 54)))) (.pivot 5 (.pivot 8 (.leaf 4) (.pivot 7 (.pivot 10 (.pivot 11 (.leaf 79) (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 44) (.leaf 29)))) (.leaf 9)) (.pivot 11 (.pivot 10 (.pivot 13 (.leaf 78) (.pivot 14 (.leaf 44) (.leaf 28))) (.leaf 9)) (.leaf 54)))) (.pivot 11 (.pivot 10 (.pivot 7 (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 76) (.leaf 43))) (.pivot 8 (.pivot 13 (.leaf 81) (.pivot 14 (.leaf 51) (.leaf 43))) (.leaf 21))) (.leaf 9)) (.leaf 20)))) (.pivot 10 (.pivot 11 (.pivot 4 (.pivot 8 (.leaf 15) (.pivot 7 (.leaf 2) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 38)) (.leaf 23)))) (.pivot 5 (.pivot 7 (.leaf 79) (.pivot 8 (.leaf 4) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 38)) (.leaf 23)))) (.pivot 14 (.pivot 13 (.leaf 65) (.leaf 23)) (.leaf 64)))) (.pivot 13 (.pivot 14 (.pivot 4 (.pivot 7 (.leaf 2) (.pivot 8 (.leaf 61) (.leaf 54))) (.pivot 5 (.pivot 7 (.leaf 56) (.pivot 8 (.leaf 4) (.leaf 54))) (.leaf 20))) (.leaf 27)) (.leaf 23))) (.leaf 9)))) (.pivot 9 (.pivot 12 (.pivot 4 (.pivot 10 (.leaf 10) (.pivot 11 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 27) (.pivot 7 (.pivot 8 (.leaf 50) (.leaf 55)) (.leaf 12)))) (.pivot 8 (.pivot 7 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 30) (.leaf 65))) (.leaf 12)) (.leaf 74)))) (.pivot 5 (.pivot 11 (.leaf 26) (.pivot 10 (.pivot 7 (.pivot 8 (.leaf 66) (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 44) (.leaf 55)))) (.leaf 12)) (.pivot 8 (.pivot 7 (.pivot 13 (.leaf 57) (.pivot 14 (.leaf 44) (.leaf 65))) (.leaf 12)) (.leaf 74)))) (.pivot 8 (.pivot 7 (.pivot 10 (.pivot 13 (.leaf 14) (.pivot 14 (.leaf 68) (.leaf 43))) (.pivot 11 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 27) (.leaf 43))) (.leaf 67))) (.leaf 12)) (.leaf 63)))) (.pivot 7 (.pivot 8 (.pivot 4 (.pivot 11 (.leaf 50) (.pivot 10 (.leaf 10) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 73)) (.leaf 23)))) (.pivot 5 (.pivot 10 (.leaf 66) (.pivot 11 (.leaf 26) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 73)) (.leaf 23)))) (.pivot 14 (.pivot 13 (.leaf 28) (.leaf 23)) (.leaf 64)))) (.pivot 13 (.pivot 14 (.pivot 4 (.pivot 10 (.leaf 10) (.pivot 11 (.leaf 35) (.leaf 74))) (.pivot 5 (.pivot 10 (.leaf 77) (.pivot 11 (.leaf 26) (.leaf 74))) (.leaf 63))) (.leaf 51)) (.leaf 23))) (.leaf 12))) (.pivot 7 (.pivot 8 (.pivot 12 (.pivot 4 (.pivot 14 (.leaf 30) (.pivot 13 (.leaf 17) (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 29)) (.leaf 9)))) (.pivot 5 (.pivot 13 (.leaf 57) (.pivot 10 (.pivot 11 (.leaf 8) (.pivot 14 (.leaf 44) (.leaf 29))) (.leaf 9))) (.pivot 11 (.pivot 10 (.leaf 8) (.leaf 9)) (.leaf 20)))) (.pivot 10 (.pivot 11 (.leaf 8) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 27)) (.leaf 23))) (.leaf 9))) (.pivot 10 (.pivot 11 (.pivot 12 (.pivot 4 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 75) (.leaf 55))) (.pivot 5 (.pivot 13 (.leaf 78) (.pivot 14 (.leaf 44) (.leaf 55))) (.leaf 63))) (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 51)) (.leaf 23))) (.leaf 13)) (.leaf 9))) (.leaf 12)))) 12 3 (by decide +kernel)
theorem forces_004029 : MaskForcesClause (m := 15) fixedMasks 4 11 := by
  exact ColourTree.checkMasks_sound (.pivot 4 (.pivot 5 (.pivot 7 (.pivot 8 (.leaf 21) (.pivot 6 (.pivot 9 (.pivot 12 (.pivot 11 (.leaf 52) (.pivot 10 (.leaf 6) (.pivot 13 (.leaf 39) (.pivot 14 (.leaf 42) (.leaf 65))))) (.pivot 11 (.leaf 52) (.pivot 10 (.leaf 6) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 73)) (.leaf 23))))) (.pivot 12 (.pivot 14 (.leaf 42) (.pivot 10 (.pivot 11 (.leaf 67) (.pivot 13 (.leaf 39) (.leaf 29))) (.leaf 9))) (.pivot 10 (.pivot 11 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 27)) (.leaf 23))) (.leaf 9)))) (.pivot 10 (.pivot 13 (.pivot 11 (.leaf 67) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 43) (.leaf 51))) (.leaf 13))) (.pivot 14 (.pivot 11 (.leaf 67) (.pivot 9 (.pivot 12 (.leaf 71) (.leaf 23)) (.leaf 13))) (.leaf 55))) (.pivot 13 (.pivot 11 (.pivot 9 (.pivot 12 (.leaf 47) (.pivot 14 (.leaf 43) (.leaf 51))) (.leaf 9)) (.leaf 74)) (.pivot 11 (.pivot 9 (.pivot 12 (.pivot 14 (.leaf 27) (.leaf 55)) (.leaf 23)) (.leaf 9)) (.leaf 74)))))) (.pivot 6 (.pivot 8 (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 70) (.pivot 11 (.leaf 13) (.pivot 13 (.leaf 60) (.pivot 14 (.leaf 51) (.leaf 65))))) (.pivot 10 (.leaf 70) (.pivot 11 (.leaf 13) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 73)) (.leaf 23))))) (.pivot 12 (.pivot 13 (.leaf 60) (.pivot 10 (.pivot 11 (.leaf 67) (.pivot 14 (.leaf 51) (.leaf 29))) (.leaf 9))) (.pivot 10 (.pivot 11 (.leaf 67) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 27)) (.leaf 23))) (.leaf 9)))) (.pivot 11 (.pivot 14 (.pivot 10 (.leaf 67) (.pivot 9 (.pivot 12 (.leaf 27) (.pivot 13 (.leaf 43) (.leaf 23))) (.leaf 9))) (.pivot 12 (.pivot 10 (.leaf 67) (.pivot 9 (.pivot 13 (.leaf 47) (.leaf 28)) (.leaf 9))) (.leaf 38))) (.pivot 14 (.pivot 9 (.pivot 10 (.pivot 12 (.leaf 71) (.pivot 13 (.leaf 43) (.leaf 23))) (.leaf 8)) (.leaf 54)) (.pivot 9 (.pivot 10 (.pivot 12 (.pivot 13 (.leaf 14) (.leaf 28)) (.leaf 38)) (.leaf 8)) (.leaf 54))))) (.leaf 12))) (.pivot 7 (.pivot 10 (.pivot 13 (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 65) (.leaf 44))) (.leaf 26))) (.pivot 8 (.pivot 11 (.leaf 8) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 14 (.leaf 28) (.leaf 44))) (.leaf 26))) (.leaf 4))) (.pivot 14 (.pivot 12 (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.leaf 76) (.leaf 26))) (.pivot 8 (.pivot 9 (.leaf 68) (.pivot 11 (.leaf 8) (.leaf 26))) (.leaf 4))) (.leaf 23)) (.leaf 24))) (.pivot 11 (.pivot 13 (.pivot 9 (.pivot 6 (.pivot 12 (.leaf 39) (.pivot 14 (.leaf 49) (.leaf 44))) (.pivot 8 (.pivot 12 (.leaf 25) (.pivot 14 (.leaf 28) (.leaf 44))) (.leaf 4))) (.leaf 9)) (.pivot 14 (.pivot 9 (.pivot 12 (.leaf 27) (.leaf 23)) (.leaf 9)) (.leaf 24))) (.leaf 72))) (.pivot 8 (.pivot 6 (.pivot 11 (.pivot 14 (.pivot 9 (.leaf 13) (.pivot 10 (.pivot 12 (.leaf 51) (.pivot 13 (.leaf 65) (.leaf 23))) (.leaf 9))) (.pivot 13 (.pivot 9 (.leaf 13) (.pivot 10 (.pivot 12 (.leaf 81) (.leaf 44)) (.leaf 9))) (.leaf 24))) (.pivot 14 (.pivot 10 (.pivot 9 (.pivot 12 (.leaf 51) (.pivot 13 (.leaf 80) (.leaf 23))) (.leaf 26)) (.leaf 72)) (.pivot 10 (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 14) (.leaf 24)) (.leaf 44)) (.leaf 26)) (.leaf 72)))) (.leaf 12)) (.leaf 48)))) (.leaf 0)) 4 11 (by decide +kernel)
theorem forces_003617 : MaskForcesClause (m := 15) fixedMasks 4 3 := by
  exact mask_tree_join 3 forces_003618 forces_004029
theorem forces_004304 : MaskForcesClause (m := 15) fixedMasks 0 7 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 6 (.pivot 9 (.pivot 12 (.pivot 4 (.pivot 7 (.leaf 2) (.pivot 8 (.pivot 10 (.leaf 10) (.pivot 11 (.leaf 13) (.leaf 18))) (.leaf 7))) (.pivot 5 (.pivot 8 (.leaf 4) (.pivot 7 (.pivot 10 (.leaf 6) (.pivot 11 (.leaf 26) (.leaf 18))) (.leaf 7))) (.leaf 1))) (.pivot 13 (.pivot 14 (.pivot 4 (.pivot 8 (.leaf 61) (.pivot 7 (.leaf 2) (.leaf 7))) (.pivot 5 (.pivot 7 (.leaf 56) (.pivot 8 (.leaf 4) (.leaf 7))) (.leaf 1))) (.leaf 36)) (.leaf 23))) (.pivot 12 (.pivot 10 (.pivot 11 (.pivot 4 (.pivot 8 (.leaf 15) (.pivot 7 (.leaf 2) (.leaf 7))) (.pivot 5 (.pivot 7 (.leaf 79) (.pivot 8 (.leaf 4) (.leaf 7))) (.leaf 1))) (.leaf 11)) (.leaf 9)) (.pivot 10 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 65) (.leaf 36)) (.leaf 23)) (.leaf 11)) (.leaf 9)))) (.pivot 7 (.pivot 8 (.pivot 9 (.pivot 12 (.pivot 4 (.pivot 11 (.leaf 50) (.pivot 10 (.leaf 10) (.leaf 18))) (.pivot 5 (.pivot 10 (.leaf 66) (.pivot 11 (.leaf 26) (.leaf 18))) (.leaf 1))) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 36)) (.leaf 23))) (.pivot 12 (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 11)) (.leaf 9)) (.pivot 10 (.pivot 11 (.leaf 8) (.leaf 11)) (.leaf 9)))) (.leaf 5)) (.leaf 12))) (.pivot 4 (.pivot 5 (.pivot 7 (.pivot 10 (.pivot 13 (.pivot 8 (.leaf 21) (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.leaf 67) (.leaf 11))) (.leaf 5))) (.pivot 8 (.leaf 21) (.pivot 6 (.pivot 9 (.leaf 6) (.pivot 11 (.leaf 67) (.leaf 11))) (.leaf 5)))) (.pivot 13 (.pivot 8 (.leaf 21) (.pivot 6 (.pivot 9 (.pivot 11 (.leaf 52) (.leaf 18)) (.leaf 9)) (.leaf 5))) (.pivot 9 (.pivot 11 (.pivot 6 (.leaf 52) (.pivot 8 (.leaf 21) (.leaf 5))) (.leaf 18)) (.leaf 9)))) (.pivot 6 (.pivot 8 (.pivot 9 (.pivot 12 (.pivot 10 (.leaf 70) (.pivot 11 (.leaf 13) (.leaf 18))) (.pivot 10 (.leaf 70) (.pivot 11 (.leaf 13) (.leaf 18)))) (.pivot 12 (.pivot 13 (.leaf 60) (.pivot 14 (.leaf 51) (.leaf 31))) (.pivot 10 (.pivot 11 (.leaf 67) (.leaf 11)) (.leaf 9)))) (.leaf 7)) (.leaf 12))) (.leaf 3)) (.leaf 0))) 0 7 (by decide +kernel)
theorem forces_003616 : MaskForcesClause (m := 15) fixedMasks 0 3 := by
  exact mask_tree_join 2 forces_003617 forces_004304

#print axioms forces_003618
#print axioms forces_004029
#print axioms forces_003617
#print axioms forces_004304
#print axioms forces_003616

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002240 : MaskForcesClause (m := 15) fixedMasks 0 1 := by
  exact mask_tree_join 1 forces_002241 forces_003616
theorem forces_000000 : MaskForcesClause (m := 15) fixedMasks 0 0 := by
  exact mask_tree_join 0 forces_000001 forces_002240

#print axioms forces_002240
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 7, 7, 7, 7, 7]

def facets : List Nat := [9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 129, 130, 132]

def originalOrder : StrictOrder 8 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[9], [10], [17], [33], [34], [65], [18], [66]]

def witnesses000 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨27, ⟨[(3,0), (3,1), (4,0), (4,1)], [9]⟩⟩,
  .edge ⟨54, ⟨[(3,1), (3,2), (4,1), (4,2)], [10]⟩⟩,
  .edge ⟨216, ⟨[(4,0), (4,1), (5,0), (5,1)], [17]⟩⟩,
  .edge ⟨45, ⟨[(3,0), (3,2), (4,0), (4,2)], [9]⟩⟩,
  .edge ⟨360, ⟨[(4,0), (4,2), (5,0), (5,2)], [17]⟩⟩,
  .edge ⟨325, ⟨[(3,0), (3,2), (5,0), (5,2)], [9]⟩⟩,
  .edge ⟨1728, ⟨[(5,0), (5,1), (6,0), (6,1)], [33]⟩⟩,
  .edge ⟨390, ⟨[(3,1), (3,2), (5,1), (5,2)], [10]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨3456, ⟨[(5,1), (5,2), (6,1), (6,2)], [34]⟩⟩,
  .edge ⟨1539, ⟨[(3,0), (3,1), (6,0), (6,1)], [9]⟩⟩,
  .edge ⟨1560, ⟨[(4,0), (4,1), (6,0), (6,1)], [17]⟩⟩,
  .edge ⟨2565, ⟨[(3,0), (3,2), (6,0), (6,2)], [9]⟩⟩,
  .edge ⟨195, ⟨[(3,0), (3,1), (5,0), (5,1)], [9]⟩⟩,
  .edge ⟨2880, ⟨[(5,0), (5,2), (6,0), (6,2)], [33]⟩⟩,
  .edge ⟨13824, ⟨[(6,0), (6,1), (7,0), (7,1)], [65]⟩⟩,
  .edge ⟨3416, ⟨[(4,0), (4,1), (5,0), (5,2), (6,1), (6,2)], [17]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨350, ⟨[(3,1), (3,2), (4,0), (4,1), (5,0), (5,2)], [10]⟩⟩,
  .edge ⟨12312, ⟨[(4,0), (4,1), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨3078, ⟨[(3,1), (3,2), (6,1), (6,2)], [10]⟩⟩,
  .edge ⟨12614, ⟨[(3,1), (3,2), (5,0), (5,2), (7,0), (7,1)], [10]⟩⟩,
  .edge ⟨2611, ⟨[(3,0), (3,1), (4,1), (4,2), (6,0), (6,2)], [9]⟩⟩,
  .edge ⟨432, ⟨[(4,1), (4,2), (5,1), (5,2)], [18]⟩⟩,
  .edge ⟨12334, ⟨[(3,1), (3,2), (4,0), (4,2), (7,0), (7,1)], [10]⟩⟩,
  .edge ⟨12291, ⟨[(3,0), (3,1), (7,0), (7,1)], [9]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨24619, ⟨[(3,0), (3,1), (4,0), (4,2), (7,1), (7,2)], [9]⟩⟩,
  .edge ⟨15232, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [34]⟩⟩,
  .edge ⟨2600, ⟨[(4,0), (4,2), (6,0), (6,2)], [17]⟩⟩,
  .edge ⟨23040, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨24960, ⟨[(5,1), (5,2), (7,1), (7,2)], [34]⟩⟩,
  .edge ⟨27139, ⟨[(3,0), (3,1), (6,0), (6,2), (7,1), (7,2)], [9]⟩⟩,
  .edge ⟨20888, ⟨[(4,0), (4,1), (5,1), (5,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨24582, ⟨[(3,1), (3,2), (7,1), (7,2)], [10]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨413, ⟨[(3,0), (3,2), (4,0), (4,1), (5,1), (5,2)], [9]⟩⟩,
  .edge ⟨14854, ⟨[(3,1), (3,2), (6,0), (6,2), (7,0), (7,1)], [10]⟩⟩,
  .edge ⟨2590, ⟨[(3,1), (3,2), (4,0), (4,1), (6,0), (6,2)], [10]⟩⟩,
  .edge ⟨27160, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨20485, ⟨[(3,0), (3,2), (7,0), (7,2)], [9]⟩⟩,
  .edge ⟨12677, ⟨[(3,0), (3,2), (5,1), (5,2), (7,0), (7,1)], [9]⟩⟩,
  .edge ⟨20867, ⟨[(3,0), (3,1), (5,1), (5,2), (7,0), (7,2)], [9]⟩⟩,
  .edge ⟨12480, ⟨[(5,0), (5,1), (7,0), (7,1)], [33]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨24773, ⟨[(3,0), (3,2), (5,0), (5,1), (7,1), (7,2)], [9]⟩⟩,
  .edge ⟨245, ⟨[(3,0), (3,2), (4,1), (4,2), (5,0), (5,1)], [9]⟩⟩,
  .edge ⟨20720, ⟨[(4,1), (4,2), (5,0), (5,1), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨24624, ⟨[(4,1), (4,2), (7,1), (7,2)], [18]⟩⟩,
  .edge ⟨20520, ⟨[(4,0), (4,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨238, ⟨[(3,1), (3,2), (4,0), (4,2), (5,0), (5,1)], [10]⟩⟩,
  .edge ⟨20678, ⟨[(3,1), (3,2), (5,0), (5,1), (7,0), (7,2)], [10]⟩⟩,
  .edge ⟨14896, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨427, ⟨[(3,0), (3,1), (4,0), (4,2), (5,1), (5,2)], [9]⟩⟩,
  .edge ⟨27328, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [33]⟩⟩,
  .edge ⟨2968, ⟨[(4,0), (4,1), (5,1), (5,2), (6,0), (6,2)], [17]⟩⟩,
  .edge ⟨20800, ⟨[(5,0), (5,2), (7,0), (7,2)], [33]⟩⟩,
  .edge ⟨2800, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,2)], [18]⟩⟩,
  .edge ⟨2758, ⟨[(3,1), (3,2), (5,0), (5,1), (6,0), (6,2)], [10]⟩⟩,
  .edge ⟨2947, ⟨[(3,0), (3,1), (5,1), (5,2), (6,0), (6,2)], [9]⟩⟩,
  .edge ⟨24899, ⟨[(3,0), (3,1), (5,0), (5,2), (7,1), (7,2)], [9]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨24808, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨12712, ⟨[(4,0), (4,2), (5,1), (5,2), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨12341, ⟨[(3,0), (3,2), (4,1), (4,2), (7,0), (7,1)], [9]⟩⟩,
  .edge ⟨24605, ⟨[(3,0), (3,2), (4,0), (4,1), (7,1), (7,2)], [9]⟩⟩,
  .edge ⟨12656, ⟨[(4,1), (4,2), (5,0), (5,2), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨24920, ⟨[(4,0), (4,1), (5,0), (5,2), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨20510, ⟨[(3,1), (3,2), (4,0), (4,1), (7,0), (7,2)], [10]⟩⟩,
  .edge ⟨371, ⟨[(3,0), (3,1), (4,1), (4,2), (5,0), (5,2)], [9]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨20531, ⟨[(3,0), (3,1), (4,1), (4,2), (7,0), (7,2)], [9]⟩⟩,
  .edge ⟨27648, ⟨[(6,1), (6,2), (7,1), (7,2)], [66]⟩⟩,
  .edge ⟨1960, ⟨[(4,0), (4,2), (5,1), (5,2), (6,0), (6,1)], [17]⟩⟩,
  .edge ⟨3120, ⟨[(4,1), (4,2), (6,1), (6,2)], [18]⟩⟩,
  .edge ⟨22400, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [34]⟩⟩,
  .edge ⟨1925, ⟨[(3,0), (3,2), (5,1), (5,2), (6,0), (6,1)], [9]⟩⟩,
  .edge ⟨1904, ⟨[(4,1), (4,2), (5,0), (5,2), (6,0), (6,1)], [18]⟩⟩,
  .edge ⟨22064, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨3115, ⟨[(3,0), (3,1), (4,0), (4,2), (6,1), (6,2)], [9]⟩⟩,
  .edge ⟨23555, ⟨[(3,0), (3,1), (6,1), (6,2), (7,0), (7,2)], [9]⟩⟩,
  .edge ⟨3395, ⟨[(3,0), (3,1), (5,0), (5,2), (6,1), (6,2)], [9]⟩⟩,
  .edge ⟨23576, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨23744, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [33]⟩⟩,
  .edge ⟨26152, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨15400, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨3304, ⟨[(4,0), (4,2), (5,0), (5,1), (6,1), (6,2)], [17]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨26432, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [33]⟩⟩,
  .edge ⟨15680, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [33]⟩⟩,
  .edge ⟨1589, ⟨[(3,0), (3,2), (4,1), (4,2), (6,0), (6,1)], [9]⟩⟩,
  .edge ⟨1862, ⟨[(3,1), (3,2), (5,0), (5,2), (6,0), (6,1)], [10]⟩⟩,
  .edge ⟨15365, ⟨[(3,0), (3,2), (6,1), (6,2), (7,0), (7,1)], [9]⟩⟩,
  .edge ⟨3101, ⟨[(3,0), (3,2), (4,0), (4,1), (6,1), (6,2)], [9]⟩⟩,
  .edge ⟨3269, ⟨[(3,0), (3,2), (5,0), (5,1), (6,1), (6,2)], [9]⟩⟩,
  .edge ⟨22022, ⟨[(3,1), (3,2), (6,0), (6,1), (7,0), (7,2)], [10]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨1582, ⟨[(3,1), (3,2), (4,0), (4,2), (6,0), (6,1)], [10]⟩⟩,
  .edge ⟨26117, ⟨[(3,0), (3,2), (6,0), (6,1), (7,1), (7,2)], [9]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 8) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011

def cert : PackedFirstMixedCocycleCertificate 8 := ⟨facets, fixedBlockers.toArray, "AjABANhDACyFABLHAAGJAAAAAAILAAAGAAkPAALNAAAYAANRAAAOAAZTAAUZAARVAAASAATXAAAWAACGAAYbAAXdAAA-AABmAAB4AAfZAAeVAAdXAAAkAAAaAACMAAjVAAiXAAAkAAAaAACMAA4VAAvbAAoTAAASAAqXAAAkAAuNAAtRAAAKAAAqAABoAA3RAAyNAAAKAA0TAAASAA2XAAAkAABoAAAqABCbABBRAA8NAAAKABATAA_XAAAWAACGAAAMAAAqABKRABFNAAAKABJTABIXAAAWAACGAAAMAAAqABvNABOPAAAYABQRAAAKABcTABXZABUVAAASABWXAAAWAAAQABZVAAASABbXAAAWAAAQABiZABfbAAAuABhdAABIAAA4ABqJABlLAAACABpVABoXAAAkAAA0AACEABuXABtVAAAkAAAUAABkACLTAB6ZABzVAAASAB1XAAAWAB3bAAAuAB5dAABIAACCAB8VAAASAB-XAAAWACGJACBLAAACACFPACERAAAOAAAIAACeACKRACJPAAAOAAAEAAAeACdZACObAAAuACQdAABIACYJACTLAAACACXPACWRAAAOAAAIAABwACcRACbPAAAOAAAEAAB6ACpJACgLAAACACoRACjPAAAOACnVACmXAAAkAAA0AAAMAAAIACxPACsRAAAOACwVACvXAAAkAAAaAAAUAAAEAHGHAC1JAAAAAEjLADiPAC5RAABgAC7NAAAYADPXADGdAC_VAACQADBTAAA0ADDZAABYADFbAAAwAAAcADIVAACQADKTAAA0ADOZADNbAAAuAACgAABmADZdADSbAAAwADYTADVVAAASADXZAABYAACiAAAaADhTADcVAAASADgZADfbAAAuAACCAABmAAAaAD8VADlXAACQADtbADodAAAwADqTAAASADsZAAAuAAA2ADvTAAASAD3NADyRAAAIAD2ZAD1dAABYAAA4AAAyAD7ZAD6dAABYAABiAABOAEObAD_dAAAwAEBZAAAuAEJNAEERAAAIAEITAEHXAAA0AAAQAACIAENTAEMXAAA0AACYAAAMAEaNAERRAAAIAEZXAEUTAAA0AEYZAEXdAABYAAA4AAAcAAAQAEiTAEdXAAA0AEhZAEgdAABYAACCAABOAAAMAF1PAEmNAAAYAFORAE7XAEydAErTAABsAEtVAAAQAEvZAABMAExbAAA4AAAcAE0TAABsAE2VAAAQAE6ZAE5bAAAuAABWAACOAFFdAE-ZAABMAFEVAFBTAAASAFDbAAA4AABeAACGAFNVAFITAAASAFMZAFLbAAAuAABWAAA2AACGAFiTAFZZAFSVAAASAFYXAFVbAAAuAFXdAAA2AABWAACGAFhbAFcVAAASAFgXAFfdAAA6AABmAACGAAB4AFsZAFrVAFqXAFnbAAAuAFpdAACSAABWAAAaAACMAF0VAFzXAFybAFxdAACCAABmAAB4AAAaAACMAHFRAGeNAGLVAGCbAF7XAACUAF9TAAASAF_ZAAAuAGBdAABuAAA2AGEXAACUAGGTAAASAGKZAGJdAABmAABWAABeAGVbAGOdAABuAGUXAGRTAAAaAGTZAAAuAACOAACGAGdXAGYTAAAaAGcZAGbdAABmAABWAAAcAACGAGyTAGpZAGiVAAASAGoXAGlbAAAuAGndAAA2AABWAACGAGxdAGsVAAASAGwXAGvbAAA6AABOAACGAABUAG8ZAG7XAG6VAG3bAAAuAG5dAACSAABWAAAMAABoAHEXAHDVAHCbAHBdAACCAABUAABOAAAMAABoAAAqAJwNAIFTAHKPAAAYAHiRAHNVAAASAHPXAAAaAHVZAHSbAAAuAHUdAABmAACCAHdJAHYLAAB-AHcbAHbdAABuAABYAACcAHhbAHgdAABuAACWAAAiAHsZAHlVAAASAHrXAHobAAAuAHqdAAA2AAA4AAAQAH8JAHzLAHwXAAAoAHyVAAASAAAQAH7bAH2VAAASAH6XAH5dAAA6AABYAAAQAAByAIEdAIDbAIAVAAASAICXAAA6AAAQAAAiAAA8AIzZAIIPAAAYAIaRAILbAAAuAINdAABmAIVJAIQLAAB-AIUVAITXAACUAAA0AACaAIZVAIYXAACUAABGAAAUAIqJAIhLAIedAACAAIgbAAAuAAA4AIpVAIoXAIlbAAAuAIndAACSAAA4AAA0AACEAIyXAIxVAIubAAAuAIwdAACSAAA4AAAUAABkAJbJAJGLAI3RAAB-AI5PAAAYAJBVAI8XAACGAJAbAI_dAABWAAA2AAAyAJFbAJEdAABWAACIAAAcAJaXAJRVAJKRAACUAJMPAAAYAJQbAJPdAACCAABYAAByAJTPAAAYAJZRAJYbAJXdAABuAABYAAAcAACEAAA0AJvVAJmXAJfRAACUAJhPAAAYAJlbAJkdAACCAAA8AAAiAJubAJtdAJqPAAAYAJsRAABuAABkAAA2AAAiAAAUALcTAKfZAJ0VAAASAKGXAJ3bAAAuAJ5dAAA2AKBJAJ8LAAAoAKAPAJ_RAABsAAAIAABwAKFPAKERAABsAAB6AAAEAKWJAKNLAKKdAACAAKMbAAAuAACCAKVPAKURAKRbAAAuAKTdAABMAACCAAAIAACeAKeRAKdPAKabAAAuAKcdAABMAACCAAAEAAAeALHJAKyLAKjXAAAoAKlVAAASAKtPAKoRAAAqAKsbAKrdAABWAABmAACiAKxbAKwdAABWAACYAABOALGRAK9PAK2XAABsAK4VAAASAK8bAK7dAAA4AABYAACcAK_VAAASALFXALEbALDdAAA6AABYAABOAACeAAAIALbPALSRALLXAABsALNVAAASALRbALQdAAA4AACWAAAiALabALZdALWVAAASALYXAAA6AAAeAABmAAAiAAAEAMaZAMFJALwLALhdAACAALjbAAAuALrPALmRAAAqALqVALpXAACGAAAaAACgALvVALuXAACGAABiAAAMAMERAL7PAL0dAABMAL6XAL3VAAAQAL5bAAAuAACaAAA0AMDVAMCXAL_bAAAuAMBdAACSAABwAAA0AAAMAAAIAMZPAMQRAMJdAABMAMLbAAAuAMPVAMOXAAAQAABGAAAUAMYVAMXXAMUbAAAuAMWdAACSAAB6AAAaAAAUAAAEANEJAMxLAMoPAMfRAAAqAMnXAMiVAACGAMmbAMldAABWAABmAAAcAAAaAMwVAMrXAACGAMvbAMudAABWAAA2AABOAAAMANDRANCXAM7PAM2VAAAQAM6bAM5dAAA4AABYAAAcANBbANAVAM_dAACCAABYAAAMAABOAAA0AAAIANYLANXPANWVANPRANKXAAAQANObANNdAAA4AAA2AAAiANVdANUXANTbAACCAAAiAAAaAABmAAAUAAAEANgPANfVANeRANdXAAAQAAA0AAAIAAAUAAAEAYRFAR2HANlLAAAGAPTJAOSPANpRAABAANrNAAAEAN_XAN2dANvVAACqANxTAAAWANzZAABIAN1bAAB2AAAcAN4VAACqAN6TAAAWAN-ZAN9bAAAiAACgAABmAOJdAOCbAAB2AOITAOFVAAAUAOHZAABIAACiAAAaAORTAOMVAAAUAOQZAOPbAAAiAACCAABmAAAaAOsVAOVXAACqAOdbAOYdAAB2AOaTAAAUAOcZAAAiAAA2AOfTAAAUAOnNAOiRAAAKAOmZAOldAABIAAA4AAAyAOrZAOqdAABIAABiAABOAO-bAOvdAAB2AOxZAAAiAO5NAO0RAAAKAO4TAO3XAAAWAAAQAACIAO9TAO8XAAAWAACYAAAMAPKNAPBRAAAKAPJXAPETAAAWAPIZAPHdAABIAAA4AAAcAAAQAPSTAPNXAAAWAPRZAPQdAABIAACCAABOAAAMAQlRAPWNAAAKAP-PAPrVAPibAPbTAACKAPdXAAAQAPfZAABKAPhdAAA4AAA2APkTAACKAPmXAAAQAPqZAPpdAABIAABWAABeAP1bAPuZAABKAP0XAPxTAAAWAPzdAAA4AACOAACGAP9XAP4TAAAWAP8ZAP7dAABIAABWAAAcAACGAQSTAQJZAQCXAAAWAQIVAQFbAAAcAQHdAABIAABWAACGAQRdAQMXAAAWAQQVAQPbAACyAABOAACGAABUAQcZAQbXAQaVAQXbAACoAQZdAABIAABWAAAMAABoAQkXAQjVAQibAQhdAACCAABUAABOAAAMAABoAR1PARONAQ7VAQybAQrXAACsAQtTAAAMAQvZAABOAQxdAABQAAA2AQ0XAACsAQ2TAAAMAQ6ZAQ5dAABIAABWAABeARFbAQ-dAABQAREXARBTAAAWARDZAABOAACOAACGARNXARITAAAWARMZARLdAABIAABWAAAcAACGARiTARZZARSXAAAWARYVARVbAAAcARXdAABIAABWAACGARhbARcXAAAWARgVARfdAACyAABmAACGAAB4ARsZARrVARqXARnbAACoARpdAABIAABWAAAaAACMAR0VARzXARybARxdAACCAABmAAB4AAAaAACMAAAqAUgNAS1TAR6RAAAKASSPAR9VAAAMAR_XAAAWASFZASCbAABOASEdAABIAACCASNJASILAABSASMbASLdAABQAABYAACcASRbASQdAABQAACWAAAiAScZASVXAAAWASbVASYbAAAcASadAABIAAA4AAAQASsJASjLASgVAACkASiXAAAWAAAQASrbASmXAAAWASqVASpdAACyAABYAAAQAAByAS0dASzbASwVAACyASyXAAAWAAAQAAAiAAA8ATjZAS4RAAAKATKPAS7bAABOAS9dAABIATFJATALAABSATEVATDXAACsAAA0AACaATJVATIXAACsAABGAAAUATaJATRLATObAAB0ATQdAABIAAA4ATZVATYXATVbAACoATXdAABIAAA4AAA0AACEATiXAThVATebAACoATgdAABIAAA4AAAUAABkAULJAT2LATnPAABSATpRAAAKATxVATsXAACGATwbATvdAABWAAA2AAAyAT1bAT0dAABWAACIAAAcAUKXAUBVAT6PAACsAT8RAAAKAUAbAT_dAACCAABYAAByAUDRAAAKAUJPAUIbAUHdAABQAABYAAAcAACEAAA0AUfVAUWXAUPPAACsAURRAAAKAUVbAUUdAACCAAA8AAAiAUebAUddAUaPAABQAUcRAAAKAABkAAA2AAAiAAAUAWMTAVPZAUkXAAAWAU2VAUnbAAAcAUpdAABIAUxJAUsLAACkAUwPAUvRAACKAAAIAABwAU1PAU0RAACKAAB6AAAEAVGJAU9LAU6bAAB0AU8dAABIAACCAVFPAVERAVBbAABKAVDdAABIAACCAAAIAACeAVORAVNPAVKbAABKAVMdAABIAACCAAAEAAAeAV3JAViLAVTVAACkAVVXAAAWAVdPAVYRAAAqAVcbAVbdAABWAABmAACiAVhbAVgdAABWAACYAABOAV2RAVtPAVmVAACKAVoXAAAWAVsbAVrdAAA4AABYAACcAVvXAAAWAV1VAV0bAVzdAACyAABYAABOAACeAAAIAWLPAWCRAV7VAACKAV9XAAAWAWBbAWAdAAA4AACWAAAiAWKbAWJdAWGVAACyAWIXAAAWAAAeAABmAAAiAAAEAXKZAW1JAWgLAWRbAAB0AWTdAABIAWbPAWWRAAAqAWaVAWZXAACGAAAaAACgAWfVAWeXAACGAABiAAAMAW0RAWrPAWkbAABKAWqXAWnVAAAQAWpdAABIAACaAAA0AWzVAWyXAWvbAACoAWxdAABIAABwAAA0AAAMAAAIAXJPAXARAW5bAABKAW7dAABIAW_VAW-XAAAQAABGAAAUAXIVAXHXAXEbAACoAXGdAABIAAB6AAAaAAAUAAAEAX0JAXhLAXYPAXPRAAAqAXXXAXSVAACGAXWbAXVdAABWAABmAAAcAAAaAXgVAXbXAACGAXfbAXedAABWAAA2AABOAAAMAXzRAXyXAXrPAXmVAAAQAXqbAXpdAAA4AABYAAAcAXxbAXwVAXvdAACCAABYAAAMAABOAAA0AAAIAYILAYHPAYGVAX_RAX6XAAAQAX-bAX9dAAA4AAA2AAAiAYFdAYEXAYDbAACCAAAiAAAaAABmAAAUAAAEAYQPAYPVAYORAYNXAAAQAAA0AAAIAAAUAAAEAetJAcEPAaZVAZcbAYzHAYgLAYZNAAAEAYbTAAAUAYdRAAAqAYfXAACGAAAaAYiNAAAEAYkTAAAUAYsRAYndAAA4AYpXAAAQAYrZAAAiAAA2AYyXAYvZAAAiAYxdAACCAABmAAAaAZHLAY2RAAAqAY4XAACGAZANAY7ZAABOAY9TAAAMAY_dAABWAAA2AZGTAZDZAAAcAZFdAABWAABmAAAaAZRNAZKTAAAMAZQXAZNZAABOAZPdAACCAABYAAA0AZbRAZUXAAAQAZaTAZXZAAAcAZZdAAA4AABYAAA0AAAIAZyHAZfNAAAEAZpRAZiTAAAUAZkXAAAQAZoZAZndAAA8AAA-AABCAZxZAZwdAZtTAAAUAZvXAACWAAAaAAA-AAAmAaILAZ1RAAAqAZ_NAZ4TAAAMAZ6XAACGAZ-ZAZ9dAABUAAA-AABCAaHZAaCXAACGAaGTAaFdAACOAAA-AAAaAAAmAaYZAaXdAaQNAaNTAAAMAaPXAACYAAA0AaWRAaTTAACIAaVXAAAQAAA0AAAIAAA-AAAsAbXbAawHAadNAAAEAanRAagZAAAiAaidAAA4AamTAalXAABkAAAkAACuAavTAauXAarZAAAiAatdAABGAABmAAAkAACmAbGLAazRAAAqAa9NAa8XAa3TAABoAa5ZAABOAa7dAABWAACuAAAkAbFTAbEXAbBZAABeAbDdAABWAABmAAAkAACmAbWTAbVXAbONAbLZAABOAbNdAABiAABYAbURAbRZAAAyAbTdAAA4AABYAAAIAAAkAACwAcDXAbyTAbjHAbcRAABkAbeNAAAEAbiZAbhdAAA2AAA-AAAmAbtLAbmNAABoAboRAAAqAbsZAbrdAAA2AAA-AAAmAbxZAbwdAAA2AAA-AAAsAcCZAcBdAb6HAb3NAAAEAb5RAAA8AACmAcALAb9NAABUAb_RAAAqAACmAACwAAA-AAAcAAAkAdwVAdDbAccHAcJTAAAUAcTXAcMZAAAiAcOdAACCAcSNAcRRAAAeAAAOAABcAcbNAcaRAcXZAAAiAcZdAAB6AAA2AAAOAABqAcyLAcfXAACGAcpTAcoRAcjNAACMAclZAAAcAcndAABWAABcAAAOAcxNAcwRActZAAB4AcvdAABWAAA2AAAOAABqAdCNAdBRAc6TAc3ZAAAcAc5dAACgAABYAdAXAc9ZAACiAc_dAACCAABYAAA0AAAOAABaAdvRAdeNAdPHAdIXAAAeAdKTAAAUAdOZAdNdAABmAAA-AABCAdZLAdSTAACMAdUXAACGAdYZAdXdAABmAAA-AABCAddZAdcdAABmAAA-AAAsAduZAdtdAdmHAdjTAAAUAdlXAACWAABqAdsLAdpTAACOAdrXAACGAABqAABaAAA-AABOAAAOAesRAeVNAeMbAd9HAd2dAAB6Ad4ZAAAiAd8TAd7XAAAaAAAkAACuAeHLAeAZAAB4AeGXAeDTAAAaAeFdAABWAACuAAAkAeLTAeKXAAAaAAAkAACwAeUXAePTAAAaAeTZAeSdAABmAAA-AAAcAAAkAerTAeqXAehZAeadAAA2AegbAedHAAAiAefLAABeAABaAAA-AepbAeodAelHAABGAenLAABWAABaAABcAABOAAAkAAAMAAAOAi_LAhSHAgBRAeyNAAAIAfaPAfHVAe-bAe3TAACEAe5XAAAQAe7ZAAByAe9dAAA4AAA2AfATAACEAfCXAAAQAfGZAfFdAABYAAA-AABCAfRbAfKZAAByAfQXAfNTAAA0AfPdAAA4AACuAAAkAfZXAfUTAAA0AfYZAfXdAABYAAA-AAAcAAAkAfuTAflZAfeXAAA0AfkVAfhbAAAcAfjdAABYAAA-AAAkAftdAfoXAAA0AfsVAfrbAACaAABOAAAkAABcAf4ZAf3XAf2VAfzbAACcAf1dAABYAAA-AAAMAABqAgAXAf_VAf-bAf9dAACCAABcAABOAAAMAABqAhRPAgqNAgXVAgObAgHXAACeAgJTAAAMAgLZAABOAgNdAABwAAA2AgQXAACeAgSTAAAMAgWZAgVdAABYAAA-AABCAghbAgadAABwAggXAgdTAAA0AgfZAABOAACuAAAkAgpXAgkTAAA0AgoZAgndAABYAAA-AAAcAAAkAg-TAg1ZAguXAAA0Ag0VAgxbAAAcAgzdAABYAAA-AAAkAg9bAg4XAAA0Ag8VAg7dAACaAABmAAAkAAAmAhIZAhHVAhGXAhDbAACcAhFdAABYAAA-AAAaAACmAhQVAhPXAhObAhNdAACCAABmAAAmAAAaAACmAAAOAiUNAh7TAhqZAhfPAhYVAAAMAheXAhbbAABOAhddAAA2AAA-AAAkAhpRAhiXAAAaAhoVAhlbAAAcAhndAABmAAA-AAAkAAAOAh6dAh5bAhyPAhvVAAAMAhxXAABiAAAkAh4RAh1VAACgAh3XAAAaAAAkAAAOAAAiAAB8AiTXAiMZAiLVAiEPAiBbAABOAiDdAACYAAA-AiKRAiHbAACiAiJdAABmAAA-AAAOAAAUAiSdAiRVAiQbAACCAAAiAAAUAAB8AABEAi-RAi9PAiqXAihdAiaVAAAQAigTAidZAAA2AifbAAA4AAAiAAAUAipZAikVAAAQAioTAinbAAAyAAA-AAAUAAB8Ai0dAizTAiyVAivZAACIAixbAAA4AAAiAAAkAABEAi8TAi7VAi6ZAi5bAAAcAAA-AAB8AAAkAABEAAAEAAAgAAACA4gDAtxFAnWJAjFLAAACAkzHAjyNAjJRAAAgAjLPAAAEAjfXAjWdAjPTAABEAjRVAAAkAjTZAAB8AjVbAAA-AAAcAjYTAABEAjaVAAAkAjeZAjdbAAAiAAA4AACIAjpdAjiZAAB8AjoVAjlTAAAUAjnbAAA-AAAyAAAQAjxVAjsTAAAUAjwZAjvbAAAiAAA4AAA2AAAQAkMTAj1XAABEAj9ZAj4dAAB8Aj6VAAAUAj8bAAAiAACCAj_VAAAUAkHPAkCRAAAOAkGbAkFdAAA-AABmAACiAkLbAkKdAAA-AACYAABOAkeZAkPdAAB8AkRbAAAiAkZPAkURAAAOAkYVAkXXAAAkAAAaAACgAkdVAkcXAAAkAABiAAAMAkqPAkhRAAAOAkpXAkkVAAAkAkobAkndAAA-AABmAAAcAAAaAkyVAktXAAAkAkxbAkwdAAA-AAA2AABOAAAMAmFRAk2PAAAOAleNAlLTAlCZAk7VAACmAk9XAAAaAk_bAAAmAlBdAABmAACCAlEVAACmAlGXAAAaAlKbAlJdAAA-AABYAACcAlVZAlObAAAmAlUXAlRVAAAkAlTdAABmAACaAAA0AldXAlYVAAAkAlcbAlbdAAA-AABYAAAcAAA0AlyVAlpbAliXAAAkAloTAllZAAAcAlndAAA-AABYAAA0AlxdAlsXAAAkAlwTAlvZAACuAABOAAA0AABwAl8bAl7XAl6TAl3ZAABCAl5dAAA-AABYAAAMAACeAmEXAmDTAmCZAmBdAAA2AABwAABOAAAMAACeAnVNAmuPAmbTAmSZAmLXAABqAmNVAAAMAmPbAABOAmRdAABcAACCAmUXAABqAmWVAAAMAmabAmZdAAA-AABYAACcAmlZAmedAABcAmkXAmhVAAAkAmjbAABOAACaAAA0AmtXAmoVAAAkAmsbAmrdAAA-AABYAAAcAAA0AnCVAm5bAmyXAAAkAm4TAm1ZAAAcAm3dAAA-AABYAAA0AnBZAm8XAAAkAnATAm_dAACuAAA4AAA0AAByAnMbAnLTAnKXAnHZAABCAnJdAAA-AABYAAAQAACEAnUTAnTXAnSZAnRdAAA2AAA4AAByAAAQAACEAAAIAqAPAoVVAnaRAAAOAnyNAndTAAAMAnfXAAAkAnpZAnibAABOAnkdAABcAnoHAnnLAABaAABWAABGAnxdAnsbAAA-AnwHAnvLAABaAABeAAAiAAA2An8bAn1XAAAkAn7TAn4ZAAAcAn6dAAA-AABmAAAaAoMHAoDLAoATAACwAoCXAAAkAAAaAoLZAoGXAAAkAoKTAoJdAACuAABWAAAaAAB4AoUdAoTZAoQTAACuAoSXAAAkAAAaAAAiAAB6ApDbAoYRAAAOAoqNAobZAABOAoddAAA-AolHAogLAABaAokTAojXAABqAACGAACOAopTAooXAABqAACWAAAUAo6HAoxLAouZAAAsAowdAAA-AABmAo5TAo4XAo1ZAABCAo3dAAA-AABmAACGAACMApCXApBTAo-ZAABCApAdAAA-AABmAAAUAAAeAprHApWLApHNAABaApJRAAAOApRTApMXAAA0ApQZApPdAABYAACCAACiApVZApUdAABYAACgAAAcApqXAphTApaNAABqApcRAAAOApgZApfdAAA2AABWAAB4ApjRAAAOAppNApoZApndAABcAABWAAAcAACMAACGAp_TAp2XApvNAABqApxRAAAOAp1ZAp0dAAA2AAB6AAAiAp-ZAp9dAp6NAABcAp8RAAAOAAAeAACCAAAiAAAUArsVAqvbAqEXAAAkAqWTAqHZAAAcAqJdAAA-AqRHAqMLAACwAqQNAqPRAACmAAAqAABUAqVNAqURAACmAAA8AAAEAqmHAqdLAqaZAAAsAqcdAAA-AAA2AqlNAqkRAqhZAAAmAqjdAAA-AAA2AAAqAABoAquRAqtNAqqZAAAmAqsdAAA-AAA2AAAEAABkArXHArCLAqzTAACwAq1XAAAkAq9NAq4RAAAIAq8ZAq7dAABYAAA4AAAyArBZArAdAABYAABiAABOArWRArNNArGTAACmArIXAAAkArMZArLdAABmAABWAABeArPXAAAkArVTArUZArTdAACuAABWAABOAABoAAAqArrNAriRArbTAACmArdXAAAkArhZArgdAABmAABGAAAiArqZArpdArmTAACuAroXAAAkAABkAAA4AAAiAAAEAsqbAsVHAsALArxZAAAsArzdAAA-Ar7NAr2RAAAIAr6TAr5XAAA0AAAQAACIAr_TAr-XAAA0AACYAAAMAsURAsLNAsEZAAAmAsKXAsHTAAAaAsJdAAA-AACOAACGAsTTAsSXAsPZAABCAsRdAAA-AABUAACGAAAMAAAqAspNAsgRAsZZAAAmAsbdAAA-AsfTAseXAAAaAACWAAAUAsoTAsnXAskZAABCAsmdAAA-AAA8AAAQAAAUAAAEAtUHAtBLAs4NAsvRAAAIAs3XAsyTAAA0As2ZAs1dAABYAAA4AAAcAAAQAtATAs7XAAA0As_ZAs-dAABYAACCAABOAAAMAtTRAtSXAtLNAtGTAAAaAtKZAtJdAABmAABWAAAcAtRZAtQTAtPdAAA2AABWAAAMAABOAACGAAAqAtoLAtnNAtmTAtfRAtaXAAAaAteZAtddAABmAACCAAAiAtldAtkXAtjZAAA2AAAiAAAQAAA4AAAUAAAEAtwNAtvTAtuRAttXAAAaAACGAAAqAAAUAAAEA0NHAxkNAv5TAu8ZAuTJAuALAt5PAAAEAt7VAAAUAt9RAAAIAt_XAAA0AAAQAuCPAAAEAuEVAAAUAuMRAuHdAABmAuJXAAAaAuLbAAAiAACCAuSXAuPbAAAiAuRdAAA2AAA4AAAQAunLAuWRAAAIAuYXAAA0AugPAubbAABOAudVAAAMAufdAABYAACCAumVAujbAAAcAuldAABYAAA4AAAQAuxPAuqVAAAMAuwXAutbAABOAuvdAAA2AABWAACGAu7RAu0XAAAaAu6VAu3bAAAcAu5dAABmAABWAACGAAAqAvSJAu_PAAAEAvJRAvCVAAAUAvEXAAAaAvIbAvHdAAB6AABIAACoAvRbAvQdAvNVAAAUAvPXAABGAAAQAABIAABKAvoLAvVRAAAIAvfPAvYVAAAMAvaXAAA0AvebAvddAABwAABIAACoAvnbAviXAAA0AvmVAvldAACaAABIAAAQAABKAv4bAv3dAvwPAvtVAAAMAvvXAABiAACGAv2RAvzVAACgAv1XAAAaAACGAAAqAABIAAB0Aw3ZAwQJAv9PAAAEAwHRAwAbAAAiAwCdAABmAwGVAwFXAAAeAAAWAACyAwPVAwOXAwLbAAAiAwNdAACWAAA4AAAWAACKAwmLAwTRAAAIAwdPAwcXAwXVAACeAwZbAABOAwbdAABYAACyAAAWAwlVAwkXAwhbAACcAwjdAABYAAA4AAAWAACKAw2VAw1XAwuPAwrbAABOAwtdAACYAABWAw0RAwxbAACiAwzdAABmAABWAAAqAAAWAACkAxjXAxSVAxDJAw8RAAAeAw-PAAAEAxCbAxBdAACCAABIAABKAxNLAxGPAACeAxIRAAAIAxMbAxLdAACCAABIAABKAxRbAxQdAACCAABIAAB0AxibAxhdAxaJAxXPAAAEAxZRAAB6AACKAxgLAxdPAABwAxfRAAAIAACKAACkAABIAAAcAAAWAzQTAyjZAx8JAxpVAAAUAxzXAxsbAAAiAxudAAA2AxyPAxxRAABkAAAKAABQAx7PAx6RAx3bAAAiAx5dAAA8AACCAAAKAACsAySLAx_XAAA0AyJVAyIRAyDPAACEAyFbAAAcAyHdAABYAABQAAAKAyRPAyQRAyNbAAByAyPdAABYAACCAAAKAACsAyiPAyhRAyaVAyXbAAAcAyZdAACIAABWAygXAydbAAAyAyfdAAA2AABWAACGAAAKAABSAzPRAy-PAyvJAyoXAABkAyqVAAAUAyubAytdAAA4AABIAACoAy5LAyyVAACEAy0XAAA0Ay4bAy3dAAA4AABIAACoAy9bAy8dAAA4AABIAAB0AzObAzNdAzGJAzDVAAAUAzFXAABGAACsAzMLAzJVAACaAzLXAAA0AACsAABSAABIAABOAAAKA0MRAz1PAzsZAzdJAzWdAAA8AzYbAAAiAzcVAzbXAAAQAAAWAACyAznLAzgbAAByAzmXAzjVAAAQAzldAABYAACyAAAWAzrVAzqXAAAQAAAWAACkAz0XAzvVAAAQAzzbAzydAAA4AABIAAAcAAAWA0LVA0KXA0FZAz-JAz7bAAAiAz9dAACWAABQA0ELA0BbAACcA0DdAABYAABQAABSA0JbA0IdAACCAABIAABOAAAWAAAMAAAKA4fLA2yJA1hRA0SPAAAqA06NA0nTA0eZA0XVAACMA0ZXAAAaA0bbAAB4A0ddAABmAACCA0gVAACMA0iXAAAaA0mbA0ldAABWAABIAACoA0xZA0qbAAB4A0wXA0tVAACGA0vdAABmAACyAAAWA05XA00VAACGA04bA03dAABWAABIAAAcAAAWA1OVA1FbA0-XAACGA1ETA1BZAAAcA1DdAABWAABIAAAWA1NdA1IXAACGA1MTA1LZAACOAABOAAAWAABQA1YbA1XXA1WTA1TZAABeA1VdAABWAABIAAAMAACsA1gXA1fTA1eZA1ddAAA2AABQAABOAAAMAACsA2xNA2KPA13TA1uZA1nXAABoA1pVAAAMA1rbAABOA1tdAABUAACCA1wXAABoA1yVAAAMA12bA11dAABWAABIAACoA2BZA16dAABUA2AXA19VAACGA1_bAABOAACyAAAWA2JXA2EVAACGA2IbA2HdAABWAABIAAAcAAAWA2eVA2VbA2OXAACGA2UTA2RZAAAcA2TdAABWAABIAAAWA2dZA2YXAACGA2cTA2bdAACOAAA4AAAWAABKA2obA2nTA2mXA2jZAABeA2ldAABWAABIAAAQAACKA2wTA2vXA2uZA2tdAAA2AAA4AABKAAAQAACKAAAKA30PA3bVA3KbA2_NA24TAAAMA2-XA27ZAABOA29dAACCAABIAAAWA3JRA3CXAAAQA3ITA3FZAAAcA3HdAAA4AABIAAAWAAAKA3adA3ZZA3SNA3PTAAAMA3RXAACYAAAWA3YRA3VTAACIA3XXAAAQAAAWAAAKAAAiAAB2A3zXA3sbA3rTA3kNA3hZAABOA3jdAABiAABIA3qRA3nZAAAyA3pdAAA4AABIAAAKAAAUA3ydA3xTA3wZAAA2AAAiAAAUAAB2AACqA4eRA4dNA4KXA4BdA36TAAAaA4AVA39ZAABmA3_bAACCAAAiAAAUA4JbA4ETAAAaA4IVA4HZAACiAABIAAAUAAB2A4UdA4TVA4STA4PZAABmA4RbAACgAAAiAAAWAACqA4cVA4bTA4aZA4ZbAAAcAAB2AABIAAAWAACqAAAEAABAAAAGBDQFA-9HA8UNA6pTA5sZA5DJA4wLA4pPAAAEA4rVAAAUA4tRAAAIA4vXAAA0AAAQA4yPAAAEA40VAAAUA48RA43dAABmA45XAAAaA47bAAAiAACCA5CXA4_bAAAiA5BdAAA2AAA4AAAQA5XLA5GRAAAIA5IXAAA0A5QPA5LbAABOA5NVAAAMA5PdAABYAACCA5WVA5TbAAAcA5VdAABYAAA4AAAQA5hPA5aVAAAMA5gXA5dbAABOA5fdAAA2AABWAACGA5rRA5kXAAAaA5qVA5nbAAAcA5pdAABmAABWAACGAAAqA6CJA5vPAAAEA55RA5yVAAAUA50XAAAaA54bA53dAAB6AACSAAAuA6BdA6AbA59VAAAUA5_XAABGAAAQAAAuAABMA6YLA6FRAAAIA6PPA6IVAAAMA6KXAAA0A6ObA6NdAABwAACSAAAuA6XdA6SXAAA0A6WVA6VbAACaAAAuAAAQAABMA6odA6nbA6gPA6dVAAAMA6fXAABiAACGA6mRA6jVAACgA6lXAAAaAACGAAAqAAAuAACAA7nZA7AJA6tPAAAEA63RA6wbAAAiA6ydAABmA62VA61XAAAeAAA6AAASA6_XA6-VA67bAAAiA69dAACWAAA4AAASAABsA7WLA7DRAAAIA7NPA7MVA7HXAACeA7JbAABOA7LdAABYAAA6AAASA7VXA7UVA7RbAACcA7TdAABYAAA4AAASAABsA7mXA7lVA7ePA7bbAABOA7ddAACYAABWA7kRA7hbAACiA7jdAABmAABWAAAqAAASAAAoA8TVA8CXA7zJA7sRAAAeA7uPAAAEA7ybA7xdAACCAABMAAAuA79LA72PAACeA74RAAAIA78bA77dAACCAABMAAAuA8BdA8AbAACCAAAuAACAA8SbA8RdA8KJA8HPAAAEA8JRAAB6AABsA8QLA8NPAABwA8PRAAAIAABsAAAoAAA2AAAuAAASA-ATA9TZA8sJA8ZVAAAUA8jXA8cbAAAiA8edAAA2A8iPA8hRAABkAABuAAAYA8rRA8qPA8nbAAAiA8pdAAA8AACCAAAYAACUA9CLA8vXAAA0A85VA84PA8zRAACEA81bAAAcA83dAABYAABuAAAYA9BRA9APA89bAAByA8_dAABYAACCAAAYAACUA9SRA9RPA9KVA9HbAAAcA9JdAACIAABWA9QXA9NbAAAyA9PdAAA2AABWAACGAAAYAAB-A9_PA9uRA9fJA9YXAABkA9aVAAAUA9ebA9ddAAA4AACSAAAuA9pLA9iVAACEA9kXAAA0A9obA9ndAAA4AACSAAAuA9tdA9sbAAA4AAAuAACAA9-bA99dA92JA9zVAAAUA91XAABGAACUA98LA95VAACaA97XAAA0AACUAAB-AABmAAAuAAAYA-8PA-lRA-cZA-NJA-GdAAA8A-IbAAAiA-MVA-LXAAAQAAA6AAASA-XLA-QbAAByA-WVA-TXAAAQA-VdAABYAAA6AAASA-bXA-aVAAAQAAASAAAoA-kVA-fXAAAQA-jbA-idAAA4AAA2AAAuAAASA-7VA-6XA-1ZA-uJA-rbAAAiA-tdAACWAABuA-0LA-xbAACcA-zdAABYAABuAAB-A-5bA-4dAACCAABmAAAuAAAaAAASAAAYBDPJBBiLBARPA_CRAAAqA_qNA_XTA_OZA_HXAABoA_JVAAAMA_LbAABOA_NdAABUAACCA_QXAABoA_SVAAAMA_WbA_VdAABWAACSAAAuA_hZA_adAABUA_gVA_dXAACGA_fbAABOAAA6AAASA_pVA_kXAACGA_obA_ndAABWAAA2AAAuAAASA_-VA_1bA_uXAACGA_0TA_xZAAAcA_zdAABWAABmAAAaA_9dA_4XAACGA_8TA_7ZAACOAAAuAAAaAABuBAIbBAHXBAGTBADZAABeBAFdAABWAABmAAASAACUBAQXBAPTBAOZBANdAAA2AABuAAAuAAASAACUBBhNBA6RBAnTBAeZBAXVAACMBAZXAAAaBAbbAAB4BAddAABmAACCBAgVAACMBAiXAAAaBAmbBAldAABWAACSAAAuBAxZBAqbAAB4BAwVBAtXAACGBAvdAABmAAA6AAASBA5VBA0XAACGBA4bBA3dAABWAAA2AAAuAAASBBOXBBFdBA-VAACGBBETBBBZAAA2BBDbAABWAAAuAAASBBNZBBIVAACGBBMTBBLbAABeAAA4AAASAABMBBYdBBXTBBWVBBTZAACOBBVbAABWAAAuAAAQAABsBBgTBBfVBBeZBBdbAAAcAAA4AABMAAAQAABsAAAYBCkPBCLVBB6bBBvNBBoTAAAMBBuXBBrZAABOBBtdAACCAABYAAA0BB5RBByXAAAQBB4TBB1ZAAAcBB3dAAA4AABYAAA0AAAIBCKdBCJZBCCNBB_TAAAMBCBXAACYAAA0BCIRBCFTAACIBCHXAAAQAAA0AAAIAAAuAAAwBCjXBCcbBCbTBCUNBCRZAABOBCTdAABiAABYBCaRBCXZAAAyBCZdAAA4AABYAAAIAAASBCidBChTBCgZAAA2AAAuAAASAAAwAACQBDORBDNNBC6XBCxdBCqTAAAaBCwVBCtZAABmBCvbAACCAAAuAAASBC5bBC0TAAAaBC4VBC3ZAACiAABYAAASAAAwBDEdBDDVBDCTBC_ZAABmBDBbAACgAAAuAAA0AACQBDMVBDLTBDKZBDJbAAAcAAAwAABYAAA0AACQAAAYAABgAAAABE4HBEVNBD6TBDpZBDeJBDXPAAAEBDdRBDaVAAAUBDcXAAAaAAAkAAAOBDoLBDhRAAAIBDnPBDkVAAAMBDmXAAA0AAAkAAAOAAACBD5bBD4dBDxJBDuRAAB6BDwPAAAEAAAOBD3LBD0PAABwBD2RAAAIAAAOAAACAABIAAAuBEMZBELVBEKXBEDJBEARAAAeBECPAAAEAAAOBEJLBEGPAACeBEIRAAAIAAAOAAACAAAWAAASBEUVBETXBESbBERdAACCAABIAAAuAAAWAAASBE3PBE2RBErTBEmZBEfJBEcXAABkBEeVAAAUAAAkBElLBEiVAACEBEkXAAA0AAAkAAACBEqbBEpdAAA4AABIAAAuBExZBEwVBEvXAAAQAAAWAAASBE1VBE0XAAAQAAAWAAASAAAKAAAYBF-JBF9LBFiPBFPVBFGbBE_RAAAqBFFNBFCTAAAMBFEXAACGAAAWAAAKBFIRAAAqBFONBFLTAAAMBFNXAACGAAAWAAAKBFZbBFSRAAAqBFYNBFXTBFWXAABoAAAkAAASAAAKBFhTBFgXBFdNAABoBFfRAAAqAAAKAAAkAAASBF8NBF7RBFwTBFrZBFoVAACMBFqXAAAaAAAkBFtVAACMBFvXAAAaAAAkBF2ZBFzbAAB4BF1dAABmAAA-BF6VBF5XAACGAAAWAAASAAAOAAAYAAAGAAAA"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor03
