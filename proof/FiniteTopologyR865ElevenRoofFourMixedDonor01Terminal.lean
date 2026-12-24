module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[51, 102, 204, 170, 153, 816, 937, 1632, 922, 1738, 1360, 3264, 13770, 24778, 20485, 24629, 21760, 12336, 2617, 771, 1542, 26112, 1285, 25859, 12291, 13056, 13574, 85, 27148, 24672, 24748, 22019, 1619, 26940, 20560, 23696, 2668, 2707, 14700, 3221, 14602, 13904, 22796, 24582, 13829, 3161, 22950, 14752, 2720, 2570, 24659, 21420, 3084, 23561, 22976, 27658, 2313, 21344, 22890, 12389, 20579, 12442, 2501, 14992, 13980, 2467, 22170, 20636, 1708, 2448, 22064, 27075, 27045, 14857, 20534, 12374, 2362, 1589, 20681, 27328, 21450, 1334, 3238, 25545, 14025, 2396, 22185, 12457, 14790, 15510, 25424, 27225, 26970, 15525, 27808, 13740, 1436, 25904, 23235, 23145, 26010, 25349, 869, 27795, 21254, 15045, 2758, 27705, 23610, 15450, 1481, 3178, 13664, 27285, 1379, 15465, 854, 26025, 23190, 23100, 14940, 23715, 25500]


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 16) fixedMasks 19 0 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.leaf 0) (.pivot 6 (.pivot 2 (.leaf 27) (.pivot 3 (.pivot 7 (.leaf 4) (.pivot 11 (.pivot 10 (.leaf 45) (.pivot 8 (.leaf 56) (.pivot 9 (.leaf 49) (.pivot 12 (.pivot 13 (.leaf 24) (.pivot 14 (.leaf 34) (.leaf 21))) (.pivot 13 (.pivot 14 (.leaf 50) (.leaf 16)) (.leaf 25)))))) (.pivot 9 (.pivot 10 (.leaf 32) (.pivot 13 (.pivot 8 (.leaf 19) (.pivot 12 (.leaf 24) (.pivot 14 (.leaf 50) (.leaf 16)))) (.pivot 8 (.leaf 19) (.pivot 12 (.pivot 14 (.leaf 34) (.leaf 94)) (.leaf 47))))) (.leaf 48)))) (.pivot 10 (.pivot 9 (.leaf 32) (.pivot 14 (.pivot 8 (.leaf 10) (.pivot 12 (.leaf 34) (.pivot 13 (.leaf 50) (.leaf 25)))) (.pivot 7 (.pivot 11 (.leaf 11) (.pivot 8 (.leaf 10) (.pivot 12 (.pivot 13 (.leaf 24) (.leaf 28)) (.leaf 42)))) (.pivot 13 (.pivot 8 (.leaf 10) (.pivot 12 (.leaf 24) (.leaf 51))) (.leaf 30))))) (.pivot 14 (.pivot 11 (.pivot 7 (.pivot 9 (.leaf 37) (.pivot 8 (.leaf 69) (.pivot 12 (.leaf 34) (.pivot 13 (.leaf 50) (.leaf 25))))) (.pivot 13 (.leaf 50) (.pivot 9 (.pivot 8 (.leaf 19) (.pivot 12 (.leaf 34) (.leaf 95))) (.leaf 68)))) (.leaf 52)) (.pivot 11 (.pivot 7 (.pivot 9 (.leaf 37) (.pivot 8 (.leaf 69) (.pivot 12 (.pivot 13 (.leaf 24) (.leaf 21)) (.leaf 16)))) (.pivot 9 (.pivot 8 (.leaf 19) (.pivot 12 (.pivot 13 (.leaf 24) (.leaf 30)) (.leaf 16))) (.leaf 68))) (.leaf 52)))))) (.pivot 9 (.pivot 13 (.pivot 12 (.leaf 24) (.pivot 8 (.leaf 19) (.pivot 11 (.pivot 3 (.leaf 49) (.pivot 7 (.leaf 37) (.pivot 2 (.pivot 10 (.leaf 20) (.pivot 14 (.leaf 43) (.leaf 16))) (.leaf 2)))) (.pivot 10 (.pivot 14 (.leaf 21) (.pivot 2 (.leaf 20) (.pivot 3 (.pivot 7 (.leaf 4) (.leaf 54)) (.leaf 42)))) (.pivot 7 (.pivot 3 (.leaf 4) (.pivot 2 (.pivot 14 (.leaf 43) (.leaf 16)) (.leaf 52))) (.leaf 11)))))) (.pivot 7 (.pivot 8 (.leaf 19) (.pivot 11 (.leaf 37) (.pivot 14 (.pivot 12 (.pivot 2 (.leaf 14) (.pivot 3 (.leaf 4) (.pivot 10 (.leaf 31) (.leaf 52)))) (.pivot 3 (.leaf 4) (.pivot 2 (.pivot 10 (.leaf 20) (.leaf 112)) (.leaf 38)))) (.leaf 29)))) (.pivot 8 (.leaf 19) (.pivot 14 (.pivot 10 (.pivot 2 (.leaf 20) (.pivot 3 (.pivot 11 (.leaf 49) (.pivot 12 (.leaf 31) (.leaf 47))) (.leaf 2))) (.pivot 11 (.pivot 3 (.leaf 49) (.pivot 2 (.pivot 12 (.leaf 14) (.leaf 112)) (.leaf 2))) (.leaf 11))) (.leaf 29))))) (.pivot 10 (.pivot 7 (.pivot 3 (.leaf 4) (.pivot 2 (.pivot 8 (.leaf 22) (.pivot 12 (.pivot 13 (.leaf 24) (.pivot 14 (.leaf 14) (.leaf 29))) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 57)) (.leaf 25)))) (.pivot 11 (.pivot 14 (.pivot 8 (.leaf 69) (.pivot 12 (.leaf 35) (.pivot 13 (.leaf 103) (.leaf 25)))) (.pivot 8 (.leaf 69) (.pivot 12 (.pivot 13 (.leaf 24) (.leaf 29)) (.leaf 57)))) (.leaf 36)))) (.pivot 11 (.pivot 14 (.pivot 2 (.pivot 8 (.leaf 22) (.pivot 12 (.leaf 14) (.pivot 13 (.leaf 43) (.leaf 25)))) (.pivot 3 (.pivot 8 (.leaf 56) (.pivot 12 (.leaf 53) (.pivot 13 (.leaf 55) (.leaf 25)))) (.leaf 2))) (.pivot 13 (.pivot 8 (.pivot 2 (.leaf 22) (.pivot 3 (.leaf 56) (.leaf 2))) (.pivot 12 (.leaf 24) (.leaf 57))) (.leaf 29))) (.leaf 48))) (.leaf 7))))) 19 0 (by decide +kernel)
theorem forces_000268 : MaskForcesClause (m := 16) fixedMasks 3 16 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 24) (.pivot 14 (.pivot 9 (.leaf 19) (.pivot 10 (.leaf 16) (.pivot 5 (.pivot 6 (.leaf 60) (.pivot 11 (.pivot 2 (.leaf 14) (.pivot 3 (.leaf 56) (.pivot 7 (.leaf 65) (.leaf 2)))) (.pivot 2 (.leaf 14) (.pivot 3 (.pivot 7 (.leaf 3) (.leaf 11)) (.leaf 52))))) (.pivot 11 (.pivot 2 (.leaf 14) (.pivot 3 (.leaf 56) (.pivot 6 (.pivot 7 (.leaf 54) (.leaf 68)) (.leaf 7)))) (.pivot 2 (.leaf 14) (.pivot 3 (.pivot 6 (.pivot 7 (.leaf 78) (.leaf 48)) (.leaf 7)) (.leaf 52))))))) (.pivot 9 (.leaf 19) (.pivot 10 (.pivot 5 (.pivot 6 (.leaf 114) (.pivot 11 (.pivot 2 (.leaf 22) (.pivot 3 (.leaf 56) (.pivot 7 (.leaf 65) (.leaf 2)))) (.pivot 2 (.leaf 22) (.pivot 3 (.pivot 7 (.leaf 3) (.leaf 79)) (.leaf 28))))) (.pivot 11 (.pivot 2 (.leaf 22) (.pivot 3 (.leaf 56) (.pivot 6 (.pivot 7 (.leaf 11) (.leaf 30)) (.leaf 29)))) (.pivot 2 (.leaf 22) (.pivot 3 (.pivot 6 (.pivot 7 (.leaf 110) (.leaf 48)) (.leaf 29)) (.leaf 28))))) (.leaf 21))))) (.pivot 9 (.leaf 19) (.pivot 10 (.pivot 11 (.pivot 6 (.pivot 5 (.leaf 114) (.pivot 3 (.leaf 56) (.pivot 2 (.leaf 22) (.pivot 7 (.leaf 11) (.pivot 13 (.pivot 14 (.leaf 23) (.leaf 67)) (.leaf 17)))))) (.pivot 14 (.pivot 13 (.leaf 23) (.pivot 2 (.leaf 22) (.pivot 3 (.leaf 56) (.pivot 5 (.pivot 7 (.leaf 65) (.leaf 2)) (.leaf 17))))) (.leaf 34))) (.pivot 5 (.pivot 6 (.leaf 114) (.pivot 14 (.pivot 13 (.leaf 23) (.pivot 2 (.leaf 22) (.pivot 3 (.pivot 7 (.leaf 3) (.leaf 63)) (.leaf 120)))) (.leaf 34))) (.pivot 13 (.pivot 14 (.leaf 23) (.pivot 2 (.leaf 22) (.pivot 3 (.pivot 6 (.pivot 7 (.leaf 110) (.leaf 48)) (.leaf 34)) (.leaf 119)))) (.leaf 17)))) (.pivot 5 (.pivot 7 (.pivot 6 (.pivot 2 (.leaf 1) (.pivot 3 (.leaf 3) (.pivot 11 (.leaf 65) (.leaf 52)))) (.pivot 13 (.pivot 3 (.leaf 3) (.pivot 11 (.leaf 65) (.pivot 2 (.pivot 14 (.leaf 43) (.leaf 34)) (.leaf 52)))) (.leaf 41))) (.pivot 6 (.pivot 2 (.leaf 1) (.pivot 3 (.pivot 11 (.leaf 56) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 35)) (.leaf 63))) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 67)) (.leaf 64)))) (.pivot 11 (.pivot 3 (.leaf 56) (.pivot 2 (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 34)) (.leaf 41)) (.leaf 2))) (.leaf 11)))) (.pivot 14 (.pivot 13 (.pivot 6 (.pivot 7 (.pivot 2 (.leaf 43) (.pivot 3 (.leaf 13) (.pivot 11 (.leaf 71) (.leaf 52)))) (.pivot 2 (.leaf 43) (.pivot 3 (.pivot 11 (.leaf 56) (.leaf 48)) (.leaf 68)))) (.leaf 7)) (.leaf 17)) (.leaf 70)))))) (.pivot 12 (.pivot 13 (.leaf 24) (.pivot 14 (.pivot 6 (.pivot 5 (.leaf 60) (.pivot 9 (.pivot 7 (.pivot 3 (.leaf 78) (.pivot 2 (.leaf 14) (.pivot 10 (.leaf 31) (.pivot 11 (.leaf 98) (.leaf 52))))) (.pivot 10 (.leaf 31) (.pivot 2 (.leaf 14) (.pivot 3 (.pivot 11 (.leaf 49) (.leaf 69)) (.leaf 96))))) (.leaf 5))) (.pivot 10 (.pivot 9 (.leaf 31) (.pivot 11 (.pivot 2 (.leaf 14) (.pivot 3 (.leaf 53) (.pivot 5 (.pivot 7 (.leaf 121) (.leaf 2)) (.leaf 5)))) (.pivot 2 (.leaf 14) (.pivot 3 (.pivot 5 (.pivot 7 (.leaf 3) (.leaf 69)) (.leaf 5)) (.leaf 85))))) (.leaf 10))) (.pivot 5 (.pivot 9 (.pivot 6 (.pivot 7 (.pivot 2 (.leaf 1) (.pivot 3 (.leaf 3) (.pivot 10 (.leaf 7) (.pivot 11 (.leaf 48) (.leaf 52))))) (.pivot 2 (.leaf 1) (.pivot 10 (.leaf 7) (.pivot 3 (.pivot 11 (.leaf 49) (.leaf 69)) (.leaf 96))))) (.pivot 7 (.pivot 3 (.leaf 3) (.pivot 10 (.pivot 2 (.leaf 20) (.pivot 11 (.leaf 48) (.leaf 85))) (.leaf 10))) (.pivot 10 (.pivot 2 (.leaf 20) (.pivot 3 (.pivot 11 (.leaf 49) (.leaf 69)) (.leaf 2))) (.leaf 10)))) (.pivot 6 (.pivot 2 (.leaf 1) (.pivot 3 (.pivot 7 (.leaf 3) (.pivot 10 (.pivot 11 (.leaf 111) (.leaf 69)) (.leaf 21))) (.pivot 7 (.pivot 10 (.pivot 11 (.leaf 11) (.leaf 28)) (.leaf 21)) (.leaf 122)))) (.leaf 90))) (.pivot 9 (.pivot 10 (.pivot 2 (.leaf 20) (.pivot 3 (.pivot 6 (.pivot 7 (.leaf 9) (.pivot 11 (.leaf 49) (.leaf 69))) (.leaf 29)) (.pivot 6 (.pivot 7 (.pivot 11 (.leaf 11) (.leaf 33)) (.leaf 30)) (.leaf 29)))) (.leaf 97)) (.leaf 5))))) (.pivot 5 (.pivot 6 (.pivot 7 (.pivot 3 (.leaf 3) (.pivot 2 (.leaf 1) (.pivot 11 (.pivot 9 (.leaf 48) (.pivot 10 (.leaf 11) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 16)) (.leaf 25)))) (.pivot 14 (.pivot 10 (.pivot 9 (.leaf 7) (.pivot 13 (.leaf 29) (.leaf 25))) (.leaf 52)) (.leaf 42))))) (.pivot 2 (.leaf 1) (.pivot 11 (.pivot 3 (.pivot 10 (.leaf 111) (.pivot 9 (.leaf 49) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 16)) (.leaf 25)))) (.pivot 10 (.pivot 9 (.leaf 7) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 67)) (.leaf 25))) (.leaf 96))) (.leaf 69)))) (.pivot 10 (.pivot 14 (.pivot 11 (.pivot 9 (.pivot 2 (.leaf 20) (.pivot 3 (.leaf 49) (.pivot 7 (.leaf 48) (.leaf 2)))) (.pivot 13 (.pivot 2 (.leaf 43) (.pivot 3 (.leaf 55) (.pivot 7 (.leaf 94) (.leaf 2)))) (.leaf 25))) (.pivot 7 (.pivot 2 (.pivot 9 (.leaf 20) (.pivot 13 (.leaf 43) (.leaf 25))) (.pivot 3 (.leaf 3) (.leaf 85))) (.leaf 69))) (.leaf 34)) (.leaf 10))) (.pivot 9 (.pivot 10 (.pivot 13 (.pivot 14 (.leaf 21) (.pivot 11 (.pivot 2 (.leaf 20) (.pivot 3 (.leaf 49) (.pivot 6 (.pivot 7 (.leaf 11) (.leaf 67)) (.leaf 34)))) (.pivot 2 (.leaf 20) (.pivot 3 (.pivot 6 (.pivot 7 (.leaf 9) (.leaf 69)) (.leaf 34)) (.leaf 42))))) (.leaf 17)) (.pivot 14 (.pivot 13 (.pivot 11 (.pivot 2 (.leaf 43) (.pivot 3 (.leaf 49) (.pivot 6 (.pivot 7 (.leaf 79) (.leaf 96)) (.leaf 10)))) (.pivot 2 (.leaf 43) (.pivot 3 (.pivot 6 (.pivot 7 (.leaf 13) (.leaf 69)) (.leaf 10)) (.leaf 52)))) (.leaf 17)) (.leaf 16))) (.leaf 5))))) 3 16 (by decide +kernel)
theorem forces_000002 : MaskForcesClause (m := 16) fixedMasks 3 0 := by
  exact mask_tree_join 4 forces_000003 forces_000268
theorem forces_000746 : MaskForcesClause (m := 16) fixedMasks 5 2 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 7 (.pivot 4 (.leaf 4) (.pivot 6 (.leaf 2) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 14) (.pivot 5 (.pivot 13 (.leaf 87) (.pivot 9 (.leaf 6) (.pivot 10 (.leaf 22) (.leaf 21)))) (.pivot 10 (.leaf 22) (.pivot 9 (.pivot 13 (.leaf 25) (.leaf 29)) (.leaf 7))))) (.pivot 5 (.pivot 9 (.leaf 6) (.pivot 10 (.leaf 22) (.pivot 13 (.pivot 14 (.leaf 30) (.leaf 34)) (.leaf 41)))) (.pivot 10 (.leaf 22) (.pivot 9 (.pivot 13 (.pivot 14 (.leaf 101) (.leaf 34)) (.leaf 17)) (.leaf 7))))) (.pivot 10 (.pivot 5 (.pivot 9 (.leaf 68) (.pivot 12 (.pivot 13 (.leaf 87) (.pivot 14 (.leaf 14) (.leaf 90))) (.pivot 13 (.pivot 14 (.leaf 30) (.leaf 34)) (.leaf 25)))) (.pivot 12 (.pivot 14 (.leaf 14) (.pivot 9 (.pivot 13 (.leaf 44) (.leaf 29)) (.leaf 5))) (.pivot 9 (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 34)) (.leaf 17)) (.leaf 5)))) (.leaf 10))))) (.pivot 11 (.pivot 8 (.leaf 56) (.pivot 10 (.leaf 52) (.pivot 9 (.pivot 4 (.pivot 12 (.pivot 5 (.leaf 18) (.pivot 6 (.leaf 27) (.pivot 13 (.leaf 73) (.pivot 14 (.leaf 14) (.leaf 29))))) (.pivot 5 (.leaf 18) (.pivot 6 (.leaf 27) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 16)) (.leaf 112))))) (.pivot 12 (.pivot 6 (.pivot 5 (.leaf 36) (.pivot 13 (.leaf 73) (.pivot 14 (.leaf 14) (.leaf 97)))) (.leaf 10)) (.pivot 6 (.pivot 5 (.leaf 36) (.pivot 13 (.pivot 14 (.leaf 28) (.leaf 16)) (.leaf 17))) (.leaf 10)))) (.pivot 4 (.pivot 12 (.pivot 6 (.leaf 27) (.pivot 5 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 14) (.leaf 21))) (.leaf 7))) (.pivot 6 (.leaf 27) (.pivot 5 (.pivot 13 (.pivot 14 (.leaf 15) (.leaf 16)) (.leaf 25)) (.leaf 7)))) (.pivot 12 (.pivot 5 (.pivot 6 (.pivot 13 (.leaf 59) (.pivot 14 (.leaf 14) (.leaf 21))) (.leaf 10)) (.leaf 5)) (.pivot 5 (.pivot 6 (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 16)) (.leaf 25)) (.leaf 10)) (.leaf 5))))))) (.pivot 4 (.pivot 6 (.leaf 27) (.pivot 10 (.pivot 5 (.pivot 9 (.leaf 77) (.pivot 14 (.pivot 8 (.leaf 22) (.pivot 12 (.leaf 14) (.pivot 13 (.leaf 15) (.leaf 25)))) (.pivot 8 (.leaf 22) (.pivot 12 (.pivot 13 (.leaf 17) (.leaf 79)) (.leaf 54))))) (.pivot 14 (.pivot 8 (.leaf 22) (.pivot 9 (.pivot 12 (.leaf 14) (.pivot 13 (.leaf 21) (.leaf 47))) (.leaf 48))) (.pivot 8 (.leaf 22) (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 44) (.leaf 29)) (.leaf 54)) (.leaf 48))))) (.leaf 11))) (.pivot 8 (.pivot 10 (.leaf 22) (.pivot 9 (.pivot 12 (.pivot 6 (.pivot 5 (.leaf 102) (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 14) (.leaf 94)))) (.leaf 11)) (.pivot 14 (.pivot 6 (.pivot 5 (.leaf 102) (.pivot 13 (.leaf 101) (.leaf 17))) (.leaf 11)) (.leaf 35))) (.pivot 12 (.pivot 5 (.pivot 6 (.pivot 13 (.leaf 59) (.pivot 14 (.leaf 14) (.leaf 21))) (.leaf 11)) (.leaf 48)) (.pivot 13 (.pivot 5 (.pivot 6 (.pivot 14 (.leaf 29) (.leaf 35)) (.leaf 11)) (.leaf 48)) (.leaf 63))))) (.leaf 69))))) (.pivot 4 (.pivot 6 (.leaf 27) (.pivot 10 (.pivot 14 (.pivot 9 (.pivot 5 (.leaf 77) (.pivot 12 (.leaf 14) (.pivot 7 (.pivot 8 (.leaf 22) (.pivot 11 (.leaf 39) (.pivot 13 (.leaf 21) (.leaf 40)))) (.leaf 3)))) (.pivot 11 (.pivot 7 (.leaf 39) (.pivot 5 (.pivot 8 (.leaf 22) (.pivot 12 (.leaf 14) (.pivot 13 (.leaf 15) (.leaf 25)))) (.leaf 3))) (.leaf 49))) (.pivot 5 (.pivot 9 (.leaf 77) (.pivot 11 (.pivot 7 (.leaf 39) (.pivot 8 (.leaf 22) (.pivot 12 (.pivot 13 (.leaf 17) (.leaf 13)) (.leaf 80)))) (.leaf 49))) (.pivot 7 (.pivot 11 (.leaf 39) (.pivot 8 (.leaf 22) (.pivot 12 (.pivot 9 (.pivot 13 (.leaf 44) (.leaf 29)) (.leaf 49)) (.leaf 58)))) (.leaf 3)))) (.pivot 5 (.pivot 13 (.pivot 9 (.pivot 8 (.leaf 5) (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 15) (.leaf 16)))) (.pivot 7 (.pivot 11 (.pivot 8 (.leaf 69) (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 15) (.leaf 16)))) (.leaf 49)) (.leaf 9))) (.pivot 9 (.pivot 7 (.pivot 11 (.leaf 48) (.pivot 8 (.leaf 5) (.pivot 12 (.pivot 14 (.leaf 14) (.leaf 55)) (.leaf 40)))) (.pivot 14 (.pivot 8 (.leaf 5) (.pivot 12 (.leaf 14) (.leaf 12))) (.leaf 13))) (.pivot 14 (.pivot 7 (.pivot 11 (.pivot 8 (.leaf 69) (.pivot 12 (.leaf 14) (.leaf 25))) (.leaf 49)) (.leaf 9)) (.leaf 21)))) (.pivot 11 (.pivot 7 (.pivot 9 (.pivot 13 (.pivot 8 (.leaf 69) (.pivot 12 (.leaf 63) (.pivot 14 (.leaf 113) (.leaf 16)))) (.pivot 8 (.leaf 69) (.pivot 12 (.pivot 14 (.leaf 14) (.leaf 29)) (.leaf 112)))) (.leaf 7)) (.leaf 3)) (.leaf 111))))) (.pivot 8 (.pivot 12 (.pivot 10 (.leaf 22) (.pivot 9 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 14) (.pivot 5 (.pivot 6 (.leaf 102) (.pivot 7 (.pivot 11 (.leaf 48) (.leaf 55)) (.leaf 13))) (.pivot 6 (.pivot 7 (.pivot 11 (.leaf 62) (.leaf 55)) (.leaf 3)) (.leaf 29))))) (.pivot 11 (.pivot 6 (.pivot 7 (.leaf 62) (.pivot 5 (.pivot 13 (.leaf 59) (.pivot 14 (.leaf 14) (.leaf 21))) (.leaf 3))) (.pivot 5 (.pivot 7 (.pivot 13 (.leaf 47) (.pivot 14 (.leaf 14) (.leaf 21))) (.leaf 9)) (.leaf 7))) (.leaf 49)))) (.pivot 10 (.leaf 22) (.pivot 6 (.pivot 5 (.pivot 9 (.leaf 102) (.pivot 11 (.pivot 7 (.leaf 62) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 66)) (.leaf 61))) (.leaf 49))) (.pivot 7 (.pivot 11 (.leaf 62) (.pivot 14 (.pivot 9 (.pivot 13 (.leaf 101) (.leaf 17)) (.leaf 49)) (.leaf 108))) (.leaf 3))) (.pivot 13 (.pivot 9 (.pivot 14 (.leaf 101) (.leaf 34)) (.pivot 5 (.pivot 7 (.pivot 11 (.pivot 14 (.leaf 72) (.leaf 34)) (.leaf 49)) (.leaf 9)) (.leaf 7))) (.pivot 14 (.pivot 7 (.pivot 5 (.pivot 9 (.pivot 11 (.leaf 48) (.leaf 109)) (.leaf 41)) (.leaf 17)) (.leaf 61)) (.leaf 34)))))) (.pivot 12 (.pivot 5 (.pivot 6 (.pivot 13 (.leaf 59) (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 14 (.leaf 14) (.pivot 7 (.pivot 11 (.leaf 48) (.leaf 55)) (.leaf 100)))) (.pivot 7 (.pivot 11 (.pivot 10 (.leaf 11) (.pivot 14 (.leaf 14) (.leaf 21))) (.leaf 49)) (.leaf 8)))) (.pivot 7 (.pivot 10 (.pivot 9 (.pivot 13 (.leaf 44) (.pivot 11 (.leaf 48) (.pivot 14 (.leaf 14) (.leaf 92)))) (.pivot 11 (.pivot 13 (.leaf 93) (.pivot 14 (.leaf 14) (.leaf 90))) (.leaf 49))) (.leaf 10)) (.pivot 9 (.pivot 10 (.pivot 13 (.leaf 44) (.pivot 14 (.leaf 14) (.leaf 13))) (.leaf 10)) (.leaf 8)))) (.pivot 9 (.pivot 11 (.pivot 14 (.leaf 14) (.pivot 13 (.pivot 7 (.pivot 6 (.leaf 105) (.pivot 10 (.leaf 44) (.leaf 10))) (.leaf 3)) (.pivot 6 (.pivot 7 (.pivot 10 (.leaf 11) (.leaf 97)) (.leaf 3)) (.leaf 29)))) (.leaf 76)) (.leaf 5))) (.pivot 13 (.pivot 5 (.pivot 14 (.pivot 9 (.pivot 6 (.leaf 29) (.pivot 10 (.leaf 21) (.leaf 10))) (.pivot 7 (.pivot 6 (.leaf 29) (.pivot 10 (.pivot 11 (.leaf 94) (.leaf 49)) (.leaf 10))) (.leaf 8))) (.pivot 6 (.pivot 10 (.pivot 9 (.leaf 7) (.pivot 7 (.pivot 11 (.leaf 11) (.leaf 49)) (.leaf 8))) (.leaf 16)) (.leaf 34))) (.pivot 9 (.pivot 11 (.pivot 10 (.pivot 7 (.pivot 6 (.leaf 11) (.pivot 14 (.leaf 21) (.leaf 34))) (.leaf 3)) (.pivot 6 (.pivot 7 (.pivot 14 (.leaf 79) (.leaf 16)) (.leaf 3)) (.leaf 10))) (.leaf 76)) (.leaf 5))) (.pivot 7 (.pivot 5 (.pivot 9 (.pivot 11 (.leaf 48) (.leaf 40)) (.leaf 25)) (.leaf 17)) (.leaf 61))))))) 5 2 (by decide +kernel)
theorem forces_001345 : MaskForcesClause (m := 16) fixedMasks 1 6 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 5 (.pivot 9 (.pivot 13 (.pivot 12 (.pivot 7 (.leaf 87) (.pivot 4 (.leaf 17) (.pivot 8 (.leaf 25) (.pivot 11 (.leaf 73) (.leaf 69))))) (.pivot 4 (.pivot 8 (.leaf 5) (.pivot 11 (.leaf 18) (.pivot 10 (.pivot 6 (.leaf 7) (.pivot 7 (.leaf 4) (.pivot 14 (.leaf 21) (.leaf 54)))) (.pivot 7 (.leaf 4) (.pivot 6 (.pivot 14 (.leaf 29) (.leaf 16)) (.leaf 11)))))) (.pivot 14 (.pivot 6 (.leaf 29) (.pivot 10 (.leaf 21) (.pivot 8 (.pivot 7 (.leaf 6) (.pivot 11 (.leaf 56) (.leaf 11))) (.leaf 10)))) (.pivot 8 (.pivot 7 (.leaf 6) (.pivot 6 (.pivot 10 (.leaf 7) (.pivot 11 (.leaf 56) (.leaf 35))) (.leaf 34))) (.pivot 6 (.pivot 10 (.leaf 7) (.leaf 16)) (.leaf 34)))))) (.pivot 4 (.pivot 8 (.leaf 5) (.pivot 11 (.leaf 18) (.pivot 14 (.pivot 12 (.pivot 6 (.leaf 34) (.pivot 7 (.leaf 4) (.pivot 10 (.leaf 70) (.leaf 11)))) (.pivot 7 (.leaf 4) (.pivot 6 (.pivot 10 (.leaf 7) (.leaf 26)) (.leaf 88)))) (.leaf 43)))) (.pivot 6 (.pivot 7 (.pivot 8 (.leaf 6) (.pivot 10 (.leaf 7) (.pivot 12 (.pivot 14 (.leaf 78) (.leaf 43)) (.leaf 26)))) (.pivot 10 (.leaf 7) (.pivot 8 (.pivot 11 (.leaf 56) (.pivot 12 (.pivot 14 (.leaf 57) (.leaf 43)) (.leaf 89))) (.pivot 12 (.pivot 11 (.pivot 14 (.leaf 99) (.leaf 43)) (.leaf 69)) (.leaf 26))))) (.pivot 12 (.pivot 8 (.pivot 7 (.leaf 6) (.pivot 11 (.leaf 56) (.pivot 10 (.pivot 14 (.leaf 16) (.leaf 43)) (.leaf 11)))) (.pivot 10 (.pivot 14 (.pivot 7 (.leaf 86) (.pivot 11 (.leaf 53) (.leaf 69))) (.leaf 43)) (.leaf 10))) (.leaf 75))))) (.pivot 13 (.pivot 10 (.pivot 6 (.pivot 12 (.pivot 14 (.leaf 29) (.pivot 7 (.leaf 87) (.pivot 4 (.leaf 17) (.pivot 8 (.leaf 112) (.pivot 11 (.leaf 115) (.leaf 69)))))) (.pivot 8 (.pivot 4 (.leaf 10) (.pivot 7 (.leaf 110) (.pivot 11 (.leaf 56) (.pivot 14 (.leaf 29) (.leaf 118))))) (.pivot 14 (.leaf 29) (.leaf 104)))) (.pivot 4 (.pivot 7 (.leaf 4) (.pivot 11 (.pivot 14 (.leaf 107) (.pivot 8 (.leaf 56) (.pivot 12 (.leaf 17) (.leaf 104)))) (.leaf 106))) (.pivot 8 (.pivot 11 (.leaf 56) (.pivot 7 (.pivot 12 (.leaf 87) (.pivot 14 (.leaf 117) (.leaf 34))) (.leaf 106))) (.leaf 116)))) (.leaf 20)) (.pivot 10 (.pivot 8 (.pivot 11 (.leaf 56) (.pivot 6 (.pivot 4 (.leaf 10) (.pivot 7 (.leaf 110) (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 43)) (.leaf 63)))) (.pivot 7 (.pivot 4 (.leaf 4) (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 43)) (.leaf 75))) (.leaf 106)))) (.pivot 12 (.pivot 14 (.pivot 4 (.pivot 6 (.leaf 34) (.pivot 7 (.leaf 4) (.pivot 11 (.leaf 53) (.leaf 106)))) (.pivot 6 (.pivot 7 (.leaf 78) (.pivot 11 (.leaf 53) (.leaf 69))) (.leaf 116))) (.leaf 43)) (.leaf 25))) (.leaf 20)))) (.pivot 6 (.pivot 10 (.pivot 4 (.pivot 11 (.leaf 45) (.pivot 7 (.leaf 4) (.pivot 8 (.leaf 10) (.pivot 12 (.pivot 9 (.pivot 13 (.leaf 41) (.pivot 14 (.leaf 34) (.leaf 43))) (.leaf 48)) (.pivot 9 (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 46)) (.leaf 47)) (.leaf 48)))))) (.pivot 12 (.pivot 8 (.pivot 14 (.leaf 16) (.pivot 7 (.leaf 110) (.pivot 11 (.leaf 56) (.pivot 9 (.pivot 13 (.leaf 25) (.leaf 43)) (.leaf 48))))) (.pivot 7 (.pivot 14 (.leaf 78) (.pivot 9 (.pivot 13 (.leaf 84) (.leaf 43)) (.leaf 5))) (.pivot 11 (.pivot 9 (.pivot 13 (.leaf 73) (.pivot 14 (.leaf 53) (.leaf 43))) (.leaf 5)) (.leaf 69)))) (.pivot 8 (.pivot 7 (.leaf 110) (.pivot 11 (.leaf 56) (.pivot 9 (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 74)) (.leaf 17)) (.leaf 48)))) (.pivot 9 (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 74)) (.leaf 17)) (.leaf 5))))) (.pivot 14 (.pivot 4 (.pivot 7 (.leaf 4) (.pivot 11 (.pivot 9 (.pivot 13 (.leaf 91) (.pivot 8 (.leaf 56) (.pivot 12 (.leaf 34) (.leaf 26)))) (.leaf 20)) (.leaf 82))) (.pivot 8 (.pivot 11 (.leaf 56) (.pivot 7 (.pivot 9 (.pivot 12 (.leaf 78) (.pivot 13 (.leaf 83) (.leaf 17))) (.leaf 20)) (.leaf 82))) (.leaf 81))) (.pivot 8 (.pivot 11 (.leaf 56) (.pivot 7 (.pivot 4 (.leaf 4) (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 43)) (.leaf 74)) (.leaf 20))) (.leaf 82))) (.pivot 4 (.pivot 12 (.pivot 7 (.leaf 4) (.pivot 9 (.pivot 11 (.pivot 13 (.leaf 73) (.leaf 43)) (.leaf 82)) (.leaf 20))) (.leaf 16)) (.leaf 81))))) (.leaf 1))) (.pivot 7 (.pivot 11 (.pivot 5 (.pivot 9 (.leaf 48) (.pivot 10 (.pivot 8 (.pivot 13 (.pivot 12 (.leaf 47) (.pivot 4 (.leaf 69) (.pivot 6 (.leaf 11) (.pivot 14 (.leaf 94) (.leaf 34))))) (.pivot 4 (.leaf 69) (.pivot 6 (.leaf 11) (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 43)) (.leaf 75))))) (.pivot 13 (.pivot 14 (.leaf 94) (.pivot 6 (.leaf 11) (.pivot 4 (.pivot 12 (.leaf 17) (.leaf 104)) (.leaf 116)))) (.pivot 6 (.leaf 11) (.pivot 4 (.pivot 12 (.pivot 14 (.leaf 35) (.leaf 43)) (.leaf 25)) (.leaf 116))))) (.leaf 20))) (.pivot 6 (.pivot 10 (.leaf 11) (.pivot 4 (.pivot 14 (.pivot 8 (.leaf 69) (.pivot 9 (.pivot 12 (.leaf 34) (.pivot 13 (.leaf 79) (.leaf 26))) (.leaf 20))) (.pivot 8 (.leaf 69) (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 63) (.leaf 43)) (.leaf 16)) (.leaf 20)))) (.pivot 8 (.pivot 14 (.pivot 9 (.pivot 12 (.leaf 54) (.pivot 13 (.leaf 79) (.leaf 17))) (.leaf 20)) (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 43)) (.leaf 74)) (.leaf 20))) (.leaf 81)))) (.leaf 1))) (.pivot 9 (.pivot 10 (.pivot 8 (.pivot 5 (.pivot 13 (.pivot 4 (.leaf 5) (.pivot 6 (.leaf 7) (.pivot 12 (.leaf 25) (.pivot 14 (.leaf 21) (.leaf 34))))) (.pivot 4 (.leaf 5) (.pivot 6 (.leaf 7) (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 43)) (.leaf 75))))) (.pivot 13 (.pivot 6 (.pivot 4 (.leaf 10) (.pivot 12 (.leaf 25) (.pivot 14 (.leaf 21) (.leaf 74)))) (.leaf 1)) (.pivot 6 (.pivot 4 (.leaf 10) (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 43)) (.leaf 17))) (.leaf 1)))) (.pivot 5 (.pivot 13 (.pivot 6 (.leaf 7) (.pivot 4 (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 21) (.leaf 42))) (.leaf 85))) (.pivot 6 (.leaf 7) (.pivot 4 (.pivot 12 (.pivot 14 (.leaf 70) (.leaf 43)) (.leaf 40)) (.leaf 85)))) (.pivot 13 (.pivot 4 (.pivot 6 (.pivot 12 (.leaf 41) (.pivot 14 (.leaf 21) (.leaf 42))) (.leaf 1)) (.leaf 76)) (.pivot 4 (.pivot 6 (.pivot 12 (.pivot 14 (.leaf 34) (.leaf 43)) (.leaf 40)) (.leaf 1)) (.leaf 76))))) (.leaf 52)) (.leaf 49))) (.pivot 5 (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 4 (.pivot 13 (.pivot 8 (.leaf 5) (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 29) (.leaf 16)))) (.pivot 14 (.pivot 8 (.leaf 5) (.pivot 12 (.leaf 34) (.leaf 26))) (.leaf 43))) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 57) (.leaf 43))) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 67)) (.leaf 61))) (.leaf 96)))) (.pivot 13 (.pivot 4 (.pivot 10 (.pivot 8 (.leaf 10) (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 29) (.leaf 104)))) (.leaf 20)) (.pivot 8 (.pivot 10 (.pivot 12 (.leaf 112) (.pivot 14 (.leaf 29) (.leaf 67))) (.leaf 20)) (.leaf 8))) (.pivot 14 (.pivot 4 (.pivot 10 (.pivot 8 (.leaf 10) (.pivot 12 (.leaf 34) (.leaf 25))) (.leaf 20)) (.pivot 12 (.pivot 8 (.pivot 10 (.leaf 16) (.leaf 20)) (.leaf 8)) (.leaf 61))) (.leaf 43)))) (.leaf 2)) (.leaf 3)))) 1 6 (by decide +kernel)

#print axioms forces_000003
#print axioms forces_000268
#print axioms forces_000002
#print axioms forces_000746
#print axioms forces_001345

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000745 : MaskForcesClause (m := 16) fixedMasks 1 2 := by
  exact mask_tree_join 2 forces_000746 forces_001345
theorem forces_000001 : MaskForcesClause (m := 16) fixedMasks 1 0 := by
  exact mask_tree_join 1 forces_000002 forces_000745
theorem forces_001946 : MaskForcesClause (m := 16) fixedMasks 6 1 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 7 (.pivot 5 (.leaf 3) (.pivot 6 (.leaf 2) (.pivot 9 (.pivot 13 (.pivot 14 (.leaf 43) (.pivot 4 (.pivot 12 (.leaf 61) (.pivot 8 (.leaf 8) (.pivot 10 (.leaf 20) (.leaf 16)))) (.pivot 10 (.leaf 20) (.pivot 8 (.pivot 12 (.leaf 25) (.leaf 34)) (.leaf 10))))) (.pivot 4 (.pivot 8 (.leaf 8) (.pivot 10 (.leaf 20) (.pivot 12 (.pivot 14 (.leaf 67) (.leaf 29)) (.leaf 112)))) (.pivot 10 (.leaf 20) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 104) (.leaf 29)) (.leaf 17)) (.leaf 10))))) (.pivot 10 (.pivot 4 (.pivot 8 (.leaf 96) (.pivot 12 (.pivot 13 (.leaf 61) (.pivot 14 (.leaf 67) (.leaf 29))) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 57)) (.leaf 25)))) (.pivot 13 (.pivot 14 (.leaf 43) (.pivot 8 (.pivot 12 (.leaf 26) (.leaf 34)) (.leaf 5))) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 29)) (.leaf 17)) (.leaf 5)))) (.leaf 7))))) (.pivot 11 (.pivot 9 (.leaf 49) (.pivot 10 (.leaf 52) (.pivot 8 (.pivot 5 (.pivot 13 (.pivot 4 (.leaf 76) (.pivot 6 (.leaf 1) (.pivot 12 (.leaf 40) (.pivot 14 (.leaf 43) (.leaf 34))))) (.pivot 4 (.leaf 76) (.pivot 6 (.leaf 1) (.pivot 12 (.pivot 14 (.leaf 42) (.leaf 21)) (.leaf 41))))) (.pivot 13 (.pivot 6 (.pivot 4 (.leaf 85) (.pivot 12 (.leaf 40) (.pivot 14 (.leaf 43) (.leaf 70)))) (.leaf 7)) (.pivot 6 (.pivot 4 (.leaf 85) (.pivot 12 (.pivot 14 (.leaf 42) (.leaf 21)) (.leaf 17))) (.leaf 7)))) (.pivot 5 (.pivot 13 (.pivot 6 (.leaf 1) (.pivot 4 (.pivot 12 (.leaf 17) (.pivot 14 (.leaf 43) (.leaf 16))) (.leaf 10))) (.pivot 6 (.leaf 1) (.pivot 4 (.pivot 12 (.pivot 14 (.leaf 74) (.leaf 21)) (.leaf 25)) (.leaf 10)))) (.pivot 13 (.pivot 4 (.pivot 6 (.pivot 12 (.leaf 75) (.pivot 14 (.leaf 43) (.leaf 16))) (.leaf 7)) (.leaf 5)) (.pivot 4 (.pivot 6 (.pivot 12 (.pivot 14 (.leaf 34) (.leaf 21)) (.leaf 25)) (.leaf 7)) (.leaf 5))))))) (.pivot 5 (.pivot 6 (.leaf 1) (.pivot 10 (.pivot 4 (.pivot 8 (.leaf 81) (.pivot 14 (.pivot 9 (.leaf 20) (.pivot 12 (.leaf 74) (.pivot 13 (.leaf 43) (.leaf 25)))) (.pivot 9 (.leaf 20) (.pivot 12 (.pivot 13 (.leaf 17) (.leaf 79)) (.leaf 54))))) (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 20) (.pivot 12 (.leaf 16) (.pivot 13 (.leaf 43) (.leaf 63)))) (.leaf 69)) (.pivot 8 (.pivot 9 (.leaf 20) (.pivot 12 (.pivot 13 (.leaf 26) (.leaf 79)) (.leaf 34))) (.leaf 69)))) (.leaf 11))) (.pivot 9 (.pivot 10 (.leaf 20) (.pivot 8 (.pivot 13 (.pivot 6 (.pivot 4 (.leaf 116) (.pivot 12 (.leaf 25) (.pivot 14 (.leaf 43) (.leaf 35)))) (.leaf 11)) (.pivot 14 (.pivot 6 (.pivot 4 (.leaf 116) (.pivot 12 (.leaf 104) (.leaf 17))) (.leaf 11)) (.leaf 94))) (.pivot 13 (.pivot 4 (.pivot 6 (.pivot 12 (.leaf 75) (.pivot 14 (.leaf 43) (.leaf 16))) (.leaf 11)) (.leaf 69)) (.pivot 12 (.pivot 4 (.pivot 6 (.pivot 14 (.leaf 34) (.leaf 94)) (.leaf 11)) (.leaf 69)) (.leaf 47))))) (.leaf 48))))) (.pivot 5 (.pivot 6 (.leaf 1) (.pivot 10 (.pivot 14 (.pivot 8 (.pivot 4 (.leaf 81) (.pivot 12 (.leaf 16) (.pivot 7 (.pivot 9 (.leaf 20) (.pivot 11 (.leaf 82) (.pivot 13 (.leaf 43) (.leaf 73)))) (.leaf 4)))) (.pivot 11 (.pivot 7 (.leaf 82) (.pivot 4 (.pivot 9 (.leaf 20) (.pivot 12 (.leaf 74) (.pivot 13 (.leaf 43) (.leaf 25)))) (.leaf 4))) (.leaf 56))) (.pivot 4 (.pivot 8 (.leaf 81) (.pivot 11 (.pivot 7 (.leaf 82) (.pivot 9 (.leaf 20) (.pivot 12 (.pivot 13 (.leaf 17) (.leaf 83)) (.leaf 78)))) (.leaf 56))) (.pivot 7 (.pivot 11 (.leaf 82) (.pivot 9 (.leaf 20) (.pivot 13 (.pivot 8 (.pivot 12 (.leaf 26) (.leaf 34)) (.leaf 56)) (.leaf 91)))) (.leaf 4)))) (.pivot 4 (.pivot 12 (.pivot 8 (.pivot 9 (.leaf 5) (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 74) (.leaf 21)))) (.pivot 7 (.pivot 11 (.pivot 9 (.leaf 48) (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 74) (.leaf 21)))) (.leaf 56)) (.leaf 110))) (.pivot 8 (.pivot 7 (.pivot 11 (.leaf 69) (.pivot 9 (.leaf 5) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 53)) (.leaf 73)))) (.pivot 14 (.pivot 9 (.leaf 5) (.pivot 13 (.leaf 43) (.leaf 84))) (.leaf 78))) (.pivot 14 (.pivot 7 (.pivot 11 (.pivot 9 (.leaf 48) (.pivot 13 (.leaf 43) (.leaf 25))) (.leaf 56)) (.leaf 110)) (.leaf 16)))) (.pivot 11 (.pivot 7 (.pivot 8 (.pivot 12 (.pivot 9 (.leaf 48) (.pivot 13 (.leaf 47) (.pivot 14 (.leaf 46) (.leaf 21)))) (.pivot 9 (.leaf 48) (.pivot 13 (.pivot 14 (.leaf 43) (.leaf 34)) (.leaf 41)))) (.leaf 10)) (.leaf 4)) (.leaf 45))))) (.pivot 9 (.pivot 13 (.pivot 10 (.leaf 20) (.pivot 8 (.pivot 12 (.leaf 25) (.pivot 14 (.leaf 43) (.pivot 4 (.pivot 6 (.leaf 116) (.pivot 7 (.pivot 11 (.leaf 69) (.leaf 53)) (.leaf 78))) (.pivot 6 (.pivot 7 (.pivot 11 (.leaf 106) (.leaf 53)) (.leaf 4)) (.leaf 34))))) (.pivot 11 (.pivot 6 (.pivot 7 (.leaf 106) (.pivot 4 (.pivot 12 (.leaf 75) (.pivot 14 (.leaf 43) (.leaf 16))) (.leaf 4))) (.pivot 4 (.pivot 7 (.pivot 12 (.leaf 63) (.pivot 14 (.leaf 43) (.leaf 16))) (.leaf 110)) (.leaf 10))) (.leaf 56)))) (.pivot 10 (.leaf 20) (.pivot 6 (.pivot 4 (.pivot 8 (.leaf 116) (.pivot 11 (.pivot 7 (.leaf 106) (.pivot 12 (.pivot 14 (.leaf 34) (.leaf 117)) (.leaf 87))) (.leaf 56))) (.pivot 7 (.pivot 11 (.leaf 106) (.pivot 14 (.pivot 8 (.pivot 12 (.leaf 104) (.leaf 17)) (.leaf 56)) (.leaf 107))) (.leaf 4))) (.pivot 12 (.pivot 8 (.pivot 14 (.leaf 104) (.leaf 29)) (.pivot 4 (.pivot 7 (.pivot 11 (.pivot 14 (.leaf 118) (.leaf 29)) (.leaf 56)) (.leaf 110)) (.leaf 10))) (.pivot 14 (.pivot 7 (.pivot 4 (.pivot 8 (.pivot 11 (.leaf 69) (.leaf 115)) (.leaf 112)) (.leaf 17)) (.leaf 87)) (.leaf 29)))))) (.pivot 13 (.pivot 4 (.pivot 6 (.pivot 12 (.leaf 75) (.pivot 8 (.pivot 10 (.leaf 10) (.pivot 14 (.leaf 43) (.pivot 7 (.pivot 11 (.leaf 69) (.leaf 53)) (.leaf 86)))) (.pivot 7 (.pivot 11 (.pivot 10 (.leaf 11) (.pivot 14 (.leaf 43) (.leaf 16))) (.leaf 56)) (.leaf 6)))) (.pivot 7 (.pivot 10 (.pivot 8 (.pivot 12 (.leaf 26) (.pivot 11 (.leaf 69) (.pivot 14 (.leaf 43) (.leaf 99)))) (.pivot 11 (.pivot 12 (.leaf 89) (.pivot 14 (.leaf 43) (.leaf 57))) (.leaf 56))) (.leaf 7)) (.pivot 8 (.pivot 10 (.pivot 12 (.leaf 26) (.pivot 14 (.leaf 43) (.leaf 78))) (.leaf 7)) (.leaf 6)))) (.pivot 8 (.pivot 11 (.pivot 14 (.leaf 43) (.pivot 12 (.pivot 7 (.pivot 6 (.leaf 88) (.pivot 10 (.leaf 26) (.leaf 7))) (.leaf 4)) (.pivot 6 (.pivot 7 (.pivot 10 (.leaf 11) (.leaf 70)) (.leaf 4)) (.leaf 34)))) (.leaf 18)) (.leaf 5))) (.pivot 12 (.pivot 4 (.pivot 14 (.pivot 8 (.pivot 6 (.leaf 34) (.pivot 10 (.leaf 16) (.leaf 7))) (.pivot 7 (.pivot 6 (.leaf 34) (.pivot 10 (.pivot 11 (.leaf 35) (.leaf 56)) (.leaf 7))) (.leaf 6))) (.pivot 6 (.pivot 10 (.pivot 8 (.leaf 10) (.pivot 7 (.pivot 11 (.leaf 11) (.leaf 56)) (.leaf 6))) (.leaf 21)) (.leaf 29))) (.pivot 8 (.pivot 11 (.pivot 10 (.pivot 7 (.pivot 6 (.leaf 11) (.pivot 14 (.leaf 16) (.leaf 29))) (.leaf 4)) (.pivot 6 (.pivot 7 (.pivot 14 (.leaf 54) (.leaf 21)) (.leaf 4)) (.leaf 7))) (.leaf 18)) (.leaf 5))) (.pivot 7 (.pivot 4 (.pivot 8 (.pivot 11 (.leaf 69) (.leaf 73)) (.leaf 25)) (.leaf 17)) (.leaf 87))))))) 6 1 (by decide +kernel)
theorem forces_002545 : MaskForcesClause (m := 16) fixedMasks 2 5 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 4 (.pivot 8 (.pivot 12 (.pivot 13 (.pivot 7 (.leaf 61) (.pivot 5 (.leaf 17) (.pivot 9 (.leaf 25) (.pivot 11 (.leaf 40) (.leaf 48))))) (.pivot 5 (.pivot 9 (.leaf 5) (.pivot 11 (.leaf 76) (.pivot 10 (.pivot 6 (.leaf 10) (.pivot 7 (.leaf 3) (.pivot 14 (.leaf 16) (.leaf 79)))) (.pivot 7 (.leaf 3) (.pivot 6 (.pivot 14 (.leaf 34) (.leaf 21)) (.leaf 11)))))) (.pivot 14 (.pivot 6 (.leaf 34) (.pivot 10 (.leaf 16) (.pivot 9 (.pivot 7 (.leaf 8) (.pivot 11 (.leaf 49) (.leaf 11))) (.leaf 7)))) (.pivot 9 (.pivot 7 (.leaf 8) (.pivot 6 (.pivot 10 (.leaf 10) (.pivot 11 (.leaf 49) (.leaf 94))) (.leaf 29))) (.pivot 6 (.pivot 10 (.leaf 10) (.leaf 21)) (.leaf 29)))))) (.pivot 5 (.pivot 9 (.leaf 5) (.pivot 11 (.leaf 76) (.pivot 14 (.pivot 13 (.pivot 6 (.leaf 29) (.pivot 7 (.leaf 3) (.pivot 10 (.leaf 97) (.leaf 11)))) (.pivot 7 (.leaf 3) (.pivot 6 (.pivot 10 (.leaf 10) (.leaf 44)) (.leaf 105)))) (.leaf 14)))) (.pivot 6 (.pivot 7 (.pivot 9 (.leaf 8) (.pivot 10 (.leaf 10) (.pivot 13 (.pivot 14 (.leaf 13) (.leaf 14)) (.leaf 44)))) (.pivot 10 (.leaf 10) (.pivot 9 (.pivot 11 (.leaf 49) (.pivot 13 (.pivot 14 (.leaf 90) (.leaf 14)) (.leaf 93))) (.pivot 13 (.pivot 11 (.pivot 14 (.leaf 92) (.leaf 14)) (.leaf 48)) (.leaf 44))))) (.pivot 13 (.pivot 9 (.pivot 7 (.leaf 8) (.pivot 11 (.leaf 49) (.pivot 10 (.pivot 14 (.leaf 21) (.leaf 14)) (.leaf 11)))) (.pivot 10 (.pivot 14 (.pivot 7 (.leaf 100) (.pivot 11 (.leaf 55) (.leaf 48))) (.leaf 14)) (.leaf 7))) (.leaf 59))))) (.pivot 12 (.pivot 10 (.pivot 6 (.pivot 13 (.pivot 14 (.leaf 34) (.pivot 7 (.leaf 61) (.pivot 5 (.leaf 17) (.pivot 9 (.leaf 41) (.pivot 11 (.leaf 109) (.leaf 48)))))) (.pivot 9 (.pivot 5 (.leaf 7) (.pivot 7 (.leaf 9) (.pivot 11 (.leaf 49) (.pivot 14 (.leaf 34) (.leaf 72))))) (.pivot 14 (.leaf 34) (.leaf 101)))) (.pivot 5 (.pivot 7 (.leaf 3) (.pivot 11 (.pivot 14 (.leaf 108) (.pivot 9 (.leaf 49) (.pivot 13 (.leaf 17) (.leaf 101)))) (.leaf 62))) (.pivot 9 (.pivot 11 (.leaf 49) (.pivot 7 (.pivot 13 (.leaf 61) (.pivot 14 (.leaf 66) (.leaf 29))) (.leaf 62))) (.leaf 102)))) (.leaf 22)) (.pivot 10 (.pivot 9 (.pivot 11 (.leaf 49) (.pivot 6 (.pivot 5 (.leaf 7) (.pivot 7 (.leaf 9) (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 14)) (.leaf 47)))) (.pivot 7 (.pivot 5 (.leaf 3) (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 14)) (.leaf 59))) (.leaf 62)))) (.pivot 13 (.pivot 14 (.pivot 5 (.pivot 6 (.leaf 29) (.pivot 7 (.leaf 3) (.pivot 11 (.leaf 55) (.leaf 62)))) (.pivot 6 (.pivot 7 (.leaf 13) (.pivot 11 (.leaf 55) (.leaf 48))) (.leaf 102))) (.leaf 14)) (.leaf 25))) (.leaf 22)))) (.pivot 6 (.pivot 10 (.pivot 5 (.pivot 11 (.leaf 111) (.pivot 7 (.leaf 3) (.pivot 9 (.leaf 7) (.pivot 13 (.pivot 8 (.pivot 12 (.leaf 112) (.pivot 14 (.leaf 29) (.leaf 14))) (.leaf 69)) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 113)) (.leaf 63)) (.leaf 69)))))) (.pivot 13 (.pivot 9 (.pivot 14 (.leaf 21) (.pivot 7 (.leaf 9) (.pivot 11 (.leaf 49) (.pivot 8 (.pivot 12 (.leaf 25) (.leaf 14)) (.leaf 69))))) (.pivot 7 (.pivot 14 (.leaf 13) (.pivot 8 (.pivot 12 (.leaf 12) (.leaf 14)) (.leaf 5))) (.pivot 11 (.pivot 8 (.pivot 12 (.leaf 40) (.pivot 14 (.leaf 55) (.leaf 14))) (.leaf 5)) (.leaf 48)))) (.pivot 9 (.pivot 7 (.leaf 9) (.pivot 11 (.leaf 49) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 15)) (.leaf 17)) (.leaf 69)))) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 15)) (.leaf 17)) (.leaf 5))))) (.pivot 14 (.pivot 5 (.pivot 7 (.leaf 3) (.pivot 11 (.pivot 8 (.pivot 12 (.leaf 58) (.pivot 9 (.leaf 49) (.pivot 13 (.leaf 29) (.leaf 44)))) (.leaf 22)) (.leaf 39))) (.pivot 9 (.pivot 11 (.leaf 49) (.pivot 7 (.pivot 8 (.pivot 12 (.leaf 80) (.pivot 13 (.leaf 13) (.leaf 17))) (.leaf 22)) (.leaf 39))) (.leaf 77))) (.pivot 9 (.pivot 11 (.leaf 49) (.pivot 7 (.pivot 5 (.leaf 3) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 15)) (.leaf 14)) (.leaf 22))) (.leaf 39))) (.pivot 5 (.pivot 12 (.pivot 7 (.leaf 3) (.pivot 8 (.pivot 11 (.pivot 13 (.leaf 40) (.leaf 21)) (.leaf 39)) (.leaf 22))) (.leaf 14)) (.leaf 77))))) (.leaf 27))) (.pivot 7 (.pivot 11 (.pivot 4 (.pivot 8 (.leaf 69) (.pivot 10 (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 63) (.pivot 5 (.leaf 48) (.pivot 6 (.leaf 11) (.pivot 14 (.leaf 35) (.leaf 29))))) (.pivot 5 (.leaf 48) (.pivot 6 (.leaf 11) (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 14)) (.leaf 59))))) (.pivot 12 (.pivot 14 (.leaf 35) (.pivot 6 (.leaf 11) (.pivot 5 (.pivot 13 (.leaf 17) (.leaf 101)) (.leaf 102)))) (.pivot 6 (.leaf 11) (.pivot 5 (.pivot 13 (.pivot 14 (.leaf 94) (.leaf 14)) (.leaf 25)) (.leaf 102))))) (.leaf 22))) (.pivot 6 (.pivot 10 (.leaf 11) (.pivot 5 (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 48) (.pivot 12 (.leaf 54) (.pivot 13 (.leaf 29) (.leaf 44)))) (.leaf 22)) (.pivot 8 (.pivot 9 (.leaf 48) (.pivot 12 (.pivot 13 (.leaf 47) (.leaf 21)) (.leaf 14))) (.leaf 22))) (.pivot 9 (.pivot 14 (.pivot 8 (.pivot 12 (.leaf 54) (.pivot 13 (.leaf 79) (.leaf 17))) (.leaf 22)) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 15)) (.leaf 14)) (.leaf 22))) (.leaf 77)))) (.leaf 27))) (.pivot 8 (.pivot 10 (.pivot 9 (.pivot 4 (.pivot 12 (.pivot 5 (.leaf 5) (.pivot 6 (.leaf 10) (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 16) (.leaf 29))))) (.pivot 5 (.leaf 5) (.pivot 6 (.leaf 10) (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 14)) (.leaf 59))))) (.pivot 12 (.pivot 6 (.pivot 5 (.leaf 7) (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 16) (.leaf 15)))) (.leaf 27)) (.pivot 6 (.pivot 5 (.leaf 7) (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 14)) (.leaf 17))) (.leaf 27)))) (.pivot 4 (.pivot 12 (.pivot 6 (.leaf 10) (.pivot 5 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 16) (.leaf 28))) (.leaf 36))) (.pivot 6 (.leaf 10) (.pivot 5 (.pivot 13 (.pivot 14 (.leaf 97) (.leaf 14)) (.leaf 73)) (.leaf 36)))) (.pivot 12 (.pivot 5 (.pivot 6 (.pivot 13 (.leaf 112) (.pivot 14 (.leaf 16) (.leaf 28))) (.leaf 27)) (.leaf 18)) (.pivot 5 (.pivot 6 (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 14)) (.leaf 73)) (.leaf 27)) (.leaf 18))))) (.leaf 52)) (.leaf 56))) (.pivot 4 (.pivot 6 (.pivot 8 (.pivot 10 (.leaf 10) (.pivot 5 (.pivot 12 (.pivot 9 (.leaf 5) (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 34) (.leaf 21)))) (.pivot 14 (.pivot 9 (.leaf 5) (.pivot 13 (.leaf 29) (.leaf 44))) (.leaf 14))) (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 34) (.leaf 30))) (.pivot 13 (.pivot 14 (.leaf 90) (.leaf 14)) (.leaf 87))) (.leaf 68)))) (.pivot 12 (.pivot 5 (.pivot 10 (.pivot 9 (.leaf 7) (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 34) (.leaf 101)))) (.leaf 22)) (.pivot 9 (.pivot 10 (.pivot 13 (.leaf 41) (.pivot 14 (.leaf 34) (.leaf 30))) (.leaf 22)) (.leaf 6))) (.pivot 14 (.pivot 5 (.pivot 10 (.pivot 9 (.leaf 7) (.pivot 13 (.leaf 29) (.leaf 25))) (.leaf 22)) (.pivot 13 (.pivot 9 (.pivot 10 (.leaf 21) (.leaf 22)) (.leaf 6)) (.leaf 87))) (.leaf 14)))) (.leaf 2)) (.leaf 4)))) 2 5 (by decide +kernel)
theorem forces_001945 : MaskForcesClause (m := 16) fixedMasks 2 1 := by
  exact mask_tree_join 2 forces_001946 forces_002545

#print axioms forces_000745
#print axioms forces_000001
#print axioms forces_001946
#print axioms forces_002545
#print axioms forces_001945

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003145 : MaskForcesClause (m := 16) fixedMasks 16 3 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 12 (.pivot 5 (.pivot 9 (.leaf 5) (.pivot 10 (.pivot 14 (.leaf 16) (.pivot 13 (.leaf 17) (.pivot 11 (.pivot 2 (.pivot 3 (.leaf 52) (.pivot 6 (.leaf 10) (.pivot 7 (.leaf 69) (.leaf 13)))) (.leaf 43)) (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 10) (.pivot 7 (.leaf 96) (.leaf 79))) (.leaf 49)) (.leaf 43))))) (.pivot 13 (.leaf 17) (.pivot 14 (.pivot 11 (.pivot 2 (.pivot 3 (.leaf 42) (.pivot 6 (.leaf 34) (.pivot 7 (.leaf 69) (.leaf 9)))) (.leaf 20)) (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 34) (.pivot 7 (.leaf 67) (.leaf 11))) (.leaf 49)) (.leaf 20))) (.leaf 21))))) (.pivot 6 (.pivot 10 (.leaf 10) (.pivot 14 (.leaf 34) (.pivot 11 (.pivot 7 (.leaf 69) (.pivot 2 (.pivot 3 (.leaf 85) (.leaf 3)) (.pivot 9 (.pivot 13 (.leaf 25) (.leaf 43)) (.leaf 20)))) (.pivot 9 (.pivot 13 (.leaf 25) (.pivot 2 (.pivot 3 (.pivot 7 (.leaf 2) (.leaf 94)) (.leaf 55)) (.leaf 43))) (.pivot 2 (.pivot 3 (.pivot 7 (.leaf 2) (.leaf 48)) (.leaf 49)) (.leaf 20)))))) (.pivot 7 (.pivot 2 (.pivot 11 (.leaf 69) (.pivot 3 (.pivot 10 (.leaf 96) (.pivot 9 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 67) (.leaf 29))) (.leaf 7))) (.pivot 10 (.pivot 9 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 16) (.leaf 29))) (.leaf 49)) (.leaf 111)))) (.leaf 1)) (.pivot 3 (.pivot 2 (.pivot 11 (.pivot 14 (.leaf 42) (.pivot 10 (.leaf 52) (.pivot 9 (.pivot 13 (.leaf 25) (.leaf 29)) (.leaf 7)))) (.pivot 9 (.pivot 10 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 16) (.leaf 29))) (.leaf 11)) (.leaf 48))) (.leaf 1)) (.leaf 3))))) (.pivot 13 (.pivot 14 (.pivot 5 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 97) (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 29) (.pivot 7 (.leaf 30) (.pivot 11 (.leaf 33) (.leaf 11)))) (.pivot 6 (.leaf 29) (.pivot 7 (.pivot 11 (.leaf 69) (.leaf 49)) (.leaf 9)))) (.leaf 20)))) (.pivot 9 (.pivot 6 (.leaf 90) (.pivot 2 (.pivot 3 (.pivot 7 (.leaf 122) (.pivot 10 (.leaf 21) (.pivot 11 (.leaf 28) (.leaf 11)))) (.pivot 7 (.pivot 10 (.leaf 21) (.pivot 11 (.leaf 69) (.leaf 111))) (.leaf 3))) (.leaf 1))) (.pivot 6 (.pivot 7 (.pivot 10 (.leaf 10) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 11 (.leaf 69) (.leaf 49))) (.leaf 20))) (.pivot 3 (.pivot 10 (.leaf 10) (.pivot 2 (.pivot 11 (.leaf 85) (.leaf 48)) (.leaf 20))) (.leaf 3))) (.pivot 7 (.pivot 2 (.pivot 10 (.pivot 3 (.leaf 96) (.pivot 11 (.leaf 69) (.leaf 49))) (.leaf 7)) (.leaf 1)) (.pivot 2 (.pivot 3 (.pivot 10 (.pivot 11 (.leaf 52) (.leaf 48)) (.leaf 7)) (.leaf 3)) (.leaf 1)))))) (.pivot 6 (.pivot 10 (.leaf 10) (.pivot 9 (.pivot 11 (.pivot 2 (.pivot 3 (.leaf 85) (.pivot 5 (.leaf 5) (.pivot 7 (.leaf 69) (.leaf 3)))) (.leaf 14)) (.pivot 2 (.pivot 3 (.pivot 5 (.leaf 5) (.pivot 7 (.leaf 2) (.leaf 121))) (.leaf 53)) (.leaf 14))) (.leaf 31))) (.pivot 5 (.pivot 9 (.leaf 5) (.pivot 7 (.pivot 10 (.pivot 2 (.pivot 3 (.leaf 96) (.pivot 11 (.leaf 69) (.leaf 49))) (.leaf 14)) (.leaf 31)) (.pivot 3 (.pivot 2 (.pivot 10 (.pivot 11 (.leaf 52) (.leaf 98)) (.leaf 31)) (.leaf 14)) (.leaf 78)))) (.leaf 60)))) (.leaf 24))) (.pivot 12 (.pivot 9 (.pivot 10 (.pivot 5 (.pivot 14 (.leaf 70) (.pivot 13 (.leaf 17) (.pivot 6 (.leaf 7) (.pivot 7 (.pivot 2 (.pivot 3 (.leaf 68) (.pivot 11 (.leaf 48) (.leaf 56))) (.leaf 43)) (.pivot 2 (.pivot 3 (.pivot 11 (.leaf 52) (.leaf 71)) (.leaf 13)) (.leaf 43)))))) (.pivot 7 (.pivot 6 (.pivot 11 (.leaf 11) (.pivot 3 (.pivot 2 (.leaf 2) (.pivot 13 (.leaf 41) (.pivot 14 (.leaf 34) (.leaf 43)))) (.leaf 56))) (.pivot 2 (.pivot 3 (.pivot 13 (.leaf 64) (.pivot 14 (.leaf 67) (.leaf 29))) (.pivot 11 (.pivot 13 (.leaf 63) (.pivot 14 (.leaf 35) (.leaf 29))) (.leaf 56))) (.leaf 1))) (.pivot 6 (.pivot 13 (.leaf 41) (.pivot 3 (.pivot 11 (.pivot 2 (.leaf 52) (.pivot 14 (.leaf 34) (.leaf 43))) (.leaf 65)) (.leaf 3))) (.pivot 2 (.pivot 3 (.pivot 11 (.leaf 52) (.leaf 65)) (.leaf 3)) (.leaf 1))))) (.pivot 11 (.pivot 5 (.pivot 13 (.leaf 17) (.pivot 14 (.pivot 2 (.pivot 3 (.leaf 119) (.pivot 6 (.leaf 34) (.pivot 7 (.leaf 48) (.leaf 110)))) (.leaf 22)) (.leaf 23))) (.pivot 6 (.pivot 14 (.leaf 34) (.pivot 13 (.pivot 2 (.pivot 3 (.leaf 120) (.pivot 7 (.leaf 63) (.leaf 3))) (.leaf 22)) (.leaf 23))) (.leaf 114))) (.pivot 6 (.pivot 14 (.leaf 34) (.pivot 13 (.pivot 2 (.pivot 3 (.pivot 5 (.leaf 17) (.pivot 7 (.leaf 2) (.leaf 65))) (.leaf 56)) (.leaf 22)) (.leaf 23))) (.pivot 5 (.pivot 3 (.pivot 2 (.pivot 7 (.pivot 13 (.leaf 17) (.pivot 14 (.leaf 67) (.leaf 23))) (.leaf 11)) (.leaf 22)) (.leaf 56)) (.leaf 114))))) (.leaf 19)) (.pivot 13 (.pivot 14 (.pivot 9 (.pivot 10 (.leaf 21) (.pivot 5 (.pivot 11 (.pivot 2 (.pivot 3 (.leaf 28) (.pivot 6 (.leaf 29) (.pivot 7 (.leaf 48) (.leaf 110)))) (.leaf 22)) (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 29) (.pivot 7 (.leaf 30) (.leaf 11))) (.leaf 56)) (.leaf 22))) (.pivot 6 (.pivot 11 (.pivot 2 (.pivot 3 (.leaf 28) (.pivot 7 (.leaf 79) (.leaf 3))) (.leaf 22)) (.pivot 2 (.pivot 3 (.pivot 7 (.leaf 2) (.leaf 65)) (.leaf 56)) (.leaf 22))) (.leaf 114)))) (.leaf 19)) (.pivot 9 (.pivot 10 (.pivot 5 (.pivot 11 (.pivot 2 (.pivot 3 (.leaf 52) (.pivot 6 (.leaf 7) (.pivot 7 (.leaf 48) (.leaf 78)))) (.leaf 14)) (.pivot 2 (.pivot 3 (.pivot 6 (.leaf 7) (.pivot 7 (.leaf 68) (.leaf 54))) (.leaf 56)) (.leaf 14))) (.pivot 6 (.pivot 11 (.pivot 2 (.pivot 3 (.leaf 52) (.pivot 7 (.leaf 11) (.leaf 3))) (.leaf 14)) (.pivot 2 (.pivot 3 (.pivot 7 (.leaf 2) (.leaf 65)) (.leaf 56)) (.leaf 14))) (.leaf 60))) (.leaf 16)) (.leaf 19))) (.leaf 24)))) 16 3 (by decide +kernel)
theorem forces_003622 : MaskForcesClause (m := 16) fixedMasks 0 19 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 6 (.pivot 9 (.pivot 10 (.leaf 7) (.pivot 7 (.pivot 11 (.leaf 48) (.pivot 14 (.pivot 13 (.leaf 29) (.pivot 8 (.pivot 12 (.leaf 57) (.leaf 24)) (.pivot 2 (.pivot 3 (.leaf 2) (.leaf 56)) (.leaf 22)))) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 55)) (.leaf 53)) (.leaf 56))) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 43)) (.leaf 14)) (.leaf 22))))) (.pivot 3 (.pivot 2 (.pivot 11 (.leaf 36) (.pivot 14 (.pivot 8 (.pivot 12 (.leaf 57) (.pivot 13 (.leaf 29) (.leaf 24))) (.leaf 69)) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 103)) (.leaf 35)) (.leaf 69)))) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 57) (.leaf 43))) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 14)) (.leaf 24))) (.leaf 22))) (.leaf 4)))) (.pivot 13 (.pivot 7 (.pivot 8 (.pivot 14 (.leaf 29) (.pivot 10 (.pivot 11 (.leaf 11) (.pivot 3 (.pivot 2 (.leaf 2) (.pivot 12 (.leaf 112) (.leaf 14))) (.leaf 49))) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 11 (.pivot 12 (.leaf 47) (.leaf 31)) (.leaf 49))) (.leaf 20)))) (.leaf 19)) (.pivot 8 (.pivot 11 (.pivot 14 (.leaf 29) (.pivot 12 (.pivot 3 (.pivot 2 (.leaf 38) (.pivot 10 (.leaf 112) (.leaf 20))) (.leaf 4)) (.pivot 2 (.pivot 3 (.pivot 10 (.leaf 52) (.leaf 31)) (.leaf 4)) (.leaf 14)))) (.leaf 37)) (.leaf 19))) (.pivot 12 (.pivot 8 (.pivot 11 (.pivot 10 (.pivot 7 (.leaf 11) (.pivot 3 (.pivot 2 (.leaf 52) (.pivot 14 (.leaf 16) (.leaf 43))) (.leaf 4))) (.pivot 14 (.pivot 2 (.pivot 3 (.leaf 42) (.pivot 7 (.leaf 54) (.leaf 4))) (.leaf 20)) (.leaf 21))) (.pivot 3 (.pivot 7 (.pivot 2 (.leaf 2) (.pivot 10 (.pivot 14 (.leaf 16) (.leaf 43)) (.leaf 20))) (.leaf 37)) (.leaf 49))) (.leaf 19)) (.leaf 24)))) (.pivot 2 (.pivot 3 (.pivot 10 (.pivot 14 (.pivot 11 (.leaf 52) (.pivot 7 (.pivot 9 (.leaf 68) (.pivot 8 (.pivot 12 (.leaf 16) (.pivot 13 (.leaf 30) (.leaf 24))) (.leaf 19))) (.pivot 9 (.pivot 8 (.pivot 12 (.leaf 16) (.pivot 13 (.leaf 21) (.leaf 24))) (.leaf 69)) (.leaf 37)))) (.pivot 11 (.leaf 52) (.pivot 7 (.pivot 13 (.pivot 9 (.leaf 68) (.pivot 8 (.pivot 12 (.leaf 95) (.leaf 34)) (.leaf 19))) (.leaf 50)) (.pivot 9 (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 50)) (.leaf 34)) (.leaf 69)) (.leaf 37))))) (.pivot 9 (.pivot 14 (.pivot 7 (.pivot 13 (.leaf 30) (.pivot 8 (.pivot 12 (.leaf 51) (.leaf 24)) (.leaf 10))) (.pivot 11 (.pivot 8 (.pivot 12 (.leaf 42) (.pivot 13 (.leaf 28) (.leaf 24))) (.leaf 10)) (.leaf 11))) (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 25) (.leaf 50)) (.leaf 34)) (.leaf 10))) (.leaf 32))) (.pivot 7 (.pivot 11 (.pivot 9 (.leaf 48) (.pivot 10 (.pivot 13 (.pivot 8 (.pivot 12 (.leaf 47) (.pivot 14 (.leaf 94) (.leaf 34))) (.leaf 19)) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 16) (.leaf 50)) (.leaf 24)) (.leaf 19))) (.leaf 32))) (.pivot 10 (.pivot 8 (.pivot 9 (.pivot 12 (.pivot 13 (.leaf 25) (.pivot 14 (.leaf 16) (.leaf 50))) (.pivot 13 (.pivot 14 (.leaf 21) (.leaf 34)) (.leaf 24))) (.leaf 49)) (.leaf 56)) (.leaf 45))) (.leaf 4))) (.leaf 27))) (.leaf 0)) 0 19 (by decide +kernel)
theorem forces_003144 : MaskForcesClause (m := 16) fixedMasks 0 3 := by
  exact mask_tree_join 4 forces_003145 forces_003622
theorem forces_001944 : MaskForcesClause (m := 16) fixedMasks 0 1 := by
  exact mask_tree_join 1 forces_001945 forces_003144
theorem forces_000000 : MaskForcesClause (m := 16) fixedMasks 0 0 := by
  exact mask_tree_join 0 forces_000001 forces_001944

#print axioms forces_003145
#print axioms forces_003622
#print axioms forces_003144
#print axioms forces_001944
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 15, 15, 15, 15]

def facets : List Nat := [17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 68, 72, 129, 130, 132, 136]

def originalOrder : StrictOrder 8 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[17], [18], [20], [33], [34], [36], [65], [66]]

def witnesses000 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨51, ⟨[(4,0), (4,1), (5,0), (5,1)], [17]⟩⟩,
  .edge ⟨102, ⟨[(4,1), (4,2), (5,1), (5,2)], [18]⟩⟩,
  .edge ⟨204, ⟨[(4,2), (4,3), (5,2), (5,3)], [20]⟩⟩,
  .edge ⟨170, ⟨[(4,1), (4,3), (5,1), (5,3)], [18]⟩⟩,
  .edge ⟨153, ⟨[(4,0), (4,3), (5,0), (5,3)], [17]⟩⟩,
  .edge ⟨816, ⟨[(5,0), (5,1), (6,0), (6,1)], [33]⟩⟩,
  .edge ⟨937, ⟨[(4,0), (4,3), (5,1), (5,3), (6,0), (6,1)], [17]⟩⟩,
  .edge ⟨1632, ⟨[(5,1), (5,2), (6,1), (6,2)], [34]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨922, ⟨[(4,1), (4,3), (5,0), (5,3), (6,0), (6,1)], [18]⟩⟩,
  .edge ⟨1738, ⟨[(4,1), (4,3), (5,2), (5,3), (6,1), (6,2)], [18]⟩⟩,
  .edge ⟨1360, ⟨[(5,0), (5,2), (6,0), (6,2)], [33]⟩⟩,
  .edge ⟨3264, ⟨[(5,2), (5,3), (6,2), (6,3)], [36]⟩⟩,
  .edge ⟨13770, ⟨[(4,1), (4,3), (5,2), (5,3), (6,0), (6,2), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨24778, ⟨[(4,1), (4,3), (5,2), (5,3), (7,1), (7,2)], [18]⟩⟩,
  .edge ⟨20485, ⟨[(4,0), (4,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨24629, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [17]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨21760, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨12336, ⟨[(5,0), (5,1), (7,0), (7,1)], [33]⟩⟩,
  .edge ⟨2617, ⟨[(4,0), (4,3), (5,0), (5,1), (6,1), (6,3)], [17]⟩⟩,
  .edge ⟨771, ⟨[(4,0), (4,1), (6,0), (6,1)], [17]⟩⟩,
  .edge ⟨1542, ⟨[(4,1), (4,2), (6,1), (6,2)], [18]⟩⟩,
  .edge ⟨26112, ⟨[(6,1), (6,2), (7,1), (7,2)], [66]⟩⟩,
  .edge ⟨1285, ⟨[(4,0), (4,2), (6,0), (6,2)], [17]⟩⟩,
  .edge ⟨25859, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨12291, ⟨[(4,0), (4,1), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨13056, ⟨[(6,0), (6,1), (7,0), (7,1)], [65]⟩⟩,
  .edge ⟨13574, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨85, ⟨[(4,0), (4,2), (5,0), (5,2)], [17]⟩⟩,
  .edge ⟨27148, ⟨[(4,2), (4,3), (6,1), (6,3), (7,1), (7,2)], [20]⟩⟩,
  .edge ⟨24672, ⟨[(5,1), (5,2), (7,1), (7,2)], [34]⟩⟩,
  .edge ⟨24748, ⟨[(4,2), (4,3), (5,1), (5,3), (7,1), (7,2)], [20]⟩⟩,
  .edge ⟨22019, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨1619, ⟨[(4,0), (4,1), (5,0), (5,2), (6,1), (6,2)], [17]⟩⟩,
  .edge ⟨26940, ⟨[(4,2), (4,3), (5,0), (5,1), (6,0), (6,3), (7,1), (7,2)], [20]⟩⟩,
  .edge ⟨20560, ⟨[(5,0), (5,2), (7,0), (7,2)], [33]⟩⟩,
  .edge ⟨23696, ⟨[(5,0), (5,3), (6,2), (6,3), (7,0), (7,2)], [33]⟩⟩,
  .edge ⟨2668, ⟨[(4,2), (4,3), (5,1), (5,2), (6,1), (6,3)], [20]⟩⟩,
  .edge ⟨2707, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,3)], [17]⟩⟩,
  .edge ⟨14700, ⟨[(4,2), (4,3), (5,1), (5,2), (6,0), (6,3), (7,0), (7,1)], [20]⟩⟩,
  .edge ⟨3221, ⟨[(4,0), (4,2), (5,0), (5,3), (6,2), (6,3)], [17]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨14602, ⟨[(4,1), (4,3), (6,0), (6,3), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨13904, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [33]⟩⟩,
  .edge ⟨22796, ⟨[(4,2), (4,3), (6,0), (6,3), (7,0), (7,2)], [20]⟩⟩,
  .edge ⟨24582, ⟨[(4,1), (4,2), (7,1), (7,2)], [18]⟩⟩,
  .edge ⟨13829, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨3161, ⟨[(4,0), (4,3), (5,0), (5,2), (6,2), (6,3)], [17]⟩⟩,
  .edge ⟨22950, ⟨[(4,1), (4,2), (5,1), (5,3), (6,0), (6,3), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨14752, ⟨[(5,1), (5,3), (6,0), (6,3), (7,0), (7,1)], [34]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨2720, ⟨[(5,1), (5,3), (6,1), (6,3)], [34]⟩⟩,
  .edge ⟨2570, ⟨[(4,1), (4,3), (6,1), (6,3)], [18]⟩⟩,
  .edge ⟨24659, ⟨[(4,0), (4,1), (5,0), (5,2), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨21420, ⟨[(4,2), (4,3), (5,1), (5,3), (6,0), (6,1), (7,0), (7,2)], [20]⟩⟩,
  .edge ⟨3084, ⟨[(4,2), (4,3), (6,2), (6,3)], [20]⟩⟩,
  .edge ⟨23561, ⟨[(4,0), (4,3), (6,2), (6,3), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨22976, ⟨[(5,2), (5,3), (6,0), (6,3), (7,0), (7,2)], [36]⟩⟩,
  .edge ⟨27658, ⟨[(4,1), (4,3), (6,2), (6,3), (7,1), (7,2)], [18]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨2313, ⟨[(4,0), (4,3), (6,0), (6,3)], [17]⟩⟩,
  .edge ⟨21344, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [34]⟩⟩,
  .edge ⟨22890, ⟨[(4,1), (4,3), (5,1), (5,2), (6,0), (6,3), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨12389, ⟨[(4,0), (4,2), (5,1), (5,2), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨20579, ⟨[(4,0), (4,1), (5,1), (5,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨12442, ⟨[(4,1), (4,3), (5,0), (5,3), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨2501, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,3)], [17]⟩⟩,
  .edge ⟨14992, ⟨[(5,0), (5,3), (6,1), (6,3), (7,0), (7,1)], [33]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨13980, ⟨[(4,2), (4,3), (5,0), (5,3), (6,1), (6,2), (7,0), (7,1)], [20]⟩⟩,
  .edge ⟨2467, ⟨[(4,0), (4,1), (5,1), (5,3), (6,0), (6,3)], [17]⟩⟩,
  .edge ⟨22170, ⟨[(4,1), (4,3), (5,0), (5,3), (6,1), (6,2), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨20636, ⟨[(4,2), (4,3), (5,0), (5,3), (7,0), (7,2)], [20]⟩⟩,
  .edge ⟨1708, ⟨[(4,2), (4,3), (5,1), (5,3), (6,1), (6,2)], [20]⟩⟩,
  .edge ⟨2448, ⟨[(5,0), (5,3), (6,0), (6,3)], [33]⟩⟩,
  .edge ⟨22064, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [33]⟩⟩,
  .edge ⟨27075, ⟨[(4,0), (4,1), (5,2), (5,3), (6,0), (6,3), (7,1), (7,2)], [17]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨27045, ⟨[(4,0), (4,2), (5,1), (5,3), (6,0), (6,3), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨14857, ⟨[(4,0), (4,3), (6,1), (6,3), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨20534, ⟨[(4,1), (4,2), (5,0), (5,1), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨12374, ⟨[(4,1), (4,2), (5,0), (5,2), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨2362, ⟨[(4,1), (4,3), (5,0), (5,1), (6,0), (6,3)], [18]⟩⟩,
  .edge ⟨1589, ⟨[(4,0), (4,2), (5,0), (5,1), (6,1), (6,2)], [17]⟩⟩,
  .edge ⟨20681, ⟨[(4,0), (4,3), (5,2), (5,3), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨27328, ⟨[(5,2), (5,3), (6,1), (6,3), (7,1), (7,2)], [36]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨21450, ⟨[(4,1), (4,3), (5,2), (5,3), (6,0), (6,1), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨1334, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,2)], [18]⟩⟩,
  .edge ⟨3238, ⟨[(4,1), (4,2), (5,1), (5,3), (6,2), (6,3)], [18]⟩⟩,
  .edge ⟨25545, ⟨[(4,0), (4,3), (5,2), (5,3), (6,0), (6,1), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨14025, ⟨[(4,0), (4,3), (5,2), (5,3), (6,1), (6,2), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨2396, ⟨[(4,2), (4,3), (5,0), (5,2), (6,0), (6,3)], [20]⟩⟩,
  .edge ⟨22185, ⟨[(4,0), (4,3), (5,1), (5,3), (6,1), (6,2), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨12457, ⟨[(4,0), (4,3), (5,1), (5,3), (7,0), (7,1)], [17]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨14790, ⟨[(4,1), (4,2), (5,2), (5,3), (6,0), (6,3), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨15510, ⟨[(4,1), (4,2), (5,0), (5,3), (6,2), (6,3), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨25424, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [33]⟩⟩,
  .edge ⟨27225, ⟨[(4,0), (4,3), (5,0), (5,2), (6,1), (6,3), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨26970, ⟨[(4,1), (4,3), (5,0), (5,2), (6,0), (6,3), (7,1), (7,2)], [18]⟩⟩,
  .edge ⟨15525, ⟨[(4,0), (4,2), (5,1), (5,3), (6,2), (6,3), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨27808, ⟨[(5,1), (5,3), (6,2), (6,3), (7,1), (7,2)], [34]⟩⟩,
  .edge ⟨13740, ⟨[(4,2), (4,3), (5,1), (5,3), (6,0), (6,2), (7,0), (7,1)], [20]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨1436, ⟨[(4,2), (4,3), (5,0), (5,3), (6,0), (6,2)], [20]⟩⟩,
  .edge ⟨25904, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [33]⟩⟩,
  .edge ⟨23235, ⟨[(4,0), (4,1), (5,2), (5,3), (6,1), (6,3), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨23145, ⟨[(4,0), (4,3), (5,1), (5,2), (6,1), (6,3), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨26010, ⟨[(4,1), (4,3), (5,0), (5,3), (6,0), (6,2), (7,1), (7,2)], [18]⟩⟩,
  .edge ⟨25349, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨869, ⟨[(4,0), (4,2), (5,1), (5,2), (6,0), (6,1)], [17]⟩⟩,
  .edge ⟨27795, ⟨[(4,0), (4,1), (5,0), (5,3), (6,2), (6,3), (7,1), (7,2)], [17]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨21254, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨15045, ⟨[(4,0), (4,2), (5,2), (5,3), (6,1), (6,3), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨2758, ⟨[(4,1), (4,2), (5,2), (5,3), (6,1), (6,3)], [18]⟩⟩,
  .edge ⟨27705, ⟨[(4,0), (4,3), (5,0), (5,1), (6,2), (6,3), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨23610, ⟨[(4,1), (4,3), (5,0), (5,1), (6,2), (6,3), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨15450, ⟨[(4,1), (4,3), (5,0), (5,2), (6,2), (6,3), (7,0), (7,1)], [18]⟩⟩,
  .edge ⟨1481, ⟨[(4,0), (4,3), (5,2), (5,3), (6,0), (6,2)], [17]⟩⟩,
  .edge ⟨3178, ⟨[(4,1), (4,3), (5,1), (5,2), (6,2), (6,3)], [18]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨13664, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [34]⟩⟩,
  .edge ⟨27285, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,3), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨1379, ⟨[(4,0), (4,1), (5,1), (5,2), (6,0), (6,2)], [17]⟩⟩,
  .edge ⟨15465, ⟨[(4,0), (4,3), (5,1), (5,2), (6,2), (6,3), (7,0), (7,1)], [17]⟩⟩,
  .edge ⟨854, ⟨[(4,1), (4,2), (5,0), (5,2), (6,0), (6,1)], [18]⟩⟩,
  .edge ⟨26025, ⟨[(4,0), (4,3), (5,1), (5,3), (6,0), (6,2), (7,1), (7,2)], [17]⟩⟩,
  .edge ⟨23190, ⟨[(4,1), (4,2), (5,0), (5,3), (6,1), (6,3), (7,0), (7,2)], [18]⟩⟩,
  .edge ⟨23100, ⟨[(4,2), (4,3), (5,0), (5,1), (6,1), (6,3), (7,0), (7,2)], [20]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 8) := [
  .edge ⟨14940, ⟨[(4,2), (4,3), (5,0), (5,2), (6,1), (6,3), (7,0), (7,1)], [20]⟩⟩,
  .edge ⟨23715, ⟨[(4,0), (4,1), (5,1), (5,3), (6,2), (6,3), (7,0), (7,2)], [17]⟩⟩,
  .edge ⟨25500, ⟨[(4,2), (4,3), (5,0), (5,3), (6,0), (6,1), (7,1), (7,2)], [20]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 8) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015

def cert : PackedFirstMixedCocycleCertificate 8 := ⟨facets, fixedBlockers.toArray, "AeYBALpDAEMJAAFLAAAAAB3NAAIFAAA2AAwHAALPAAAIAAdXAAOVAABaAAQRAABwAASTAABiAAYZAAVbAAAwAAXdAABEAAAqAAcbAAbdAABkAAAgAAAyAAvTAAgVAABAAAobAAjRAAAmAAlZAAAwAAndAABkAAAgAAqRAAAmAAuZAAtdAABEAAC8AABeAABgABMVAAzTAABAAA7dAA2RAAAUAA4ZAABEAA6bAABkAAAyABFPAA-XAAAWABARAAAUABEZABDbAAAwAAA4AABUABLbABIRAAAUABKZAAAwAABmAAA8ABidABhXABYPABRTAABKABTRAACKABVZAABEABXbAABkAAAyABabAABkABgTABdRAAAmABfZAABEAAC-AACIAABoAB2XABtPABmTAABKABoRAACKABsZABrbAAAwAAAqAAAgAB1TABwRAAAmAB0ZABzbAAAwAAA8AAAgAACIAABoADJTACcbAB7ZAAAwAB9RAAAmACJXACAHAABiACCPAABKACIFACFVAAAoACHdAABWAAAgAAAEACTVACMdAAAqACOFAAAoACSHACRPAAAIAABsAABUACbPACWHAAAIACaFACZdAABWAAAgAABoAAAWACyPACfRAAAmAChXAABKACxdACqZAClFAAAcACnHAAAIACpVAAA-AABoACsHAAAIACwFACvVAAAoAADgAABMAAA6AC0RAAAmADIdAC_VAC4FAAAoAC-HAC7XAABiAC9ZAAA-AABeAAAEADHXADCHAABiADGFADFZAAAcAADgAAAEAAAWAAA6AELVADsPADNHAAAIADbFADQRAAAsADWZADTbAAAwADVdAAAcAAA6ADabADZdAABWAAByAAAyADrXADkdADfRAACKADhZAABGADjbAADOAAAyADmRAACKADqZADpbAAAwAAA6AAByAABIAEKXAD_dAD2FADxRAAAsADzZAAAcAD1bAABWAAAyAD-HAD5RAABwAD7ZAABqAD9bAABuAAAyAAAEAEJbAEGRAEDFAAAsAEFHAABwAAAEAEIZAAAwAAByAAA6AABgAAAOAHiRAFjZAEQbAAAwAE6dAETTAAAmAEVVAAAgAEnLAEYNAAB4AEgXAEbFAAAcAEdHAABwAEfPAACCAAAEAEiFAAAcAEmHAElPAAAGAAAWAABoAExXAEqFAAAcAEsHAABwAEwNAEvPAABsAACIAAAOAEzFAAAcAE5HAE4NAE3PAACcAABgAAAOAABoAE8TAAAmAFiVAFPLAFANAADkAFIXAFDFAAAsAFFHAABwAFHPAACCAAAEAFKFAAAsAFOHAFNPAAAGAACeAAA4AFZXAFSFAAAsAFUHAABwAFYNAFXPAAAWAAA8AAA6AFbFAAAsAFhHAFgNAFfPAADcAABgAAA6AAA4AAAqAFlTAAAmAGdVAGCXAF1NAFqLAADkAFsHAABwAFuFAAAsAFwPAAAWAF0bAFzdAAAuAACGAAAiAGBdAF4bAAAuAF6FAAAsAF8HAABwAGALAF_PAACCAAAEAAAiAABEAGQLAGFNAADkAGPdAGIbAAAuAGKFAAAsAGOHAGNPAAAGAAB-AADwAABEAGcbAGTdAAAuAGVFAAAsAGbHAGaNAGZPAADcAABgAABEAADuAAAiAHNLAGyPAGnNAGiFAAACAGkHAAAGAGmXAACCAABoAGxbAGqHAAAGAGsXAACCAGwFAGvdAABWAABEAABoAABSAHCNAG1FAAACAG9HAG4XAABwAG8bAG7dAAA6AABGAAB-AHBbAHAdAAA6AACGAACAAHMXAHFHAABwAHLFAHKbAHJdAABWAABEAABSAAAEAAAWAHhdAHgbAHfNAHYPAHTFAABWAHVHAAAaAHXXAACOAABoAHaFAABWAHeHAHdXAABwAABgAACIAAAOAAAiAACMAJmZAHlbAAAwAIVdAH-NAHpLAAB4AH9TAH0PAHtHAACcAHvFAAAcAHxVAAA-AHzXAADEAABoAH2VAAA-AH4FAAAcAH8HAH7XAABiAACKAADAAAAKAIUVAIBTAAA-AILXAIEFAAAcAIGHAABqAIKLAIJPAADyAAAEAAAKAINFAAAcAITHAISLAIRPAAAGAACKAAAKAACqAAAUAJRLAI-TAIrNAIiPAIbFAAACAIdHAAAGAIfVAAAOAIhXAABgAABoAIkFAAACAImVAAAOAIqHAIpXAABiAACKAADAAI1PAIuHAAAGAI0VAIxFAAAoAIzXAABgAACqAAAUAI9VAI4FAAAoAI8HAI7XAABiAACKAAAEAAAUAJQNAJBFAAACAJJHAJEPAAAGAJIVAJHXAADeAACKAAAqAJPPAJOVAJNXAAAWAAA4AAAqAAD0AAC0AJlTAJkVAJVFAAAoAJdHAJcNAJZPAAASAJbXAABiAACKAAA6AJjNAJiPAJhXAAAWAABCAAA8AAA6AADCAAAKAK4LAKXNAKAPAJrHAAAGAJtFAAACAJ3XAJwTAABgAJyVAAAWAJ2bAJ1dAAA6AAAgAAAyAJ_dAJ-VAJ7TAAAOAJ9bAAA6AAAyAABoAABUAKCFAAACAKWXAKNHAKGVAADeAKITAABiAKMbAKLdAAA6AAAgAAAyAKVVAKQTAAAOAKUbAKTdAAA6AACGAAAyAADAAACKAK3VAK2dAKrXAKiTAKdFAAAoAKfHAABiAKhPAABgAAAEAKqbAKlFAABWAKnHAABuAKpPAAC8AAAEAAAyAK1PAKyFAKvTAAAoAKxbAABWAAAyAK0HAAAGAACqAACKAABEAAAUALoTALRVALQbAK9dAAAqALHXALAFAAAoALCHAABiALGNALFPAAAWAACGAABEALJFAAAoALPHALONALNPAAASAACKAABEAABUAAAiALndALmbALdXALWFAABWALYHAABiALcNALbPAACeAADAAAAUALfFAABWALlHALkNALjPAAAaAACKAAAUAABoAAAiAAAgAAAKAVBFAPeHAM1PALuJAAAIALwNAAAEAMWRAMDZAL0dAAAcAL8LAL3bAACuAL5TAAAMAL7VAAAsAAAqAL-VAAAsAMCTAMBbAAAyAAA6AAAOAMNLAMGTAAAMAMIVAAAsAMMbAMLdAAA8AABEAABSAMPVAAAsAMVTAMUbAMTdAADKAABEAAAiAAAOAM0VAMlLAMaTAACIAMgZAMdbAACuAMfdAAAcAAC0AMkbAMjdAAA8AABEAAAyAMtZAModAAAcAMsTAMrbAABYAAA6AAAKAMzTAMybAMxdAAAqAABEAAAiAAAKAAAUAOJXAM4RAABwAM6VAABoANiTANPJANGZAM_LAAAkANBNAAA2ANDbAACSANFdAAAcAAA6ANILAAAkANKNAAA2ANObANNdAAA4AAAgAADgANZZANYNANTLAABIANVbAACSANXdAAAcAADCAAAUANhNANcLAABIANgbANfdAAA4AAAgAAAiAAAUAN2JANtZANmNAAA2ANsLANpbAAAiANrdAAAcAAAqAAAOANvNAAA2AN1LAN0bANzdAAAeAAAgAAAyAAAOAOAZAN_LAN-NAN7bAAB2AN9dAAAcAAAqAAAUAAAKAOILAOHNAOGbAOFdAAA6AAAgAAAyAAAUAAAKAOzJAOMNAAA2AOyVAOfLAOQTAACaAOYdAOTRAAAsAOVZAAAcAOXbAAAeAAAyAOaRAAAsAOeZAOdbAAAiAACeAABsAOpdAOiRAAAsAOoTAOlZAAAcAOnbAAAqAABeAABgAOrRAAAsAOxTAOwZAOvbAABYAAA6AABsAABgAAAWAPdRAO2VAAAsAPKTAPBZAPANAO7LAADMAO9bAAAyAO_dAAAcAAC8AAAWAPJdAPINAPFLAADMAPHbAADKAAAiAAAWAABGAPUZAPTLAPSNAPPbAAB2APRdAAAcAAAqAAAWAABgAPcbAPbLAPaNAPZdAAA6AABGAAAWAABgAAB-AACKARgJAPhNAAA2AQZVAP-dAPxTAPmLAACaAPoZAAAcAPwPAPrRAAAsAPtXAABOAPvbAAAqAABQAAAGAP9XAP0PAABOAP8LAP3RAAAsAP5ZAAAcAP7bAAAeAAAyAAAGAABiAQMLAQBTAACaAQLXAQEPAABOAQGRAAAsAQKZAQJbAAAiAAAaAACgAABiAQYPAQPXAABOAQRRAAAsAQXZAQWTAQVbAABYAAA6AABiAAB0AAAGARLLAQubAQjTAQeRAAAKAQgZAAAiAQidAAAeAAAgAQtPAQsXAQnRAACKAQpZAAAiAQrdAAAeAAAgAABiAAASARATAQ5PAQyXAABgAQ0RAAAKAQ4ZAQ3dAAAcAABuAABQAQ_dAQ8RAAAKAQ-ZAAAcAAAYAAAaARKdARJPARIXARFRAACKARHZAAAcAAAyAABiAAASAAAqARfXARePARdTARWbARRRAACKARTZAAB-ARVdAADiAAAgARYRAACKARcZARbdAAAcAAA6AADgAAAOAAAGAADeATARASNZARkVAAAsAR4TARnbAAAyARpdAAAcARxLARsNAADMARwPARvXAABgAABuAAAaAR3NAR2PAR1XAAB8AABuAAAGAAA6ASMXASDNAR8PAAB8ASCLAR_bAAB2ASBdAAAcAAAqAAAGASLLASKPASHbAABeASJdAAAcAAAqAAASAAAOAABiASPVAAAsASnNAScLASTTAADMASbXASWPAAB8ASabASZdAAA6AACEAAB6AABiASmPASfXAAB8ASldASkTASjbAADKAAAiAABiAADYAAAGAS1bASsTASrdAADKAABEAS0LASzPASyXASxdAACQAABEAABiAAASAAAOAS_dAS-PAS9LAS8TAS7XAABgAADaAABSAAAiAAB6AABEAUIZATzLATYNATFbAAB2ATPTATIVAAAOATKdAAAcATOPATNXAABgAABuAADIATXPATWXATTVAAAWATVdAAAcAAAqAABiAAAQATqPATpVATiTATdbAABYATfXAABgAThdAAAcAAC4AToXATlbAAC6ATndAAAcAAC0AABiAAAUATyTATxVATubAABYATwdAAAcAAAaAAAUAAAQAUHTAUGXAT3dAAAcAT_bAT-PAT7NAADSAT9VAABYAAAUAAAGAUFNAUEPAUDVAAAWAADCAAAGAAA6AACYAAAKAU4bAUlLAUadAURTAUONAAA6AUQVAAAqAAAUAUZPAUUNAAA6AUYVAUXXAAC8AABiAAAUAAAQAUkNAUjVAUeTAAAOAUiPAUhXAAAWAABiAAAQAAAgAABEAU3TAU2XAUvVAUuPAUrNAAAWAUtdAAAqAABEAAAGAU1NAU0PAUzdAACeAAAgAAAGAAAUAACYAAAKAVAPAU_LAU-TAU9XAABgAABQAAAyAAAiAAB6AalHAYkLAXFTAV-bAVPZAVIPAACuAVKJAAAiAVMRAAAyAVOXAACSAACKAVjJAVSRAAAKAVUXAAAkAVcVAVXNAAAOAVZPAAAIAVbdAAAqAABsAVePAAAIAViNAVhdAAA6AAAgAAAWAVvdAVmNAAA6AVoVAAAqAVuRAVrPAAAMAVtXAABwAAAWAAAUAV5RAVyPAAAMAV4NAV1VAAAOAV3XAABwAABGAABEAV9NAV8VAAAOAAAgAABEAWUJAWBRAAAKAWDXAAAkAWTdAWMZAWHNAABEAWJPAAAIAWLVAACMAAAWAWOPAAAIAWSNAWRVAAAOAAA0AACwAABWAWwNAWfPAWYRAAAMAWaVAAAOAWeZAWddAACcAABWAAA0AWhVAAAOAWpRAWkXAABwAWoZAWndAAByAABWAACyAWvZAWuXAWtdAADGAABWAACKAAA0AXEZAW7RAW0PAAAMAW2XAABwAW6VAW5dAAAgAABWAAAWAXDVAXCdAW_PAACsAXBXAABqAACKAABWAAAUAACWAX5bAX4VAXhNAXUZAXLdAAA6AXNPAACuAXPJAAAiAXRRAADgAXTXAADmAACKAXeRAXXJAAAUAXZPAADcAXbXAABwAXddAAA6AADsAXgdAAA6AADQAXtJAXkPAAAIAXsXAXndAADWAXpRAABwAXrZAAAiAADQAADUAX3RAXwXAABwAX2PAXzZAACuAX1dAADqAABEAADUAADoAAAoAYjVAYQRAX9XAABwAYHNAYAJAAAUAYCPAADcAYGZAYFdAAAgAABWAAB-AYPPAYKJAAAIAYOZAYNdAAAgAABWAACWAADUAYiZAYhdAYaJAYVNAABEAYXPAAAIAYZXAABqAADUAYgNAYdPAACcAYfXAABqAACKAADoAABWAAAyAAAoAakNAZtVAY8JAYpXAABaAYrPAAAIAYtRAAAUAY1ZAY0TAYxbAABSAYzdAABEAABWAABgAY7TAY6bAY5dAAAqAABcAABeAABgAZaZAZJRAZAdAAAgAZCPAADcAZEXAABwAZITAZHbAAAyAABWAABgAZRPAZMdAACcAZQTAZPbAACoAABWAAAKAZZXAZYTAZVbAACSAZXdAABqAABWAAAKAACKAZmRAZdPAADcAZfXAABwAZlTAZkbAZjdAAAqAACUAAAiAABgAZsTAZrbAZqdAAAqAACUAAAiAAAKAaJdAZ8JAZxPAAAIAZ7XAZ6TAZ1bAAC2AZ3RAABwAZ5ZAABEAAA0AAAoAACkAaIRAZ_XAABwAaHPAaGTAaDZAACcAaFbAACmAAAiAAAoAACkAACiAaXRAaMXAABwAaWPAaPJAAAIAaVTAaUZAaTbAAAyAABWAACUAAAoAACkAajJAaiZAabPAAAIAahTAagXAafbAACSAABWAACkAAAoAAAgAACiAAACAdPPAb8XAbTLAaqTAABgAbSVAa_RAa2bAavZAABeAaxJAACKAazNAAAWAa1dAAC8AABEAa4JAACKAa6NAAAWAa-ZAa9dAAAgAABWAACWAbJbAbCdAAC8AbENAAAWAbIJAbHZAAAiAADQAADoAbLNAAAWAbRJAbQZAbPdAABGAABWAAAyAADoAAAoAb7NAbWVAAAWAbqJAbhdAbaRAACKAbgTAbdZAABEAbfbAACeAAA0AAAoAbjRAACKAbpTAboZAbnbAAB-AABWAAAgAAAoAb6RAbzdAbyTAbvZAABsAbxbAACeAAAiAAAoAb5TAb4ZAb3bAAAyAABWAACUAAAoAACiAAACAdOTAdNVAcmRAcTLAcKbAcDJAAAKAcFNAAAOAcHZAAAyAcJdAAAqAABEAcMJAAAKAcONAAAOAcSZAcRdAAAgAABWAACWAcdbAccNAcXJAAAUAcZZAAAyAcbdAAAqAACUAAACAclNAcgJAAAUAckZAcjdAAAgAABWAAAiAAACAc6LAcxbAcqNAAAOAcwJActZAAAiAcvdAAAqAABUAACqAczNAAAOAc5JAc4ZAc3dAACMAABWAABQAACqAdEbAdDJAdCNAc_ZAABSAdBdAAAqAABUAAACAACYAdMJAdLNAdKZAdJdAABEAABWAABQAAACAACYAABoAABiAeXLAeWNAdxTAdUVAAAOAdkJAddbAdYRAAAKAdaZAAAiAdcdAAA6AAAgAdjdAdgRAAAKAdiZAABEAAA0AABWAdwRAdrZAdobAAAyAdqdAAByAABWAdvbAdudAAA6AACGAAB6AADAAeFbAd8JAd7VAd2RAAAUAd4ZAAAiAd6dAAA6AADQAAAoAeERAeDVAeAZAADgAeCdAAA6AACGAAAoAAAQAeVdAeOJAeNVAeKRAAAUAeMZAABEAAAyAAAoAeUZAeTRAeSVAAAgAAAoAAAQAAB6AABWAAAEAAAGAxIDAnxFAiOHAflPAeeLAAAGAegNAAAEAfGTAezbAekdAABWAesJAenZAAB6AepRAAAQAerVAAAoAAAgAeuVAAAoAeyRAexZAAAyAABEAAAUAe9JAe2RAAAQAe4VAAAoAe8ZAe7dAACGAAA6AADgAe_VAAAoAfFRAfEZAfDdAADQAAA6AAAiAAAUAfkVAfVJAfKRAADAAfQZAfNbAAB6AfPdAACGAAA6AfUbAfTdAABWAAByAAAyAfdbAfYdAABWAfcRAfbZAAA0AABEAAAKAfjRAfiZAfhdAAAgAAA6AAAiAAAKAAAOAg5XAfoTAABiAfqVAABoAgSRAf_LAf2bAfvJAACYAfxNAAACAfzZAABQAf1dAABWAABEAf4JAACYAf6NAAACAf-ZAf9dAABUAAAqAABSAgJbAgINAgDJAACqAgFZAABQAgHdAABWAACMAAAOAgRNAgMJAACqAgQZAgPdAABUAAAqAAAiAAAOAgmLAgdbAgWNAAACAgcJAgZZAAAiAgbdAABWAAAgAAAUAgfNAAACAglJAgkZAgjdAACUAAAqAAAyAAAUAgwbAgvJAguNAgrZAACWAgtdAABWAAAgAAAOAAAKAg4JAg3NAg2ZAg1dAABEAAAqAAAyAAAOAAAKAhjLAg8NAAACAhiVAhPJAhARAACiAhIdAhDTAAAoAhFZAACUAhHbAABWAAAyAhKTAAAoAhOZAhNbAAAiAACeAABsAhZdAhYRAhTTAAAoAhVZAAAgAhXbAABWAAB-AACKAhhRAhcTAAAoAhgZAhfbAAA0AACeAABEAACKAAAWAiNTAhmVAAAoAh6RAhxbAhwNAhrJAADoAhtZAAAyAhvdAABWAABGAAAWAh5dAh4NAh1JAADoAh3ZAADQAAAiAAAWAAC8AiEbAiDJAiCNAh_ZAACWAiBdAABWAAAgAAAWAACKAiMZAiLJAiKNAiJdAABEAAC8AAAWAACKAABeAABgAkQLAiRNAAACAjJVAiudAihRAiWJAACiAiYZAAAgAigPAibTAAAoAidXAACkAifbAABWAACSAAAIAitXAikPAACkAisJAinTAAAoAipZAACUAirbAABWAAAyAAAIAABwAi8JAixRAACiAi7XAi0PAACkAi2TAAAoAi6ZAi5bAAAiAACmAACcAABwAjIPAi_XAACkAjBTAAAoAjHbAjGRAjFZAAA0AABEAABwAAC2AAAIAj7JAjeZAjTRAjOTAAAKAjQbAAAiAjSdAACUAAAqAjdPAjcXAjXTAABgAjZbAAAiAjbdAACUAAAqAABwAADcAjwRAjpPAjiXAACKAjkTAAAKAjobAjndAABWAABqAACSAjvdAjsTAAAKAjubAABWAACoAACcAj6dAj5PAj4XAj1TAABgAj3bAABWAAAyAABwAADcAAAgAkPXAkOPAkNRAkGZAkBTAABgAkDbAABeAkFdAABcAAAqAkITAABgAkMbAkLdAABWAABEAABSAAAUAAAIAABaAlwTAk9bAkUVAAAoAkoRAkXZAAAyAkZdAABWAkhJAkcNAADoAkgPAkfXAACKAABqAACcAknNAkmPAklXAADUAABqAAAIAABEAk8XAkzNAksPAADUAkyJAkvZAACWAkxdAABWAAAgAAAIAk7JAk6PAk3ZAAB-Ak5dAABWAAAgAADcAAAUAABwAk_VAAAoAlXNAlMJAlDRAADoAlLXAlGPAADUAlKZAlJdAABEAADqAACuAABwAlWPAlPXAADUAlVdAlURAlTZAADQAAAiAABwAADWAAAIAllZAlcRAlbdAADQAAA6AlkJAljPAliXAlhdAADsAAA6AABwAADcAAAUAlvdAluPAltJAlsRAlrXAACKAADmAADgAAAiAACuAAA6Am4bAmjJAmINAl1ZAACWAl_RAl4VAAAUAl6dAABWAl-PAl9XAACKAABqAACsAmHPAmGXAmDVAAAWAmFdAABWAAAgAABwAAAMAmaPAmZVAmSRAmNZAAA0AmPXAACKAmRdAABWAADGAmYXAmVZAACyAmXdAABWAAByAABwAAAOAmiRAmhVAmeZAAA0AmgdAABWAACcAAAOAAAMAm3RAm2XAmndAABWAmvZAmuPAmrNAACwAmtVAAA0AAAOAAAIAm1NAm0PAmzVAAAWAACMAAAIAABEAAAkAAAKAnoZAnVJAnKdAnBRAm-NAABEAnAVAAAgAAAOAnJPAnENAABEAnIVAnHXAABGAABwAAAOAAAMAnUNAnTVAnORAAAUAnSPAnRXAAAWAABwAAAMAAAqAAA6AnnRAnmXAnfVAnePAnbNAAAWAnddAAAgAAA6AAAIAnlNAnkPAnjdAABsAAAqAAAIAAAOAAAkAAAKAnwPAnvJAnuRAntXAACKAACSAAAyAAAiAACuAtVHArUJAp1RAouZAn_bAn4PAAB6An6LAAAiAn8TAAAyAn-XAABQAABgAoTLAoCTAAAKAoEXAACYAoMVAoHNAAAUAoJPAAAGAoLdAAAgAACeAoOPAAAGAoSNAoRdAABEAAAqAAAWAofdAoWNAABEAoYVAAAgAoeTAobPAAAQAodXAABiAAAWAAAOAopTAoiPAAAQAooNAolVAAAUAonXAABiAAC8AAA6AotNAosVAAAUAAAqAAA6ApELAoxTAAAKAozXAACYApDdAo8bAo3NAAA6Ao5PAAAGAo7VAADCAAAWAo-PAAAGApCNApBVAAAUAABYAADSAAAcApgNApPPApITAAAQApKVAAAUApObApNdAAAaAAAcAABYApRVAAAUApZTApUXAABiApYbApXdAAC0AAAcAAC6ApfbApeXApddAAC4AAAcAABgAABYAp0bAprTApkPAAAQApmXAABiApqVAppdAAAqAAAcAAAWApzVApydApvPAADIApxXAABuAABgAAAcAAAOAAB2AqpZAqoVAqRNAqEbAp7dAABEAp9PAAB6Ap_LAAAiAqBTAABSAqDXAADaAABgAqOTAqHLAAAOAqJPAAASAqLXAABiAqNdAABEAACQAqQdAABEAADKAqdLAqUPAAAGAqcXAqXdAADYAqZTAABiAqbbAAAiAADKAAB8AqnTAqgXAABiAqmPAqjbAAB6AqldAACEAAA6AAB8AADMAAAsArTVArATAqtXAABiAq3NAqwLAAAOAqyPAAASAq2bAq1dAAAqAAAcAABeAq_PAq6LAAAGAq-bAq9dAAAqAAAcAAB2AAB8ArSbArRdArKLArFNAAA6ArHPAAAGArJXAABuAAB8ArQNArNPAAAaArPXAABuAABgAADMAAAcAAAyAAAsAtUNAsdVArsLArZXAADeArbPAAAGArdTAAAOArlbArkRArhZAADgArjdAAA6AAAcAACKArrRArqZArpdAAAgAADiAAB-AACKAsKbAr5TArwdAAAqAryPAAASAr0XAABiAr4RAr3ZAAAyAAAcAACKAsBPAr8dAAAaAsARAr_ZAAAYAAAcAAAKAsJXAsIRAsFZAABQAsHdAABuAAAcAAAKAABgAsWTAsNPAAASAsPXAABiAsVRAsUZAsTdAAAgAAAeAAAiAACKAscRAsbZAsadAAAgAAAeAAAiAAAKAs5dAssLAshPAAAGAsrXAsqRAslZAAB0AsnTAABiAspbAAA6AABYAAAsAABOAs4TAsvXAABiAs3PAs2RAszZAACgAs1bAAAaAAAiAAAsAABOAACaAtHTAs8XAABiAtGPAs_LAAAGAtFRAtEZAtDbAAAyAAAeAAAcAAAsAABOAtTLAtSZAtLPAAAGAtRRAtQXAtPbAABQAAAqAABOAAAsAAAcAACaAAA2Av_PAusXAuDJAtaRAACKAuCVAtvTAtmZAtfbAAB-AthLAABgAtjNAAAWAtldAABGAAA6AtoLAABgAtqNAAAWAtubAttdAAAqAAAcAAB2At5ZAtydAABGAt0NAAAWAt4LAt3bAAAiAADKAADMAt7NAAAWAuBLAuAbAt_dAAC8AAAcAAAyAADMAAAsAurNAuGVAAAWAuaLAuRdAuQRAuLTAABgAuNZAABsAuPbAAA6AABYAAAsAuZRAuUTAABgAuYZAuXbAABeAAAqAAAcAAAsAuqTAujdAuiRAufZAABsAuhbAACeAAAiAAAsAupRAuoZAunbAAAyAAAeAAAcAAAsAACaAAA2Av-RAv9VAvWTAvDJAu6ZAuzLAAAKAu1NAAAUAu3bAAAyAu5dAAAgAAA6Au8LAAAKAu-NAAAUAvCbAvBdAAAqAAAcAAB2AvNZAvMNAvHLAAAOAvJbAAAyAvLdAAAgAAAeAAA2AvVNAvQLAAAOAvUbAvTdAAAqAAAcAAAiAAA2AvqJAvhZAvaNAAAUAvgLAvdbAAAiAvfdAAAgAAA4AABIAvjNAAAUAvpLAvobAvndAADCAAAcAACSAABIAv0ZAvzLAvyNAvvbAADgAvxdAAAgAAA4AAA2AAAkAv8LAv7NAv6bAv5dAAA6AAAcAACSAAA2AAAkAABoAABwAxHJAxGNAwhRAwEVAAAUAwULAwNZAwITAAAKAwKbAAAiAwMdAABEAAAqAwTdAwQTAAAKAwSbAAA6AABYAAAcAwgTAwbZAwYbAAAyAwadAABEAAA8AwfbAwedAAC0AAAcAACuAACIAw1ZAwsLAwrVAwmTAAAOAwobAAAiAwqdAABEAADKAAAsAw0TAwzVAwwbAABSAwydAABEAAA8AAAsAAAMAxFdAw-LAw9VAw6TAAAOAw8bAAA6AAAyAAAsAxEbAxDTAxCVAAAqAAAsAAAMAACuAAAcAAAEAAAIA4mJA1RRAzOZAx9LAxOTAAAKAxmVAxRdAAAgAxTbAAAiAxdXAxcFAxXHAABoAxZNAAAUAxbPAACKAAAaAABWAxlFAxkHAxhNAAAUAxjPAADAAACeAABiAABWAxobAAAiAx8dAxzXAxyFAxtHAABUAxvNAABEAxxPAACKAAASAAAoAx7FAx6HAx3NAABEAx5PAACGAAAWAABiAAAoAAAqAyfNAyAVAAAUAyCdAABEAyOXAyFPAACKAyJFAyIHAACqAAAGAyNTAyMbAAAyAABWAAAoAyYTAyRbAAAyAyXFAyWHAyVPAAAEAAC8AABuAABWAyeFAydHAycPAAAEAABgAABiAAAoAy3PAy2FAyjXAACKAytHAymVAADAAysTAypbAAAyAyrdAACGAAA6AAAOAy1VAy0TAyxbAAAyAyzdAAAgAAA6AABiAADeAAACAzNHAzMFAzDXAy8dAABUAy-VAABoAzCTAzBbAAAyAAA6AAAOAzLTAzKVAzHbAAAyAzJdAAAgAAA6AAAWAABgAAACAAAGA1QbA0hdAzmLAzTTAAAKAzVVAADCAzlFAzeHAzZNAAA6AzbPAAA8AzdXAABCAAAWAzgNAAA6AzkPAzjXAACKAABiAAASAAAoAz6TAzpNAAC0Az5FAzyHAztPAAD0AzvVAAAqAzxXAAA4AAAWAz4PAz1VAAAqAz3XAACKAADeAAAGAAACA0ONA0FPAz-VAAAUA0EFA0BHAAAEA0DXAACKAABiAAAoA0NHA0IVAAAUA0MFA0LXAACqAABgAAAoAAAGA0YPA0XFA0WVA0THAADAA0VXAACKAABiAAAOAAACA0gFA0fHA0eVA0dXAABoAABgAAAOAAAGAAACA05NA0kVAAAUA04TA0vXA0uFA0pHAACqA0rLAAAKA0tPAACKAAAGAAAcA03FA02HA0zLAAAKA01PAAAEAADyAABqAAAcAAA-A1PLA08TAAAKA1GPA1FVA1EFA1BHAADAA1DXAACKAABiAAAcAAA-A1OHA1NFA1MVA1LXAABoAADEAAA-AAAcAACcAAB4AAAwA3RZA3QTA2ZVA1qLA1XdAACMA1ZbAAAiA1bNAAAOA1jPA1iFA1fHAACIA1hXAABgAABwAABWA1pFA1oHA1nXAABoAACOAAAaAABWA2GPA13NA1uXAAAWA12HA1xFAAAEA1zbAABSA11dAABEAABWAABwA2FFA1-HA17bAACAA19dAACGAAA6A2EXA2BbAAB-A2DdAABGAAA6AABwAAACA2SNA2JbAABSA2RHA2QXA2NFAABoA2PdAABEAABWAACCAAAGA2YFA2XHA2WXAABoAACCAAAGAAACA21XA2oLA2dbAAAiA2ndA2mFA2hHAADuA2jNAABEA2lPAABgAADcAAAsAAAuA20NA2rdAABEA2zbA2yFA2vHAADwA2xPAAB-AAAGAAAsAAAuAADkA3DNA24dAABEA3CbA3BFA3AHA29LAAAiA2_PAAAEAACCAABwAAAsAAAuA3PLA3OHA3NFA3MPA3JbAAAiA3LdAACGAAAuAAAWAAAsAABwAADkAAAmA4lbA38dA37TA3WVAAAqA3qLA3hXA3gFA3bHAAA4A3dNAAA6A3fPAABgAADcAAAsA3pFA3oHA3lNAAA6A3nPAAA8AAAWAABwAAAsA36NA3zXA3yFA3vHAAA4A3xPAACeAAAGAAAsA35FA34HA33PAAAEAACCAABwAAAsAADkAAAmA4kTA4jVA4SLA4JXA4IFA4DHAABoA4FNAAAOA4HPAABgAACcAAAcA4RFA4QHA4NNAAAOA4PPAACIAABsAABwAAAcA4iNA4bXA4aFA4XHAABoA4ZPAAAWAAAGAAAcA4hFA4gHA4fPAAAEAACCAABwAAAcAAB4AAAgAAAmAAAwA8uLA69NA5sTA4rVAAAOA5LPA4uXAABgA46dA4xbAAA6A41RA40ZAAByAAAwA45FA44HAAAEAABwAAAsA5EFA49HAAAEA5DRA5CZA5BbAAAyAABuAABqAABwA5KRA5JZA5IbAAAyAABWAAAcAAAsA5rHA5eFA5PXAABIA5XdA5WRA5TZAAByA5VbAAA6AAAwAACKA5dRA5cZA5bbAAAyAADOAABGAACKA5qRA5lZA5ibAAAyA5kdAAByAABWA5pbA5odAAA6AAAcAAAwAAAsAAAIA6abA6FPA6ERA5xdAAA6A57VA50XAAAWA56HA53FAAAEA55ZAADgAAAcAABiA6DFA5-HAAAEA6CXA6BZAABeAAA-AABiAAAoAAAmA6ZRA6YXA6JdAAA6A6RZA6QHA6NFAABMA6PVAADgAAAoAAAIA6XFA6WHA6VVAABoAAA-AAAIAAAcAABKAAAmA68ZA67RA6wXA6nVA6gPAAAWA6mHA6jFAABoA6ldAAAgAABWAAAIA6vdA6uFA6rHAABUA6tPAABsAAAIAAAoAAAqA66HA65PA60FAAAEA64VA63dAAAgAABWAAAoAABKAABiAAAmAAAwA8tFA8GHA7rVA7WdA7DXAABoA7NPA7GTAACIA7MRA7JZAAAgA7LbAAA8AAAwAAAmA7VTA7URA7RZAAAgA7TbAAAqAAAwAACKAABKA7YXAABoA7iPA7hbA7cTAACIA7gRA7fZAAC-AABEAAAmAABkA7qTA7pRA7oZA7nbAAAyAABkAABEAACKAABKA8FTA7-dA71PA7wbAAA8A70RA7zZAABmAAAwAAAUA79XA78RA75ZAABUA77bAAA4AAAwAAAUAAAWA8ERA8DZA8CbAAAyAABkAABEAAAUAABAA8sPA8bXA8KTAABgA8aVA8TbA8SRA8PZAABeA8RdAAC8AABEAAAmA8ZRA8YZA8XdAAAgAABkAAAwAAAmAABAA8rVA8qRA8pTA8kZA8hbAAAyA8jdAAAgAABkA8obA8ndAAAqAABEAAAwAABiAABwAABaAAAIAAA2AAAA"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor01
