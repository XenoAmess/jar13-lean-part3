module

public import FiniteTopologyR865OriginalMixedMaskTree
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def fixedMasks : Array Nat := #[195, 390, 780, 585, 1560, 325, 1105, 1170, 12480, 13394, 20800, 1300, 24960, 25748, 79009, 67112, 91300, 3624, 27812, 525864, 550052, 591953, 25228, 41600, 74880, 98328, 26804, 157844, 163880, 166985, 24582, 81940, 2356, 74132, 650, 49164, 2616, 74392, 49733, 83013, 83200, 42136, 49920, 41356, 99840, 82257, 75274, 133656, 147492, 73746, 25354, 83468, 66657, 74819, 73937, 24899, 24773, 139298, 82712, 69649, 592148, 12937, 69972, 21257, 69842, 20485, 12291, 133266, 21068, 12874, 66852, 70917, 70787, 70720, 75014, 83078, 82322, 13457, 12614, 70232, 12677, 71177, 25874, 20678, 20867, 21588, 21777, 37440, 37637, 37507, 14450, 40970, 50456, 38417, 36873, 135185, 49798, 99466, 49546, 2226, 135201, 3364, 98962, 41161, 41539, 41734, 42514, 98897, 99596, 99401, 49481, 37976, 66722, 37196, 99092, 69858, 50708, 37066]


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000003 : MaskForcesClause (m := 20) fixedMasks 66576 0 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 14 (.leaf 31) (.pivot 9 (.pivot 3 (.leaf 4) (.pivot 0 (.pivot 12 (.leaf 59) (.pivot 6 (.leaf 6) (.leaf 10))) (.pivot 1 (.pivot 7 (.leaf 7) (.pivot 13 (.leaf 49) (.leaf 12))) (.pivot 15 (.leaf 44) (.pivot 6 (.pivot 12 (.leaf 73) (.leaf 94)) (.leaf 110)))))) (.pivot 7 (.pivot 1 (.leaf 7) (.pivot 0 (.pivot 12 (.leaf 59) (.pivot 6 (.leaf 6) (.leaf 10))) (.pivot 13 (.leaf 24) (.pivot 3 (.pivot 15 (.leaf 25) (.leaf 42)) (.leaf 50))))) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 12 (.leaf 73) (.pivot 1 (.pivot 13 (.leaf 49) (.leaf 12)) (.leaf 84)))) (.pivot 12 (.pivot 0 (.leaf 59) (.pivot 1 (.pivot 13 (.leaf 49) (.leaf 12)) (.leaf 0))) (.leaf 10))))))) (.pivot 3 (.pivot 9 (.leaf 4) (.pivot 15 (.leaf 25) (.pivot 0 (.pivot 12 (.leaf 59) (.pivot 6 (.leaf 6) (.leaf 87))) (.pivot 1 (.pivot 7 (.leaf 7) (.pivot 13 (.leaf 49) (.leaf 23))) (.pivot 12 (.pivot 6 (.leaf 73) (.pivot 13 (.pivot 7 (.leaf 24) (.leaf 0)) (.leaf 104))) (.pivot 13 (.pivot 7 (.leaf 24) (.leaf 89)) (.leaf 66))))))) (.pivot 0 (.pivot 1 (.pivot 7 (.leaf 7) (.pivot 6 (.leaf 6) (.pivot 12 (.leaf 59) (.pivot 13 (.leaf 49) (.leaf 8))))) (.pivot 12 (.leaf 59) (.pivot 6 (.leaf 6) (.pivot 13 (.pivot 7 (.leaf 24) (.pivot 14 (.pivot 8 (.leaf 40) (.leaf 1)) (.leaf 83))) (.pivot 14 (.pivot 8 (.leaf 40) (.leaf 78)) (.leaf 30)))))) (.pivot 1 (.pivot 7 (.leaf 7) (.pivot 13 (.leaf 49) (.pivot 12 (.pivot 6 (.leaf 73) (.pivot 14 (.pivot 8 (.leaf 40) (.leaf 5)) (.leaf 56))) (.pivot 14 (.pivot 8 (.leaf 40) (.leaf 80)) (.leaf 65))))) (.pivot 12 (.pivot 6 (.leaf 73) (.pivot 7 (.pivot 13 (.leaf 24) (.pivot 14 (.pivot 8 (.leaf 40) (.leaf 5)) (.leaf 30))) (.leaf 0))) (.pivot 13 (.pivot 14 (.pivot 7 (.leaf 24) (.pivot 8 (.leaf 40) (.leaf 1))) (.leaf 65)) (.leaf 66))))))) 66576 0 (by decide +kernel)
theorem forces_000163 : MaskForcesClause (m := 20) fixedMasks 1048 65536 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.leaf 4) (.pivot 15 (.pivot 12 (.pivot 0 (.leaf 94) (.pivot 6 (.leaf 111) (.pivot 2 (.pivot 7 (.pivot 13 (.leaf 41) (.pivot 8 (.leaf 11) (.pivot 1 (.leaf 7) (.pivot 14 (.leaf 35) (.leaf 55))))) (.pivot 8 (.leaf 11) (.pivot 14 (.leaf 35) (.pivot 1 (.pivot 13 (.leaf 91) (.leaf 12)) (.leaf 0))))) (.pivot 1 (.pivot 7 (.leaf 7) (.pivot 13 (.leaf 91) (.pivot 14 (.pivot 8 (.leaf 92) (.leaf 5)) (.leaf 56)))) (.pivot 7 (.pivot 13 (.leaf 41) (.pivot 14 (.pivot 8 (.leaf 92) (.leaf 5)) (.leaf 30))) (.leaf 0)))))) (.pivot 7 (.pivot 13 (.leaf 41) (.pivot 1 (.leaf 7) (.pivot 0 (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 6 (.leaf 6) (.pivot 14 (.leaf 35) (.leaf 10)))) (.pivot 6 (.leaf 6) (.pivot 14 (.pivot 8 (.leaf 92) (.leaf 78)) (.leaf 30)))) (.leaf 66)))) (.pivot 8 (.pivot 2 (.leaf 11) (.pivot 14 (.leaf 92) (.pivot 0 (.pivot 6 (.leaf 6) (.pivot 1 (.pivot 13 (.leaf 91) (.leaf 8)) (.leaf 83))) (.leaf 65)))) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 1 (.pivot 13 (.leaf 91) (.pivot 2 (.pivot 14 (.leaf 35) (.leaf 12)) (.leaf 80))) (.pivot 2 (.pivot 14 (.leaf 35) (.leaf 84)) (.leaf 1)))) (.pivot 1 (.pivot 13 (.leaf 91) (.leaf 8)) (.pivot 2 (.pivot 14 (.leaf 35) (.leaf 10)) (.leaf 1))))))) (.pivot 7 (.pivot 1 (.leaf 7) (.pivot 13 (.pivot 14 (.pivot 2 (.leaf 13) (.pivot 12 (.pivot 0 (.leaf 77) (.pivot 6 (.leaf 8) (.pivot 8 (.leaf 12) (.leaf 5)))) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 8 (.leaf 12) (.leaf 88))) (.leaf 87)))) (.pivot 12 (.pivot 0 (.leaf 77) (.pivot 8 (.pivot 2 (.leaf 11) (.pivot 6 (.leaf 8) (.leaf 38))) (.leaf 42))) (.pivot 8 (.pivot 2 (.leaf 11) (.pivot 0 (.pivot 6 (.leaf 6) (.leaf 87)) (.leaf 65))) (.leaf 42)))) (.pivot 0 (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 12 (.pivot 14 (.leaf 65) (.leaf 42)) (.pivot 6 (.leaf 6) (.leaf 87)))) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 86) (.leaf 30)) (.pivot 6 (.leaf 6) (.leaf 87))) (.leaf 105))) (.pivot 2 (.pivot 8 (.leaf 11) (.pivot 6 (.pivot 12 (.pivot 14 (.leaf 85) (.leaf 42)) (.leaf 66)) (.leaf 104))) (.pivot 6 (.pivot 12 (.pivot 14 (.pivot 8 (.leaf 10) (.leaf 105)) (.leaf 30)) (.leaf 66)) (.leaf 104)))))) (.pivot 8 (.pivot 6 (.pivot 2 (.leaf 11) (.pivot 0 (.leaf 6) (.pivot 12 (.pivot 13 (.pivot 1 (.leaf 9) (.pivot 14 (.leaf 10) (.leaf 96))) (.leaf 23)) (.pivot 1 (.pivot 13 (.pivot 14 (.leaf 82) (.leaf 65)) (.leaf 23)) (.leaf 89))))) (.pivot 12 (.pivot 0 (.pivot 2 (.leaf 11) (.pivot 14 (.leaf 86) (.pivot 1 (.pivot 13 (.leaf 66) (.leaf 23)) (.leaf 96)))) (.pivot 2 (.leaf 11) (.pivot 14 (.pivot 1 (.pivot 13 (.leaf 82) (.leaf 23)) (.leaf 0)) (.leaf 38)))) (.leaf 87))) (.pivot 13 (.pivot 12 (.pivot 0 (.pivot 1 (.leaf 66) (.pivot 2 (.pivot 14 (.leaf 65) (.leaf 42)) (.leaf 1))) (.pivot 1 (.pivot 6 (.leaf 9) (.pivot 2 (.pivot 14 (.leaf 30) (.leaf 42)) (.leaf 5))) (.pivot 2 (.pivot 14 (.pivot 6 (.leaf 85) (.leaf 0)) (.leaf 42)) (.leaf 1)))) (.pivot 6 (.pivot 0 (.leaf 6) (.pivot 1 (.pivot 2 (.pivot 14 (.leaf 30) (.leaf 42)) (.leaf 88)) (.leaf 89))) (.leaf 87))) (.leaf 23)))))) 1048 65536 (by decide +kernel)
theorem forces_000430 : MaskForcesClause (m := 20) fixedMasks 1040 65544 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 1 (.pivot 7 (.leaf 7) (.pivot 13 (.pivot 8 (.leaf 11) (.pivot 12 (.pivot 0 (.leaf 66) (.pivot 6 (.leaf 9) (.pivot 14 (.leaf 30) (.pivot 15 (.pivot 9 (.leaf 106) (.leaf 3)) (.leaf 110))))) (.pivot 14 (.leaf 30) (.pivot 0 (.pivot 6 (.leaf 6) (.leaf 10)) (.pivot 15 (.pivot 9 (.leaf 106) (.leaf 63)) (.leaf 94)))))) (.pivot 0 (.pivot 8 (.leaf 11) (.pivot 14 (.pivot 12 (.leaf 65) (.pivot 6 (.leaf 6) (.leaf 8))) (.leaf 12))) (.pivot 8 (.leaf 11) (.pivot 14 (.pivot 12 (.pivot 6 (.leaf 85) (.pivot 15 (.pivot 9 (.leaf 116) (.leaf 3)) (.leaf 103))) (.pivot 15 (.pivot 9 (.leaf 116) (.leaf 61)) (.leaf 94))) (.leaf 12)))))) (.pivot 0 (.pivot 12 (.pivot 14 (.leaf 65) (.pivot 8 (.leaf 11) (.pivot 13 (.pivot 7 (.leaf 77) (.pivot 15 (.pivot 9 (.leaf 93) (.leaf 34)) (.leaf 98))) (.pivot 15 (.pivot 9 (.leaf 93) (.leaf 50)) (.leaf 91))))) (.pivot 6 (.leaf 6) (.pivot 7 (.pivot 13 (.pivot 14 (.leaf 13) (.pivot 8 (.leaf 11) (.leaf 10))) (.pivot 8 (.leaf 11) (.pivot 9 (.pivot 14 (.pivot 15 (.leaf 116) (.leaf 91)) (.leaf 10)) (.leaf 69)))) (.pivot 15 (.pivot 8 (.leaf 11) (.pivot 13 (.pivot 14 (.pivot 9 (.leaf 116) (.leaf 34)) (.leaf 10)) (.leaf 8))) (.leaf 117))))) (.pivot 13 (.pivot 7 (.pivot 14 (.leaf 13) (.pivot 8 (.leaf 11) (.pivot 12 (.pivot 6 (.leaf 8) (.pivot 15 (.pivot 9 (.leaf 23) (.leaf 3)) (.leaf 110))) (.pivot 15 (.pivot 9 (.leaf 23) (.leaf 63)) (.leaf 94))))) (.pivot 6 (.pivot 8 (.leaf 11) (.pivot 12 (.pivot 14 (.leaf 85) (.pivot 15 (.pivot 9 (.leaf 87) (.leaf 34)) (.leaf 98))) (.pivot 14 (.pivot 15 (.pivot 9 (.leaf 116) (.leaf 34)) (.leaf 94)) (.leaf 84)))) (.leaf 0))) (.pivot 12 (.pivot 6 (.pivot 8 (.leaf 11) (.pivot 14 (.leaf 85) (.pivot 15 (.pivot 9 (.leaf 87) (.leaf 50)) (.leaf 91)))) (.pivot 15 (.pivot 8 (.leaf 11) (.pivot 14 (.pivot 9 (.leaf 116) (.leaf 3)) (.leaf 55))) (.leaf 91))) (.leaf 66))))) (.pivot 1 (.pivot 0 (.pivot 12 (.pivot 13 (.leaf 66) (.pivot 7 (.leaf 7) (.pivot 14 (.pivot 8 (.leaf 86) (.pivot 15 (.pivot 9 (.leaf 93) (.leaf 2)) (.leaf 43))) (.pivot 15 (.pivot 9 (.leaf 93) (.leaf 22)) (.leaf 35))))) (.pivot 6 (.leaf 6) (.pivot 7 (.leaf 7) (.pivot 13 (.pivot 14 (.pivot 8 (.leaf 82) (.pivot 15 (.pivot 9 (.leaf 106) (.leaf 2)) (.leaf 113))) (.pivot 15 (.pivot 9 (.leaf 106) (.leaf 68)) (.leaf 35))) (.leaf 8))))) (.pivot 12 (.pivot 6 (.pivot 13 (.leaf 9) (.pivot 7 (.leaf 7) (.pivot 14 (.pivot 8 (.leaf 10) (.pivot 15 (.pivot 9 (.leaf 87) (.leaf 2)) (.leaf 43))) (.pivot 15 (.pivot 9 (.leaf 87) (.leaf 22)) (.leaf 35))))) (.pivot 7 (.leaf 7) (.pivot 13 (.pivot 8 (.pivot 14 (.leaf 82) (.pivot 15 (.pivot 9 (.leaf 106) (.leaf 3)) (.leaf 35))) (.leaf 5)) (.pivot 14 (.pivot 15 (.pivot 8 (.pivot 9 (.leaf 42) (.leaf 3)) (.leaf 5)) (.leaf 103)) (.leaf 56))))) (.pivot 14 (.pivot 7 (.leaf 7) (.pivot 13 (.pivot 8 (.leaf 82) (.pivot 15 (.pivot 9 (.leaf 106) (.leaf 2)) (.leaf 94))) (.pivot 15 (.pivot 8 (.pivot 9 (.leaf 42) (.leaf 61)) (.leaf 80)) (.leaf 94)))) (.leaf 65)))) (.pivot 0 (.pivot 12 (.pivot 13 (.pivot 7 (.leaf 77) (.pivot 8 (.pivot 14 (.leaf 86) (.pivot 15 (.pivot 9 (.leaf 93) (.leaf 34)) (.leaf 35))) (.leaf 1))) (.pivot 14 (.pivot 8 (.leaf 86) (.pivot 15 (.pivot 9 (.leaf 93) (.leaf 2)) (.leaf 91))) (.leaf 30))) (.pivot 6 (.leaf 6) (.pivot 7 (.pivot 13 (.pivot 14 (.pivot 8 (.leaf 12) (.pivot 15 (.pivot 9 (.leaf 23) (.leaf 2)) (.leaf 113))) (.pivot 15 (.pivot 9 (.leaf 23) (.leaf 68)) (.leaf 35))) (.pivot 8 (.pivot 14 (.pivot 15 (.pivot 9 (.leaf 42) (.leaf 69)) (.leaf 91)) (.leaf 30)) (.leaf 78))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 8 (.pivot 9 (.leaf 42) (.leaf 34)) (.leaf 1)) (.leaf 117)) (.leaf 83)) (.leaf 8))))) (.pivot 12 (.pivot 6 (.pivot 13 (.pivot 7 (.leaf 8) (.pivot 8 (.pivot 14 (.leaf 10) (.pivot 15 (.pivot 9 (.leaf 87) (.leaf 34)) (.leaf 35))) (.leaf 1))) (.pivot 14 (.pivot 8 (.leaf 10) (.pivot 15 (.pivot 9 (.leaf 87) (.leaf 2)) (.leaf 91))) (.leaf 30))) (.pivot 7 (.pivot 8 (.pivot 13 (.pivot 14 (.leaf 12) (.pivot 15 (.pivot 9 (.leaf 23) (.leaf 3)) (.leaf 35))) (.pivot 15 (.pivot 14 (.pivot 9 (.leaf 42) (.leaf 3)) (.leaf 30)) (.leaf 91))) (.leaf 5)) (.leaf 0))) (.pivot 6 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 7 (.pivot 8 (.leaf 12) (.pivot 9 (.leaf 23) (.leaf 2))) (.pivot 8 (.pivot 9 (.leaf 42) (.leaf 34)) (.leaf 1))) (.leaf 94)) (.leaf 65)) (.leaf 66)) (.pivot 7 (.pivot 14 (.pivot 13 (.pivot 8 (.leaf 12) (.leaf 5)) (.leaf 66)) (.leaf 65)) (.leaf 0))))))) 1040 65544 (by decide +kernel)
theorem forces_000162 : MaskForcesClause (m := 20) fixedMasks 1040 65536 := by
  exact mask_tree_join 3 forces_000163 forces_000430
theorem forces_000002 : MaskForcesClause (m := 20) fixedMasks 1040 0 := by
  exact mask_tree_join 16 forces_000003 forces_000162

#print axioms forces_000003
#print axioms forces_000163
#print axioms forces_000430
#print axioms forces_000162
#print axioms forces_000002

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000822 : MaskForcesClause (m := 20) fixedMasks 65552 1024 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 9 (.pivot 15 (.leaf 25) (.pivot 12 (.pivot 0 (.leaf 59) (.pivot 6 (.leaf 79) (.pivot 2 (.pivot 8 (.leaf 2) (.pivot 1 (.pivot 13 (.leaf 49) (.pivot 7 (.leaf 34) (.pivot 14 (.leaf 31) (.leaf 12)))) (.pivot 14 (.leaf 31) (.pivot 13 (.pivot 7 (.leaf 37) (.leaf 0)) (.leaf 55))))) (.pivot 1 (.pivot 7 (.leaf 34) (.pivot 13 (.leaf 49) (.pivot 14 (.pivot 8 (.leaf 58) (.leaf 5)) (.leaf 56)))) (.pivot 8 (.pivot 14 (.leaf 58) (.pivot 13 (.pivot 7 (.leaf 37) (.leaf 0)) (.leaf 30))) (.leaf 5)))))) (.pivot 2 (.pivot 8 (.leaf 2) (.pivot 14 (.leaf 31) (.pivot 7 (.pivot 1 (.leaf 34) (.pivot 13 (.leaf 37) (.pivot 0 (.pivot 6 (.leaf 3) (.leaf 10)) (.leaf 66)))) (.pivot 6 (.pivot 0 (.leaf 3) (.pivot 1 (.pivot 13 (.leaf 49) (.leaf 12)) (.leaf 84))) (.leaf 10))))) (.pivot 1 (.pivot 7 (.leaf 34) (.pivot 13 (.leaf 49) (.pivot 14 (.pivot 8 (.leaf 58) (.pivot 0 (.pivot 6 (.leaf 3) (.leaf 8)) (.leaf 80))) (.pivot 0 (.pivot 6 (.leaf 3) (.leaf 8)) (.leaf 65))))) (.pivot 0 (.pivot 6 (.leaf 3) (.pivot 13 (.pivot 7 (.leaf 37) (.pivot 8 (.pivot 14 (.leaf 58) (.leaf 83)) (.leaf 1))) (.pivot 14 (.pivot 8 (.leaf 58) (.leaf 78)) (.leaf 30)))) (.pivot 13 (.pivot 7 (.leaf 37) (.pivot 8 (.pivot 14 (.leaf 58) (.leaf 65)) (.leaf 1))) (.leaf 66))))))) (.pivot 15 (.leaf 25) (.pivot 12 (.pivot 0 (.leaf 59) (.pivot 2 (.pivot 14 (.leaf 31) (.pivot 8 (.pivot 7 (.pivot 1 (.leaf 1) (.pivot 13 (.leaf 33) (.pivot 6 (.leaf 62) (.leaf 104)))) (.pivot 13 (.pivot 1 (.leaf 49) (.pivot 6 (.leaf 62) (.leaf 0))) (.leaf 23))) (.leaf 42))) (.pivot 1 (.pivot 7 (.pivot 6 (.leaf 64) (.pivot 8 (.pivot 14 (.leaf 76) (.leaf 38)) (.leaf 5))) (.pivot 13 (.leaf 49) (.leaf 23))) (.pivot 13 (.pivot 6 (.pivot 7 (.leaf 8) (.pivot 8 (.pivot 14 (.leaf 10) (.leaf 96)) (.leaf 1))) (.pivot 8 (.pivot 14 (.pivot 7 (.leaf 12) (.leaf 0)) (.leaf 38)) (.leaf 5))) (.pivot 14 (.pivot 8 (.pivot 6 (.leaf 10) (.leaf 104)) (.leaf 105)) (.leaf 30)))))) (.pivot 2 (.pivot 14 (.leaf 31) (.pivot 8 (.pivot 7 (.pivot 1 (.leaf 1) (.pivot 13 (.leaf 33) (.pivot 0 (.pivot 6 (.leaf 5) (.leaf 87)) (.leaf 66)))) (.pivot 6 (.pivot 0 (.leaf 5) (.pivot 1 (.pivot 13 (.leaf 49) (.leaf 23)) (.leaf 89))) (.leaf 87))) (.leaf 42))) (.pivot 0 (.pivot 6 (.pivot 1 (.pivot 7 (.leaf 0) (.pivot 13 (.leaf 49) (.leaf 23))) (.pivot 13 (.pivot 7 (.leaf 54) (.pivot 8 (.pivot 14 (.leaf 45) (.leaf 96)) (.leaf 1))) (.pivot 14 (.pivot 8 (.leaf 45) (.leaf 105)) (.leaf 30)))) (.leaf 87)) (.pivot 1 (.pivot 8 (.pivot 14 (.pivot 7 (.leaf 76) (.pivot 13 (.leaf 49) (.leaf 23))) (.leaf 65)) (.leaf 88)) (.pivot 8 (.pivot 7 (.pivot 13 (.pivot 14 (.leaf 12) (.leaf 65)) (.leaf 66)) (.leaf 89)) (.leaf 88)))))))) (.pivot 2 (.pivot 0 (.pivot 12 (.leaf 59) (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 14 (.leaf 31) (.pivot 1 (.pivot 7 (.leaf 0) (.pivot 13 (.leaf 49) (.leaf 12))) (.pivot 9 (.pivot 15 (.leaf 107) (.pivot 13 (.pivot 7 (.leaf 54) (.leaf 98)) (.leaf 91))) (.pivot 13 (.pivot 7 (.leaf 54) (.leaf 34)) (.leaf 50)))))) (.pivot 1 (.pivot 13 (.leaf 49) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 31) (.leaf 10))) (.leaf 8))) (.pivot 9 (.pivot 14 (.leaf 31) (.pivot 8 (.pivot 15 (.leaf 114) (.pivot 13 (.pivot 7 (.leaf 33) (.leaf 117)) (.leaf 91))) (.leaf 10))) (.pivot 13 (.pivot 7 (.pivot 14 (.leaf 31) (.pivot 8 (.leaf 33) (.leaf 10))) (.leaf 34)) (.leaf 69)))))) (.pivot 1 (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 31) (.pivot 12 (.pivot 6 (.leaf 64) (.pivot 9 (.pivot 15 (.leaf 102) (.leaf 110)) (.leaf 3))) (.pivot 9 (.pivot 15 (.leaf 102) (.leaf 94)) (.leaf 63))))) (.pivot 13 (.leaf 49) (.pivot 9 (.pivot 15 (.pivot 8 (.leaf 114) (.pivot 14 (.leaf 31) (.leaf 12))) (.pivot 6 (.pivot 12 (.pivot 8 (.leaf 62) (.pivot 14 (.leaf 31) (.leaf 12))) (.leaf 94)) (.leaf 103))) (.pivot 12 (.pivot 6 (.pivot 8 (.leaf 62) (.pivot 14 (.leaf 31) (.leaf 12))) (.leaf 3)) (.leaf 61))))) (.pivot 9 (.pivot 15 (.pivot 8 (.leaf 114) (.pivot 14 (.leaf 31) (.pivot 12 (.pivot 6 (.leaf 87) (.pivot 13 (.pivot 7 (.leaf 23) (.leaf 0)) (.leaf 55))) (.pivot 13 (.pivot 7 (.leaf 23) (.leaf 84)) (.leaf 66))))) (.pivot 13 (.pivot 14 (.leaf 31) (.pivot 8 (.pivot 12 (.pivot 6 (.leaf 62) (.pivot 7 (.leaf 33) (.leaf 0))) (.leaf 94)) (.pivot 6 (.pivot 12 (.pivot 7 (.leaf 8) (.leaf 98)) (.leaf 94)) (.leaf 110)))) (.leaf 91))) (.pivot 6 (.pivot 12 (.pivot 8 (.leaf 62) (.pivot 14 (.leaf 31) (.pivot 13 (.pivot 7 (.leaf 8) (.leaf 34)) (.leaf 50)))) (.pivot 13 (.pivot 7 (.pivot 14 (.leaf 31) (.pivot 8 (.leaf 33) (.leaf 63))) (.leaf 34)) (.leaf 66))) (.leaf 3))))) (.pivot 0 (.pivot 1 (.pivot 12 (.leaf 59) (.pivot 6 (.pivot 7 (.leaf 0) (.pivot 13 (.leaf 49) (.pivot 14 (.pivot 8 (.leaf 45) (.pivot 9 (.pivot 15 (.leaf 107) (.leaf 43)) (.leaf 2))) (.pivot 9 (.pivot 15 (.leaf 107) (.leaf 35)) (.leaf 22))))) (.pivot 9 (.pivot 7 (.pivot 15 (.leaf 102) (.pivot 8 (.pivot 14 (.leaf 76) (.leaf 35)) (.leaf 113))) (.pivot 13 (.leaf 49) (.leaf 8))) (.pivot 14 (.pivot 8 (.pivot 7 (.leaf 76) (.pivot 13 (.leaf 49) (.leaf 8))) (.leaf 2)) (.leaf 68))))) (.pivot 9 (.pivot 15 (.pivot 6 (.leaf 107) (.pivot 12 (.leaf 59) (.pivot 13 (.pivot 7 (.leaf 23) (.pivot 8 (.pivot 14 (.leaf 42) (.leaf 83)) (.leaf 1))) (.pivot 14 (.pivot 8 (.leaf 42) (.leaf 78)) (.leaf 30))))) (.pivot 12 (.leaf 59) (.pivot 13 (.pivot 6 (.pivot 14 (.pivot 8 (.leaf 45) (.pivot 7 (.leaf 54) (.leaf 1))) (.leaf 35)) (.pivot 8 (.pivot 14 (.pivot 7 (.leaf 12) (.leaf 117)) (.leaf 35)) (.leaf 113))) (.leaf 91)))) (.pivot 8 (.pivot 14 (.pivot 12 (.leaf 59) (.pivot 6 (.leaf 45) (.pivot 13 (.pivot 7 (.leaf 12) (.leaf 34)) (.leaf 69)))) (.pivot 13 (.pivot 12 (.leaf 59) (.pivot 6 (.pivot 7 (.leaf 54) (.leaf 34)) (.leaf 68))) (.leaf 30))) (.leaf 2)))) (.pivot 1 (.pivot 9 (.pivot 15 (.pivot 7 (.leaf 102) (.pivot 13 (.leaf 49) (.pivot 14 (.pivot 8 (.leaf 42) (.pivot 12 (.pivot 6 (.leaf 87) (.leaf 5)) (.leaf 80))) (.pivot 12 (.pivot 6 (.leaf 87) (.leaf 56)) (.leaf 65))))) (.pivot 12 (.pivot 6 (.pivot 7 (.leaf 64) (.pivot 13 (.leaf 49) (.pivot 14 (.pivot 8 (.leaf 10) (.leaf 43)) (.leaf 35)))) (.pivot 13 (.leaf 49) (.pivot 7 (.pivot 8 (.pivot 14 (.leaf 76) (.leaf 35)) (.leaf 5)) (.leaf 103)))) (.leaf 94))) (.pivot 6 (.pivot 12 (.pivot 7 (.leaf 64) (.pivot 13 (.leaf 49) (.pivot 14 (.pivot 8 (.leaf 10) (.leaf 2)) (.leaf 22)))) (.pivot 8 (.pivot 14 (.pivot 7 (.leaf 76) (.pivot 13 (.leaf 49) (.leaf 61))) (.leaf 65)) (.leaf 2))) (.leaf 3))) (.pivot 9 (.pivot 15 (.pivot 13 (.pivot 7 (.leaf 23) (.pivot 8 (.pivot 14 (.leaf 42) (.pivot 12 (.pivot 6 (.leaf 87) (.leaf 0)) (.leaf 65))) (.leaf 1))) (.pivot 14 (.pivot 8 (.leaf 42) (.pivot 12 (.pivot 6 (.leaf 87) (.leaf 5)) (.leaf 66))) (.leaf 30))) (.pivot 13 (.pivot 12 (.pivot 6 (.pivot 14 (.pivot 8 (.leaf 10) (.pivot 7 (.leaf 8) (.leaf 1))) (.leaf 35)) (.pivot 8 (.pivot 14 (.pivot 7 (.leaf 12) (.leaf 0)) (.leaf 35)) (.leaf 5))) (.leaf 94)) (.leaf 91))) (.pivot 15 (.pivot 8 (.pivot 7 (.pivot 12 (.pivot 6 (.pivot 13 (.leaf 8) (.pivot 14 (.leaf 10) (.leaf 30))) (.leaf 3)) (.pivot 13 (.pivot 14 (.leaf 12) (.leaf 65)) (.leaf 66))) (.leaf 34)) (.leaf 2)) (.pivot 13 (.pivot 12 (.pivot 6 (.pivot 7 (.leaf 8) (.leaf 34)) (.leaf 3)) (.leaf 94)) (.leaf 91)))))))) 65552 1024 (by decide +kernel)
theorem forces_001458 : MaskForcesClause (m := 20) fixedMasks 144 66560 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 8 (.pivot 1 (.pivot 3 (.leaf 34) (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 12 (.pivot 14 (.leaf 84) (.pivot 15 (.leaf 89) (.leaf 35))) (.pivot 6 (.leaf 0) (.leaf 73))) (.pivot 15 (.pivot 14 (.leaf 42) (.pivot 6 (.pivot 12 (.leaf 87) (.leaf 65)) (.leaf 39))) (.pivot 6 (.pivot 12 (.pivot 14 (.leaf 10) (.leaf 35)) (.leaf 94)) (.leaf 109)))))) (.pivot 13 (.pivot 14 (.leaf 12) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 12 (.pivot 0 (.leaf 80) (.pivot 6 (.leaf 8) (.pivot 15 (.leaf 23) (.leaf 109)))) (.pivot 6 (.pivot 0 (.leaf 5) (.pivot 15 (.leaf 23) (.leaf 94))) (.leaf 73)))) (.pivot 0 (.pivot 12 (.pivot 3 (.leaf 61) (.pivot 15 (.leaf 23) (.leaf 35))) (.pivot 3 (.pivot 6 (.leaf 3) (.leaf 73)) (.pivot 15 (.leaf 23) (.leaf 35)))) (.pivot 6 (.pivot 12 (.leaf 8) (.leaf 65)) (.leaf 39))))) (.pivot 0 (.pivot 3 (.pivot 2 (.leaf 2) (.pivot 12 (.pivot 14 (.leaf 63) (.leaf 30)) (.pivot 6 (.leaf 3) (.leaf 73)))) (.pivot 15 (.pivot 12 (.pivot 2 (.leaf 88) (.pivot 14 (.leaf 42) (.leaf 30))) (.pivot 14 (.leaf 42) (.pivot 2 (.pivot 6 (.leaf 5) (.leaf 73)) (.leaf 30)))) (.leaf 91))) (.pivot 6 (.pivot 12 (.pivot 14 (.leaf 10) (.pivot 2 (.pivot 3 (.leaf 2) (.pivot 15 (.leaf 87) (.leaf 91))) (.leaf 30))) (.leaf 66)) (.leaf 53))))) (.pivot 6 (.pivot 1 (.pivot 3 (.leaf 34) (.pivot 2 (.pivot 14 (.pivot 0 (.leaf 0) (.pivot 12 (.leaf 83) (.pivot 15 (.leaf 96) (.leaf 94)))) (.leaf 40)) (.pivot 15 (.pivot 12 (.leaf 87) (.pivot 0 (.leaf 0) (.leaf 71))) (.leaf 108)))) (.pivot 13 (.pivot 12 (.leaf 8) (.pivot 2 (.pivot 14 (.pivot 3 (.leaf 22) (.pivot 0 (.leaf 56) (.pivot 15 (.leaf 23) (.leaf 94)))) (.leaf 40)) (.pivot 0 (.pivot 3 (.leaf 3) (.pivot 15 (.leaf 23) (.leaf 108))) (.leaf 71)))) (.pivot 2 (.pivot 3 (.pivot 14 (.pivot 0 (.leaf 3) (.pivot 12 (.leaf 68) (.leaf 66))) (.leaf 40)) (.pivot 15 (.pivot 12 (.leaf 87) (.pivot 0 (.pivot 14 (.leaf 38) (.leaf 40)) (.leaf 66))) (.leaf 91))) (.leaf 74)))) (.pivot 2 (.pivot 14 (.pivot 3 (.pivot 13 (.leaf 22) (.pivot 1 (.leaf 34) (.pivot 0 (.pivot 12 (.leaf 65) (.leaf 73)) (.leaf 53)))) (.pivot 0 (.pivot 12 (.leaf 65) (.leaf 73)) (.pivot 15 (.pivot 1 (.leaf 96) (.pivot 13 (.leaf 23) (.leaf 53))) (.leaf 109)))) (.leaf 40)) (.pivot 0 (.pivot 12 (.pivot 1 (.pivot 3 (.leaf 34) (.pivot 5 (.pivot 15 (.leaf 89) (.leaf 108)) (.leaf 70))) (.pivot 13 (.pivot 3 (.leaf 61) (.pivot 15 (.leaf 23) (.leaf 108))) (.leaf 74))) (.leaf 73)) (.leaf 5))))) (.pivot 3 (.pivot 15 (.pivot 8 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 12 (.leaf 94) (.pivot 6 (.leaf 0) (.leaf 73))) (.pivot 14 (.leaf 98) (.pivot 6 (.pivot 12 (.leaf 117) (.leaf 65)) (.leaf 39))))) (.pivot 0 (.pivot 12 (.leaf 94) (.pivot 6 (.pivot 2 (.leaf 5) (.pivot 13 (.leaf 103) (.pivot 14 (.leaf 110) (.leaf 30)))) (.leaf 73))) (.pivot 13 (.pivot 2 (.leaf 43) (.pivot 14 (.leaf 12) (.pivot 6 (.pivot 12 (.leaf 8) (.leaf 65)) (.leaf 39)))) (.pivot 6 (.pivot 12 (.pivot 2 (.leaf 113) (.pivot 14 (.leaf 10) (.leaf 30))) (.leaf 66)) (.leaf 53))))) (.pivot 2 (.pivot 14 (.leaf 35) (.leaf 40)) (.pivot 0 (.pivot 12 (.leaf 94) (.pivot 6 (.pivot 1 (.leaf 0) (.pivot 13 (.leaf 103) (.leaf 74))) (.leaf 73))) (.pivot 6 (.pivot 12 (.pivot 1 (.leaf 117) (.pivot 13 (.leaf 8) (.leaf 74))) (.leaf 71)) (.leaf 5))))) (.leaf 44)) (.pivot 2 (.pivot 0 (.pivot 1 (.pivot 5 (.pivot 12 (.pivot 14 (.leaf 65) (.pivot 8 (.leaf 1) (.leaf 40))) (.pivot 6 (.leaf 0) (.leaf 73))) (.leaf 15)) (.pivot 13 (.pivot 5 (.pivot 14 (.pivot 12 (.leaf 65) (.pivot 6 (.leaf 56) (.leaf 73))) (.pivot 8 (.pivot 12 (.leaf 80) (.pivot 6 (.leaf 5) (.leaf 73))) (.leaf 40))) (.leaf 15)) (.leaf 46))) (.pivot 6 (.pivot 5 (.pivot 1 (.pivot 12 (.pivot 14 (.leaf 83) (.pivot 8 (.leaf 1) (.leaf 40))) (.leaf 81)) (.pivot 13 (.pivot 12 (.leaf 8) (.leaf 81)) (.leaf 46))) (.leaf 15)) (.leaf 3))) (.pivot 8 (.pivot 14 (.pivot 6 (.pivot 12 (.leaf 10) (.pivot 5 (.pivot 1 (.pivot 0 (.leaf 0) (.leaf 81)) (.pivot 13 (.leaf 12) (.leaf 46))) (.leaf 15))) (.pivot 0 (.pivot 12 (.pivot 5 (.pivot 1 (.leaf 84) (.pivot 13 (.leaf 12) (.leaf 46))) (.leaf 15)) (.leaf 73)) (.leaf 3))) (.leaf 51)) (.leaf 2))))) 144 66560 (by decide +kernel)
theorem forces_001821 : MaskForcesClause (m := 20) fixedMasks 16 66688 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 13 (.pivot 3 (.pivot 15 (.leaf 91) (.pivot 9 (.pivot 8 (.pivot 6 (.pivot 12 (.leaf 69) (.pivot 2 (.leaf 2) (.pivot 0 (.leaf 3) (.pivot 14 (.leaf 50) (.leaf 65))))) (.pivot 2 (.leaf 2) (.pivot 0 (.pivot 12 (.leaf 66) (.leaf 73)) (.pivot 14 (.leaf 50) (.leaf 39))))) (.pivot 12 (.pivot 0 (.leaf 66) (.pivot 6 (.leaf 69) (.pivot 2 (.pivot 5 (.pivot 14 (.leaf 30) (.leaf 40)) (.leaf 52)) (.leaf 5)))) (.pivot 6 (.pivot 2 (.pivot 14 (.leaf 30) (.leaf 40)) (.pivot 5 (.pivot 0 (.leaf 3) (.leaf 71)) (.leaf 70))) (.leaf 73)))) (.leaf 44))) (.pivot 9 (.pivot 0 (.pivot 12 (.leaf 66) (.pivot 8 (.pivot 6 (.pivot 2 (.leaf 5) (.pivot 14 (.leaf 55) (.pivot 15 (.leaf 104) (.leaf 35)))) (.leaf 73)) (.pivot 2 (.pivot 14 (.leaf 30) (.leaf 40)) (.pivot 15 (.pivot 6 (.leaf 104) (.leaf 73)) (.leaf 108))))) (.pivot 2 (.pivot 6 (.pivot 8 (.pivot 12 (.leaf 78) (.pivot 15 (.leaf 105) (.leaf 94))) (.pivot 14 (.leaf 30) (.leaf 40))) (.pivot 15 (.pivot 8 (.leaf 105) (.pivot 14 (.leaf 30) (.leaf 40))) (.leaf 109))) (.pivot 6 (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 10) (.pivot 15 (.leaf 87) (.leaf 35))) (.pivot 14 (.pivot 15 (.leaf 42) (.leaf 94)) (.leaf 65))) (.pivot 5 (.pivot 12 (.pivot 15 (.leaf 87) (.leaf 108)) (.leaf 71)) (.leaf 70))) (.pivot 8 (.pivot 15 (.pivot 14 (.leaf 42) (.leaf 39)) (.leaf 109)) (.leaf 5))))) (.pivot 5 (.pivot 12 (.pivot 0 (.leaf 66) (.pivot 2 (.pivot 6 (.pivot 8 (.leaf 78) (.pivot 14 (.leaf 30) (.leaf 40))) (.leaf 3)) (.pivot 6 (.pivot 8 (.pivot 14 (.leaf 10) (.leaf 51)) (.leaf 2)) (.leaf 3)))) (.pivot 2 (.pivot 0 (.pivot 14 (.leaf 30) (.pivot 8 (.pivot 6 (.leaf 5) (.leaf 73)) (.leaf 40))) (.leaf 81)) (.pivot 0 (.pivot 14 (.pivot 6 (.pivot 8 (.leaf 55) (.leaf 2)) (.leaf 73)) (.leaf 51)) (.leaf 81)))) (.leaf 15)))) (.leaf 24)) (.pivot 13 (.pivot 3 (.pivot 0 (.pivot 2 (.pivot 12 (.pivot 14 (.leaf 65) (.pivot 8 (.pivot 9 (.leaf 2) (.pivot 15 (.leaf 94) (.leaf 44))) (.leaf 40))) (.pivot 6 (.pivot 9 (.leaf 3) (.pivot 8 (.leaf 5) (.pivot 14 (.pivot 15 (.leaf 35) (.leaf 44)) (.leaf 40)))) (.leaf 73))) (.pivot 5 (.pivot 12 (.pivot 15 (.leaf 94) (.pivot 9 (.pivot 17 (.leaf 95) (.pivot 8 (.pivot 14 (.leaf 63) (.leaf 75)) (.leaf 1))) (.leaf 44))) (.pivot 14 (.pivot 9 (.pivot 6 (.leaf 3) (.leaf 73)) (.pivot 15 (.pivot 6 (.pivot 8 (.leaf 110) (.leaf 1)) (.leaf 73)) (.leaf 44))) (.leaf 75))) (.leaf 112))) (.pivot 2 (.pivot 5 (.pivot 12 (.pivot 9 (.pivot 8 (.leaf 2) (.pivot 14 (.pivot 6 (.leaf 68) (.leaf 0)) (.leaf 40))) (.pivot 15 (.pivot 14 (.leaf 35) (.pivot 8 (.pivot 6 (.leaf 113) (.leaf 0)) (.leaf 40))) (.leaf 44))) (.leaf 72)) (.leaf 112)) (.pivot 12 (.pivot 6 (.pivot 8 (.pivot 14 (.leaf 10) (.leaf 75)) (.leaf 1)) (.leaf 0)) (.leaf 72)))) (.pivot 9 (.pivot 15 (.pivot 12 (.pivot 8 (.pivot 0 (.pivot 2 (.leaf 88) (.pivot 14 (.leaf 42) (.leaf 75))) (.pivot 6 (.leaf 87) (.leaf 0))) (.pivot 2 (.pivot 0 (.pivot 14 (.leaf 65) (.leaf 40)) (.pivot 6 (.leaf 87) (.leaf 0))) (.leaf 1))) (.pivot 0 (.pivot 6 (.pivot 2 (.pivot 8 (.leaf 5) (.pivot 14 (.leaf 38) (.leaf 40))) (.pivot 8 (.pivot 14 (.leaf 42) (.leaf 75)) (.leaf 1))) (.leaf 73)) (.leaf 72))) (.leaf 97)) (.leaf 34))) (.leaf 24))) 16 66688 (by decide +kernel)
theorem forces_001457 : MaskForcesClause (m := 20) fixedMasks 16 66560 := by
  exact mask_tree_join 7 forces_001458 forces_001821
theorem forces_000821 : MaskForcesClause (m := 20) fixedMasks 16 1024 := by
  exact mask_tree_join 16 forces_000822 forces_001457

#print axioms forces_000822
#print axioms forces_001458
#print axioms forces_001821
#print axioms forces_001457
#print axioms forces_000821

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_000001 : MaskForcesClause (m := 20) fixedMasks 16 0 := by
  exact mask_tree_join 10 forces_000002 forces_000821
theorem forces_002105 : MaskForcesClause (m := 20) fixedMasks 66688 16 := by
  exact ColourTree.checkMasks_sound (.pivot 1 (.pivot 13 (.leaf 24) (.pivot 3 (.pivot 9 (.leaf 34) (.pivot 15 (.leaf 97) (.pivot 12 (.pivot 0 (.leaf 72) (.pivot 6 (.leaf 73) (.pivot 2 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 75) (.leaf 42))) (.pivot 8 (.pivot 14 (.leaf 40) (.leaf 38)) (.leaf 5))))) (.pivot 8 (.pivot 2 (.leaf 1) (.pivot 0 (.pivot 6 (.leaf 0) (.leaf 87)) (.pivot 14 (.leaf 40) (.leaf 65)))) (.pivot 0 (.pivot 6 (.leaf 0) (.leaf 87)) (.pivot 2 (.pivot 14 (.leaf 75) (.leaf 42)) (.leaf 88))))))) (.pivot 0 (.pivot 2 (.pivot 12 (.leaf 72) (.pivot 6 (.leaf 0) (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 75) (.leaf 10))))) (.pivot 5 (.leaf 112) (.pivot 12 (.leaf 72) (.pivot 9 (.pivot 15 (.leaf 44) (.pivot 14 (.pivot 8 (.leaf 40) (.pivot 6 (.leaf 0) (.leaf 113))) (.leaf 35))) (.pivot 8 (.pivot 14 (.leaf 40) (.pivot 6 (.leaf 0) (.leaf 68))) (.leaf 2)))))) (.pivot 2 (.pivot 5 (.leaf 112) (.pivot 12 (.pivot 14 (.leaf 75) (.pivot 9 (.pivot 15 (.leaf 44) (.pivot 6 (.leaf 73) (.pivot 8 (.leaf 1) (.leaf 110)))) (.pivot 6 (.leaf 73) (.leaf 3)))) (.pivot 15 (.pivot 9 (.leaf 44) (.pivot 17 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 75) (.leaf 63))) (.leaf 95))) (.leaf 94)))) (.pivot 12 (.pivot 6 (.leaf 73) (.pivot 9 (.pivot 8 (.pivot 14 (.leaf 40) (.pivot 15 (.leaf 44) (.leaf 35))) (.leaf 5)) (.leaf 3))) (.pivot 14 (.pivot 8 (.leaf 40) (.pivot 9 (.pivot 15 (.leaf 44) (.leaf 94)) (.leaf 2))) (.leaf 65))))))) (.pivot 13 (.leaf 24) (.pivot 3 (.pivot 9 (.pivot 5 (.leaf 15) (.pivot 12 (.pivot 2 (.pivot 0 (.leaf 81) (.pivot 14 (.leaf 51) (.pivot 6 (.leaf 73) (.pivot 8 (.leaf 2) (.leaf 55))))) (.pivot 0 (.leaf 81) (.pivot 14 (.pivot 8 (.leaf 40) (.pivot 6 (.leaf 73) (.leaf 5))) (.leaf 30)))) (.pivot 0 (.pivot 2 (.pivot 6 (.leaf 3) (.pivot 8 (.leaf 2) (.pivot 14 (.leaf 51) (.leaf 10)))) (.pivot 6 (.leaf 3) (.pivot 8 (.pivot 14 (.leaf 40) (.leaf 30)) (.leaf 78)))) (.leaf 66)))) (.pivot 0 (.pivot 2 (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 15 (.leaf 109) (.pivot 14 (.leaf 39) (.leaf 42)))) (.pivot 8 (.pivot 5 (.leaf 70) (.pivot 12 (.leaf 71) (.pivot 15 (.leaf 108) (.leaf 87)))) (.pivot 12 (.pivot 14 (.leaf 65) (.pivot 15 (.leaf 94) (.leaf 42))) (.pivot 14 (.pivot 15 (.leaf 35) (.leaf 87)) (.leaf 10))))) (.pivot 6 (.pivot 15 (.leaf 109) (.pivot 8 (.pivot 14 (.leaf 40) (.leaf 30)) (.leaf 105))) (.pivot 8 (.pivot 14 (.leaf 40) (.leaf 30)) (.pivot 12 (.pivot 15 (.leaf 94) (.leaf 105)) (.leaf 78))))) (.pivot 12 (.pivot 8 (.pivot 2 (.pivot 15 (.leaf 108) (.pivot 6 (.leaf 73) (.leaf 104))) (.pivot 14 (.leaf 40) (.leaf 30))) (.pivot 6 (.leaf 73) (.pivot 2 (.pivot 14 (.pivot 15 (.leaf 35) (.leaf 104)) (.leaf 55)) (.leaf 5)))) (.leaf 66)))) (.pivot 15 (.pivot 9 (.leaf 44) (.pivot 8 (.pivot 12 (.pivot 6 (.leaf 73) (.pivot 2 (.pivot 5 (.leaf 70) (.pivot 0 (.leaf 71) (.leaf 3))) (.pivot 14 (.leaf 40) (.leaf 30)))) (.pivot 0 (.pivot 6 (.pivot 2 (.leaf 5) (.pivot 5 (.leaf 52) (.pivot 14 (.leaf 40) (.leaf 30)))) (.leaf 69)) (.leaf 66))) (.pivot 6 (.pivot 2 (.pivot 0 (.pivot 14 (.leaf 39) (.leaf 50)) (.pivot 12 (.leaf 73) (.leaf 66))) (.leaf 2)) (.pivot 12 (.pivot 2 (.pivot 0 (.pivot 14 (.leaf 65) (.leaf 50)) (.leaf 3)) (.leaf 2)) (.leaf 69))))) (.leaf 91))))) 66688 16 (by decide +kernel)
theorem forces_002386 : MaskForcesClause (m := 20) fixedMasks 66560 144 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 3 (.pivot 2 (.pivot 8 (.leaf 2) (.pivot 14 (.leaf 51) (.pivot 6 (.pivot 0 (.leaf 3) (.pivot 12 (.leaf 73) (.pivot 5 (.leaf 15) (.pivot 1 (.pivot 13 (.leaf 46) (.leaf 12)) (.leaf 84))))) (.pivot 12 (.pivot 5 (.leaf 15) (.pivot 1 (.pivot 13 (.leaf 46) (.leaf 12)) (.pivot 0 (.leaf 81) (.leaf 0)))) (.leaf 10))))) (.pivot 0 (.pivot 6 (.leaf 3) (.pivot 5 (.leaf 15) (.pivot 1 (.pivot 13 (.leaf 46) (.pivot 12 (.leaf 81) (.leaf 8))) (.pivot 12 (.leaf 81) (.pivot 14 (.pivot 8 (.leaf 40) (.leaf 1)) (.leaf 83)))))) (.pivot 1 (.pivot 13 (.leaf 46) (.pivot 5 (.leaf 15) (.pivot 14 (.pivot 8 (.leaf 40) (.pivot 12 (.pivot 6 (.leaf 73) (.leaf 5)) (.leaf 80))) (.pivot 12 (.pivot 6 (.leaf 73) (.leaf 56)) (.leaf 65))))) (.pivot 5 (.leaf 15) (.pivot 12 (.pivot 6 (.leaf 73) (.leaf 0)) (.pivot 14 (.pivot 8 (.leaf 40) (.leaf 1)) (.leaf 65))))))) (.pivot 15 (.leaf 44) (.pivot 8 (.pivot 2 (.pivot 0 (.pivot 6 (.leaf 5) (.pivot 12 (.leaf 71) (.pivot 1 (.pivot 13 (.leaf 74) (.leaf 8)) (.leaf 117)))) (.pivot 12 (.pivot 6 (.leaf 73) (.pivot 1 (.pivot 13 (.leaf 74) (.leaf 103)) (.leaf 0))) (.leaf 94))) (.pivot 14 (.leaf 40) (.leaf 35))) (.pivot 1 (.pivot 0 (.pivot 13 (.pivot 6 (.leaf 53) (.pivot 12 (.leaf 66) (.pivot 2 (.pivot 14 (.leaf 30) (.leaf 10)) (.leaf 113)))) (.pivot 2 (.pivot 14 (.pivot 6 (.leaf 39) (.pivot 12 (.leaf 65) (.leaf 8))) (.leaf 12)) (.leaf 43))) (.pivot 12 (.pivot 6 (.leaf 73) (.pivot 2 (.pivot 13 (.pivot 14 (.leaf 30) (.leaf 110)) (.leaf 103)) (.leaf 5))) (.leaf 94))) (.pivot 2 (.pivot 0 (.pivot 14 (.pivot 6 (.leaf 39) (.pivot 12 (.leaf 65) (.leaf 117))) (.leaf 98)) (.pivot 12 (.pivot 6 (.leaf 73) (.leaf 0)) (.leaf 94))) (.leaf 1)))))) (.pivot 8 (.pivot 6 (.pivot 2 (.pivot 0 (.leaf 5) (.pivot 12 (.leaf 73) (.pivot 1 (.pivot 13 (.leaf 74) (.pivot 3 (.pivot 15 (.leaf 108) (.leaf 23)) (.leaf 61))) (.pivot 3 (.pivot 5 (.leaf 70) (.pivot 15 (.leaf 108) (.leaf 89))) (.leaf 34))))) (.pivot 14 (.leaf 40) (.pivot 3 (.pivot 0 (.pivot 15 (.leaf 109) (.pivot 1 (.pivot 13 (.leaf 53) (.leaf 23)) (.leaf 96))) (.pivot 12 (.leaf 73) (.leaf 65))) (.pivot 13 (.pivot 1 (.pivot 0 (.leaf 53) (.pivot 12 (.leaf 73) (.leaf 65))) (.leaf 34)) (.leaf 22))))) (.pivot 1 (.pivot 13 (.pivot 2 (.leaf 74) (.pivot 3 (.pivot 15 (.leaf 91) (.pivot 12 (.pivot 0 (.leaf 66) (.pivot 14 (.leaf 40) (.leaf 38))) (.leaf 87))) (.pivot 14 (.leaf 40) (.pivot 0 (.pivot 12 (.leaf 66) (.leaf 68)) (.leaf 3))))) (.pivot 12 (.pivot 2 (.pivot 0 (.leaf 71) (.pivot 3 (.pivot 15 (.leaf 108) (.leaf 23)) (.leaf 3))) (.pivot 14 (.leaf 40) (.pivot 3 (.pivot 0 (.pivot 15 (.leaf 94) (.leaf 23)) (.leaf 56)) (.leaf 22)))) (.leaf 8))) (.pivot 3 (.pivot 2 (.pivot 15 (.leaf 108) (.pivot 12 (.pivot 0 (.leaf 71) (.leaf 0)) (.leaf 87))) (.pivot 14 (.leaf 40) (.pivot 0 (.pivot 12 (.pivot 15 (.leaf 94) (.leaf 96)) (.leaf 83)) (.leaf 0)))) (.leaf 34)))) (.pivot 1 (.pivot 13 (.pivot 0 (.pivot 6 (.leaf 53) (.pivot 12 (.leaf 66) (.pivot 14 (.pivot 2 (.leaf 30) (.pivot 3 (.pivot 15 (.leaf 91) (.leaf 87)) (.leaf 2))) (.leaf 10)))) (.pivot 3 (.pivot 15 (.leaf 91) (.pivot 12 (.pivot 14 (.pivot 2 (.leaf 30) (.pivot 6 (.leaf 73) (.leaf 5))) (.leaf 42)) (.pivot 2 (.pivot 14 (.leaf 30) (.leaf 42)) (.leaf 88)))) (.pivot 2 (.pivot 12 (.pivot 6 (.leaf 73) (.leaf 3)) (.pivot 14 (.leaf 30) (.leaf 63))) (.leaf 2)))) (.pivot 14 (.pivot 2 (.pivot 0 (.pivot 6 (.leaf 39) (.pivot 12 (.leaf 65) (.leaf 8))) (.pivot 12 (.pivot 3 (.pivot 15 (.leaf 35) (.leaf 23)) (.pivot 6 (.leaf 73) (.leaf 3))) (.pivot 3 (.pivot 15 (.leaf 35) (.leaf 23)) (.leaf 61)))) (.pivot 3 (.pivot 12 (.pivot 6 (.leaf 73) (.pivot 0 (.pivot 15 (.leaf 94) (.leaf 23)) (.leaf 5))) (.pivot 0 (.pivot 6 (.pivot 15 (.leaf 109) (.leaf 23)) (.leaf 8)) (.leaf 80))) (.leaf 2))) (.leaf 12))) (.pivot 3 (.pivot 2 (.pivot 0 (.pivot 15 (.pivot 6 (.leaf 109) (.pivot 12 (.leaf 94) (.pivot 14 (.leaf 35) (.leaf 10)))) (.pivot 14 (.pivot 6 (.leaf 39) (.pivot 12 (.leaf 65) (.leaf 87))) (.leaf 42))) (.pivot 12 (.pivot 6 (.leaf 73) (.leaf 0)) (.pivot 14 (.pivot 15 (.leaf 35) (.leaf 89)) (.leaf 84)))) (.leaf 1)) (.leaf 34))))) 66560 144 (by decide +kernel)
theorem forces_002104 : MaskForcesClause (m := 20) fixedMasks 66560 16 := by
  exact mask_tree_join 7 forces_002105 forces_002386
theorem forces_002749 : MaskForcesClause (m := 20) fixedMasks 1024 65552 := by
  exact ColourTree.checkMasks_sound (.pivot 3 (.pivot 2 (.pivot 0 (.pivot 1 (.pivot 9 (.pivot 15 (.pivot 13 (.leaf 91) (.pivot 12 (.leaf 94) (.pivot 6 (.leaf 3) (.pivot 7 (.leaf 34) (.leaf 8))))) (.pivot 8 (.leaf 2) (.pivot 7 (.leaf 34) (.pivot 12 (.pivot 13 (.leaf 66) (.pivot 14 (.leaf 65) (.leaf 12))) (.pivot 6 (.leaf 3) (.pivot 13 (.pivot 14 (.leaf 30) (.leaf 10)) (.leaf 8))))))) (.pivot 15 (.pivot 13 (.leaf 91) (.pivot 12 (.leaf 94) (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 0) (.leaf 12)))) (.pivot 14 (.leaf 35) (.pivot 8 (.pivot 7 (.leaf 1) (.leaf 8)) (.leaf 10)))))) (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.pivot 12 (.leaf 66) (.pivot 6 (.leaf 5) (.leaf 87))) (.leaf 42))) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.pivot 12 (.leaf 65) (.pivot 6 (.leaf 0) (.leaf 87))) (.leaf 42))) (.leaf 23))))) (.pivot 9 (.pivot 6 (.leaf 3) (.pivot 12 (.pivot 8 (.leaf 2) (.pivot 14 (.leaf 65) (.pivot 7 (.pivot 13 (.leaf 61) (.leaf 49)) (.leaf 76)))) (.pivot 7 (.pivot 13 (.pivot 14 (.leaf 22) (.pivot 8 (.leaf 2) (.leaf 10))) (.leaf 49)) (.leaf 64)))) (.pivot 15 (.pivot 12 (.leaf 94) (.pivot 6 (.pivot 13 (.pivot 7 (.leaf 103) (.pivot 8 (.leaf 5) (.pivot 14 (.leaf 35) (.leaf 76)))) (.leaf 49)) (.pivot 7 (.pivot 13 (.pivot 14 (.leaf 35) (.pivot 8 (.leaf 43) (.leaf 10))) (.leaf 49)) (.leaf 64)))) (.pivot 7 (.pivot 13 (.pivot 14 (.pivot 12 (.leaf 65) (.pivot 6 (.leaf 56) (.leaf 87))) (.pivot 8 (.pivot 12 (.leaf 80) (.pivot 6 (.leaf 5) (.leaf 87))) (.leaf 42))) (.leaf 49)) (.leaf 102))))) (.pivot 1 (.pivot 9 (.pivot 8 (.leaf 2) (.pivot 14 (.pivot 13 (.leaf 30) (.pivot 12 (.pivot 6 (.leaf 68) (.pivot 7 (.leaf 34) (.leaf 54))) (.leaf 59))) (.pivot 12 (.pivot 6 (.pivot 13 (.leaf 69) (.pivot 7 (.leaf 34) (.leaf 12))) (.leaf 45)) (.leaf 59)))) (.pivot 15 (.pivot 12 (.pivot 13 (.leaf 91) (.pivot 6 (.pivot 8 (.leaf 113) (.pivot 14 (.leaf 35) (.pivot 7 (.leaf 117) (.leaf 12)))) (.pivot 14 (.leaf 35) (.pivot 8 (.pivot 7 (.leaf 1) (.leaf 54)) (.leaf 45))))) (.leaf 59)) (.pivot 6 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 78) (.leaf 42))) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 83) (.leaf 42))) (.leaf 23))) (.leaf 59)) (.leaf 107)))) (.pivot 12 (.pivot 6 (.pivot 9 (.pivot 14 (.leaf 68) (.pivot 8 (.leaf 2) (.pivot 7 (.pivot 13 (.leaf 8) (.leaf 49)) (.leaf 76)))) (.pivot 7 (.pivot 13 (.leaf 8) (.leaf 49)) (.pivot 15 (.pivot 8 (.leaf 113) (.pivot 14 (.leaf 35) (.leaf 76))) (.leaf 102)))) (.pivot 7 (.pivot 13 (.pivot 14 (.pivot 9 (.leaf 22) (.pivot 15 (.leaf 35) (.leaf 107))) (.pivot 8 (.pivot 9 (.leaf 2) (.pivot 15 (.leaf 43) (.leaf 107))) (.leaf 45))) (.leaf 49)) (.leaf 0))) (.leaf 59)))) (.pivot 0 (.pivot 1 (.pivot 9 (.pivot 6 (.leaf 3) (.pivot 12 (.pivot 13 (.leaf 66) (.pivot 7 (.leaf 34) (.pivot 14 (.pivot 8 (.leaf 63) (.leaf 33)) (.leaf 31)))) (.pivot 8 (.pivot 14 (.pivot 13 (.leaf 50) (.pivot 7 (.leaf 34) (.leaf 8))) (.leaf 31)) (.leaf 62)))) (.pivot 15 (.pivot 13 (.leaf 91) (.pivot 14 (.pivot 8 (.pivot 6 (.leaf 110) (.pivot 12 (.leaf 94) (.pivot 7 (.leaf 98) (.leaf 8)))) (.pivot 12 (.leaf 94) (.pivot 6 (.pivot 7 (.leaf 0) (.leaf 33)) (.leaf 62)))) (.leaf 31))) (.pivot 8 (.pivot 14 (.pivot 12 (.pivot 13 (.leaf 66) (.pivot 7 (.leaf 84) (.leaf 23))) (.pivot 6 (.pivot 13 (.leaf 55) (.pivot 7 (.leaf 0) (.leaf 23))) (.leaf 87))) (.leaf 31)) (.leaf 114)))) (.pivot 7 (.pivot 13 (.pivot 9 (.pivot 12 (.leaf 61) (.pivot 6 (.leaf 3) (.pivot 8 (.pivot 14 (.leaf 12) (.leaf 31)) (.leaf 62)))) (.pivot 15 (.pivot 6 (.leaf 103) (.pivot 12 (.leaf 94) (.pivot 8 (.pivot 14 (.leaf 12) (.leaf 31)) (.leaf 62)))) (.pivot 8 (.pivot 14 (.leaf 12) (.leaf 31)) (.leaf 114)))) (.leaf 49)) (.pivot 8 (.pivot 14 (.pivot 12 (.pivot 9 (.leaf 63) (.pivot 15 (.leaf 94) (.leaf 102))) (.pivot 6 (.pivot 9 (.leaf 3) (.pivot 15 (.leaf 110) (.leaf 102))) (.leaf 64))) (.leaf 31)) (.leaf 1)))) (.pivot 12 (.pivot 6 (.pivot 1 (.pivot 9 (.pivot 13 (.leaf 69) (.pivot 7 (.leaf 34) (.pivot 14 (.pivot 8 (.leaf 10) (.leaf 33)) (.leaf 31)))) (.pivot 14 (.pivot 8 (.leaf 10) (.pivot 15 (.pivot 13 (.leaf 91) (.pivot 7 (.leaf 117) (.leaf 33))) (.leaf 114))) (.leaf 31))) (.pivot 13 (.pivot 7 (.leaf 8) (.pivot 8 (.pivot 14 (.leaf 10) (.leaf 31)) (.leaf 1))) (.leaf 49))) (.pivot 8 (.pivot 14 (.pivot 1 (.pivot 9 (.pivot 13 (.leaf 50) (.pivot 7 (.leaf 34) (.leaf 54))) (.pivot 15 (.pivot 13 (.leaf 91) (.pivot 7 (.leaf 98) (.leaf 54))) (.leaf 107))) (.pivot 7 (.pivot 13 (.leaf 12) (.leaf 49)) (.leaf 0))) (.leaf 31)) (.leaf 5))) (.leaf 59)))) (.pivot 9 (.pivot 15 (.pivot 12 (.pivot 2 (.pivot 0 (.pivot 1 (.pivot 8 (.leaf 88) (.pivot 7 (.leaf 89) (.pivot 13 (.leaf 66) (.pivot 14 (.leaf 65) (.leaf 12))))) (.pivot 8 (.leaf 88) (.pivot 14 (.leaf 65) (.pivot 7 (.pivot 13 (.leaf 23) (.leaf 49)) (.leaf 76))))) (.pivot 6 (.leaf 87) (.pivot 1 (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 105) (.leaf 45))) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 96) (.leaf 45))) (.leaf 54))) (.pivot 7 (.pivot 13 (.leaf 23) (.leaf 49)) (.leaf 0))))) (.pivot 14 (.pivot 8 (.leaf 42) (.pivot 7 (.pivot 6 (.leaf 87) (.pivot 0 (.pivot 1 (.leaf 89) (.pivot 13 (.leaf 23) (.leaf 49))) (.leaf 5))) (.pivot 1 (.pivot 13 (.pivot 0 (.leaf 66) (.pivot 6 (.leaf 87) (.leaf 5))) (.leaf 33)) (.leaf 1)))) (.leaf 31))) (.pivot 0 (.pivot 2 (.pivot 1 (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 105) (.pivot 6 (.leaf 104) (.leaf 10)))) (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 14 (.leaf 38) (.pivot 7 (.leaf 0) (.leaf 12)))) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 96) (.leaf 10))) (.leaf 8)))) (.pivot 7 (.pivot 13 (.leaf 23) (.leaf 49)) (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 14 (.leaf 38) (.leaf 76))) (.leaf 64)))) (.pivot 14 (.pivot 8 (.leaf 42) (.pivot 7 (.pivot 13 (.leaf 23) (.pivot 1 (.pivot 6 (.leaf 0) (.leaf 62)) (.leaf 49))) (.pivot 1 (.pivot 13 (.pivot 6 (.leaf 104) (.leaf 62)) (.leaf 33)) (.leaf 1)))) (.leaf 31))) (.leaf 59))) (.leaf 25)) (.pivot 15 (.pivot 12 (.pivot 2 (.pivot 1 (.pivot 0 (.pivot 13 (.leaf 66) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 65) (.leaf 58))) (.leaf 37))) (.pivot 6 (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 78) (.leaf 58))) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.leaf 83) (.leaf 58))) (.leaf 37))) (.leaf 3))) (.pivot 7 (.pivot 13 (.pivot 14 (.pivot 0 (.leaf 65) (.pivot 6 (.leaf 8) (.leaf 3))) (.pivot 8 (.pivot 0 (.leaf 80) (.pivot 6 (.leaf 8) (.leaf 3))) (.leaf 58))) (.leaf 49)) (.leaf 34))) (.pivot 8 (.pivot 14 (.pivot 7 (.pivot 6 (.leaf 10) (.pivot 0 (.pivot 1 (.leaf 84) (.pivot 13 (.leaf 12) (.leaf 49))) (.leaf 3))) (.pivot 1 (.pivot 13 (.pivot 0 (.leaf 66) (.pivot 6 (.leaf 10) (.leaf 3))) (.leaf 37)) (.leaf 34))) (.leaf 31)) (.leaf 2))) (.pivot 0 (.pivot 6 (.pivot 2 (.pivot 1 (.pivot 8 (.leaf 5) (.pivot 14 (.pivot 13 (.leaf 30) (.pivot 7 (.leaf 0) (.leaf 37))) (.leaf 58))) (.pivot 7 (.pivot 13 (.pivot 14 (.leaf 56) (.pivot 8 (.leaf 5) (.leaf 58))) (.leaf 49)) (.leaf 34))) (.pivot 8 (.pivot 1 (.pivot 14 (.pivot 13 (.leaf 55) (.pivot 7 (.leaf 0) (.leaf 37))) (.leaf 31)) (.pivot 13 (.pivot 7 (.pivot 14 (.leaf 12) (.leaf 31)) (.leaf 34)) (.leaf 49))) (.leaf 2))) (.leaf 79)) (.leaf 59))) (.leaf 25)))) 1024 65552 (by decide +kernel)

#print axioms forces_000001
#print axioms forces_002105
#print axioms forces_002386
#print axioms forces_002104
#print axioms forces_002749

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_002103 : MaskForcesClause (m := 20) fixedMasks 1024 16 := by
  exact mask_tree_join 16 forces_002104 forces_002749
theorem forces_003386 : MaskForcesClause (m := 20) fixedMasks 65544 1040 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 1 (.pivot 0 (.pivot 12 (.pivot 6 (.pivot 7 (.leaf 0) (.pivot 14 (.leaf 65) (.pivot 13 (.leaf 66) (.pivot 8 (.leaf 5) (.leaf 12))))) (.pivot 13 (.leaf 66) (.pivot 14 (.leaf 65) (.pivot 15 (.leaf 94) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 9 (.leaf 34) (.leaf 42))) (.pivot 8 (.pivot 9 (.leaf 2) (.leaf 23)) (.leaf 12))))))) (.pivot 6 (.pivot 7 (.leaf 0) (.pivot 8 (.leaf 5) (.pivot 13 (.pivot 15 (.leaf 91) (.pivot 14 (.leaf 30) (.pivot 9 (.leaf 3) (.leaf 42)))) (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 9 (.leaf 3) (.leaf 23))) (.leaf 12))))) (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.pivot 15 (.leaf 91) (.pivot 9 (.leaf 2) (.leaf 87))) (.leaf 10))) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 9 (.leaf 34) (.leaf 87))) (.leaf 10))) (.leaf 8))))) (.pivot 12 (.pivot 6 (.pivot 7 (.pivot 13 (.leaf 8) (.pivot 14 (.leaf 83) (.pivot 15 (.leaf 117) (.pivot 8 (.leaf 1) (.pivot 9 (.leaf 34) (.leaf 42)))))) (.pivot 13 (.pivot 8 (.leaf 78) (.pivot 14 (.leaf 30) (.pivot 15 (.leaf 91) (.pivot 9 (.leaf 69) (.leaf 42))))) (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 9 (.leaf 68) (.leaf 23))) (.pivot 8 (.pivot 15 (.leaf 113) (.pivot 9 (.leaf 2) (.leaf 23))) (.leaf 12))))) (.leaf 6)) (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.pivot 15 (.leaf 91) (.pivot 9 (.leaf 2) (.leaf 93))) (.leaf 86))) (.pivot 7 (.pivot 8 (.leaf 1) (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 9 (.leaf 34) (.leaf 93))) (.leaf 86))) (.leaf 77))))) (.pivot 0 (.pivot 12 (.pivot 14 (.leaf 65) (.pivot 7 (.pivot 13 (.pivot 15 (.leaf 94) (.pivot 8 (.leaf 80) (.pivot 9 (.leaf 61) (.leaf 42)))) (.pivot 8 (.pivot 15 (.leaf 94) (.pivot 9 (.leaf 2) (.leaf 106))) (.leaf 82))) (.leaf 7))) (.pivot 6 (.pivot 7 (.pivot 13 (.pivot 14 (.leaf 56) (.pivot 15 (.leaf 103) (.pivot 8 (.leaf 5) (.pivot 9 (.leaf 3) (.leaf 42))))) (.pivot 8 (.leaf 5) (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 9 (.leaf 3) (.leaf 106))) (.leaf 82)))) (.leaf 7)) (.pivot 13 (.pivot 7 (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 9 (.leaf 22) (.leaf 87))) (.pivot 8 (.pivot 15 (.leaf 43) (.pivot 9 (.leaf 2) (.leaf 87))) (.leaf 10))) (.leaf 7)) (.leaf 9)))) (.pivot 12 (.pivot 6 (.pivot 7 (.pivot 13 (.leaf 8) (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 9 (.leaf 68) (.leaf 106))) (.pivot 8 (.pivot 15 (.leaf 113) (.pivot 9 (.leaf 2) (.leaf 106))) (.leaf 82)))) (.leaf 7)) (.leaf 6)) (.pivot 13 (.pivot 7 (.pivot 14 (.pivot 15 (.leaf 35) (.pivot 9 (.leaf 22) (.leaf 93))) (.pivot 8 (.pivot 15 (.leaf 43) (.pivot 9 (.leaf 2) (.leaf 93))) (.leaf 86))) (.leaf 7)) (.leaf 66))))) (.pivot 1 (.pivot 0 (.pivot 13 (.pivot 12 (.leaf 66) (.pivot 6 (.pivot 15 (.leaf 91) (.pivot 8 (.pivot 14 (.leaf 55) (.pivot 9 (.leaf 3) (.leaf 116))) (.leaf 11))) (.pivot 8 (.pivot 14 (.pivot 15 (.leaf 91) (.pivot 9 (.leaf 50) (.leaf 87))) (.leaf 85)) (.leaf 11)))) (.pivot 7 (.pivot 6 (.leaf 0) (.pivot 8 (.pivot 12 (.pivot 14 (.leaf 84) (.pivot 15 (.leaf 94) (.pivot 9 (.leaf 34) (.leaf 116)))) (.pivot 14 (.pivot 15 (.leaf 98) (.pivot 9 (.leaf 34) (.leaf 87))) (.leaf 85))) (.leaf 11))) (.pivot 14 (.pivot 8 (.pivot 12 (.pivot 15 (.leaf 94) (.pivot 9 (.leaf 63) (.leaf 23))) (.pivot 6 (.pivot 15 (.leaf 110) (.pivot 9 (.leaf 3) (.leaf 23))) (.leaf 8))) (.leaf 11)) (.leaf 13)))) (.pivot 12 (.pivot 6 (.pivot 7 (.pivot 15 (.leaf 117) (.pivot 8 (.pivot 13 (.leaf 8) (.pivot 14 (.leaf 10) (.pivot 9 (.leaf 34) (.leaf 116)))) (.leaf 11))) (.pivot 13 (.pivot 8 (.pivot 9 (.leaf 69) (.pivot 14 (.leaf 10) (.pivot 15 (.leaf 91) (.leaf 116)))) (.leaf 11)) (.pivot 14 (.pivot 8 (.leaf 10) (.leaf 11)) (.leaf 13)))) (.leaf 6)) (.pivot 14 (.pivot 8 (.pivot 13 (.pivot 15 (.leaf 91) (.pivot 9 (.leaf 50) (.leaf 93))) (.pivot 7 (.pivot 15 (.leaf 98) (.pivot 9 (.leaf 34) (.leaf 93))) (.leaf 77))) (.leaf 11)) (.leaf 65)))) (.pivot 7 (.pivot 13 (.pivot 0 (.pivot 8 (.pivot 14 (.leaf 12) (.pivot 12 (.pivot 15 (.leaf 94) (.pivot 9 (.leaf 61) (.leaf 116))) (.pivot 6 (.pivot 15 (.leaf 103) (.pivot 9 (.leaf 3) (.leaf 116))) (.leaf 85)))) (.leaf 11)) (.pivot 8 (.pivot 14 (.leaf 12) (.pivot 12 (.pivot 6 (.leaf 8) (.leaf 6)) (.leaf 65))) (.leaf 11))) (.pivot 8 (.pivot 12 (.pivot 14 (.pivot 0 (.pivot 15 (.leaf 94) (.pivot 9 (.leaf 63) (.leaf 106))) (.pivot 6 (.leaf 10) (.leaf 6))) (.leaf 30)) (.pivot 0 (.pivot 6 (.pivot 14 (.pivot 15 (.leaf 110) (.pivot 9 (.leaf 3) (.leaf 106))) (.leaf 30)) (.leaf 9)) (.leaf 66))) (.leaf 11))) (.leaf 7)))) 65544 1040 (by decide +kernel)
theorem forces_003777 : MaskForcesClause (m := 20) fixedMasks 65536 1048 := by
  exact ColourTree.checkMasks_sound (.pivot 9 (.pivot 15 (.pivot 7 (.pivot 8 (.pivot 13 (.leaf 23) (.pivot 12 (.pivot 6 (.leaf 87) (.pivot 0 (.pivot 1 (.leaf 89) (.pivot 2 (.leaf 88) (.pivot 14 (.leaf 42) (.leaf 30)))) (.leaf 6))) (.pivot 0 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 14 (.leaf 42) (.pivot 6 (.leaf 0) (.leaf 85)))) (.pivot 6 (.pivot 2 (.leaf 5) (.pivot 14 (.leaf 42) (.leaf 30))) (.leaf 9))) (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 14 (.leaf 42) (.leaf 65))) (.leaf 66))))) (.pivot 6 (.pivot 12 (.leaf 87) (.pivot 0 (.pivot 2 (.pivot 14 (.leaf 38) (.pivot 1 (.leaf 0) (.pivot 13 (.leaf 23) (.leaf 82)))) (.leaf 11)) (.pivot 2 (.pivot 14 (.pivot 1 (.leaf 96) (.pivot 13 (.leaf 23) (.leaf 66))) (.leaf 86)) (.leaf 11)))) (.pivot 2 (.pivot 0 (.pivot 12 (.pivot 1 (.leaf 89) (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 65) (.leaf 82)))) (.pivot 13 (.leaf 23) (.pivot 1 (.pivot 14 (.leaf 96) (.leaf 10)) (.leaf 9)))) (.leaf 6)) (.leaf 11)))) (.pivot 1 (.pivot 13 (.pivot 0 (.pivot 2 (.pivot 6 (.leaf 104) (.pivot 12 (.leaf 66) (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 105) (.leaf 10))))) (.pivot 8 (.pivot 6 (.leaf 104) (.pivot 12 (.leaf 66) (.pivot 14 (.leaf 42) (.leaf 85)))) (.leaf 11))) (.pivot 2 (.pivot 8 (.leaf 105) (.pivot 12 (.pivot 6 (.leaf 87) (.leaf 6)) (.pivot 14 (.leaf 30) (.leaf 86)))) (.pivot 8 (.pivot 12 (.pivot 6 (.leaf 87) (.leaf 6)) (.pivot 14 (.leaf 42) (.leaf 65))) (.leaf 11)))) (.pivot 14 (.pivot 12 (.pivot 8 (.leaf 42) (.pivot 2 (.pivot 0 (.leaf 65) (.pivot 6 (.leaf 87) (.leaf 6))) (.leaf 11))) (.pivot 0 (.pivot 8 (.leaf 42) (.pivot 2 (.pivot 6 (.leaf 38) (.leaf 8)) (.leaf 11))) (.leaf 77))) (.pivot 2 (.pivot 12 (.pivot 6 (.leaf 87) (.pivot 0 (.pivot 8 (.leaf 88) (.leaf 12)) (.leaf 6))) (.pivot 0 (.pivot 6 (.pivot 8 (.leaf 5) (.leaf 12)) (.leaf 8)) (.leaf 77))) (.leaf 13)))) (.leaf 7))) (.pivot 12 (.pivot 7 (.pivot 8 (.pivot 6 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 14 (.leaf 10) (.leaf 35))) (.pivot 13 (.leaf 8) (.leaf 91))) (.pivot 0 (.pivot 1 (.pivot 2 (.leaf 1) (.pivot 14 (.leaf 84) (.leaf 35))) (.pivot 13 (.pivot 2 (.leaf 80) (.pivot 14 (.leaf 12) (.leaf 35))) (.leaf 91))) (.leaf 6))) (.pivot 2 (.pivot 14 (.pivot 0 (.leaf 65) (.pivot 6 (.pivot 1 (.leaf 83) (.pivot 13 (.leaf 8) (.leaf 91))) (.leaf 6))) (.leaf 92)) (.leaf 11))) (.pivot 13 (.pivot 1 (.pivot 0 (.leaf 66) (.pivot 2 (.pivot 6 (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 78) (.leaf 92))) (.leaf 6)) (.pivot 8 (.pivot 6 (.pivot 14 (.leaf 10) (.leaf 35)) (.leaf 6)) (.leaf 11)))) (.leaf 7)) (.leaf 41))) (.pivot 0 (.pivot 6 (.pivot 2 (.pivot 1 (.pivot 7 (.leaf 0) (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 5) (.leaf 92))) (.leaf 41))) (.pivot 7 (.pivot 13 (.pivot 14 (.leaf 56) (.pivot 8 (.leaf 5) (.leaf 92))) (.leaf 91)) (.leaf 7))) (.pivot 7 (.pivot 8 (.pivot 14 (.pivot 1 (.leaf 0) (.pivot 13 (.leaf 12) (.leaf 91))) (.leaf 35)) (.leaf 11)) (.pivot 13 (.pivot 8 (.pivot 1 (.pivot 14 (.leaf 55) (.leaf 35)) (.leaf 7)) (.leaf 11)) (.leaf 41)))) (.leaf 111)) (.leaf 94)))) (.leaf 4)) 65536 1048 (by decide +kernel)
theorem forces_003385 : MaskForcesClause (m := 20) fixedMasks 65536 1040 := by
  exact mask_tree_join 3 forces_003386 forces_003777
theorem forces_004044 : MaskForcesClause (m := 20) fixedMasks 0 66576 := by
  exact ColourTree.checkMasks_sound (.pivot 2 (.pivot 3 (.pivot 0 (.pivot 1 (.pivot 12 (.pivot 13 (.leaf 66) (.pivot 14 (.leaf 65) (.pivot 7 (.pivot 8 (.leaf 1) (.leaf 40)) (.leaf 24)))) (.pivot 6 (.pivot 7 (.leaf 0) (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 5) (.leaf 40))) (.leaf 24))) (.leaf 73))) (.pivot 7 (.pivot 13 (.pivot 12 (.pivot 14 (.leaf 65) (.pivot 8 (.leaf 80) (.leaf 40))) (.pivot 6 (.pivot 14 (.leaf 56) (.pivot 8 (.leaf 5) (.leaf 40))) (.leaf 73))) (.leaf 49)) (.leaf 7))) (.pivot 1 (.pivot 12 (.pivot 6 (.pivot 13 (.pivot 14 (.leaf 30) (.pivot 8 (.leaf 78) (.leaf 40))) (.pivot 7 (.pivot 14 (.leaf 83) (.pivot 8 (.leaf 1) (.leaf 40))) (.leaf 24))) (.leaf 6)) (.leaf 59)) (.pivot 7 (.pivot 6 (.pivot 12 (.pivot 13 (.leaf 8) (.leaf 49)) (.leaf 59)) (.leaf 6)) (.leaf 7)))) (.pivot 9 (.pivot 15 (.pivot 0 (.pivot 1 (.pivot 12 (.pivot 13 (.leaf 66) (.pivot 7 (.leaf 89) (.leaf 24))) (.pivot 6 (.pivot 13 (.leaf 104) (.pivot 7 (.leaf 0) (.leaf 24))) (.leaf 73))) (.pivot 7 (.pivot 13 (.leaf 23) (.leaf 49)) (.leaf 7))) (.pivot 12 (.pivot 6 (.leaf 87) (.leaf 6)) (.leaf 59))) (.leaf 25)) (.leaf 4))) (.pivot 8 (.pivot 14 (.pivot 9 (.pivot 7 (.pivot 6 (.pivot 12 (.leaf 10) (.pivot 0 (.pivot 1 (.leaf 0) (.pivot 13 (.leaf 12) (.leaf 49))) (.leaf 59))) (.pivot 0 (.pivot 12 (.pivot 1 (.leaf 84) (.pivot 13 (.leaf 12) (.leaf 49))) (.leaf 73)) (.leaf 6))) (.pivot 1 (.pivot 0 (.pivot 13 (.pivot 3 (.leaf 50) (.pivot 15 (.leaf 42) (.leaf 25))) (.leaf 24)) (.pivot 12 (.pivot 6 (.leaf 10) (.leaf 6)) (.leaf 59))) (.leaf 7))) (.pivot 3 (.pivot 0 (.pivot 1 (.pivot 15 (.pivot 6 (.leaf 110) (.pivot 12 (.leaf 94) (.leaf 73))) (.leaf 44)) (.pivot 7 (.pivot 13 (.leaf 12) (.leaf 49)) (.leaf 7))) (.pivot 12 (.pivot 6 (.leaf 10) (.leaf 6)) (.leaf 59))) (.leaf 4))) (.leaf 31)) (.leaf 11))) 0 66576 (by decide +kernel)

#print axioms forces_002103
#print axioms forces_003386
#print axioms forces_003777
#print axioms forces_003385
#print axioms forces_004044

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_003384 : MaskForcesClause (m := 20) fixedMasks 0 1040 := by
  exact mask_tree_join 16 forces_003385 forces_004044
theorem forces_002102 : MaskForcesClause (m := 20) fixedMasks 0 16 := by
  exact mask_tree_join 10 forces_002103 forces_003384
theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 4 forces_000001 forces_002102

#print axioms forces_003384
#print axioms forces_002102
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1792, 1984, 1984, 1280, 1536, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 264, 336, 352, 513, 514, 516, 520, 656, 672, 1025, 1026, 1028, 1032, 1104, 1120, 1168, 1184]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[257], [258], [260], [264], [513], [514], [516], [520]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨195, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨390, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨780, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨585, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1560, ⟨[(3,8), (4,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨325, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1105, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨1170, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12480, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨13394, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨20800, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1300, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨24960, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨25748, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨79009, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨67112, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨91300, ⟨[(4,6), (5,6), (2,8), (5,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨3624, ⟨[(4,7), (5,7), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨27812, ⟨[(4,7), (5,7), (2,8), (5,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨525864, ⟨[(4,7), (5,7), (3,8), (5,8), (3,9), (4,9)], [264]⟩⟩,
  .edge ⟨550052, ⟨[(4,7), (5,7), (2,8), (5,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨591953, ⟨[(0,8), (4,8), (0,9), (5,9), (4,10), (5,10)], [257]⟩⟩,
  .edge ⟨25228, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨41600, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74880, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨98328, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨26804, ⟨[(4,6), (5,6), (2,8), (4,8), (1,9), (5,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨157844, ⟨[(4,6), (5,6), (2,8), (4,8), (1,9), (5,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨163880, ⟨[(3,8), (5,8), (3,10), (5,10)], [264]⟩⟩,
  .edge ⟨166985, ⟨[(4,7), (5,7), (0,8), (3,8), (0,9), (4,9), (3,10), (5,10)], [257]⟩⟩,
  .edge ⟨24582, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨81940, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2356, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨74132, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨650, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨49164, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨2616, ⟨[(4,6), (5,6), (3,8), (4,8), (3,9), (5,9)], [264]⟩⟩,
  .edge ⟨74392, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [264]⟩⟩,
  .edge ⟨49733, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨83013, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83200, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨42136, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨49920, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨41356, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨99840, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨82257, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨75274, ⟨[(1,8), (3,8), (3,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨133656, ⟨[(4,6), (5,6), (3,8), (4,8), (3,9), (5,9)], [264]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147492, ⟨[(2,8), (5,8), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨73746, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨25354, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨83468, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨66657, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨74819, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨73937, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨24899, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24773, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨139298, ⟨[(1,8), (5,8), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨82712, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [264]⟩⟩,
  .edge ⟨69649, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨592148, ⟨[(2,8), (4,8), (2,9), (5,9), (4,10), (5,10)], [260]⟩⟩,
  .edge ⟨12937, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨69972, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨21257, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨69842, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨20485, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨12291, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨133266, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨21068, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨12874, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨66852, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨70917, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨70787, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨70720, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨75014, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨83078, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨82322, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨13457, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨12614, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨70232, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [264]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12677, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨71177, ⟨[(0,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨25874, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨20678, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨20867, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨21588, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨21777, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨37440, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37637, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨37507, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨14450, ⟨[(4,6), (5,6), (1,8), (4,8), (0,9), (5,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨40970, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨50456, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨38417, ⟨[(0,8), (4,8), (3,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨36873, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨135185, ⟨[(4,6), (5,6), (0,8), (4,8), (0,10), (5,10)], [257]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49798, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨99466, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨49546, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨2226, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨135201, ⟨[(0,8), (5,8), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨3364, ⟨[(4,7), (5,7), (2,8), (5,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨98962, ⟨[(1,8), (4,8), (1,9), (3,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨41161, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41539, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨41734, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨42514, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨98897, ⟨[(0,8), (4,8), (0,9), (3,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨99596, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨99401, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨49481, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨37976, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66722, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨37196, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨99092, ⟨[(2,8), (4,8), (2,9), (3,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨69858, ⟨[(4,6), (5,6), (1,8), (5,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨50708, ⟨[(2,8), (4,8), (3,9), (4,9), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨37066, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Ag2JAM1VACihABBFAAGRAAAWAAIdAAA-AAeTAALHAAAIAARBAAOZAAB2AAQNAAAMAAAUAAXDAAUPAAAOAAWbAABiAAAYAAZfAABYAAdNAAcZAACSAAC8AADcAAuPAAhDAAAOAAnBAAkZAAB2AAmNAAAMAAAUAApbAAAwAAtHAAsfAAAyAABUAABkAA4NAAxBAAAMAAzZAACSAA3DAA2bAABiAAAYAACoABAZAA7BAAB2AA_DAA-bAABiAAAYAAAAAAAUABfHABETAAAIABGfAAAyABMBABJZAAB2ABLNAAAMAACuABSDABPPAAAOABRbAABiAAAuABaZABVNAACSABZbABYPAAAwAAAAAADQABebABdPAAAwAACyAACEAB7BABqDABjPAAAOABlNAAAMABnZAAB2ABpbAABiAAAQABsZAAB2ABuNAAAMAB2bABxPAAAwAB1dAB0RAABQAAACAACmAB6dAB5RAABQAACcAAA8ACNDAB-PAAAOACAbAABiACIZACDNAACSACHdACGRAABQAAAKAABwACMdACLRAABQAACgAACCACZZACQNAACSACYPACTbAAAwACXdACWRAABQAAAKAAA8AAAAAChbACgdACdPAAAwACfRAABQAAACAACCAACEAGuHAClTAAAIAEPfADSZACpBAAC8ACrNAADeAC_FAC2PACvbAABSACxRAAAWACzDAAAOAC1dAABGAABuAC4RAAAWAC6dAABGAC-DAC9bAAC2AAAYAAAAADJDADCPAAAOADEbAAC2ADIdADHRAAC4AAAKAABwADRPADMbAABSADQdADPRAAC4AAAKAAA8AAAAADoPADVbAABSADXDAAAOADnBADgFADbRAAAWADdNAAAMADfdAABGAAAUADiNAAAMADmdADlRAAC4AACcAAA8AACEAD2RADrFAAAWADtdAAC4AD1BADwNAAAMAD0DADzbAAC2AAAQAACmAACCAEGNAD5BAAAMAEBDAD8bAAC2AEAFAD_dAABGAAAYAACgAEFFAEEdAABGAACoAAACAEKDAEJbAAC2AAAQAEOFAENdAABGAAAUAAACAFfPAESDAAAOAE4bAEldAEWFAAAaAEeZAEZBAACaAEbNAAAQAEdRAAAYAAAKAEkNAEhBAAAMAEjRAAAYAACwAACuAEvZAEoBAACaAEuRAErFAAAWAEtNAAAQAABMAABUAE3RAEyFAAAWAE2BAE1NAAAMAACuAACCAABUAFMBAFDFAE8RAAAWAFAZAE_dAACCAABUAFCNAAAMAACuAFLRAFIZAFHdAACsAAA8AFKNAAAMAACuAADSAFWFAFPRAAAWAFVNAFUZAFTdAACqAABUAACEAADQAFeNAFdZAFcdAFbRAAAUAADSAAA8AACEAADQAGJRAF0NAFjFAAAWAFlBAAAMAFtZAFsbAFpDAAASAFrdAAAUAADAAAAuAFzDAFybAFxdAACkAACCAAAuAACyAGIZAF_BAF4FAAAWAF6dAACsAF-DAF9bAACEAAAuAADAAGBFAAAWAGHdAGGDAGFbAACkAAAuAAAAAABMAACuAGtbAGiZAGTBAGODAACEAGSFAGRdAACCAABUAAACAGbDAGWNAAASAGaFAGZdAAA8AABUAAAKAGhFAGgdAGfNAACqAAAAAABUAAACAGsNAGlBAAAMAGrDAGqFAGpdAAA8AABUAACwAACyAACuAAAuAJSFAHnDAGyPAAAOAHMbAG1RAAAWAHBZAG4BAACEAG6NAAASAG8dAAA8AHAfAG_TAADUAAAGAADcAHDdAAA8AHHBAHGNAAAMAAAUAHLfAHKTAADUAAB-AAC8AHWBAHPRAAAWAHVdAHSZAACCAHUNAAAMAAAQAAAYAHYRAAAWAHmdAHhZAHcNAACqAHgfAHfTAADoAAAGAADOAHlfAHkTAADoAAB6AAC8AAAYAIXBAH6ZAHrdAACCAHtRAAAWAH1bAHwPAACaAH0fAHzTAAC6AABEAADEAH5fAH4TAAC6AABkAAC2AH8NAAAMAIMPAIDbAIAdAAAaAICRAAAWAAAUAIFRAAAWAILTAIKdAIJfAADoAAC2AAAUAACKAIWfAIPRAAAWAIVbAIUdAITTAADoAABEAAAUAAAQAADqAI9bAIqPAIbdAAAaAIdRAAAWAIlZAIgNAAAQAIkfAIjTAAAuAAAGAADcAIpfAIoTAAAuAAB-AAC8AI8NAItRAAAWAI1ZAIwdAACqAI0fAIzTAACuAABEAADEAI7dAI6fAI5TAADoAABEAAC8AACoAAAAAJRZAJINAJBRAAAWAJDdAACqAJHfAJGTAACuAABkAAC2AJQfAJLRAAAWAJPdAJOTAADoAAAGAABuAAC2AACEAK0DAJ5BAJmZAJXbAACEAJZPAAAOAJhdAJcRAACsAJgfAJfTAAC6AAAEAABWAJlfAJkTAAC6AAAsAABGAJoNAAAMAJqPAAAOAJ4bAJzdAJuRAACkAJyfAJxTAADUAAAEAADiAJ3fAJ2TAADUAACIAABGAAAQAKhZAKMNAJ9bAAASAJ_PAAAOAKHdAKCRAAAUAKGfAKFTAACuAAAEAABWAKLfAKKTAACuAAAsAABGAKOPAAAOAKYbAKXRAKSdAACkAKWfAKVTAADUAAAGAABGAAAKAKgdAKffAKeRAKdTAABUAAAGAAAKAADOAABwAKzdAKkPAAAOAKsbAKnRAACkAKrfAKqTAADUAAAEAAC8AKyfAKxRAKwTAABUAAB6AACgAAC8AACCALwBALLZALCbAK5PAACaALBRAK8dAACsALAfAK_TAAC6AABEAABGAAACALKdALFRAACsALJfALITAAC6AAAEAAC2AAA8ALNNAAAMALlPALcbALXdALSRAAAYALWfALVTAAAuAAAEAADiALbfALaTAAAuAACIAABGALkRALjdALifALhTAABUAACKAAC2AAA8AACcALvbALudALtfALsRALrTAABUAABEAAACAADqAACmAAAQAMaZAMHNAL-bAL1PAAAQAL9RAL4dAAAUAL8fAL7TAACuAABEAABGAAACAMGdAMBRAAAUAMFfAMETAACuAAAEAAC2AAA8AMZPAMYRAMRbAMMdAAAYAMQfAMPTAAAuAAAGAABGAMXfAMWdAMVTAABUAAAGAAA8AAC2AAAKAAAAAMsNAMrbAMqdAMpfAMkPAMhRAAAYAMjTAAAuAAAEAMoRAMnTAABUAABEAAACAAC8AACCAACEAM0PAMzdAMybAMxRAAAYAAAKAACEAACCAAAAAWxhAQkHAOnTAM6fAAAyANkZAM9BAAB2AM_NAACeANRFANCRAAAEANKDANFbAABiANHPAABEANJdAAA-AAAYANMdAAA-ANQbANPPAABKAAAAAABuANbDANUPAABEANWbAABiANadANZRAAB0AAAKAABwANjRANedAAB0ANibANhPAABKAAAAAAA8AAAKAN8FANnRAAAEANpdAAA-ANzPANsDAABEANubAABKANyBANxNAAAGAAAUAACEAN7NAN2BAAAGAN6DAN5bAABiAAAYAACoAAAUAOODAN_PAABEAOBbAABiAOJdAOERAAB0AOIBAOHNAAAGAAAQAACgAONBAOMNAAAGAAAQAACCAOeBAORNAAAGAOZbAOUPAABKAOYRAOXdAAB0AACmAAACAOddAOcRAAB0AACcAAA8AOmbAOhPAABKAOlRAOkdAAB0AACCAAACAACEAOpfAAAyAPjZAOsBAAB2APAFAOvdAAA-AO_RAO4PAOzDAAACAO1bAABCAO3NAAB8AADQAO-bAO7DAABiAO9NAAB8AAAAAAAuAABUAPMDAPJPAPENAACAAPIRAPHdAACYAABMAAAKAPLbAABiAAAuAPcbAPVNAPQPAAAQAPURAPTdAAAUAADAAAACAPbRAPadAPZPAAAYAAAAAABMAAAKAPidAPhRAPgNAAAUAADQAADSAAA8AP7FAPmdAAA-AP6RAPxPAPqDAAACAPsbAABCAPwBAPvNAAAKAACuAACEAP5NAP0BAAAKAP4DAP3bAABiAAAuAACyAACuAABUAQRBAQQNAQDDAQAPAAAAAQCbAABiAAAuAQLbAQGPAABsAQKRAQJdAABaAADAAAACAQPdAQORAABaAADSAAA8AACuAQbDAQaRAQZdAQWPAACYAQYbAABiAAAuAACCAACwAQjRAQiPAQhbAQgdAAAYAACCAACEAACyAACwATIFARfBAQoZAAB2ARANAQrRAAAKAQtdAAA-AQzDAQwPAAAAAQybAABiAAAYAQ7TAQ2fAADWAQ6bAQ5PAABsAADEAAC2AQ_bAQ-PAABsAABEAABkARKDARDbAABiARJPARGRAAACARIdAAA-AAAUAAAQARWTARNdAAA-ARVRARQfAADkARUbARTPAABCAADqAAC2AAAUARebARdPARadAAA-ARcRAABCAAAUAABEAACKASNDARyPARjRAAACARldAAA-ARtZARoNAACAARsTARrfAADMAADcAAAGARxTARwfAADMAAC8AAB-AR0bAABiASETAR7fAR4RAADkAR6dAAA-AAAYASDNASCZAR_RAAB8ASBdAAA-AAAYAAC8AADOASMZASLNASIRAAB8ASKdAAA-AAAYAAAGAAB6ASzTASgfASRRAADkASTdAAA-ASbZASWNAACuASabASZPAAAuAAAAAABuASfbASePAAAuAACoAACEASybASjdAAA-ASrRASqZASnNAAB8ASpPAABCAAAAAAC8ASxNASwZASvPAAAQAADEAAC8AADcAAC2ATHNAS-ZAS3RAAB8AS5dAAA-AS9bAS8PAAAQAABEAABkATGbATFPATCdAAA-ATERAABCAAB-AABEAACEAAAGAUuBATzDATMZAAB2ATeNATPPAAAAATRbAABiATZdATURAABaATYTATXfAADWAABWAAAEATdTATcfAADWAABGAAAsATqTATnPATifAADMATmRATldAACYAABGAADiATpbAABiAAAQATydATxRATuPAACYATwbAABiAAAQAAAEAACIAUZTAUGfAT3NAADWAT5ZAAB2AUBbAT8PAAAuAUARAT_dAABUAACmAAACAUFdAUERAABUAACcAAA8AUIZAAB2AUYbAURNAUQdAUNRAABaAUPPAABsAAACAABGAUXRAUWdAUVPAAAYAADqAABGAADiAAC2AUtRAUkdAUdZAAB2AUfNAABaAUjbAUiPAAAYAABEAACKAUsbAUnZAAB2AUrNAUqPAABsAABEAACIAAA8AAAEAVsDAVXTAVCfAUzPAADMAU1bAABiAU9dAU4RAABUAU8ZAU7NAACuAAAKAACgAVBZAVANAACuAABwAACCAVWZAVNNAVGPAACAAVIbAABiAVMdAVLRAAAUAABWAABGAVPbAABiAVVPAVURAVTdAACYAABGAAAKAADOAAC8AVrNAViZAVbPAACAAVdbAABiAVhdAVgRAAAUAAAEAAAsAVqRAVpdAVmPAACYAVobAABiAAB6AACCAAAEAAAGAWWTAWDfAV6bAVxPAAAuAV5RAV0dAABUAV4ZAV3NAACuAAAAAACCAAACAWCdAV9RAABUAWBZAWANAACuAAAKAACEAAA8AWVbAWUZAWNNAWMdAWJRAAAUAWLPAAAQAAACAABGAWTRAWSdAWRPAAAYAAAAAABGAAAKAAC8AAC2AWofAWnRAWmPAWhZAWgNAWdbAAAQAWfdAAAUAAA8AAAGAWlbAWkdAAAYAACCAACEAABEAAAEAWwbAWvZAWuNAWtPAAAQAABEAAAGAAC8AAC2AcdPAaITAYhRAXSDAW3HAABEAW5FAAACAXDBAXAZAW9dAACoAW_fAACyAABGAXCNAAAAAACSAXLfAXGdAABUAXKNAXJZAACuAACCAABOAXRNAXQZAXPdAAAUAABGAAC8AADaAX6bAXVdAAAYAXnFAXYHAAAEAXgZAXbBAACgAXdNAAAQAXffAAAuAADaAXmNAXjBAAAKAXlfAAAuAAC8AACSAX1BAXuZAXrHAAB6AXtfAAAuAABGAXyHAXxNAAAGAACSAX0fAAAuAABGAX5NAX4ZAAAQAACCAABOAYUBAYFHAX-FAAAEAYCZAYBdAAB-AAA8AYENAAAGAACSAYTfAYMZAYJFAACwAYLdAABUAAA8AYOdAABUAYSFAYRNAAAKAACSAAA8AAC2AYgNAYfZAYYdAAAUAYeFAYbHAAAEAYdfAACuAAC2AAA8AACEAABqAZdNAY2DAYlHAABEAYvFAYudAYpBAAAAAYrZAACmAYtfAADAAAC8AABQAY1fAYyZAACuAY0BAAAAAACOAADYAZKbAY5ZAAAQAZDFAZCdAY9HAAAsAY_BAABwAZBfAAAuAAC8AABQAZJBAZGHAAAGAZIfAAAuAADYAACOAZcFAZTHAZSdAZPBAAAGAZRZAACIAACEAABQAZbfAZWZAACuAZaBAZZdAABMAABQAACEAAC2AACUAZ1FAZ0dAZpHAZibAAAsAZkDAABEAZoBAZnZAACCAACSAABqAZtBAZsZAACCAACSAZzfAZwDAADAAZybAAAuAABqAADaAABQAaHBAaGZAZ_DAZ6HAABEAZ-LAZ9fAACyAADYAACMAaFbAaCHAAB6AaEfAAAuAADYAACUAACSAAAKAbSHAbRfAa6RAabDAaOFAAACAaUBAaRZAAC8AaTNAAAAAACSAaWdAADEAaaNAaZZAADqAACCAABOAanBAaeZAAC8AamNAahFAAAKAajbAADOAaldAADcAAA8AACSAaxbAaqFAABWAasdAAAYAawNAavZAAAQAACCAABOAa5NAa4ZAa1FAADiAa3dAAAUAAA8AACEAABqAa-FAa9dAABGAABQAbIBAbBZAAC8AbHNAbEDAAAAAbGbAADOAACUAACSAbQNAbPZAbMDAADqAbObAAAQAACUAACOAAAKAABYAcCFAbxBAbgDAbfLAbcZAbZdAACCAbbRAAACAABQAbeNAAAAAACSAAAeAbwbAbvLAbodAblZAACCAbnNAABwAACSAbuRAbrZAACgAbtNAAAKAACSAABQAAAeAABcAcBNAcALAb7DAb6ZAb3dAACmAb5RAAACAABQAACiAb_bAb-ZAAAQAACiAABcAAAeAAAGAccRAcbdAcQNAcHZAAAUAcPLAcMDAcLBAAAAAACiAcObAAAYAABcAAAeAcaBAcZZAcYLAcVDAACoAcXbAAAYAABcAAAeAACSAAAGAABmAAAEAe7DAe6bAdPHAcifAAC2AdOTAc3RAcuNAcnZAACKAcpFAAAEAcrBAAAGActdAABkAACCAcwFAAAEAc0BAczZAACEAACSAc2dAABkAABOAdDZAc6BAACEAc8NAACKAdCFAdBLAdAdAAA8AABQAABoAAAKAdNNAdIFAdHdAAA8AABQAdMLAdLBAAAGAACOAACMAACSAABYAeTTAdmBAdTZAACEAddRAdcNAdXFAAAKAdZdAABuAdbfAADQAABGAACSAdhFAdgdAAA8AABQAdlfAdkNAADQAACSAADYAd4FAdxNAduRAdrZAACcAdtfAADSAAC8AdwdAAA8AABQAd3fAd0RAADSAd2dAAA8AABQAADaAeMNAeFRAeAZAd9dAAAUAd_fAACuAABGAeEdAeDfAABUAAC8AACCAeLLAeKZAeJfAACuAADYAACOAACMAeSRAeRfAeQdAABUAABOAADaAAAKAe5LAemZAeXBAACEAefFAeeNAebRAACcAeddAAA8AABQAAAGAelNAekRAejdAAAUAABmAAAEAAAGAewFAevBAeqdAAA8AeuRAetNAAAKAACSAABQAACiAe4BAe3dAe2NAe1RAABuAAAEAACSAABmAACiAAAeAAAwAg1bAgOHAfvBAfUFAfJZAfCdAACCAfIRAfFTAAAEAfHfAAC8AABYAABQAfTNAfMTAAAGAfORAAAKAfSdAfRfAABGAABYAABQAACSAfuLAfhZAfYfAAC8AfgTAfbjAAC-AffRAfedAAB-AACWAAACAABYAftdAfmTAflNAAAGAACSAfsfAfrNAfqRAADcAAACAACSAABYAACWAADgAgFFAgELAgDZAf6TAf1RAAAEAf5dAf4NAACIAAAAAABQAgCfAf9dAABGAgBRAgANAADiAAAAAABQAABYAACQAADgAgNZAgMNAgLRAgKdAAAUAACWAAACAAAAAACQAg0TAgzfAgkZAgbRAgYBAgVFAACwAgXdAABUAACWAgaNAACuAAAAAgjFAggBAgfdAACCAABQAgiNAACuAAAAAAACAgyBAgxNAgsFAgpRAAAKAgrdAABMAABQAgwRAgvdAABUAACWAAACAACSAACQAADCAABEAAAwA04VAq9hAlSPAi1DAg8bAAAwAhkHAg_TAABEAhBfAADCAhRZAhEBAACQAhGNAACSAhMFAhJRAAACAhLdAACWAABUAhQRAhPdAABQAABMAAAKAhbRAhUFAAACAhYBAhXNAAAAAACuAhadAABQAACCAhfBAheNAAAAAACuAhjFAhidAACWAABUAACwAiEBAhvFAhoZAACQAhqNAAAAAhsRAAACAhudAACWAAAUAhxLAADgAhzZAACQAh9TAh2fAABYAh8dAh5RAABQAh7NAAAAAADiAABGAiDRAiAdAABQAiCNAAAAAACIAAAEAigFAiHLAADgAiVZAiKdAACWAiSTAiNfAABYAiPNAACSAiRRAAACAADcAiUNAACSAAAGAiffAiYTAABYAiejAibRAAACAiddAACWAAB-AAC-AAC8AisZAijNAACSAirTAiqRAindAABQAipfAABYAABGAAAKAAAGAi0dAivRAABQAizTAiyfAABYAAC8AAAEAACCAi3bAAAwAkjHAjgTAi7LAAAeAjPZAjGFAi_BAACiAjBdAABmAjDNAACSAjFRAAAEAABuAjIBAACiAjOdAjLRAABQAjNNAACSAAAKAAA8AjfBAjYFAjTNAAAGAjVRAAAEAjXdAABmAAAUAjaNAAAGAjeRAjddAABQAAA8AACcAACEAkOBAj9FAjqNAjlRAAAKAjnfAADaAjpdAABOAABUAjyRAjtLAACMAjvZAACOAjxfAADYAACuAj4ZAj1dAACCAj3fAAC8AABUAj8dAj7fAABGAACuAAAUAkFNAkAfAADaAkERAkDdAABQAAA8AADSAkJRAkIdAABQAAA8AkNZAkMfAAC8AADSAACcAkiZAkZRAkWFAkTfAADYAkVNAACSAADQAkYdAABQAAA8AkbNAACSAkhFAkgdAkffAABGAADQAABuAAAKAACEAlRfAkmTAABYAk-RAkzZAkqNAACSAkwFAktLAACMAkvBAACOAAAGAkydAABQAAA8Ak9BAk8NAk3FAAAKAk5LAABoAk7dAABQAAA8AACKAACEAlINAlHFAlEBAlDdAABOAABkAlGZAACSAACEAAAEAlQZAlPFAlOBAlNdAACCAABkAAAGAAAEAACKAAC2AnoTAmfHAlwFAlXRAAAEAlZdAABmAllNAlcBAAAGAleZAACSAlgLAAAeAlkDAljbAABcAAAYAACoAlvZAloLAAAeAlsDAlrbAABcAAAYAluBAACiAAAAAAAUAmCBAlzNAAAGAl1LAAAeAl7DAl4bAABcAl6ZAACiAAAQAl9ZAACiAmBdAmARAABQAAACAACmAmUDAmFbAABcAmHLAAAeAmPdAmKRAABQAmOZAmNNAACSAAAKAACgAmTZAmSNAACSAABwAACCAmWLAAAeAmaZAmZNAACSAAAAAmedAmdRAABQAAACAACCAmhfAABYAm5RAm2FAmtBAmmNAAAKAmoZAACOAmsDAmrbAACUAAAQAADqAm1ZAmwNAACSAm0DAmzbAACUAADOAAAAAAC8Am4dAABQAABGAnZDAnOBAnFbAm-NAABqAnAZAACEAnEFAnDdAAA8AAAUAADiAnNFAnMdAnJNAABOAnLZAACCAAAQAAAYAABWAnYZAnRNAACSAnXFAnWbAnVdAAA8AADcAADOAAAKAAC8AnnFAniBAnhdAneNAABOAngZAACCAADqAADEAnmZAnlNAACSAAAAAAC8AAACApQRAoVNAn-FAntBAAAKAnvZAACSAn3DAnybAACUAn2HAn1fAADYAAAuAAB6An9HAn6LAACMAn8fAADYAACyAABEAoAdAABQAoMHAoJBAoEfAADaAoIDAoHbAABqAAAuAADAAoLZAACSAACCAoUbAoTDAoQBAABqAoSZAACSAACCAABEAAAsAo9DAoqbAoZFAACUAojHAocfAAC2AoiZAofBAACEAohdAABQAABMAACuAoldAABQAopBAooZAACEAACIAAAGAo8ZAozFAouBAACOAoyHAoxfAADYAAAuAAAGAo1dAABQAo7HAo6BAo5fAAC8AAAuAABwAAAsAAAQApPHApGFApBfAADYApFZApEBAACOAAAAAACuApIdAABQApOBApNZApMfAAC8AADAAACmAAAAAABEAqgDAp5bApgBApVNAABqApXZAACEApfdApaFAAA8ApeHApdfAAC2AACuAAAEAAAUApwHApjfAAC2AprZApqdApnFAAA8AppNAACSAAAKAABUApvFApudAAA8AABUAACwAp4FAp1ZAp0NAACSAAAGAp3dAAA8AAB-AAAEAqfdAqOFAqBBAp-NAABOAqAZAACCAAAQAqJZAqGHAqFfAABGAAAuAqINAACSAAAGAqNHAqMfAABGAAAuAAB6AqeHAqXZAqSNAACSAqWBAqVfAAC8AAAuAAAKAqdBAqcNAqbfAADaAAAuAAAQAACgAAAEAAAYAq8HAq7FAqyBAqrfAqmNAADaAqoZAAC8AqqdAABGAAAUAqxdAquNAABOAqwZAACCAACuAABUAq2ZAq1NAACSAAAAAq6dAq5fAABGAACyAACoAAACAABEAxLHAuoFAtDBAsGDArdTArMfArFbAAC2ArHZAAC8ArJNAAAGArLPAABEAAAQArORAAAEArQPAABEArWZArTbAACEArVdAACCAAAYArYNAAAGArcbArbdAAA8AAAUAAAQArxfArgbAAC2AriZAAC8ArqNArlRAAAKArndAABGArpPAAAAAAAYArsdAABGArwRArvPAAACAAAQAAAUAr7bAr0dAAA8Ar6RAr3ZAACEAr5NAAAKAACuAABUAsFPAr-RAAACAsEdAsBZAACCAsDNAAAAAACuAABUAAAuAscTAsJNAAAGAsTZAsMRAAAEAsOdAACCAsSPAsRbAAB6AABiAACYAsbPAsabAsXdAAAsAsZRAAAEAAAUAABiAACAAsyfAsfZAAC8AspNAsobAsjPAADOAslRAAAKAsndAABGAACYAABiAsxPAswbAstdAABGAsvRAABWAAAUAABiAACAAtCPAtBbAs6dAs3ZAACCAs5NAABwAACuAtARAs9ZAACgAs_NAAAKAACuAABUAABiAADMAt_DAtaTAtHRAAAEAtRdAtKbAAA8AtQZAtNNAACIAtPPAABEAABsAAB2AtZZAtYNAtVbAACKAtXPAABEAAAYAABaAAB2AtufAttZAtebAAC2AtmNAthRAADiAtjdAABGAtlPAADqAAAYAtodAABGAtsRAtrPAAACAABsAABaAAB2At-NAt9ZAt2bAtzdAAA8At1RAACcAABUAt8PAt5RAAACAt7dAACmAABUAAAuAAB2AADWAunZAuWNAuLTAuEdAACIAuGRAAAEAuKPAuJbAAAQAABiAACYAuPPAuObAAAQAABiAuVfAuSRAADiAuUdAABGAACYAADMAumPAulbAuedAubTAAAsAudfAABGAADWAukRAuhTAAAEAujfAABWAADWAABaAABiAAAAAAB2AwSBAvlDAvATAutNAAAGAu3ZAuwbAACEAuyPAABEAu2dAu1RAAB-AABCAAA-Au_RAu-dAu7bAABkAu9PAABEAAAQAAA-AAB8AvUfAvDbAAC2AvTdAvMRAvHNAADcAvJZAAC8AvLPAADEAAAQAvOZAAC8AvSNAvRPAAAAAABCAAB8AAA-AvkRAvjdAvcZAvZbAACEAvbPAACoAAAuAviNAvfbAABuAvhPAAAAAAAuAACuAAA-AADkAwBPAwAbAvxTAvqZAAB6AvsNAAAGAvwRAvvdAAAYAAA-AAB8Av7fAv0NAADOAv2ZAAC8Av6RAv5dAAAYAAA-AAB8Av_RAv-dAAAYAAA-AADkAABiAwRRAwQdAwJZAwGTAAB-AwIfAAC8AADMAwPNAwMTAAAGAwOfAADcAADMAACAAAA-AAACAxKZAwzNAwqDAwfTAwYbAACKAwaPAABEAwedAwdRAAAUAABCAAA-AwpdAwiRAAAUAwofAwlbAAC2AwnPAADqAABCAADkAAA-AwybAwtPAAAQAwxRAwwdAAAUAAA-AAACAABiAxJRAxIdAxDDAw8TAw5bAABkAw7PAABEAABsAxCfAw_bAAC2AxBPAADEAABsAADWAxHPAxGbAAAYAABiAAAAAAA-AAAKAAB2AzJTAzIfAyPZAx4FAxjBAxaDAxTRAACwAxVPAACyAxXbAACEAxZdAACCAAAYAxcRAACwAxedAACCAxiPAxhbAAAuAABiAACYAxlNAACuAxzDAxsbAxpdAAA8AxrRAADSAABaAxyPAxvRAAACAxxdAADAAABaAABsAx3PAx2bAAAuAABiAAAAAyOdAx7RAABUAyFPAx-NAACuAyEBAyBDAACyAyDbAAAuAABiAAAKAyNDAyMbAyJBAACEAyLNAACuAAAKAABCAAACAAA-AzHBAy0FAypDAyabAyVdAAA8AyXRAADSAyZNAADQAAAUAyiNAydRAAAKAyfdAABMAyhPAAAAAAAYAyoPAylRAAACAyndAADAAAAUAAAQAytPAysbAAAuAABiAyzNAywRAAAKAyydAABMAACYAACAAzGdAy3RAABUAy_PAy6bAAAuAy-DAy9NAAAAAAB8AABiAzFDAzEbAzDNAADQAAB8AABCAAACAAA-AAB2AAAyA03fA0OZAz3FAzmDAzXBAzQbAACEAzWPAzTRAAACAzVdAACCAAB0AABKAzlNAzebAzbdAAA8AzdRAACcAAB0AzkPAzhRAAACAzjdAACmAAB0AABKAAAGAz2PAz1bAzudAzrBAACCAztNAAAQAAAGAz0RAzxBAACgAzzNAAAQAAAGAAB0AABiAABEA0NRA0MdA0DPAz8NAAAUA0CBAz_DAACoA0BbAAAYAABiAAAGA0LDA0KbA0HBAACEA0JNAAAUAAAGAABKAABEAAA-AAAEA02BA01NA0kFA0bDA0URAAAKA0adA0XbAAA8A0ZPAAAAAABKAAB0A0jPA0ibA0fdAABwA0hRAAAKAAB0AABiAABEA00RA0tDA0sdA0pbAABuA0rPAAAAAABKAAA-A0zbA0yPA0xdAAAYAAA-AABEAABiAAAEAACeAAB2AAAyA_MhA7BHA4eFA29DA2CBA1ZZA1INA1BPAAAAA1DdAACCA1FbAACEA1HRAAAKAAAYA1KbAACEA1MdAACCA1OfAAC8A1UPA1RRAAACA1TTAABEAABUA1YRA1XTAAAEAAAuAAAYA1tNA1cPAAAAA1eRAAAKA1mbA1hfAAC2A1jdAAA8A1lTAAAGAABUA1sdA1pfAABGA1rTAAAGAAAuAAAYA13bA1wdAAA8A12RA1zfAAC2A11TAAAEAACuAAAUA2BPA16RAAACA2AdA19fAABGA1_TAABEAACuAAAUAAAQA2oZA2nNA2QPA2HbAAAQA2JdAACmA2LfAADqA2NRAAACA2PTAABEAABUA2abA2TRAACcA2VdAAA8A2XfAAC2A2ZTAACKAABUA2gdA2dfAABGA2fTAACIAAAuA2mRA2jfAADiA2lTAAAEAAAuAAAYAAAMA2ybA2rdAAA8A2xRA2ufAAC2A2wTAAAEAAC6AACsA28PA21RAAACA27dA24fAABGA26TAABEAAC6AACsAACaA35BA3SZA3BdAACCA3RPA3KbA3FfAAC8A3HRAACgA3JTAAB6AABUA3QRA3NfAAC8A3PTAAAEAADUAACkAAAOA3oNA3nPA3ebA3XdAABwA3ZfAADOA3bRAAAKA3dTAAAGAABUA3gRAAAKA3mdA3jfAABGA3lTAAAGAADUAACkAAAOA34bA33PA3wdA3tfAABGA3vTAAAsAACuA32RA3zfAABWA31TAAAEAACuAAAUAAAOAAASA4NZA4MNA4LPA3-bAAAQA4EdA4BfAABGA4DTAACIAADUA4KRA4HfAADiA4JTAAAEAADUAACkAAAOAAAMA4dbA4cPA4VdA4SfAABGA4UTAAAsAAC6A4bRA4YfAABWA4aTAAAEAAC6AACsAAAOAACEA6KDA5bBA42bA4jZAACEA4tNA4mfAAC2A4sRA4pdAABuA4rTAAAGAADoAAAWA41RA40dA4xfAAC2A4zTAABkAACuAACqAAAWA5KPA45NAAAAA5JRA5CZA49dAACoA4_fAAC8A5BTAABEAADoA5IdA5FfAADEA5HTAABEAACuAACqAAAWA5adA5ZRA5SZA5PfAAC8A5RTAAB-AAAuA5YNA5VfAADcA5XTAAAGAAAuAAAQAAAWAAAaA55ZA54NA5pPA5gfAADqA5oRA5jbAAAQA5ldAAAUA5nTAABEAADoAAAWA5zbA5yRA5tTAACKA5vdAAAUA5xfAAC2AADoAAAWA53dA52RAAAUAAAWAAAaAAAMA6JdA6IRA6BbA5-fAAC2A6ATAABkAAC6A6HPA6EfAADEA6GTAABEAAC6AACaAAAWAACCA7APA6nbA6eBA6dRA6QdAAAYA6WZA6TfAAC8A6VTAAB6AADoA6cNA6ZfAADOA6bTAAAGAADoAACqAAAWA6mRA6hdAAAYA6lZA6kNAAAQAAAMAACCAAAWA6_RA60ZA6zdA6wBA6tfAAC8A6vTAAB-AADUA6yNAAAUAAAMAAA8A6-BA69NA68dA65fAADcA67TAAAGAADUAAA8AAASAACEAAAWAAAOA_LTA9ifA8TPA7qRA7HbAAAuA7TZA7KNAACuA7SBA7NDAACyA7PFAACwA7RdAABUAAA8AAAMA7jBA7cDA7XFAAACA7ZdAABUA7bNAAAAAACqA7iNA7fFAAAKA7hdAABUAAA8AAASA7pDA7mFAAACA7odAABUAACCAACEA8ANA7tZAACuA73BA72FA7xdAABMA7zDAAAAA71bAAAuAACkAAAWA7_FA7-dA77DAADAA79bAAAuAACEAACsAAAWA8SFA8RBA8KZA8FDAACyA8HbAAAuA8JdAACCAACkA8MbAAAuA8QDA8PdAADAAAAUAAASAAAMAAAWA9hDA88bA8pBA8gFA8ZNAADQA8bZAACEA8ddAAA8A8fRAADSAAAUA8oRA8jNAADQA8lZAACEA8ndAABUAACqAAAWA8zFA8sRAADSA8wZA8vNAACuAAAMA8ydAAA8AACsA87RA84ZA83NAACuAAAMA86dAABUAACCAAAWA9QdA9HZA9ARAABUA9GFA9DBAACCA9FNAACuAAAMAAAWA9PBA9KRAABUA9OFA9NNAABMAAAQAAAWAACaA9gFA9ZZA9UNAACuA9YBA9XRAACwAAAYAAAMA9fBA9eNA9dRAAAKAAAYAAAQAACaAAAaAAAOA-gZA-LPA9-RA9vNA9sDA9pFAAACA9rdAAAUAABGA9ubAAAQAAC2A99BA92DA9zFAAACA91dAACoAABGA98bA95FAACgA97dAAAYAABGAAC2AAAMA-KFA-JdA-CBAACCA-INA-FDAACmA-HbAAAQAAC2AAAMAAC4AAAWA-fbA-eDA-PBAACEA-XFA-WNA-TdAAA8A-VRAACcAAC4AAAMA-dRA-cNA-bdAAAUAABGAAAMAAAWAAAOAABSA_KBA_JNA-2FA-tDA-mPAAAAA-sbA-pdAAA8A-rRAAAKAAC4AABSA-1PA-0bA-xdAABwA-zRAAAKAAC4AAC2AAAOA_APA-_RA--dA-7DAAAAA-9bAAAYAAC2AABGAAAWA_IbA_HRA_GDA_FdAABuAABGAAAOAAAWAABSAADeAAC8AAAIBAuFBARHA_2BA_lDA_aZA_TbAACEA_VdAACCA_ZPA_YRAAACAABQAAAwA_kNA_dPAAAAA_jbA_gdAAA8A_iRAAAKAABQAAAwAACSA_1PA_0bA_tZA_qdAACCA_sRAACgAABQA_zNA_wdAABwA_yRAAAKAABQAACSAABiAAAOBAIDBAHZBAGNA__bA_8dAAA8A_-RAACcAABQBAFPBACdAACmBAERAAACAABQAAAwAAAMAAB2BAQPBAPNBAOZBANbAAAQAABiAAB2AAAMAAAOBAtTBAsfBAnBBAiDBAbZBAYbAACEBAaPAACyAAAwBAhNBAebAADQBAgPAAAAAAAwAACSBAmPBAlbAAAuAABiAAAOBArZBAqNAACuAAAMAAB2AAAyAAAIBBqRBBpdBBUTBBFPBA8NBA1ZAAAUBA7BBA4DAAAABA6bAAAYAABiAAB2BBEBBBDZBBADAACoBBCbAAAYAABiAACSAAAMBBTDBBOBBBNbBBKHAABkBBMfAABUAAAyAAAwBBSZBBRNAAAUAAAMAAB2AAAOBBoHBBjBBBeDBBdfBBaNAADcBBcZAAC8AACSAABYBBiPBBhbAAAYAABiAAAOBBnZBBmNAAAUAAAMAAB2AAAIAAA-AAAW"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 8), (4, 6, 10), (4, 7, 9), (4, 7, 10), (5, 6, 8), (5, 6, 10), (5, 7, 9), (5, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095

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
      simp only [maskClauses, Array.map_map, Function.comp_def]; rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00095
