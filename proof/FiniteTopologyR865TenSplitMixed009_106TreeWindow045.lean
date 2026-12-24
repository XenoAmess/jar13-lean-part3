module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow044

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011290 : ColourForcesClause fixedClauses [14, 0] [4, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 11 (.pivot 16 (.leaf 83) (.pivot 20 (.pivot 22 (.leaf 163) (.leaf 265)) (.pivot 18 (.pivot 22 (.leaf 163) (.leaf 124)) (.leaf 149)))) (.pivot 9 (.pivot 18 (.pivot 22 (.pivot 13 (.pivot 16 (.leaf 165) (.pivot 17 (.pivot 8 (.pivot 12 (.pivot 21 (.leaf 20) (.leaf 51)) (.leaf 50)) (.leaf 157)) (.leaf 23))) (.leaf 103)) (.leaf 123)) (.pivot 8 (.pivot 20 (.pivot 12 (.leaf 170) (.leaf 50)) (.leaf 316)) (.leaf 174))) (.leaf 245))) (.pivot 11 (.pivot 7 (.pivot 20 (.pivot 16 (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.pivot 12 (.pivot 10 (.pivot 17 (.pivot 8 (.pivot 21 (.leaf 13) (.leaf 79)) (.leaf 45)) (.leaf 85)) (.leaf 91)) (.leaf 63))) (.pivot 8 (.pivot 12 (.pivot 21 (.pivot 17 (.leaf 13) (.leaf 150)) (.pivot 10 (.pivot 17 (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 12) (.leaf 306)) (.leaf 285)) (.leaf 196)) (.leaf 150)) (.leaf 168))) (.leaf 63)) (.leaf 45))) (.leaf 154)) (.leaf 252)) (.pivot 8 (.pivot 9 (.pivot 22 (.pivot 21 (.pivot 18 (.pivot 13 (.pivot 17 (.pivot 12 (.leaf 20) (.leaf 63)) (.leaf 23)) (.leaf 154)) (.leaf 149)) (.leaf 182)) (.leaf 265)) (.leaf 25)) (.leaf 45))) (.pivot 9 (.pivot 18 (.pivot 13 (.pivot 22 (.pivot 12 (.pivot 17 (.pivot 8 (.pivot 21 (.leaf 20) (.leaf 49)) (.leaf 45)) (.leaf 299)) (.leaf 48)) (.leaf 124)) (.leaf 104)) (.leaf 316)) (.leaf 252))) (.leaf 193)) (.leaf 184))) [14, 0] [4, 2, 1, 3] (by decide +kernel)
theorem forces_011405 : ColourForcesClause fixedClauses [0] [14, 4, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.pivot 16 (.pivot 20 (.pivot 7 (.pivot 11 (.leaf 15) (.pivot 21 (.pivot 12 (.pivot 17 (.pivot 8 (.leaf 20) (.leaf 174)) (.leaf 69)) (.leaf 50)) (.leaf 51))) (.pivot 17 (.pivot 12 (.pivot 21 (.pivot 8 (.leaf 20) (.leaf 1)) (.leaf 55)) (.leaf 145)) (.leaf 69))) (.leaf 114)) (.leaf 155)) (.pivot 21 (.pivot 20 (.pivot 7 (.pivot 16 (.pivot 11 (.pivot 12 (.pivot 8 (.pivot 17 (.leaf 13) (.leaf 69)) (.leaf 158)) (.leaf 142)) (.leaf 103)) (.leaf 155)) (.leaf 143)) (.leaf 104)) (.leaf 55))) (.leaf 88)) (.pivot 11 (.pivot 16 (.pivot 20 (.pivot 7 (.pivot 17 (.pivot 12 (.pivot 21 (.pivot 8 (.leaf 13) (.leaf 2)) (.leaf 55)) (.pivot 13 (.pivot 22 (.pivot 15 (.pivot 6 (.pivot 10 (.pivot 19 (.leaf 12) (.leaf 102)) (.leaf 223)) (.leaf 224)) (.leaf 72)) (.leaf 84)) (.leaf 142))) (.leaf 69)) (.leaf 139)) (.leaf 114)) (.leaf 25)) (.leaf 245))) (.leaf 222)) (.pivot 11 (.pivot 7 (.pivot 20 (.pivot 16 (.pivot 18 (.pivot 9 (.pivot 13 (.pivot 22 (.leaf 15) (.leaf 88)) (.leaf 154)) (.leaf 252)) (.leaf 222)) (.leaf 155)) (.leaf 114)) (.leaf 193)) (.leaf 184))) [0] [14, 4, 2, 1, 3] (by decide +kernel)
theorem forces_011289 : ColourForcesClause fixedClauses [0] [4, 2, 1, 3] := by
  exact colour_tree_join 14 forces_011290 forces_011405
theorem forces_010639 : ColourForcesClause fixedClauses [0] [2, 1, 3] := by
  exact colour_tree_join 4 forces_010640 forces_011289
theorem forces_011503 : ColourForcesClause fixedClauses [5, 8, 14] [0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 20 (.pivot 11 (.pivot 16 (.leaf 83) (.pivot 6 (.pivot 15 (.leaf 8) (.leaf 17)) (.leaf 16))) (.pivot 9 (.pivot 7 (.pivot 16 (.leaf 89) (.pivot 19 (.pivot 6 (.leaf 61) (.leaf 16)) (.leaf 97))) (.pivot 15 (.leaf 120) (.leaf 256))) (.leaf 245))) (.pivot 15 (.leaf 120) (.leaf 283))) [5, 8, 14] [0, 2, 1, 3] (by decide +kernel)
theorem forces_011531 : ColourForcesClause fixedClauses [7, 11, 20, 8, 14] [5, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 4 (.pivot 21 (.pivot 12 (.pivot 17 (.leaf 13) (.pivot 9 (.pivot 19 (.pivot 6 (.pivot 15 (.pivot 10 (.leaf 12) (.pivot 22 (.pivot 13 (.pivot 18 (.leaf 15) (.leaf 150)) (.leaf 96)) (.leaf 27))) (.leaf 38)) (.leaf 39)) (.leaf 37)) (.leaf 236))) (.pivot 6 (.pivot 10 (.pivot 19 (.pivot 15 (.leaf 12) (.pivot 22 (.pivot 9 (.pivot 18 (.pivot 13 (.leaf 15) (.leaf 142)) (.leaf 241)) (.leaf 14)) (.leaf 84))) (.leaf 40)) (.leaf 33)) (.leaf 53))) (.pivot 19 (.pivot 10 (.pivot 15 (.pivot 6 (.leaf 12) (.pivot 13 (.pivot 17 (.pivot 12 (.pivot 9 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 79)) (.leaf 95)) (.leaf 3)) (.leaf 53)) (.leaf 39)) (.leaf 110))) (.leaf 57)) (.leaf 34)) (.leaf 41))) (.pivot 6 (.pivot 10 (.pivot 19 (.pivot 15 (.leaf 12) (.pivot 9 (.pivot 21 (.pivot 12 (.pivot 17 (.leaf 13) (.leaf 38)) (.leaf 63)) (.leaf 57)) (.leaf 14))) (.pivot 13 (.pivot 12 (.pivot 17 (.pivot 21 (.leaf 13) (.leaf 41)) (.leaf 37)) (.leaf 40)) (.leaf 98))) (.leaf 18)) (.leaf 6))) (.pivot 6 (.pivot 19 (.pivot 9 (.pivot 22 (.pivot 21 (.pivot 15 (.pivot 10 (.pivot 17 (.pivot 12 (.leaf 19) (.pivot 13 (.pivot 18 (.leaf 21) (.leaf 149)) (.leaf 142))) (.leaf 23)) (.pivot 12 (.pivot 13 (.pivot 17 (.pivot 18 (.leaf 20) (.leaf 149)) (.leaf 23)) (.leaf 96)) (.leaf 33))) (.leaf 17)) (.leaf 182)) (.leaf 265)) (.leaf 25)) (.leaf 302)) (.leaf 16))) [7, 11, 20, 8, 14] [5, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011648 : ColourForcesClause fixedClauses [11, 20, 8, 14] [7, 5, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 12 (.pivot 21 (.pivot 17 (.pivot 16 (.pivot 15 (.pivot 13 (.pivot 6 (.pivot 10 (.pivot 19 (.leaf 19) (.pivot 18 (.pivot 9 (.pivot 22 (.leaf 20) (.leaf 28)) (.leaf 139)) (.leaf 140))) (.leaf 220)) (.leaf 0)) (.leaf 143)) (.leaf 256)) (.pivot 9 (.pivot 22 (.pivot 18 (.pivot 13 (.leaf 20) (.leaf 143)) (.leaf 140)) (.leaf 265)) (.leaf 25))) (.leaf 134)) (.pivot 16 (.pivot 15 (.pivot 13 (.pivot 10 (.pivot 17 (.pivot 18 (.pivot 6 (.pivot 19 (.pivot 9 (.pivot 22 (.leaf 21) (.leaf 79)) (.leaf 139)) (.leaf 41)) (.leaf 0)) (.leaf 140)) (.leaf 134)) (.leaf 34)) (.leaf 110)) (.leaf 57)) (.leaf 182))) (.leaf 145)) (.leaf 193)) [11, 20, 8, 14] [7, 5, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011530 : ColourForcesClause fixedClauses [11, 20, 8, 14] [5, 0, 2, 1, 3] := by
  exact colour_tree_join 7 forces_011531 forces_011648

#print axioms forces_011290
#print axioms forces_011405
#print axioms forces_011289
#print axioms forces_010639
#print axioms forces_011503
#print axioms forces_011531
#print axioms forces_011648
#print axioms forces_011530
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
