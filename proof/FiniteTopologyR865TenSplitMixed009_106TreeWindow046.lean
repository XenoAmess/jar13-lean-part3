module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow045

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011703 : ColourForcesClause fixedClauses [20, 8, 14] [11, 5, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 4 (.pivot 7 (.pivot 19 (.pivot 6 (.pivot 21 (.pivot 22 (.pivot 12 (.pivot 17 (.pivot 10 (.pivot 15 (.leaf 19) (.pivot 18 (.pivot 13 (.leaf 20) (.leaf 103)) (.leaf 241))) (.leaf 93)) (.pivot 15 (.pivot 10 (.pivot 18 (.pivot 13 (.leaf 21) (.leaf 103)) (.leaf 150)) (.leaf 93)) (.leaf 38))) (.leaf 50)) (.leaf 123)) (.leaf 51)) (.leaf 106)) (.leaf 97)) (.pivot 18 (.pivot 22 (.pivot 13 (.pivot 12 (.pivot 21 (.pivot 17 (.leaf 20) (.leaf 134)) (.leaf 51)) (.leaf 50)) (.leaf 103)) (.leaf 123)) (.leaf 140))) (.leaf 184)) (.leaf 245)) [20, 8, 14] [11, 5, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011529 : ColourForcesClause fixedClauses [20, 8, 14] [5, 0, 2, 1, 3] := by
  exact colour_tree_join 11 forces_011530 forces_011703
theorem forces_011750 : ColourForcesClause fixedClauses [8, 14] [20, 5, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 18 (.pivot 4 (.pivot 12 (.pivot 21 (.pivot 9 (.pivot 22 (.pivot 13 (.leaf 20) (.leaf 104)) (.leaf 124)) (.pivot 10 (.pivot 15 (.pivot 19 (.pivot 6 (.leaf 19) (.leaf 3)) (.leaf 46)) (.leaf 14)) (.leaf 94))) (.leaf 49)) (.leaf 48)) (.pivot 12 (.pivot 13 (.pivot 10 (.pivot 9 (.pivot 22 (.pivot 21 (.leaf 20) (.leaf 49)) (.leaf 124)) (.leaf 252)) (.leaf 18)) (.leaf 104)) (.leaf 48))) (.leaf 316)) (.leaf 299)) [8, 14] [20, 5, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011528 : ColourForcesClause fixedClauses [8, 14] [5, 0, 2, 1, 3] := by
  exact colour_tree_join 20 forces_011529 forces_011750
theorem forces_011502 : ColourForcesClause fixedClauses [8, 14] [0, 2, 1, 3] := by
  exact colour_tree_join 5 forces_011503 forces_011528
theorem forces_011787 : ColourForcesClause fixedClauses [14] [8, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 10 (.pivot 5 (.pivot 16 (.leaf 83) (.leaf 157)) (.pivot 4 (.pivot 20 (.pivot 16 (.pivot 7 (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 12) (.pivot 13 (.pivot 18 (.pivot 22 (.pivot 9 (.leaf 15) (.leaf 2)) (.leaf 28)) (.leaf 215)) (.leaf 98))) (.leaf 67)) (.leaf 5)) (.leaf 1)) (.leaf 157)) (.pivot 15 (.pivot 6 (.pivot 19 (.pivot 16 (.pivot 7 (.pivot 13 (.pivot 18 (.pivot 22 (.pivot 9 (.leaf 21) (.leaf 2)) (.leaf 124)) (.leaf 215)) (.leaf 104)) (.leaf 1)) (.leaf 157)) (.leaf 46)) (.leaf 5)) (.leaf 67))) (.leaf 45))) (.leaf 30)) (.leaf 174)) [14] [8, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011501 : ColourForcesClause fixedClauses [14] [0, 2, 1, 3] := by
  exact colour_tree_join 8 forces_011502 forces_011787
theorem forces_011842 : ColourForcesClause fixedClauses [7, 11, 20, 8, 4, 5] [14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 21 (.pivot 12 (.pivot 17 (.leaf 13) (.pivot 9 (.pivot 19 (.pivot 6 (.pivot 15 (.pivot 10 (.leaf 12) (.pivot 22 (.pivot 13 (.pivot 18 (.leaf 15) (.leaf 150)) (.leaf 96)) (.leaf 27))) (.leaf 38)) (.leaf 39)) (.leaf 37)) (.leaf 236))) (.pivot 6 (.pivot 10 (.pivot 19 (.pivot 15 (.leaf 12) (.pivot 22 (.pivot 9 (.pivot 18 (.pivot 13 (.leaf 15) (.leaf 142)) (.leaf 241)) (.leaf 14)) (.leaf 84))) (.leaf 40)) (.leaf 33)) (.leaf 53))) (.pivot 19 (.pivot 10 (.pivot 15 (.pivot 6 (.leaf 12) (.pivot 13 (.pivot 17 (.pivot 12 (.pivot 9 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 79)) (.leaf 95)) (.leaf 3)) (.leaf 53)) (.leaf 39)) (.leaf 110))) (.leaf 57)) (.leaf 34)) (.leaf 41))) (.pivot 21 (.pivot 17 (.pivot 6 (.pivot 19 (.pivot 9 (.pivot 22 (.pivot 15 (.pivot 10 (.pivot 12 (.leaf 19) (.pivot 13 (.pivot 18 (.leaf 21) (.leaf 149)) (.leaf 142))) (.pivot 12 (.pivot 13 (.pivot 18 (.leaf 20) (.leaf 149)) (.leaf 96)) (.leaf 33))) (.leaf 17)) (.leaf 265)) (.leaf 25)) (.leaf 302)) (.leaf 16)) (.leaf 23)) (.leaf 182))) [7, 11, 20, 8, 4, 5] [14, 0, 2, 1, 3] (by decide +kernel)

#print axioms forces_011703
#print axioms forces_011529
#print axioms forces_011750
#print axioms forces_011528
#print axioms forces_011502
#print axioms forces_011787
#print axioms forces_011501
#print axioms forces_011842
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
