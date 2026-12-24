module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow046

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011931 : ColourForcesClause fixedClauses [11, 20, 8, 4, 5] [7, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 21 (.pivot 17 (.pivot 16 (.pivot 15 (.pivot 13 (.pivot 6 (.pivot 10 (.pivot 19 (.leaf 19) (.pivot 18 (.pivot 9 (.pivot 22 (.leaf 20) (.leaf 28)) (.leaf 139)) (.leaf 140))) (.leaf 220)) (.leaf 0)) (.leaf 143)) (.leaf 256)) (.pivot 9 (.pivot 22 (.pivot 18 (.pivot 13 (.leaf 20) (.leaf 143)) (.leaf 140)) (.leaf 265)) (.leaf 25))) (.leaf 134)) (.pivot 16 (.pivot 15 (.pivot 13 (.pivot 10 (.pivot 17 (.pivot 18 (.pivot 6 (.pivot 19 (.pivot 9 (.pivot 22 (.leaf 21) (.leaf 79)) (.leaf 139)) (.leaf 41)) (.leaf 0)) (.leaf 140)) (.leaf 134)) (.leaf 34)) (.leaf 110)) (.leaf 57)) (.leaf 182))) (.leaf 145)) [11, 20, 8, 4, 5] [7, 14, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011841 : ColourForcesClause fixedClauses [11, 20, 8, 4, 5] [14, 0, 2, 1, 3] := by
  exact colour_tree_join 7 forces_011842 forces_011931
theorem forces_011984 : ColourForcesClause fixedClauses [20, 8, 4, 5] [11, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 7 (.pivot 19 (.pivot 6 (.pivot 21 (.pivot 22 (.pivot 12 (.pivot 17 (.pivot 10 (.pivot 15 (.leaf 19) (.pivot 18 (.pivot 13 (.leaf 20) (.leaf 103)) (.leaf 241))) (.leaf 93)) (.pivot 15 (.pivot 10 (.pivot 18 (.pivot 13 (.leaf 21) (.leaf 103)) (.leaf 150)) (.leaf 93)) (.leaf 38))) (.leaf 50)) (.leaf 123)) (.leaf 51)) (.leaf 106)) (.leaf 97)) (.pivot 18 (.pivot 22 (.pivot 13 (.pivot 12 (.pivot 21 (.pivot 17 (.leaf 20) (.leaf 134)) (.leaf 51)) (.leaf 50)) (.leaf 103)) (.leaf 123)) (.leaf 140))) (.leaf 245)) [20, 8, 4, 5] [11, 14, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011840 : ColourForcesClause fixedClauses [20, 8, 4, 5] [14, 0, 2, 1, 3] := by
  exact colour_tree_join 11 forces_011841 forces_011984
theorem forces_012029 : ColourForcesClause fixedClauses [8, 4, 5] [20, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 17 (.pivot 12 (.pivot 21 (.pivot 9 (.pivot 22 (.pivot 13 (.leaf 20) (.leaf 104)) (.leaf 124)) (.pivot 10 (.pivot 15 (.pivot 19 (.pivot 6 (.leaf 19) (.leaf 3)) (.leaf 46)) (.leaf 14)) (.leaf 94))) (.leaf 49)) (.leaf 48)) (.leaf 299)) (.leaf 316)) [8, 4, 5] [20, 14, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011839 : ColourForcesClause fixedClauses [8, 4, 5] [14, 0, 2, 1, 3] := by
  exact colour_tree_join 20 forces_011840 forces_012029
theorem forces_012052 : ColourForcesClause fixedClauses [4, 5] [8, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 18 (.pivot 22 (.pivot 13 (.pivot 10 (.pivot 15 (.pivot 19 (.pivot 6 (.leaf 21) (.leaf 5)) (.pivot 11 (.pivot 16 (.pivot 20 (.pivot 7 (.leaf 15) (.leaf 1)) (.leaf 46)) (.leaf 47)) (.leaf 42))) (.leaf 67)) (.leaf 30)) (.leaf 158)) (.pivot 12 (.pivot 16 (.pivot 11 (.pivot 20 (.pivot 7 (.pivot 10 (.pivot 15 (.pivot 19 (.pivot 6 (.leaf 12) (.leaf 5)) (.leaf 28)) (.leaf 67)) (.leaf 27)) (.leaf 1)) (.leaf 124)) (.leaf 82)) (.leaf 81)) (.leaf 84))) (.leaf 215)) (.leaf 2)) [4, 5] [8, 14, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011838 : ColourForcesClause fixedClauses [4, 5] [14, 0, 2, 1, 3] := by
  exact colour_tree_join 8 forces_011839 forces_012052

#print axioms forces_011931
#print axioms forces_011841
#print axioms forces_011984
#print axioms forces_011840
#print axioms forces_012029
#print axioms forces_011839
#print axioms forces_012052
#print axioms forces_011838
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
