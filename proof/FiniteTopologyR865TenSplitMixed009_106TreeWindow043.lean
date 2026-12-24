module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow042

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011072 : ColourForcesClause fixedClauses [16, 7, 20, 11, 4, 0] [6, 14, 5, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.leaf 15) (.pivot 15 (.pivot 19 (.pivot 17 (.pivot 21 (.pivot 8 (.pivot 12 (.leaf 13) (.leaf 142)) (.leaf 158)) (.leaf 110)) (.leaf 117)) (.leaf 61)) (.leaf 8))) (.pivot 8 (.pivot 17 (.pivot 12 (.pivot 21 (.leaf 13) (.leaf 79)) (.leaf 84)) (.leaf 85)) (.leaf 304))) (.pivot 21 (.pivot 17 (.pivot 8 (.pivot 12 (.leaf 13) (.leaf 224)) (.leaf 2)) (.leaf 117)) (.leaf 305))) (.leaf 294)) [16, 7, 20, 11, 4, 0] [6, 14, 5, 2, 1, 3] (by decide +kernel)
theorem forces_010982 : ColourForcesClause fixedClauses [16, 7, 20, 11, 4, 0] [14, 5, 2, 1, 3] := by
  exact colour_tree_join 6 forces_010983 forces_011072
theorem forces_011109 : ColourForcesClause fixedClauses [7, 20, 11, 4, 0] [16, 14, 5, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 22 (.pivot 18 (.pivot 9 (.pivot 8 (.pivot 12 (.pivot 17 (.pivot 21 (.leaf 20) (.leaf 182)) (.leaf 23)) (.leaf 177)) (.leaf 157)) (.leaf 25)) (.leaf 149)) (.leaf 265)) (.leaf 156)) [7, 20, 11, 4, 0] [16, 14, 5, 2, 1, 3] (by decide +kernel)
theorem forces_010981 : ColourForcesClause fixedClauses [7, 20, 11, 4, 0] [14, 5, 2, 1, 3] := by
  exact colour_tree_join 16 forces_010982 forces_011109
theorem forces_011126 : ColourForcesClause fixedClauses [20, 11, 4, 0] [7, 14, 5, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 22 (.pivot 21 (.pivot 12 (.pivot 17 (.pivot 8 (.pivot 18 (.pivot 9 (.pivot 13 (.leaf 20) (.leaf 143)) (.leaf 139)) (.leaf 140)) (.leaf 1)) (.leaf 134)) (.leaf 145)) (.leaf 300)) (.leaf 351)) (.leaf 89)) [20, 11, 4, 0] [7, 14, 5, 2, 1, 3] (by decide +kernel)
theorem forces_010980 : ColourForcesClause fixedClauses [20, 11, 4, 0] [14, 5, 2, 1, 3] := by
  exact colour_tree_join 7 forces_010981 forces_011126
theorem forces_011145 : ColourForcesClause fixedClauses [11, 4, 0] [20, 14, 5, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 18 (.pivot 22 (.pivot 13 (.pivot 17 (.pivot 12 (.pivot 8 (.pivot 21 (.leaf 20) (.leaf 49)) (.leaf 298)) (.leaf 48)) (.leaf 299)) (.leaf 104)) (.leaf 124)) (.leaf 316)) (.leaf 346)) [11, 4, 0] [20, 14, 5, 2, 1, 3] (by decide +kernel)
theorem forces_010979 : ColourForcesClause fixedClauses [11, 4, 0] [14, 5, 2, 1, 3] := by
  exact colour_tree_join 20 forces_010980 forces_011145

#print axioms forces_011072
#print axioms forces_010982
#print axioms forces_011109
#print axioms forces_010981
#print axioms forces_011126
#print axioms forces_010980
#print axioms forces_011145
#print axioms forces_010979
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
