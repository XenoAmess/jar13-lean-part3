module

public import FiniteTopologyR865TenSplitMixed028_003TreeData
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow030
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow029

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_003
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008079 : ColourForcesClause fixedClauses [0, 6, 4] [14, 7, 2, 1, 5, 3] := by
  exact colour_tree_join 10 forces_008080 forces_008191
theorem forces_008043 : ColourForcesClause fixedClauses [0, 6, 4] [7, 2, 1, 5, 3] := by
  exact colour_tree_join 14 forces_008044 forces_008079
theorem forces_008013 : ColourForcesClause fixedClauses [0, 6, 4] [2, 1, 5, 3] := by
  exact colour_tree_join 7 forces_008014 forces_008043
theorem forces_008208 : ColourForcesClause fixedClauses [6, 4] [0, 2, 1, 5, 3] := by
  exact ColourTree.check_sound (.leaf 32) [6, 4] [0, 2, 1, 5, 3] (by decide +kernel)
theorem forces_008012 : ColourForcesClause fixedClauses [6, 4] [2, 1, 5, 3] := by
  exact colour_tree_join 0 forces_008013 forces_008208
theorem forces_007646 : ColourForcesClause fixedClauses [6, 4] [1, 5, 3] := by
  exact colour_tree_join 2 forces_007647 forces_008012
theorem forces_007304 : ColourForcesClause fixedClauses [6, 4] [5, 3] := by
  exact colour_tree_join 1 forces_007305 forces_007646
theorem forces_008213 : ColourForcesClause fixedClauses [2, 1, 7, 14, 4] [6, 5, 3] := by
  exact ColourTree.check_sound (.pivot 0 (.pivot 10 (.pivot 18 (.leaf 183) (.pivot 8 (.leaf 3) (.pivot 15 (.leaf 6) (.pivot 11 (.leaf 109) (.pivot 13 (.pivot 17 (.pivot 16 (.leaf 4) (.pivot 9 (.leaf 1) (.pivot 19 (.leaf 168) (.pivot 12 (.leaf 96) (.leaf 68))))) (.leaf 213)) (.leaf 104)))))) (.pivot 8 (.pivot 11 (.pivot 20 (.leaf 30) (.pivot 15 (.leaf 49) (.leaf 25))) (.leaf 263)) (.leaf 17))) (.pivot 10 (.pivot 13 (.pivot 16 (.leaf 4) (.pivot 19 (.leaf 168) (.pivot 12 (.leaf 96) (.pivot 9 (.leaf 1) (.pivot 15 (.leaf 246) (.pivot 18 (.leaf 245) (.pivot 17 (.pivot 20 (.pivot 8 (.leaf 103) (.pivot 11 (.leaf 107) (.leaf 68))) (.leaf 199)) (.leaf 267)))))))) (.pivot 17 (.pivot 16 (.leaf 4) (.pivot 9 (.leaf 1) (.pivot 12 (.leaf 186) (.pivot 8 (.leaf 103) (.leaf 198))))) (.pivot 20 (.pivot 16 (.leaf 4) (.pivot 8 (.pivot 12 (.leaf 113) (.pivot 15 (.leaf 49) (.leaf 278))) (.leaf 198))) (.pivot 15 (.leaf 246) (.leaf 275))))) (.pivot 13 (.pivot 17 (.pivot 9 (.leaf 52) (.pivot 19 (.leaf 168) (.pivot 12 (.leaf 96) (.pivot 11 (.pivot 18 (.leaf 75) (.leaf 23)) (.leaf 18))))) (.pivot 20 (.pivot 12 (.leaf 96) (.pivot 11 (.leaf 107) (.leaf 263))) (.pivot 18 (.leaf 245) (.leaf 199)))) (.pivot 17 (.pivot 8 (.leaf 103) (.leaf 17)) (.pivot 8 (.pivot 20 (.pivot 11 (.leaf 107) (.leaf 104)) (.pivot 15 (.leaf 49) (.leaf 25))) (.leaf 17)))))) [2, 1, 7, 14, 4] [6, 5, 3] (by decide +kernel)

#print axioms forces_008079
#print axioms forces_008043
#print axioms forces_008013
#print axioms forces_008208
#print axioms forces_008012
#print axioms forces_007646
#print axioms forces_007304
#print axioms forces_008213
end FiniteTopology.R865TenTargetReplay.SplitMixed028_003
