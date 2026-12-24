module

public import FiniteTopologyR865TenSplitMixed016_013TreeData
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow035

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed016_013
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009571 : ColourForcesClause fixedClauses [10, 9, 0, 2, 18] [1, 13, 3, 8] := by
  exact colour_tree_join 15 forces_009572 forces_009679
theorem forces_009704 : ColourForcesClause fixedClauses [9, 0, 2, 18] [10, 1, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 15 (.pivot 17 (.pivot 4 (.pivot 22 (.leaf 102) (.pivot 20 (.leaf 97) (.pivot 16 (.pivot 5 (.pivot 7 (.pivot 6 (.leaf 48) (.pivot 19 (.leaf 12) (.leaf 185))) (.leaf 236)) (.leaf 235)) (.pivot 19 (.leaf 12) (.leaf 249))))) (.leaf 184)) (.leaf 72)) (.leaf 75)) (.leaf 255)) [9, 0, 2, 18] [10, 1, 13, 3, 8] (by decide +kernel)
theorem forces_009570 : ColourForcesClause fixedClauses [9, 0, 2, 18] [1, 13, 3, 8] := by
  exact colour_tree_join 10 forces_009571 forces_009704
theorem forces_009729 : ColourForcesClause fixedClauses [0, 2, 18] [9, 1, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 14 (.pivot 16 (.pivot 17 (.pivot 4 (.pivot 5 (.pivot 22 (.leaf 102) (.pivot 6 (.pivot 7 (.leaf 48) (.pivot 20 (.leaf 97) (.leaf 239))) (.leaf 4))) (.leaf 183)) (.leaf 2)) (.pivot 4 (.pivot 5 (.pivot 6 (.pivot 20 (.leaf 97) (.leaf 240)) (.leaf 4)) (.leaf 135)) (.leaf 2))) (.leaf 17)) (.leaf 7)) (.leaf 47)) [0, 2, 18] [9, 1, 13, 3, 8] (by decide +kernel)
theorem forces_009569 : ColourForcesClause fixedClauses [0, 2, 18] [1, 13, 3, 8] := by
  exact colour_tree_join 9 forces_009570 forces_009729
theorem forces_009758 : ColourForcesClause fixedClauses [2, 18] [0, 1, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 6 (.pivot 7 (.pivot 5 (.pivot 10 (.pivot 12 (.pivot 9 (.pivot 11 (.leaf 19) (.pivot 15 (.pivot 16 (.pivot 14 (.pivot 17 (.leaf 48) (.leaf 70)) (.leaf 74)) (.leaf 71)) (.leaf 122))) (.pivot 17 (.pivot 15 (.pivot 14 (.pivot 16 (.leaf 48) (.leaf 17)) (.leaf 7)) (.leaf 47)) (.leaf 238))) (.pivot 16 (.pivot 14 (.pivot 15 (.pivot 17 (.leaf 48) (.leaf 53)) (.leaf 51)) (.leaf 115)) (.leaf 68))) (.pivot 14 (.pivot 16 (.pivot 15 (.pivot 17 (.leaf 48) (.leaf 72)) (.leaf 75)) (.leaf 248)) (.leaf 31))) (.pivot 9 (.pivot 14 (.pivot 16 (.pivot 15 (.pivot 17 (.pivot 11 (.pivot 10 (.pivot 12 (.leaf 15) (.leaf 124)) (.leaf 235)) (.leaf 266)) (.leaf 135)) (.leaf 121)) (.leaf 137)) (.leaf 126)) (.leaf 26))) (.pivot 9 (.pivot 14 (.pivot 16 (.pivot 15 (.pivot 17 (.pivot 11 (.pivot 10 (.pivot 12 (.leaf 15) (.leaf 49)) (.leaf 236)) (.leaf 54)) (.leaf 52)) (.leaf 50)) (.leaf 136)) (.leaf 134)) (.leaf 237))) (.pivot 14 (.pivot 17 (.pivot 15 (.pivot 16 (.pivot 9 (.pivot 12 (.pivot 10 (.pivot 11 (.leaf 15) (.leaf 120)) (.leaf 247)) (.leaf 145)) (.leaf 4)) (.leaf 22)) (.leaf 142)) (.leaf 141)) (.leaf 29))) (.pivot 15 (.pivot 10 (.pivot 12 (.pivot 9 (.pivot 11 (.pivot 17 (.pivot 16 (.pivot 14 (.leaf 15) (.leaf 16)) (.leaf 105)) (.leaf 113)) (.leaf 98)) (.leaf 2)) (.leaf 144)) (.leaf 184)) (.leaf 23))) [2, 18] [0, 1, 13, 3, 8] (by decide +kernel)
theorem forces_009568 : ColourForcesClause fixedClauses [2, 18] [1, 13, 3, 8] := by
  exact colour_tree_join 0 forces_009569 forces_009758
theorem forces_009374 : ColourForcesClause fixedClauses [2, 18] [13, 3, 8] := by
  exact colour_tree_join 1 forces_009375 forces_009568

#print axioms forces_009571
#print axioms forces_009704
#print axioms forces_009570
#print axioms forces_009729
#print axioms forces_009569
#print axioms forces_009758
#print axioms forces_009568
#print axioms forces_009374
end FiniteTopology.R865TenTargetReplay.SplitMixed016_013
