module

public import FiniteTopologyR865TenSplitMixed016_013TreeData
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow034

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed016_013
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009389 : ColourForcesClause fixedClauses [14, 15, 1, 2, 18] [0, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 17 (.pivot 19 (.leaf 33) (.pivot 5 (.pivot 21 (.leaf 226) (.pivot 6 (.pivot 4 (.pivot 7 (.leaf 48) (.pivot 20 (.leaf 86) (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 12 (.leaf 15) (.leaf 49)) (.leaf 245)) (.leaf 236)) (.leaf 239)))) (.pivot 20 (.leaf 86) (.pivot 7 (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 12 (.leaf 15) (.leaf 267)) (.leaf 98)) (.leaf 184)) (.leaf 2)) (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 12 (.leaf 15) (.leaf 49)) (.leaf 98)) (.leaf 184)) (.leaf 2))))) (.pivot 10 (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 15) (.leaf 166)) (.leaf 120)) (.leaf 4)) (.leaf 185)))) (.pivot 10 (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 15) (.leaf 124)) (.leaf 253)) (.leaf 183)) (.leaf 235)))) (.pivot 10 (.pivot 5 (.pivot 21 (.leaf 226) (.pivot 19 (.leaf 33) (.pivot 6 (.pivot 4 (.pivot 7 (.pivot 20 (.leaf 86) (.pivot 9 (.pivot 11 (.pivot 12 (.leaf 19) (.leaf 53)) (.leaf 70)) (.leaf 240))) (.leaf 52)) (.leaf 109)) (.leaf 143)))) (.leaf 135)) (.leaf 72))) (.pivot 5 (.pivot 4 (.pivot 21 (.leaf 224) (.pivot 6 (.pivot 7 (.pivot 19 (.leaf 33) (.pivot 17 (.pivot 9 (.pivot 10 (.pivot 11 (.pivot 12 (.leaf 19) (.leaf 68)) (.leaf 71)) (.leaf 249)) (.leaf 17)) (.pivot 10 (.pivot 11 (.pivot 12 (.pivot 9 (.leaf 19) (.leaf 17)) (.leaf 53)) (.leaf 70)) (.leaf 72)))) (.leaf 139)) (.leaf 22))) (.leaf 105)) (.pivot 9 (.pivot 10 (.pivot 12 (.pivot 19 (.leaf 33) (.leaf 252)) (.leaf 68)) (.leaf 235)) (.leaf 17)))) [14, 15, 1, 2, 18] [0, 13, 3, 8] (by decide +kernel)
theorem forces_009512 : ColourForcesClause fixedClauses [15, 1, 2, 18] [14, 0, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 5 (.pivot 4 (.pivot 6 (.pivot 19 (.leaf 33) (.pivot 21 (.leaf 224) (.pivot 7 (.pivot 11 (.pivot 12 (.pivot 9 (.leaf 19) (.leaf 7)) (.leaf 69)) (.leaf 74)) (.pivot 20 (.leaf 86) (.leaf 254))))) (.leaf 29)) (.leaf 16)) (.leaf 126)) (.leaf 255)) [15, 1, 2, 18] [14, 0, 13, 3, 8] (by decide +kernel)
theorem forces_009388 : ColourForcesClause fixedClauses [15, 1, 2, 18] [0, 13, 3, 8] := by
  exact colour_tree_join 14 forces_009389 forces_009512
theorem forces_009535 : ColourForcesClause fixedClauses [1, 2, 18] [15, 0, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 9 (.pivot 12 (.pivot 11 (.pivot 5 (.pivot 19 (.leaf 45) (.pivot 4 (.pivot 6 (.pivot 7 (.leaf 19) (.leaf 50)) (.leaf 188)) (.leaf 110))) (.leaf 121)) (.pivot 4 (.pivot 5 (.pivot 7 (.pivot 19 (.leaf 45) (.pivot 6 (.pivot 21 (.leaf 207) (.pivot 22 (.leaf 93) (.leaf 77))) (.leaf 120))) (.leaf 50)) (.leaf 121)) (.leaf 98))) (.leaf 51)) (.leaf 47)) (.leaf 75)) [1, 2, 18] [15, 0, 13, 3, 8] (by decide +kernel)
theorem forces_009387 : ColourForcesClause fixedClauses [1, 2, 18] [0, 13, 3, 8] := by
  exact colour_tree_join 15 forces_009388 forces_009535
theorem forces_009375 : ColourForcesClause fixedClauses [1, 2, 18] [13, 3, 8] := by
  exact colour_tree_join 0 forces_009376 forces_009387
theorem forces_009572 : ColourForcesClause fixedClauses [15, 10, 9, 0, 2, 18] [1, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 22 (.leaf 180) (.pivot 12 (.pivot 11 (.pivot 20 (.leaf 181) (.pivot 16 (.pivot 17 (.leaf 15) (.pivot 21 (.leaf 80) (.pivot 4 (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 19) (.leaf 52)) (.leaf 143)) (.leaf 135)) (.leaf 109)))) (.pivot 17 (.pivot 19 (.leaf 12) (.pivot 4 (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 19) (.leaf 139)) (.leaf 22)) (.leaf 252)) (.leaf 105))) (.pivot 6 (.pivot 7 (.pivot 4 (.pivot 5 (.leaf 19) (.leaf 135)) (.leaf 105)) (.leaf 52)) (.leaf 22))))) (.pivot 16 (.pivot 17 (.pivot 20 (.leaf 181) (.pivot 19 (.leaf 12) (.pivot 4 (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 48) (.leaf 245)) (.leaf 120)) (.leaf 253)) (.leaf 98)))) (.leaf 70)) (.leaf 71))) (.pivot 16 (.pivot 17 (.pivot 20 (.leaf 181) (.pivot 4 (.pivot 6 (.pivot 5 (.pivot 7 (.leaf 48) (.leaf 49)) (.leaf 124)) (.leaf 166)) (.leaf 267))) (.leaf 53)) (.leaf 68)))) (.pivot 12 (.pivot 11 (.pivot 4 (.pivot 22 (.leaf 102) (.pivot 20 (.leaf 97) (.pivot 6 (.pivot 7 (.pivot 5 (.leaf 19) (.leaf 126)) (.leaf 254)) (.leaf 29)))) (.leaf 16)) (.leaf 74)) (.pivot 5 (.pivot 6 (.pivot 4 (.pivot 22 (.leaf 102) (.pivot 7 (.pivot 11 (.pivot 20 (.leaf 97) (.pivot 21 (.leaf 80) (.leaf 69))) (.leaf 74)) (.leaf 49))) (.leaf 16)) (.leaf 29)) (.leaf 124)))) [15, 10, 9, 0, 2, 18] [1, 13, 3, 8] (by decide +kernel)
theorem forces_009679 : ColourForcesClause fixedClauses [10, 9, 0, 2, 18] [15, 1, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 11 (.pivot 4 (.pivot 5 (.pivot 20 (.leaf 97) (.pivot 7 (.pivot 6 (.leaf 19) (.pivot 19 (.leaf 12) (.leaf 188))) (.leaf 50))) (.leaf 121)) (.leaf 110)) (.pivot 4 (.pivot 7 (.pivot 5 (.pivot 22 (.leaf 192) (.leaf 77)) (.leaf 121)) (.leaf 50)) (.leaf 98))) (.leaf 51)) [10, 9, 0, 2, 18] [15, 1, 13, 3, 8] (by decide +kernel)

#print axioms forces_009389
#print axioms forces_009512
#print axioms forces_009388
#print axioms forces_009535
#print axioms forces_009387
#print axioms forces_009375
#print axioms forces_009572
#print axioms forces_009679
end FiniteTopology.R865TenTargetReplay.SplitMixed016_013
