module

public import FiniteTopologyR865TenSplitMixed016_013TreeData
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow039

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed016_013
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010648 : ColourForcesClause fixedClauses [2, 1] [14, 0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 5 (.pivot 6 (.pivot 20 (.pivot 21 (.pivot 15 (.pivot 16 (.pivot 11 (.pivot 4 (.pivot 7 (.pivot 9 (.pivot 12 (.leaf 19) (.pivot 22 (.pivot 19 (.leaf 58) (.leaf 8)) (.leaf 66))) (.leaf 7)) (.pivot 12 (.pivot 9 (.pivot 22 (.pivot 19 (.leaf 18) (.leaf 8)) (.leaf 125)) (.leaf 7)) (.leaf 49))) (.leaf 16)) (.leaf 74)) (.pivot 19 (.pivot 22 (.pivot 4 (.pivot 7 (.leaf 58) (.leaf 139)) (.leaf 16)) (.leaf 117)) (.leaf 8))) (.pivot 11 (.pivot 9 (.pivot 4 (.pivot 7 (.pivot 12 (.leaf 19) (.leaf 51)) (.leaf 50)) (.leaf 16)) (.leaf 7)) (.leaf 74))) (.leaf 132)) (.leaf 131)) (.leaf 29)) (.leaf 126)) (.leaf 255)) [2, 1] [14, 0, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010424 : ColourForcesClause fixedClauses [2, 1] [0, 18, 13, 3, 8] := by
  exact colour_tree_join 14 forces_010425 forces_010648
theorem forces_010703 : ColourForcesClause fixedClauses [1] [2, 0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 17 (.pivot 16 (.pivot 22 (.pivot 21 (.pivot 15 (.pivot 20 (.leaf 106) (.pivot 12 (.pivot 10 (.pivot 11 (.leaf 15) (.leaf 87)) (.leaf 64)) (.leaf 65))) (.pivot 20 (.pivot 7 (.pivot 5 (.pivot 6 (.leaf 58) (.leaf 3)) (.leaf 121)) (.leaf 50)) (.leaf 76))) (.leaf 80)) (.pivot 15 (.pivot 6 (.pivot 7 (.pivot 5 (.leaf 48) (.leaf 147)) (.leaf 125)) (.leaf 3)) (.leaf 118))) (.leaf 10)) (.pivot 7 (.pivot 6 (.pivot 22 (.pivot 5 (.pivot 21 (.pivot 20 (.leaf 58) (.leaf 148)) (.leaf 80)) (.leaf 135)) (.leaf 104)) (.leaf 3)) (.leaf 52))) (.leaf 12)) (.leaf 42)) (.leaf 5)) (.leaf 101)) [1] [2, 0, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010423 : ColourForcesClause fixedClauses [1] [0, 18, 13, 3, 8] := by
  exact colour_tree_join 2 forces_010424 forces_010703
theorem forces_010760 : ColourForcesClause fixedClauses [14, 2] [1, 0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 9 (.pivot 19 (.pivot 16 (.pivot 17 (.pivot 15 (.pivot 6 (.pivot 5 (.pivot 7 (.leaf 48) (.pivot 11 (.pivot 12 (.pivot 10 (.leaf 15) (.leaf 236)) (.leaf 49)) (.leaf 54))) (.pivot 11 (.pivot 12 (.pivot 10 (.leaf 15) (.leaf 235)) (.leaf 124)) (.leaf 266))) (.pivot 12 (.pivot 22 (.pivot 10 (.pivot 11 (.leaf 15) (.leaf 120)) (.leaf 247)) (.leaf 156)) (.leaf 145))) (.pivot 11 (.pivot 12 (.pivot 10 (.pivot 6 (.pivot 5 (.pivot 7 (.leaf 19) (.leaf 50)) (.leaf 121)) (.leaf 142)) (.leaf 75)) (.leaf 51)) (.leaf 122))) (.pivot 6 (.pivot 21 (.pivot 22 (.pivot 20 (.pivot 7 (.pivot 5 (.leaf 58) (.leaf 135)) (.leaf 52)) (.leaf 148)) (.leaf 104)) (.leaf 78)) (.leaf 141))) (.pivot 22 (.pivot 12 (.pivot 17 (.pivot 7 (.pivot 5 (.pivot 6 (.pivot 10 (.pivot 11 (.leaf 19) (.leaf 71)) (.leaf 248)) (.leaf 22)) (.leaf 137)) (.leaf 136)) (.leaf 28)) (.leaf 68)) (.leaf 107))) (.pivot 16 (.pivot 17 (.pivot 15 (.pivot 10 (.pivot 12 (.pivot 11 (.leaf 15) (.leaf 35)) (.leaf 37)) (.leaf 38)) (.leaf 39)) (.leaf 25)) (.leaf 11))) (.pivot 16 (.pivot 15 (.pivot 17 (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 48) (.leaf 237)) (.leaf 4)) (.leaf 26)) (.leaf 238)) (.leaf 47)) (.leaf 17))) (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 20 (.pivot 10 (.pivot 12 (.pivot 9 (.pivot 11 (.leaf 15) (.leaf 98)) (.leaf 2)) (.leaf 144)) (.leaf 184)) (.leaf 96)) (.leaf 113)) (.leaf 105)) (.leaf 23))) [14, 2] [1, 0, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010879 : ColourForcesClause fixedClauses [2] [14, 1, 0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 20 (.pivot 15 (.pivot 5 (.pivot 12 (.pivot 22 (.pivot 21 (.pivot 19 (.pivot 7 (.pivot 6 (.pivot 4 (.leaf 58) (.leaf 16)) (.leaf 29)) (.leaf 134)) (.leaf 8)) (.leaf 132)) (.leaf 116)) (.leaf 115)) (.leaf 126)) (.leaf 32)) (.leaf 131)) (.leaf 31)) [2] [14, 1, 0, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010759 : ColourForcesClause fixedClauses [2] [1, 0, 18, 13, 3, 8] := by
  exact colour_tree_join 14 forces_010760 forces_010879
theorem forces_010902 : ColourForcesClause fixedClauses [] [2, 1, 0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 16 (.pivot 17 (.pivot 22 (.pivot 15 (.pivot 21 (.pivot 20 (.leaf 106) (.leaf 86)) (.leaf 80)) (.leaf 57)) (.leaf 93)) (.leaf 27)) (.leaf 10)) (.leaf 12)) (.leaf 42)) (.leaf 5)) (.leaf 101)) [] [2, 1, 0, 18, 13, 3, 8] (by decide +kernel)

#print axioms forces_010648
#print axioms forces_010424
#print axioms forces_010703
#print axioms forces_010423
#print axioms forces_010760
#print axioms forces_010879
#print axioms forces_010759
#print axioms forces_010902
end FiniteTopology.R865TenTargetReplay.SplitMixed016_013
