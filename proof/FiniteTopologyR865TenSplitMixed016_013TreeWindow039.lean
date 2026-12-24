module

public import FiniteTopologyR865TenSplitMixed016_013TreeData
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow037
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow038

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed016_013
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010063 : ColourForcesClause fixedClauses [0] [18, 13, 3, 8] := by
  exact colour_tree_join 1 forces_010064 forces_010079
theorem forces_010428 : ColourForcesClause fixedClauses [19, 4, 9, 14, 2, 1] [0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 22 (.pivot 12 (.pivot 7 (.pivot 5 (.pivot 6 (.pivot 10 (.pivot 11 (.leaf 19) (.pivot 16 (.pivot 15 (.leaf 48) (.pivot 20 (.pivot 21 (.leaf 58) (.leaf 61)) (.leaf 76))) (.leaf 71))) (.pivot 15 (.pivot 16 (.leaf 48) (.pivot 21 (.pivot 20 (.leaf 58) (.leaf 64)) (.leaf 73))) (.leaf 75))) (.pivot 11 (.pivot 16 (.pivot 10 (.pivot 15 (.leaf 15) (.pivot 20 (.pivot 21 (.leaf 18) (.leaf 24)) (.leaf 76))) (.pivot 15 (.pivot 20 (.pivot 21 (.leaf 106) (.leaf 24)) (.leaf 64)) (.leaf 75))) (.leaf 22)) (.leaf 120))) (.pivot 10 (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 15) (.pivot 21 (.pivot 20 (.leaf 18) (.leaf 140)) (.leaf 73))) (.leaf 121)) (.pivot 16 (.pivot 15 (.pivot 21 (.pivot 20 (.leaf 106) (.leaf 140)) (.leaf 61)) (.leaf 121)) (.leaf 71))) (.leaf 235))) (.pivot 15 (.pivot 16 (.pivot 10 (.pivot 21 (.pivot 20 (.leaf 106) (.leaf 146)) (.leaf 150)) (.leaf 236)) (.leaf 139)) (.leaf 50))) (.pivot 7 (.pivot 5 (.pivot 6 (.pivot 15 (.pivot 16 (.leaf 48) (.leaf 68)) (.leaf 51)) (.leaf 166)) (.leaf 124)) (.leaf 49))) (.pivot 12 (.pivot 15 (.pivot 16 (.pivot 10 (.pivot 11 (.leaf 15) (.leaf 88)) (.leaf 62)) (.leaf 117)) (.leaf 118)) (.leaf 66))) (.pivot 22 (.pivot 12 (.pivot 7 (.pivot 6 (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 19) (.leaf 70)) (.leaf 72)) (.leaf 135)) (.leaf 143)) (.leaf 52)) (.leaf 53)) (.leaf 104))) [19, 4, 9, 14, 2, 1] [0, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010543 : ColourForcesClause fixedClauses [4, 9, 14, 2, 1] [19, 0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 12 (.pivot 11 (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 19) (.pivot 16 (.pivot 15 (.pivot 17 (.leaf 15) (.leaf 52)) (.leaf 50)) (.leaf 11))) (.leaf 14)) (.leaf 20)) (.leaf 35)) (.pivot 5 (.pivot 16 (.pivot 6 (.pivot 7 (.pivot 15 (.pivot 17 (.leaf 48) (.leaf 53)) (.leaf 51)) (.leaf 49)) (.leaf 14)) (.leaf 11)) (.leaf 20))) (.leaf 43)) [4, 9, 14, 2, 1] [19, 0, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010427 : ColourForcesClause fixedClauses [4, 9, 14, 2, 1] [0, 18, 13, 3, 8] := by
  exact colour_tree_join 19 forces_010428 forces_010543
theorem forces_010574 : ColourForcesClause fixedClauses [9, 14, 2, 1] [4, 0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 11 (.pivot 12 (.leaf 15) (.pivot 20 (.pivot 21 (.pivot 19 (.pivot 22 (.leaf 106) (.leaf 66)) (.leaf 13)) (.leaf 89)) (.leaf 65))) (.leaf 98)) (.pivot 21 (.pivot 20 (.pivot 11 (.pivot 12 (.pivot 19 (.pivot 22 (.leaf 18) (.leaf 104)) (.leaf 13)) (.leaf 53)) (.leaf 70)) (.leaf 96)) (.leaf 109))) (.leaf 105)) (.leaf 110)) (.leaf 184)) [9, 14, 2, 1] [4, 0, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010426 : ColourForcesClause fixedClauses [9, 14, 2, 1] [0, 18, 13, 3, 8] := by
  exact colour_tree_join 4 forces_010427 forces_010574
theorem forces_010607 : ColourForcesClause fixedClauses [14, 2, 1] [9, 0, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 20 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 106) (.pivot 5 (.pivot 6 (.pivot 4 (.pivot 7 (.leaf 48) (.leaf 125)) (.leaf 2)) (.leaf 4)) (.leaf 147))) (.leaf 95)) (.leaf 169)) (.leaf 91)) (.pivot 5 (.pivot 20 (.pivot 10 (.pivot 21 (.pivot 6 (.pivot 22 (.pivot 4 (.pivot 7 (.pivot 19 (.leaf 58) (.leaf 169)) (.leaf 52)) (.leaf 2)) (.leaf 104)) (.leaf 4)) (.leaf 95)) (.leaf 72)) (.leaf 91)) (.leaf 135))) (.leaf 17)) (.leaf 47)) [14, 2, 1] [9, 0, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010425 : ColourForcesClause fixedClauses [14, 2, 1] [0, 18, 13, 3, 8] := by
  exact colour_tree_join 9 forces_010426 forces_010607

#print axioms forces_010063
#print axioms forces_010428
#print axioms forces_010543
#print axioms forces_010427
#print axioms forces_010574
#print axioms forces_010426
#print axioms forces_010607
#print axioms forces_010425
end FiniteTopology.R865TenTargetReplay.SplitMixed016_013
