module

public import FiniteTopologyR865TenSplitMixed016_013TreeData
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow036

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed016_013
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009872 : ColourForcesClause fixedClauses [0, 18] [2, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 1 (.pivot 4 (.pivot 7 (.leaf 168) (.pivot 15 (.leaf 23) (.leaf 50))) (.pivot 10 (.pivot 9 (.leaf 205) (.leaf 2)) (.leaf 184))) (.pivot 5 (.pivot 15 (.pivot 10 (.pivot 6 (.pivot 4 (.pivot 7 (.pivot 12 (.pivot 11 (.pivot 9 (.leaf 19) (.pivot 20 (.pivot 14 (.pivot 16 (.pivot 17 (.leaf 48) (.leaf 27)) (.leaf 17)) (.leaf 7)) (.leaf 173))) (.pivot 17 (.pivot 14 (.pivot 16 (.leaf 48) (.leaf 71)) (.leaf 74)) (.leaf 27))) (.leaf 36)) (.leaf 44)) (.pivot 20 (.pivot 11 (.pivot 12 (.pivot 9 (.pivot 17 (.pivot 16 (.pivot 14 (.leaf 15) (.leaf 16)) (.leaf 105)) (.leaf 27)) (.leaf 2)) (.leaf 36)) (.leaf 98)) (.leaf 195))) (.pivot 12 (.pivot 20 (.pivot 11 (.pivot 17 (.pivot 9 (.pivot 16 (.pivot 14 (.leaf 15) (.leaf 29)) (.leaf 22)) (.leaf 4)) (.leaf 27)) (.leaf 120)) (.pivot 14 (.pivot 9 (.pivot 16 (.pivot 17 (.pivot 11 (.leaf 15) (.leaf 120)) (.leaf 27)) (.leaf 22)) (.leaf 4)) (.leaf 29))) (.leaf 36))) (.leaf 34)) (.leaf 57)) (.leaf 138))) [0, 18] [2, 13, 3, 8] (by decide +kernel)
theorem forces_009955 : ColourForcesClause fixedClauses [18] [0, 2, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 1 (.pivot 4 (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 16 (.pivot 17 (.pivot 15 (.pivot 6 (.pivot 5 (.pivot 7 (.leaf 48) (.pivot 10 (.pivot 11 (.pivot 12 (.leaf 15) (.leaf 49)) (.leaf 87)) (.leaf 236))) (.pivot 10 (.pivot 12 (.pivot 11 (.leaf 15) (.leaf 87)) (.leaf 124)) (.leaf 235))) (.leaf 3)) (.pivot 7 (.pivot 5 (.pivot 6 (.pivot 11 (.pivot 10 (.pivot 12 (.leaf 19) (.leaf 51)) (.leaf 75)) (.leaf 87)) (.leaf 3)) (.leaf 121)) (.leaf 50))) (.pivot 6 (.pivot 7 (.pivot 5 (.pivot 11 (.pivot 10 (.pivot 12 (.leaf 19) (.leaf 53)) (.leaf 72)) (.leaf 70)) (.leaf 135)) (.leaf 52)) (.leaf 3))) (.leaf 10)) (.pivot 5 (.pivot 7 (.pivot 6 (.pivot 10 (.pivot 11 (.pivot 12 (.leaf 19) (.pivot 15 (.pivot 16 (.pivot 17 (.leaf 48) (.leaf 53)) (.leaf 10)) (.leaf 51))) (.leaf 87)) (.leaf 162)) (.leaf 3)) (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 10 (.pivot 11 (.pivot 12 (.leaf 15) (.leaf 49)) (.leaf 87)) (.leaf 162)) (.leaf 52)) (.leaf 10)) (.leaf 50))) (.leaf 223))) (.leaf 42)) (.leaf 5)) (.leaf 101)) (.pivot 4 (.pivot 9 (.pivot 14 (.pivot 16 (.pivot 6 (.pivot 15 (.pivot 17 (.pivot 5 (.pivot 7 (.leaf 48) (.leaf 44)) (.leaf 138)) (.leaf 27)) (.leaf 57)) (.leaf 3)) (.leaf 10)) (.leaf 42)) (.leaf 5)) (.leaf 101))) [18] [0, 2, 13, 3, 8] (by decide +kernel)
theorem forces_009871 : ColourForcesClause fixedClauses [18] [2, 13, 3, 8] := by
  exact colour_tree_join 0 forces_009872 forces_009955
theorem forces_009373 : ColourForcesClause fixedClauses [18] [13, 3, 8] := by
  exact colour_tree_join 2 forces_009374 forces_009871
theorem forces_010064 : ColourForcesClause fixedClauses [1, 0] [18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 15 (.leaf 32) (.pivot 9 (.pivot 4 (.pivot 10 (.leaf 31) (.leaf 75)) (.leaf 110)) (.leaf 47))) (.pivot 10 (.pivot 9 (.leaf 205) (.leaf 7)) (.leaf 255))) [1, 0] [18, 13, 3, 8] (by decide +kernel)
theorem forces_010084 : ColourForcesClause fixedClauses [19, 4, 9, 14, 2, 0] [1, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 22 (.pivot 12 (.pivot 7 (.pivot 5 (.pivot 6 (.pivot 10 (.pivot 11 (.leaf 19) (.pivot 16 (.pivot 15 (.leaf 48) (.pivot 20 (.pivot 21 (.leaf 58) (.leaf 61)) (.leaf 76))) (.leaf 71))) (.pivot 15 (.pivot 16 (.leaf 48) (.pivot 21 (.pivot 20 (.leaf 58) (.leaf 64)) (.leaf 73))) (.leaf 75))) (.pivot 11 (.pivot 16 (.pivot 10 (.pivot 15 (.leaf 15) (.pivot 20 (.pivot 21 (.leaf 18) (.leaf 24)) (.leaf 76))) (.pivot 15 (.pivot 20 (.pivot 21 (.leaf 106) (.leaf 24)) (.leaf 64)) (.leaf 75))) (.leaf 22)) (.leaf 120))) (.pivot 10 (.pivot 11 (.pivot 15 (.pivot 16 (.leaf 15) (.pivot 21 (.pivot 20 (.leaf 18) (.leaf 140)) (.leaf 73))) (.leaf 121)) (.pivot 16 (.pivot 15 (.pivot 21 (.pivot 20 (.leaf 106) (.leaf 140)) (.leaf 61)) (.leaf 121)) (.leaf 71))) (.leaf 235))) (.pivot 15 (.pivot 16 (.pivot 10 (.pivot 21 (.pivot 20 (.leaf 106) (.leaf 146)) (.leaf 150)) (.leaf 236)) (.leaf 139)) (.leaf 50))) (.pivot 7 (.pivot 5 (.pivot 6 (.pivot 15 (.pivot 16 (.leaf 48) (.leaf 68)) (.leaf 51)) (.leaf 166)) (.leaf 124)) (.leaf 49))) (.pivot 12 (.pivot 15 (.pivot 16 (.pivot 10 (.pivot 11 (.leaf 15) (.leaf 88)) (.leaf 62)) (.leaf 117)) (.leaf 118)) (.leaf 66))) (.pivot 22 (.pivot 12 (.pivot 7 (.pivot 6 (.pivot 5 (.pivot 10 (.pivot 11 (.leaf 19) (.leaf 70)) (.leaf 72)) (.leaf 135)) (.leaf 143)) (.leaf 52)) (.leaf 53)) (.leaf 104))) [19, 4, 9, 14, 2, 0] [1, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010199 : ColourForcesClause fixedClauses [4, 9, 14, 2, 0] [19, 1, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 12 (.pivot 11 (.pivot 5 (.pivot 6 (.pivot 7 (.leaf 19) (.pivot 16 (.pivot 15 (.pivot 17 (.leaf 15) (.leaf 52)) (.leaf 50)) (.leaf 11))) (.leaf 14)) (.leaf 20)) (.leaf 35)) (.pivot 5 (.pivot 16 (.pivot 6 (.pivot 7 (.pivot 15 (.pivot 17 (.leaf 48) (.leaf 53)) (.leaf 51)) (.leaf 49)) (.leaf 14)) (.leaf 11)) (.leaf 20))) (.leaf 43)) [4, 9, 14, 2, 0] [19, 1, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010083 : ColourForcesClause fixedClauses [4, 9, 14, 2, 0] [1, 18, 13, 3, 8] := by
  exact colour_tree_join 19 forces_010084 forces_010199

#print axioms forces_009872
#print axioms forces_009955
#print axioms forces_009871
#print axioms forces_009373
#print axioms forces_010064
#print axioms forces_010084
#print axioms forces_010199
#print axioms forces_010083
end FiniteTopology.R865TenTargetReplay.SplitMixed016_013
