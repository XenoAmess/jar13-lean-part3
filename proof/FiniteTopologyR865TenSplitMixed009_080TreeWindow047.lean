module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow046

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_013977 : ColourForcesClause fixedClauses [14, 9, 0, 3, 2] [20, 15, 10, 5, 1, 4] := by
  exact colour_tree_join 24 forces_013978 forces_014077
theorem forces_013927 : ColourForcesClause fixedClauses [14, 9, 0, 3, 2] [15, 10, 5, 1, 4] := by
  exact colour_tree_join 20 forces_013928 forces_013977
theorem forces_013869 : ColourForcesClause fixedClauses [14, 9, 0, 3, 2] [10, 5, 1, 4] := by
  exact colour_tree_join 15 forces_013870 forces_013927
theorem forces_014140 : ColourForcesClause fixedClauses [9, 0, 3, 2] [14, 10, 5, 1, 4] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 11 (.pivot 15 (.pivot 12 (.leaf 93) (.pivot 7 (.leaf 68) (.pivot 16 (.pivot 22 (.leaf 268) (.pivot 17 (.leaf 69) (.pivot 21 (.pivot 20 (.pivot 8 (.leaf 28) (.pivot 13 (.leaf 41) (.pivot 18 (.leaf 38) (.pivot 23 (.leaf 42) (.leaf 53))))) (.pivot 8 (.leaf 28) (.pivot 13 (.leaf 387) (.pivot 18 (.leaf 38) (.pivot 23 (.leaf 271) (.leaf 53)))))) (.leaf 159)))) (.leaf 325)))) (.pivot 20 (.pivot 7 (.leaf 275) (.pivot 12 (.leaf 71) (.pivot 16 (.pivot 17 (.leaf 99) (.pivot 22 (.leaf 25) (.pivot 21 (.pivot 8 (.leaf 378) (.pivot 13 (.leaf 41) (.pivot 18 (.leaf 274) (.pivot 23 (.leaf 42) (.leaf 53))))) (.leaf 159)))) (.leaf 325)))) (.pivot 16 (.pivot 21 (.pivot 7 (.pivot 8 (.leaf 2) (.pivot 13 (.leaf 127) (.pivot 18 (.leaf 73) (.pivot 23 (.leaf 128) (.leaf 110))))) (.pivot 12 (.pivot 8 (.leaf 108) (.pivot 13 (.leaf 37) (.pivot 18 (.leaf 109) (.pivot 23 (.leaf 65) (.leaf 110))))) (.pivot 17 (.pivot 22 (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 80) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 67) (.leaf 110))))) (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 115) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 116) (.leaf 110)))))) (.pivot 22 (.pivot 8 (.leaf 141) (.pivot 13 (.leaf 80) (.pivot 18 (.leaf 142) (.pivot 23 (.leaf 67) (.leaf 110))))) (.leaf 10))))) (.leaf 159)) (.leaf 160)))) (.leaf 211)) (.leaf 324)) [9, 0, 3, 2] [14, 10, 5, 1, 4] (by decide +kernel)
theorem forces_013868 : ColourForcesClause fixedClauses [9, 0, 3, 2] [10, 5, 1, 4] := by
  exact colour_tree_join 14 forces_013869 forces_014140
theorem forces_014253 : ColourForcesClause fixedClauses [0, 3, 2] [9, 10, 5, 1, 4] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 6 (.pivot 15 (.pivot 12 (.leaf 93) (.pivot 7 (.leaf 68) (.pivot 21 (.pivot 22 (.leaf 268) (.pivot 16 (.pivot 17 (.leaf 69) (.pivot 20 (.pivot 8 (.leaf 28) (.pivot 13 (.leaf 41) (.pivot 18 (.leaf 38) (.pivot 23 (.leaf 42) (.leaf 53))))) (.pivot 8 (.leaf 28) (.pivot 13 (.leaf 387) (.pivot 18 (.leaf 38) (.pivot 23 (.leaf 271) (.leaf 53))))))) (.leaf 9))) (.leaf 107)))) (.pivot 20 (.pivot 7 (.leaf 275) (.pivot 12 (.leaf 71) (.pivot 21 (.pivot 16 (.pivot 17 (.leaf 99) (.pivot 22 (.leaf 25) (.pivot 8 (.leaf 378) (.pivot 13 (.leaf 41) (.pivot 18 (.leaf 274) (.pivot 23 (.leaf 42) (.leaf 53))))))) (.leaf 9)) (.leaf 107)))) (.pivot 21 (.pivot 16 (.pivot 7 (.pivot 8 (.leaf 2) (.pivot 13 (.leaf 127) (.pivot 18 (.leaf 73) (.pivot 23 (.leaf 128) (.leaf 110))))) (.pivot 12 (.pivot 8 (.leaf 108) (.pivot 13 (.leaf 37) (.pivot 18 (.leaf 109) (.pivot 23 (.leaf 65) (.leaf 110))))) (.pivot 17 (.pivot 22 (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 80) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 67) (.leaf 110))))) (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 115) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 116) (.leaf 110)))))) (.pivot 22 (.pivot 8 (.leaf 141) (.pivot 13 (.leaf 80) (.pivot 18 (.leaf 142) (.pivot 23 (.leaf 67) (.leaf 110))))) (.leaf 10))))) (.leaf 9)) (.leaf 107)))) (.leaf 7)) (.leaf 317)) [0, 3, 2] [9, 10, 5, 1, 4] (by decide +kernel)
theorem forces_013867 : ColourForcesClause fixedClauses [0, 3, 2] [10, 5, 1, 4] := by
  exact colour_tree_join 9 forces_013868 forces_014253
theorem forces_013775 : ColourForcesClause fixedClauses [0, 3, 2] [5, 1, 4] := by
  exact colour_tree_join 10 forces_013776 forces_013867

#print axioms forces_013977
#print axioms forces_013927
#print axioms forces_013869
#print axioms forces_014140
#print axioms forces_013868
#print axioms forces_014253
#print axioms forces_013867
#print axioms forces_013775
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
