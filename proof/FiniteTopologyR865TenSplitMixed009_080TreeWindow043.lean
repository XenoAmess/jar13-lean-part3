module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow042

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012881 : ColourForcesClause fixedClauses [9, 0, 1, 3, 2] [14, 21, 15, 8, 12, 5, 11, 4] := by
  exact ColourTree.check_sound (.pivot 22 (.pivot 10 (.leaf 24) (.pivot 20 (.leaf 25) (.pivot 18 (.pivot 6 (.leaf 132) (.pivot 16 (.leaf 59) (.leaf 8))) (.pivot 6 (.pivot 7 (.leaf 1) (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 110)))) (.pivot 16 (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 110))) (.leaf 8)))))) (.pivot 18 (.pivot 6 (.leaf 132) (.pivot 16 (.leaf 59) (.pivot 7 (.leaf 73) (.pivot 17 (.leaf 76) (.leaf 12))))) (.pivot 6 (.pivot 7 (.leaf 1) (.pivot 17 (.leaf 54) (.pivot 10 (.pivot 13 (.leaf 86) (.pivot 23 (.leaf 40) (.leaf 53))) (.pivot 20 (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.leaf 53))) (.leaf 10))))) (.pivot 16 (.pivot 7 (.leaf 57) (.pivot 17 (.leaf 55) (.pivot 10 (.pivot 13 (.leaf 86) (.pivot 23 (.leaf 40) (.leaf 53))) (.pivot 20 (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.leaf 53))) (.leaf 10))))) (.pivot 10 (.pivot 13 (.leaf 86) (.pivot 23 (.leaf 40) (.leaf 33))) (.pivot 20 (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.leaf 33))) (.leaf 8))))))) [9, 0, 1, 3, 2] [14, 21, 15, 8, 12, 5, 11, 4] (by decide +kernel)
theorem forces_012839 : ColourForcesClause fixedClauses [9, 0, 1, 3, 2] [21, 15, 8, 12, 5, 11, 4] := by
  exact colour_tree_join 14 forces_012840 forces_012881
theorem forces_012966 : ColourForcesClause fixedClauses [0, 1, 3, 2] [9, 21, 15, 8, 12, 5, 11, 4] := by
  exact ColourTree.check_sound (.pivot 22 (.pivot 10 (.leaf 24) (.pivot 20 (.leaf 25) (.pivot 18 (.pivot 6 (.leaf 132) (.pivot 16 (.leaf 59) (.leaf 8))) (.pivot 6 (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 110))) (.pivot 16 (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 110))) (.leaf 8)))))) (.pivot 18 (.pivot 6 (.leaf 132) (.pivot 16 (.leaf 59) (.pivot 7 (.leaf 73) (.pivot 17 (.leaf 76) (.leaf 12))))) (.pivot 6 (.pivot 7 (.leaf 1) (.pivot 17 (.leaf 54) (.pivot 10 (.pivot 13 (.leaf 86) (.pivot 23 (.leaf 40) (.leaf 53))) (.pivot 20 (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.leaf 53))) (.leaf 10))))) (.pivot 16 (.pivot 7 (.leaf 57) (.pivot 17 (.leaf 55) (.pivot 10 (.pivot 13 (.leaf 86) (.pivot 23 (.leaf 40) (.leaf 53))) (.pivot 20 (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.leaf 53))) (.leaf 10))))) (.pivot 10 (.pivot 13 (.leaf 86) (.pivot 23 (.leaf 40) (.leaf 33))) (.pivot 20 (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.leaf 33))) (.leaf 8))))))) [0, 1, 3, 2] [9, 21, 15, 8, 12, 5, 11, 4] (by decide +kernel)
theorem forces_012838 : ColourForcesClause fixedClauses [0, 1, 3, 2] [21, 15, 8, 12, 5, 11, 4] := by
  exact colour_tree_join 9 forces_012839 forces_012966
theorem forces_012804 : ColourForcesClause fixedClauses [0, 1, 3, 2] [15, 8, 12, 5, 11, 4] := by
  exact colour_tree_join 21 forces_012805 forces_012838
theorem forces_012714 : ColourForcesClause fixedClauses [0, 1, 3, 2] [8, 12, 5, 11, 4] := by
  exact colour_tree_join 15 forces_012715 forces_012804
theorem forces_012626 : ColourForcesClause fixedClauses [0, 1, 3, 2] [12, 5, 11, 4] := by
  exact colour_tree_join 8 forces_012627 forces_012714
theorem forces_012510 : ColourForcesClause fixedClauses [0, 1, 3, 2] [5, 11, 4] := by
  exact colour_tree_join 12 forces_012511 forces_012626

#print axioms forces_012881
#print axioms forces_012839
#print axioms forces_012966
#print axioms forces_012838
#print axioms forces_012804
#print axioms forces_012714
#print axioms forces_012626
#print axioms forces_012510
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
