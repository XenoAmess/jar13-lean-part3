module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow040
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow038
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow036
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow032
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow024

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011407 : ColourForcesClause fixedClauses [4] [0, 1, 3, 2] := by
  exact colour_tree_join 11 forces_011408 forces_012059
theorem forces_010761 : ColourForcesClause fixedClauses [4] [1, 3, 2] := by
  exact colour_tree_join 0 forces_010762 forces_011407
theorem forces_009385 : ColourForcesClause fixedClauses [4] [3, 2] := by
  exact colour_tree_join 1 forces_009386 forces_010761
theorem forces_006433 : ColourForcesClause fixedClauses [4] [2] := by
  exact colour_tree_join 3 forces_006434 forces_009385
theorem forces_000001 : ColourForcesClause fixedClauses [4] [] := by
  exact colour_tree_join 2 forces_000002 forces_006433
theorem forces_012232 : ColourForcesClause fixedClauses [6, 11, 0, 1, 3, 2] [4] := by
  exact ColourTree.check_sound (.pivot 7 (.leaf 1) (.pivot 5 (.leaf 0) (.pivot 8 (.leaf 52) (.pivot 15 (.leaf 21) (.pivot 10 (.leaf 47) (.pivot 20 (.leaf 48) (.pivot 17 (.leaf 54) (.pivot 12 (.leaf 103) (.pivot 22 (.leaf 151) (.leaf 10)))))))))) [6, 11, 0, 1, 3, 2] [4] (by decide +kernel)
theorem forces_012252 : ColourForcesClause fixedClauses [7, 11, 0, 1, 3, 2] [6, 4] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 103) (.pivot 5 (.leaf 5) (.pivot 13 (.leaf 133) (.pivot 16 (.leaf 57) (.pivot 9 (.pivot 14 (.leaf 382) (.pivot 22 (.leaf 151) (.pivot 15 (.leaf 68) (.pivot 23 (.leaf 62) (.pivot 8 (.leaf 2) (.pivot 10 (.leaf 47) (.pivot 18 (.leaf 73) (.pivot 20 (.leaf 48) (.leaf 110))))))))) (.pivot 22 (.leaf 151) (.pivot 15 (.leaf 68) (.pivot 23 (.leaf 62) (.pivot 8 (.leaf 2) (.pivot 18 (.leaf 73) (.pivot 10 (.leaf 47) (.pivot 20 (.leaf 48) (.leaf 110))))))))))))) [7, 11, 0, 1, 3, 2] [6, 4] (by decide +kernel)
theorem forces_012293 : ColourForcesClause fixedClauses [11, 0, 1, 3, 2] [7, 6, 4] := by
  exact ColourTree.check_sound (.pivot 13 (.leaf 133) (.pivot 10 (.leaf 47) (.pivot 20 (.leaf 48) (.pivot 9 (.pivot 14 (.pivot 5 (.leaf 254) (.pivot 15 (.leaf 253) (.pivot 8 (.leaf 282) (.pivot 18 (.leaf 384) (.pivot 23 (.leaf 62) (.leaf 110)))))) (.pivot 17 (.pivot 16 (.leaf 55) (.pivot 23 (.leaf 62) (.pivot 5 (.leaf 97) (.pivot 15 (.leaf 69) (.pivot 8 (.leaf 77) (.pivot 18 (.leaf 76) (.leaf 110))))))) (.pivot 23 (.leaf 62) (.pivot 16 (.pivot 5 (.leaf 232) (.pivot 15 (.leaf 46) (.pivot 12 (.leaf 103) (.pivot 22 (.leaf 151) (.leaf 10))))) (.pivot 12 (.leaf 103) (.pivot 22 (.leaf 151) (.pivot 5 (.pivot 8 (.leaf 3) (.pivot 18 (.leaf 85) (.leaf 53))) (.pivot 15 (.pivot 8 (.leaf 28) (.pivot 18 (.leaf 38) (.leaf 53))) (.leaf 10))))))))) (.pivot 17 (.pivot 16 (.leaf 55) (.pivot 23 (.leaf 62) (.pivot 5 (.leaf 97) (.pivot 15 (.leaf 69) (.pivot 8 (.leaf 77) (.pivot 18 (.leaf 76) (.leaf 110))))))) (.pivot 23 (.leaf 62) (.pivot 16 (.pivot 5 (.leaf 232) (.pivot 15 (.leaf 46) (.pivot 12 (.leaf 103) (.pivot 22 (.leaf 151) (.leaf 10))))) (.pivot 12 (.leaf 103) (.pivot 22 (.leaf 151) (.pivot 5 (.pivot 8 (.leaf 3) (.pivot 18 (.leaf 85) (.leaf 53))) (.pivot 15 (.pivot 8 (.leaf 28) (.pivot 18 (.leaf 38) (.leaf 53))) (.leaf 10)))))))))))) [11, 0, 1, 3, 2] [7, 6, 4] (by decide +kernel)

#print axioms forces_011407
#print axioms forces_010761
#print axioms forces_009385
#print axioms forces_006433
#print axioms forces_000001
#print axioms forces_012232
#print axioms forces_012252
#print axioms forces_012293
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
