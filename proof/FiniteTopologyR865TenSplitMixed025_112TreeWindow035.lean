module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow034
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow032

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008025 : ColourForcesClause fixedClauses [2, 6, 3] [1, 0, 4, 5] := by
  exact colour_tree_join 7 forces_008026 forces_008173
theorem forces_008296 : ColourForcesClause fixedClauses [6, 3] [2, 1, 0, 4, 5] := by
  exact ColourTree.check_sound (.leaf 92) [6, 3] [2, 1, 0, 4, 5] (by decide +kernel)
theorem forces_008024 : ColourForcesClause fixedClauses [6, 3] [1, 0, 4, 5] := by
  exact colour_tree_join 2 forces_008025 forces_008296
theorem forces_007436 : ColourForcesClause fixedClauses [6, 3] [0, 4, 5] := by
  exact colour_tree_join 1 forces_007437 forces_008024
theorem forces_006682 : ColourForcesClause fixedClauses [6, 3] [4, 5] := by
  exact colour_tree_join 0 forces_006683 forces_007436
theorem forces_008301 : ColourForcesClause fixedClauses [2, 12, 0, 1, 3] [6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 13 (.leaf 212) (.pivot 8 (.pivot 7 (.leaf 0) (.pivot 11 (.leaf 20) (.pivot 10 (.pivot 14 (.pivot 9 (.leaf 1) (.pivot 20 (.pivot 17 (.leaf 145) (.pivot 21 (.leaf 87) (.pivot 16 (.pivot 22 (.pivot 15 (.leaf 8) (.pivot 18 (.leaf 56) (.leaf 70))) (.leaf 54)) (.leaf 11)))) (.leaf 37))) (.leaf 53)) (.leaf 104)))) (.pivot 10 (.pivot 14 (.pivot 7 (.leaf 24) (.leaf 303)) (.leaf 53)) (.leaf 15)))) [2, 12, 0, 1, 3] [6, 4, 5] (by decide +kernel)
theorem forces_008338 : ColourForcesClause fixedClauses [22, 10, 12, 0, 1, 3] [2, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.leaf 82) (.pivot 11 (.leaf 20) (.pivot 14 (.pivot 15 (.leaf 25) (.pivot 18 (.pivot 16 (.pivot 19 (.leaf 21) (.pivot 8 (.pivot 20 (.leaf 56) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 90)) (.leaf 258)) (.leaf 37)) (.leaf 264))) (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 77)) (.leaf 14)) (.leaf 303)) (.leaf 9)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 77)) (.leaf 14)) (.leaf 37)) (.leaf 9))))) (.pivot 8 (.pivot 19 (.leaf 21) (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 262)) (.leaf 127)) (.leaf 263)) (.leaf 11)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 90)) (.leaf 127)) (.leaf 37)) (.leaf 11)))) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 77)) (.leaf 14)) (.leaf 263)) (.leaf 9)))) (.pivot 20 (.pivot 8 (.pivot 19 (.leaf 21) (.pivot 16 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 108)) (.leaf 70)) (.leaf 107)) (.leaf 106)) (.leaf 118))) (.leaf 198)) (.leaf 257)))) (.pivot 16 (.pivot 20 (.pivot 15 (.leaf 10) (.pivot 8 (.pivot 19 (.leaf 21) (.pivot 18 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 69)) (.leaf 319)) (.leaf 53)) (.leaf 235)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 69)) (.leaf 70)) (.leaf 53)) (.leaf 106)))) (.leaf 79))) (.leaf 137)) (.leaf 318))))) [22, 10, 12, 0, 1, 3] [2, 6, 4, 5] (by decide +kernel)
theorem forces_008457 : ColourForcesClause fixedClauses [10, 12, 0, 1, 3] [22, 2, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 20 (.pivot 8 (.pivot 16 (.pivot 7 (.leaf 0) (.pivot 11 (.leaf 20) (.pivot 15 (.leaf 8) (.pivot 19 (.leaf 21) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 100)) (.leaf 111)) (.leaf 54)) (.leaf 110)))))) (.leaf 121)) (.pivot 11 (.leaf 20) (.pivot 7 (.pivot 16 (.leaf 81) (.leaf 121)) (.leaf 317)))) (.leaf 97)) [10, 12, 0, 1, 3] [22, 2, 6, 4, 5] (by decide +kernel)

#print axioms forces_008025
#print axioms forces_008296
#print axioms forces_008024
#print axioms forces_007436
#print axioms forces_006682
#print axioms forces_008301
#print axioms forces_008338
#print axioms forces_008457
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
