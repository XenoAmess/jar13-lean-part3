module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow038

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009132 : ColourForcesClause fixedClauses [14, 10, 13, 0, 2, 3] [1, 6, 4, 5] := by
  exact colour_tree_join 9 forces_009133 forces_009218
theorem forces_009259 : ColourForcesClause fixedClauses [10, 13, 0, 2, 3] [14, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 8 (.pivot 21 (.pivot 7 (.leaf 180) (.pivot 11 (.leaf 102) (.pivot 9 (.pivot 15 (.leaf 6) (.pivot 17 (.pivot 19 (.leaf 173) (.pivot 16 (.pivot 20 (.leaf 67) (.leaf 137)) (.leaf 318))) (.leaf 319))) (.leaf 235)))) (.leaf 69)) (.pivot 11 (.leaf 102) (.pivot 7 (.pivot 9 (.leaf 3) (.leaf 9)) (.pivot 9 (.pivot 17 (.pivot 15 (.leaf 6) (.leaf 79)) (.leaf 14)) (.leaf 9))))) (.leaf 129)) [10, 13, 0, 2, 3] [14, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009131 : ColourForcesClause fixedClauses [10, 13, 0, 2, 3] [1, 6, 4, 5] := by
  exact colour_tree_join 14 forces_009132 forces_009259
theorem forces_009294 : ColourForcesClause fixedClauses [13, 0, 2, 3] [10, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 8 (.pivot 9 (.pivot 17 (.pivot 7 (.leaf 3) (.pivot 11 (.leaf 102) (.pivot 21 (.pivot 15 (.leaf 6) (.pivot 19 (.leaf 173) (.pivot 16 (.pivot 20 (.leaf 67) (.leaf 259)) (.leaf 115)))) (.leaf 105)))) (.leaf 109)) (.leaf 101)) (.leaf 15)) (.pivot 9 (.pivot 17 (.pivot 21 (.pivot 7 (.leaf 3) (.leaf 246)) (.leaf 89)) (.leaf 109)) (.leaf 101))) [13, 0, 2, 3] [10, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009130 : ColourForcesClause fixedClauses [13, 0, 2, 3] [1, 6, 4, 5] := by
  exact colour_tree_join 10 forces_009131 forces_009294
theorem forces_009326 : ColourForcesClause fixedClauses [9, 0, 2, 3] [13, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 8 (.pivot 11 (.leaf 308) (.pivot 7 (.leaf 3) (.pivot 16 (.pivot 20 (.pivot 17 (.pivot 21 (.pivot 19 (.leaf 179) (.pivot 15 (.leaf 6) (.pivot 10 (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.leaf 107)) (.leaf 53)) (.leaf 104)))) (.pivot 10 (.pivot 14 (.pivot 19 (.leaf 215) (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.leaf 107))) (.leaf 53)) (.leaf 104))) (.pivot 21 (.pivot 10 (.pivot 14 (.pivot 15 (.leaf 6) (.pivot 19 (.leaf 179) (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.leaf 70)))) (.leaf 53)) (.leaf 104)) (.pivot 10 (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.leaf 70)) (.leaf 53)) (.leaf 104)))) (.leaf 37)) (.leaf 263)))) (.pivot 7 (.leaf 3) (.leaf 303))) (.leaf 38)) [9, 0, 2, 3] [13, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009389 : ColourForcesClause fixedClauses [0, 2, 3] [9, 13, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 8 (.pivot 20 (.pivot 16 (.pivot 17 (.pivot 21 (.pivot 7 (.leaf 12) (.pivot 11 (.leaf 103) (.pivot 10 (.pivot 14 (.pivot 15 (.leaf 13) (.pivot 19 (.leaf 179) (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.leaf 106)))) (.leaf 53)) (.leaf 101)))) (.pivot 11 (.leaf 388) (.pivot 7 (.leaf 12) (.pivot 10 (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.leaf 106)) (.leaf 53)) (.leaf 101))))) (.pivot 21 (.pivot 7 (.leaf 180) (.pivot 11 (.leaf 103) (.pivot 10 (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.leaf 70)) (.leaf 53)) (.leaf 101)))) (.pivot 10 (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.leaf 70)) (.leaf 53)) (.leaf 101)))) (.leaf 11)) (.leaf 37)) (.leaf 9)) (.leaf 38)) [0, 2, 3] [9, 13, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009325 : ColourForcesClause fixedClauses [0, 2, 3] [13, 1, 6, 4, 5] := by
  exact colour_tree_join 9 forces_009326 forces_009389

#print axioms forces_009132
#print axioms forces_009259
#print axioms forces_009131
#print axioms forces_009294
#print axioms forces_009130
#print axioms forces_009326
#print axioms forces_009389
#print axioms forces_009325
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
