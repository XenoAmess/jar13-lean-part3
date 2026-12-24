module

public import FiniteTopologyR865TenSplitMixed016_013TreeData
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow037

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed016_013
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010230 : ColourForcesClause fixedClauses [9, 14, 2, 0] [4, 1, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 11 (.pivot 12 (.leaf 15) (.pivot 20 (.pivot 21 (.pivot 19 (.pivot 22 (.leaf 106) (.leaf 66)) (.leaf 13)) (.leaf 89)) (.leaf 65))) (.leaf 98)) (.pivot 21 (.pivot 20 (.pivot 11 (.pivot 12 (.pivot 19 (.pivot 22 (.leaf 18) (.leaf 104)) (.leaf 13)) (.leaf 53)) (.leaf 70)) (.leaf 96)) (.leaf 109))) (.leaf 105)) (.leaf 110)) (.leaf 184)) [9, 14, 2, 0] [4, 1, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010082 : ColourForcesClause fixedClauses [9, 14, 2, 0] [1, 18, 13, 3, 8] := by
  exact colour_tree_join 4 forces_010083 forces_010230
theorem forces_010263 : ColourForcesClause fixedClauses [14, 2, 0] [9, 1, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 16 (.pivot 17 (.pivot 20 (.pivot 19 (.pivot 21 (.pivot 22 (.leaf 106) (.pivot 5 (.pivot 6 (.pivot 4 (.pivot 7 (.leaf 48) (.leaf 125)) (.leaf 2)) (.leaf 4)) (.leaf 147))) (.leaf 95)) (.leaf 169)) (.leaf 91)) (.pivot 5 (.pivot 20 (.pivot 10 (.pivot 21 (.pivot 6 (.pivot 22 (.pivot 4 (.pivot 7 (.pivot 19 (.leaf 58) (.leaf 169)) (.leaf 52)) (.leaf 2)) (.leaf 104)) (.leaf 4)) (.leaf 95)) (.leaf 72)) (.leaf 91)) (.leaf 135))) (.leaf 17)) (.leaf 47)) [14, 2, 0] [9, 1, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010081 : ColourForcesClause fixedClauses [14, 2, 0] [1, 18, 13, 3, 8] := by
  exact colour_tree_join 9 forces_010082 forces_010263
theorem forces_010304 : ColourForcesClause fixedClauses [2, 0] [14, 1, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 5 (.pivot 6 (.pivot 20 (.pivot 21 (.pivot 15 (.pivot 16 (.pivot 11 (.pivot 4 (.pivot 7 (.pivot 9 (.pivot 12 (.leaf 19) (.pivot 22 (.pivot 19 (.leaf 58) (.leaf 8)) (.leaf 66))) (.leaf 7)) (.pivot 12 (.pivot 9 (.pivot 22 (.pivot 19 (.leaf 18) (.leaf 8)) (.leaf 125)) (.leaf 7)) (.leaf 49))) (.leaf 16)) (.leaf 74)) (.pivot 19 (.pivot 22 (.pivot 4 (.pivot 7 (.leaf 58) (.leaf 139)) (.leaf 16)) (.leaf 117)) (.leaf 8))) (.pivot 11 (.pivot 9 (.pivot 4 (.pivot 7 (.pivot 12 (.leaf 19) (.leaf 51)) (.leaf 50)) (.leaf 16)) (.leaf 7)) (.leaf 74))) (.leaf 132)) (.leaf 131)) (.leaf 29)) (.leaf 126)) (.leaf 255)) [2, 0] [14, 1, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010080 : ColourForcesClause fixedClauses [2, 0] [1, 18, 13, 3, 8] := by
  exact colour_tree_join 14 forces_010081 forces_010304
theorem forces_010359 : ColourForcesClause fixedClauses [0] [2, 1, 18, 13, 3, 8] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 15 (.pivot 10 (.pivot 20 (.pivot 16 (.pivot 6 (.pivot 21 (.pivot 22 (.pivot 17 (.pivot 14 (.pivot 19 (.leaf 106) (.pivot 4 (.pivot 7 (.leaf 48) (.leaf 44)) (.leaf 13))) (.pivot 19 (.pivot 4 (.pivot 7 (.leaf 58) (.leaf 44)) (.leaf 16)) (.leaf 8))) (.leaf 27)) (.leaf 93)) (.pivot 17 (.pivot 14 (.pivot 7 (.pivot 4 (.leaf 48) (.leaf 111)) (.leaf 44)) (.leaf 132)) (.leaf 27))) (.pivot 21 (.pivot 22 (.pivot 14 (.pivot 17 (.pivot 19 (.leaf 106) (.leaf 14)) (.leaf 27)) (.leaf 29)) (.leaf 93)) (.leaf 24))) (.pivot 12 (.pivot 22 (.pivot 21 (.pivot 19 (.pivot 11 (.pivot 9 (.leaf 18) (.leaf 17)) (.leaf 71)) (.leaf 11)) (.leaf 73)) (.leaf 93)) (.leaf 36))) (.leaf 86)) (.leaf 34)) (.leaf 57)) (.leaf 138)) [0] [2, 1, 18, 13, 3, 8] (by decide +kernel)
theorem forces_010079 : ColourForcesClause fixedClauses [0] [1, 18, 13, 3, 8] := by
  exact colour_tree_join 2 forces_010080 forces_010359

#print axioms forces_010230
#print axioms forces_010082
#print axioms forces_010263
#print axioms forces_010081
#print axioms forces_010304
#print axioms forces_010080
#print axioms forces_010359
#print axioms forces_010079
end FiniteTopology.R865TenTargetReplay.SplitMixed016_013
