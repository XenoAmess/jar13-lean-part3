module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow040
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow038

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009711 : ColourForcesClause fixedClauses [10, 2, 3] [13, 0, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 11 (.pivot 12 (.pivot 20 (.pivot 16 (.pivot 8 (.pivot 19 (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 54)) (.pivot 7 (.pivot 15 (.leaf 71) (.leaf 136)) (.leaf 95))) (.leaf 53)) (.leaf 35)) (.pivot 7 (.pivot 19 (.pivot 15 (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 128) (.leaf 54)) (.leaf 198)) (.leaf 53)) (.leaf 8)) (.leaf 35)) (.leaf 0))) (.pivot 18 (.pivot 22 (.pivot 7 (.pivot 14 (.pivot 15 (.pivot 19 (.leaf 128) (.leaf 35)) (.leaf 10)) (.leaf 53)) (.leaf 81)) (.leaf 54)) (.leaf 118))) (.leaf 37)) (.leaf 38)) (.leaf 34)) (.pivot 7 (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.pivot 11 (.pivot 15 (.pivot 19 (.leaf 71) (.leaf 35)) (.leaf 138)) (.leaf 34)) (.leaf 37)) (.leaf 11)) (.leaf 38)) (.leaf 9)) (.leaf 84))) [10, 2, 3] [13, 0, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009453 : ColourForcesClause fixedClauses [10, 2, 3] [0, 1, 6, 4, 5] := by
  exact colour_tree_join 13 forces_009454 forces_009711
theorem forces_009776 : ColourForcesClause fixedClauses [2, 3] [10, 0, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 7 (.pivot 13 (.pivot 22 (.pivot 15 (.pivot 8 (.pivot 16 (.pivot 21 (.pivot 9 (.pivot 17 (.pivot 11 (.pivot 19 (.leaf 132) (.pivot 12 (.pivot 20 (.leaf 67) (.leaf 28)) (.leaf 21))) (.pivot 12 (.pivot 20 (.leaf 67) (.leaf 26)) (.leaf 20))) (.leaf 109)) (.leaf 101)) (.pivot 11 (.pivot 19 (.pivot 9 (.pivot 12 (.pivot 20 (.leaf 71) (.leaf 90)) (.leaf 89)) (.leaf 101)) (.leaf 99)) (.leaf 98))) (.leaf 115)) (.leaf 15)) (.leaf 40)) (.pivot 16 (.pivot 15 (.pivot 8 (.pivot 21 (.pivot 11 (.pivot 19 (.pivot 9 (.pivot 17 (.leaf 132) (.leaf 109)) (.leaf 101)) (.leaf 120)) (.leaf 119)) (.leaf 100)) (.leaf 15)) (.leaf 40)) (.leaf 115))) (.pivot 9 (.pivot 22 (.pivot 12 (.pivot 15 (.pivot 20 (.pivot 17 (.pivot 8 (.pivot 11 (.pivot 16 (.pivot 19 (.leaf 71) (.leaf 35)) (.leaf 115)) (.leaf 34)) (.leaf 15)) (.leaf 109)) (.leaf 37)) (.leaf 40)) (.leaf 38)) (.leaf 54)) (.leaf 101))) (.leaf 93)) (.pivot 13 (.pivot 7 (.pivot 8 (.pivot 15 (.pivot 11 (.pivot 19 (.pivot 16 (.pivot 12 (.pivot 20 (.leaf 71) (.leaf 137)) (.leaf 129)) (.leaf 115)) (.leaf 131)) (.leaf 130)) (.leaf 40)) (.leaf 15)) (.leaf 93)) (.leaf 53))) [2, 3] [10, 0, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009452 : ColourForcesClause fixedClauses [2, 3] [0, 1, 6, 4, 5] := by
  exact colour_tree_join 10 forces_009453 forces_009776
theorem forces_009128 : ColourForcesClause fixedClauses [2, 3] [1, 6, 4, 5] := by
  exact colour_tree_join 0 forces_009129 forces_009452
theorem forces_009873 : ColourForcesClause fixedClauses [3] [2, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.leaf 92) [3] [2, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009127 : ColourForcesClause fixedClauses [3] [1, 6, 4, 5] := by
  exact colour_tree_join 2 forces_009128 forces_009873
theorem forces_008297 : ColourForcesClause fixedClauses [3] [6, 4, 5] := by
  exact colour_tree_join 1 forces_008298 forces_009127

#print axioms forces_009711
#print axioms forces_009453
#print axioms forces_009776
#print axioms forces_009452
#print axioms forces_009128
#print axioms forces_009873
#print axioms forces_009127
#print axioms forces_008297
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
