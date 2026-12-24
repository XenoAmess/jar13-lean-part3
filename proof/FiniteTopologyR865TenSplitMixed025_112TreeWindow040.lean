module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow039

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009129 : ColourForcesClause fixedClauses [0, 2, 3] [1, 6, 4, 5] := by
  exact colour_tree_join 13 forces_009130 forces_009325
theorem forces_009457 : ColourForcesClause fixedClauses [14, 22, 7, 13, 10, 2, 3] [0, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 15 (.pivot 21 (.pivot 9 (.pivot 17 (.leaf 57) (.pivot 11 (.pivot 19 (.leaf 128) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 56) (.leaf 28)) (.leaf 127)) (.leaf 21)) (.leaf 14))) (.pivot 12 (.pivot 20 (.pivot 8 (.pivot 16 (.leaf 56) (.leaf 127)) (.leaf 14)) (.leaf 26)) (.leaf 20)))) (.pivot 8 (.pivot 16 (.pivot 11 (.pivot 19 (.leaf 128) (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 28)) (.leaf 21))) (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 26)) (.leaf 20))) (.leaf 11)) (.leaf 9))) (.pivot 11 (.pivot 19 (.leaf 128) (.leaf 99)) (.leaf 98))) (.pivot 21 (.pivot 9 (.pivot 17 (.leaf 57) (.leaf 32)) (.leaf 138)) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 56) (.leaf 90)) (.leaf 10)) (.leaf 89)) (.leaf 8)))) (.pivot 15 (.pivot 21 (.pivot 9 (.pivot 17 (.pivot 11 (.pivot 19 (.leaf 132) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 67) (.leaf 28)) (.leaf 118)) (.leaf 21)) (.leaf 198))) (.pivot 12 (.pivot 20 (.pivot 8 (.pivot 16 (.leaf 67) (.leaf 118)) (.leaf 198)) (.leaf 26)) (.leaf 20))) (.leaf 70)) (.leaf 106)) (.pivot 8 (.pivot 11 (.pivot 16 (.pivot 19 (.pivot 12 (.pivot 20 (.leaf 71) (.leaf 90)) (.leaf 89)) (.leaf 99)) (.leaf 118)) (.leaf 98)) (.leaf 198))) (.leaf 136))) [14, 22, 7, 13, 10, 2, 3] [0, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009562 : ColourForcesClause fixedClauses [22, 7, 13, 10, 2, 3] [14, 0, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 21 (.pivot 15 (.pivot 12 (.pivot 20 (.pivot 18 (.pivot 8 (.pivot 16 (.pivot 11 (.pivot 19 (.leaf 71) (.leaf 131)) (.leaf 130)) (.pivot 9 (.pivot 11 (.pivot 17 (.pivot 19 (.leaf 132) (.leaf 131)) (.leaf 127)) (.leaf 130)) (.leaf 11))) (.pivot 9 (.pivot 17 (.pivot 11 (.pivot 19 (.leaf 132) (.leaf 131)) (.leaf 130)) (.leaf 14)) (.leaf 9))) (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 17 (.leaf 67) (.leaf 70)) (.leaf 106)) (.leaf 118)) (.leaf 198))) (.leaf 137)) (.leaf 129)) (.pivot 8 (.pivot 16 (.pivot 12 (.pivot 20 (.pivot 9 (.pivot 17 (.leaf 67) (.leaf 32)) (.leaf 138)) (.leaf 137)) (.leaf 129)) (.leaf 10)) (.leaf 8))) (.leaf 69)) [22, 7, 13, 10, 2, 3] [14, 0, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009456 : ColourForcesClause fixedClauses [22, 7, 13, 10, 2, 3] [0, 1, 6, 4, 5] := by
  exact colour_tree_join 14 forces_009457 forces_009562
theorem forces_009617 : ColourForcesClause fixedClauses [7, 13, 10, 2, 3] [22, 0, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 16 (.pivot 21 (.pivot 20 (.pivot 8 (.pivot 11 (.pivot 15 (.pivot 19 (.leaf 71) (.leaf 120)) (.pivot 9 (.pivot 17 (.leaf 67) (.leaf 32)) (.leaf 138))) (.leaf 119)) (.pivot 15 (.pivot 18 (.pivot 11 (.pivot 19 (.pivot 9 (.pivot 17 (.leaf 132) (.leaf 14)) (.leaf 9)) (.leaf 120)) (.leaf 119)) (.leaf 198)) (.leaf 8))) (.leaf 97)) (.leaf 100)) (.leaf 121)) (.leaf 96)) [7, 13, 10, 2, 3] [22, 0, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009455 : ColourForcesClause fixedClauses [7, 13, 10, 2, 3] [0, 1, 6, 4, 5] := by
  exact colour_tree_join 22 forces_009456 forces_009617
theorem forces_009650 : ColourForcesClause fixedClauses [13, 10, 2, 3] [7, 0, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 18 (.pivot 9 (.pivot 17 (.pivot 21 (.pivot 22 (.pivot 14 (.leaf 57) (.pivot 19 (.pivot 8 (.pivot 16 (.pivot 12 (.pivot 20 (.leaf 67) (.leaf 137)) (.leaf 129)) (.leaf 81)) (.leaf 0)) (.leaf 131))) (.pivot 16 (.pivot 19 (.pivot 8 (.pivot 12 (.pivot 20 (.leaf 67) (.leaf 97)) (.leaf 96)) (.leaf 0)) (.leaf 120)) (.leaf 81))) (.pivot 22 (.pivot 14 (.pivot 19 (.pivot 8 (.pivot 16 (.pivot 12 (.pivot 20 (.leaf 56) (.leaf 90)) (.leaf 89)) (.leaf 81)) (.leaf 0)) (.leaf 99)) (.leaf 69)) (.leaf 100))) (.leaf 85)) (.leaf 84)) (.leaf 95)) (.pivot 22 (.pivot 18 (.pivot 14 (.pivot 17 (.pivot 9 (.pivot 21 (.leaf 57) (.leaf 98)) (.leaf 84)) (.leaf 85)) (.leaf 130)) (.leaf 95)) (.leaf 119))) [13, 10, 2, 3] [7, 0, 1, 6, 4, 5] (by decide +kernel)
theorem forces_009454 : ColourForcesClause fixedClauses [13, 10, 2, 3] [0, 1, 6, 4, 5] := by
  exact colour_tree_join 7 forces_009455 forces_009650

#print axioms forces_009129
#print axioms forces_009457
#print axioms forces_009562
#print axioms forces_009456
#print axioms forces_009617
#print axioms forces_009455
#print axioms forces_009650
#print axioms forces_009454
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
