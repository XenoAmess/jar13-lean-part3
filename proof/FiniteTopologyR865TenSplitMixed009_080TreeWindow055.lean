module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow054

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016858 : ColourForcesClause fixedClauses [6, 11, 0, 2] [16, 10, 5, 1, 3, 4] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 8 (.pivot 20 (.pivot 7 (.leaf 275) (.pivot 12 (.leaf 71) (.pivot 23 (.pivot 18 (.pivot 14 (.pivot 9 (.pivot 17 (.leaf 99) (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 158)) (.leaf 260))) (.leaf 9)) (.leaf 325)) (.leaf 59)) (.leaf 175)))) (.pivot 23 (.pivot 15 (.pivot 18 (.pivot 12 (.leaf 93) (.pivot 7 (.leaf 68) (.pivot 14 (.pivot 9 (.pivot 22 (.leaf 245) (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 158)) (.leaf 260))) (.leaf 9)) (.leaf 325)))) (.leaf 59)) (.pivot 18 (.pivot 14 (.pivot 24 (.pivot 9 (.pivot 19 (.leaf 61) (.leaf 158)) (.leaf 9)) (.leaf 155)) (.leaf 160)) (.leaf 59))) (.leaf 175))) (.leaf 169)) (.leaf 167)) [6, 11, 0, 2] [16, 10, 5, 1, 3, 4] (by decide +kernel)
theorem forces_016648 : ColourForcesClause fixedClauses [6, 11, 0, 2] [10, 5, 1, 3, 4] := by
  exact colour_tree_join 16 forces_016649 forces_016858
theorem forces_016542 : ColourForcesClause fixedClauses [6, 11, 0, 2] [5, 1, 3, 4] := by
  exact colour_tree_join 10 forces_016543 forces_016648
theorem forces_016428 : ColourForcesClause fixedClauses [6, 11, 0, 2] [1, 3, 4] := by
  exact colour_tree_join 5 forces_016429 forces_016542
theorem forces_016913 : ColourForcesClause fixedClauses [11, 0, 2] [6, 1, 3, 4] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 8 (.pivot 10 (.pivot 7 (.leaf 397) (.pivot 12 (.leaf 16) (.pivot 23 (.pivot 18 (.pivot 17 (.leaf 398) (.pivot 22 (.leaf 24) (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 358)) (.leaf 134)) (.leaf 402)) (.leaf 7)))) (.leaf 132)) (.leaf 368)))) (.pivot 5 (.pivot 12 (.leaf 314) (.pivot 7 (.leaf 5) (.pivot 18 (.pivot 23 (.pivot 9 (.pivot 14 (.pivot 22 (.leaf 246) (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 358)) (.leaf 134))) (.leaf 402)) (.leaf 7)) (.leaf 368)) (.leaf 132)))) (.pivot 23 (.pivot 18 (.pivot 14 (.pivot 9 (.pivot 15 (.pivot 12 (.leaf 306) (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 134)) (.leaf 258))) (.pivot 20 (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 134)) (.leaf 258)) (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 134)) (.leaf 258)))) (.leaf 7)) (.leaf 324)) (.leaf 132)) (.leaf 259)))) (.leaf 52)) (.pivot 14 (.pivot 9 (.pivot 5 (.pivot 12 (.leaf 380) (.pivot 7 (.leaf 5) (.leaf 369))) (.pivot 10 (.pivot 20 (.pivot 7 (.leaf 243) (.pivot 12 (.leaf 16) (.leaf 369))) (.pivot 19 (.pivot 16 (.pivot 7 (.leaf 292) (.pivot 12 (.leaf 16) (.leaf 369))) (.leaf 171)) (.leaf 134))) (.leaf 257))) (.leaf 7)) (.leaf 194))) [11, 0, 2] [6, 1, 3, 4] (by decide +kernel)
theorem forces_016427 : ColourForcesClause fixedClauses [11, 0, 2] [1, 3, 4] := by
  exact colour_tree_join 6 forces_016428 forces_016913
theorem forces_017012 : ColourForcesClause fixedClauses [0, 2] [11, 1, 3, 4] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 5 (.pivot 12 (.leaf 314) (.pivot 7 (.leaf 5) (.pivot 23 (.pivot 9 (.pivot 14 (.pivot 22 (.leaf 246) (.pivot 17 (.leaf 97) (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 135)) (.leaf 360)))) (.leaf 211)) (.leaf 371)) (.leaf 62)))) (.pivot 10 (.pivot 23 (.pivot 7 (.leaf 397) (.pivot 12 (.leaf 16) (.pivot 9 (.pivot 14 (.pivot 17 (.leaf 295) (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 135)) (.leaf 360))) (.leaf 211)) (.leaf 371)))) (.leaf 62)) (.pivot 23 (.pivot 9 (.pivot 14 (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 318)) (.leaf 135)) (.leaf 211)) (.leaf 317)) (.leaf 62)))) (.pivot 14 (.pivot 5 (.pivot 7 (.leaf 5) (.pivot 12 (.leaf 314) (.leaf 353))) (.pivot 10 (.pivot 7 (.leaf 397) (.pivot 12 (.leaf 16) (.leaf 353))) (.leaf 263))) (.leaf 211))) (.leaf 133)) (.pivot 14 (.pivot 9 (.pivot 24 (.pivot 19 (.pivot 5 (.pivot 7 (.leaf 5) (.pivot 12 (.leaf 380) (.leaf 280))) (.pivot 10 (.pivot 7 (.leaf 293) (.pivot 12 (.leaf 16) (.leaf 280))) (.leaf 262))) (.leaf 118)) (.leaf 135)) (.leaf 4)) (.leaf 211))) [0, 2] [11, 1, 3, 4] (by decide +kernel)
theorem forces_016426 : ColourForcesClause fixedClauses [0, 2] [1, 3, 4] := by
  exact colour_tree_join 11 forces_016427 forces_017012

#print axioms forces_016858
#print axioms forces_016648
#print axioms forces_016542
#print axioms forces_016428
#print axioms forces_016913
#print axioms forces_016427
#print axioms forces_017012
#print axioms forces_016426
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
