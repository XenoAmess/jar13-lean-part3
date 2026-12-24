module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow035

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008337 : ColourForcesClause fixedClauses [10, 12, 0, 1, 3] [2, 6, 4, 5] := by
  exact colour_tree_join 22 forces_008338 forces_008457
theorem forces_008486 : ColourForcesClause fixedClauses [12, 0, 1, 3] [10, 2, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 8 (.pivot 20 (.pivot 7 (.leaf 0) (.pivot 11 (.leaf 20) (.pivot 13 (.pivot 9 (.pivot 19 (.leaf 21) (.pivot 15 (.leaf 8) (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 105)) (.leaf 109)))) (.leaf 101)) (.leaf 104)))) (.pivot 7 (.leaf 0) (.pivot 11 (.leaf 20) (.leaf 259)))) (.leaf 15)) (.leaf 115)) [12, 0, 1, 3] [10, 2, 6, 4, 5] (by decide +kernel)
theorem forces_008336 : ColourForcesClause fixedClauses [12, 0, 1, 3] [2, 6, 4, 5] := by
  exact colour_tree_join 10 forces_008337 forces_008486
theorem forces_008300 : ColourForcesClause fixedClauses [12, 0, 1, 3] [6, 4, 5] := by
  exact colour_tree_join 2 forces_008301 forces_008336
theorem forces_008514 : ColourForcesClause fixedClauses [8, 0, 1, 3] [12, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.leaf 0) (.pivot 11 (.pivot 10 (.pivot 14 (.leaf 159) (.leaf 129)) (.leaf 246)) (.pivot 10 (.pivot 14 (.pivot 2 (.pivot 9 (.leaf 1) (.leaf 304)) (.pivot 22 (.pivot 18 (.pivot 16 (.pivot 19 (.leaf 114) (.pivot 15 (.leaf 8) (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 89)) (.leaf 238)) (.leaf 38)) (.leaf 304)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 89)) (.leaf 238)) (.leaf 37)) (.leaf 264))))) (.pivot 20 (.pivot 15 (.leaf 8) (.pivot 9 (.pivot 13 (.pivot 19 (.leaf 28) (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 89)) (.leaf 127))) (.leaf 38)) (.leaf 11))) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 89)) (.leaf 127)) (.leaf 37)) (.leaf 11)))) (.leaf 237)) (.leaf 96))) (.leaf 129)) (.leaf 239)))) [8, 0, 1, 3] [12, 6, 4, 5] (by decide +kernel)
theorem forces_008581 : ColourForcesClause fixedClauses [0, 1, 3] [8, 12, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 13 (.pivot 2 (.pivot 14 (.pivot 16 (.leaf 344) (.pivot 17 (.pivot 20 (.leaf 191) (.pivot 9 (.pivot 21 (.pivot 7 (.leaf 3) (.pivot 11 (.leaf 102) (.pivot 22 (.pivot 18 (.leaf 57) (.leaf 118)) (.leaf 96)))) (.leaf 89)) (.leaf 9))) (.leaf 14))) (.leaf 129)) (.pivot 22 (.pivot 16 (.pivot 11 (.leaf 113) (.pivot 7 (.leaf 81) (.pivot 18 (.pivot 14 (.pivot 9 (.pivot 19 (.leaf 114) (.pivot 17 (.pivot 15 (.leaf 10) (.pivot 21 (.leaf 57) (.leaf 77))) (.leaf 14))) (.leaf 9)) (.leaf 129)) (.leaf 198)))) (.pivot 14 (.pivot 18 (.pivot 20 (.pivot 17 (.pivot 15 (.leaf 27) (.pivot 9 (.pivot 21 (.leaf 57) (.leaf 89)) (.leaf 9))) (.leaf 14)) (.pivot 9 (.pivot 17 (.pivot 21 (.leaf 57) (.leaf 89)) (.leaf 14)) (.leaf 9))) (.leaf 118)) (.leaf 129))) (.leaf 96))) (.leaf 38)) (.leaf 15)) [0, 1, 3] [8, 12, 6, 4, 5] (by decide +kernel)
theorem forces_008513 : ColourForcesClause fixedClauses [0, 1, 3] [12, 6, 4, 5] := by
  exact colour_tree_join 8 forces_008514 forces_008581
theorem forces_008299 : ColourForcesClause fixedClauses [0, 1, 3] [6, 4, 5] := by
  exact colour_tree_join 12 forces_008300 forces_008513

#print axioms forces_008337
#print axioms forces_008486
#print axioms forces_008336
#print axioms forces_008300
#print axioms forces_008514
#print axioms forces_008581
#print axioms forces_008513
#print axioms forces_008299
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
