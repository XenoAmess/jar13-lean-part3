module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow052

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014559 : ColourForcesClause fixedClauses [7, 2, 1, 20, 10] [6, 15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 16 (.pivot 13 (.pivot 24 (.leaf 135) (.pivot 22 (.leaf 148) (.pivot 21 (.leaf 7) (.pivot 23 (.leaf 76) (.pivot 4 (.pivot 3 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 182)) (.leaf 181)) (.leaf 15)) (.leaf 97)))))) (.pivot 4 (.pivot 14 (.pivot 23 (.leaf 154) (.pivot 21 (.leaf 170) (.pivot 3 (.pivot 22 (.leaf 150) (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 182)) (.leaf 181))) (.leaf 15)))) (.pivot 12 (.pivot 3 (.pivot 11 (.pivot 24 (.leaf 42) (.pivot 23 (.leaf 40) (.pivot 22 (.leaf 41) (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 182)) (.leaf 181))))) (.pivot 18 (.pivot 19 (.leaf 14) (.pivot 22 (.leaf 112) (.leaf 182))) (.leaf 181))) (.leaf 15)) (.pivot 11 (.pivot 3 (.pivot 24 (.leaf 42) (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 185)) (.leaf 181))) (.leaf 15)) (.pivot 3 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 185)) (.leaf 181)) (.leaf 15))))) (.leaf 95))) (.leaf 8)) (.leaf 221)) [7, 2, 1, 20, 10] [6, 15, 0, 5] (by decide +kernel)
theorem forces_014231 : ColourForcesClause fixedClauses [7, 2, 1, 20, 10] [15, 0, 5] := by
  exact colour_tree_join 6 forces_014232 forces_014559
theorem forces_014636 : ColourForcesClause fixedClauses [2, 1, 20, 10] [7, 15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 3 (.pivot 4 (.pivot 16 (.pivot 17 (.pivot 14 (.pivot 23 (.leaf 154) (.pivot 24 (.leaf 99) (.pivot 21 (.leaf 170) (.pivot 22 (.leaf 150) (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 203)) (.leaf 226)))))) (.pivot 13 (.pivot 24 (.leaf 135) (.pivot 18 (.pivot 22 (.leaf 148) (.pivot 19 (.leaf 14) (.leaf 203))) (.leaf 261))) (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 203)) (.leaf 261)))) (.leaf 215)) (.leaf 178)) (.leaf 70)) (.pivot 16 (.pivot 17 (.pivot 14 (.pivot 23 (.leaf 154) (.pivot 21 (.leaf 170) (.leaf 67))) (.leaf 85)) (.leaf 215)) (.leaf 19))) [2, 1, 20, 10] [7, 15, 0, 5] (by decide +kernel)
theorem forces_014230 : ColourForcesClause fixedClauses [2, 1, 20, 10] [15, 0, 5] := by
  exact colour_tree_join 7 forces_014231 forces_014636
theorem forces_014683 : ColourForcesClause fixedClauses [1, 20, 10] [2, 15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 7 (.pivot 9 (.pivot 8 (.pivot 11 (.pivot 21 (.leaf 12) (.pivot 22 (.leaf 41) (.pivot 23 (.leaf 40) (.pivot 24 (.leaf 42) (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 56)) (.leaf 57)) (.leaf 276)) (.leaf 55)))))) (.pivot 12 (.pivot 23 (.leaf 138) (.pivot 21 (.leaf 13) (.pivot 22 (.leaf 112) (.pivot 18 (.pivot 17 (.pivot 16 (.pivot 19 (.leaf 35) (.leaf 56)) (.leaf 55)) (.leaf 276)) (.leaf 32))))) (.pivot 17 (.pivot 13 (.pivot 16 (.pivot 22 (.leaf 148) (.pivot 24 (.leaf 168) (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 56)) (.leaf 32)))) (.leaf 55)) (.pivot 14 (.pivot 16 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 56)) (.leaf 32)) (.leaf 55)) (.pivot 18 (.pivot 16 (.pivot 19 (.leaf 35) (.leaf 56)) (.leaf 55)) (.leaf 32)))) (.leaf 276)))) (.pivot 21 (.pivot 11 (.leaf 12) (.leaf 90)) (.leaf 48))) (.leaf 49)) (.leaf 21)) (.leaf 47)) [1, 20, 10] [2, 15, 0, 5] (by decide +kernel)
theorem forces_014229 : ColourForcesClause fixedClauses [1, 20, 10] [15, 0, 5] := by
  exact colour_tree_join 2 forces_014230 forces_014683
theorem forces_014758 : ColourForcesClause fixedClauses [20, 10] [1, 15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 9 (.pivot 6 (.pivot 8 (.pivot 16 (.pivot 17 (.pivot 14 (.pivot 21 (.leaf 171) (.pivot 23 (.leaf 156) (.pivot 22 (.leaf 150) (.pivot 24 (.leaf 99) (.pivot 19 (.pivot 18 (.leaf 35) (.leaf 31)) (.leaf 237)))))) (.pivot 11 (.pivot 24 (.leaf 42) (.pivot 22 (.leaf 41) (.pivot 19 (.pivot 18 (.leaf 35) (.leaf 31)) (.leaf 237)))) (.pivot 12 (.pivot 13 (.pivot 22 (.leaf 112) (.pivot 24 (.leaf 139) (.pivot 23 (.leaf 76) (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 237)) (.leaf 31))))) (.pivot 18 (.pivot 19 (.leaf 35) (.pivot 22 (.leaf 112) (.leaf 237))) (.leaf 31))) (.pivot 19 (.pivot 18 (.leaf 35) (.leaf 31)) (.leaf 207))))) (.leaf 211)) (.leaf 219)) (.leaf 4)) (.leaf 0)) (.pivot 17 (.pivot 2 (.pivot 22 (.pivot 12 (.leaf 112) (.leaf 73)) (.leaf 69)) (.leaf 49)) (.leaf 211))) (.leaf 71)) [20, 10] [1, 15, 0, 5] (by decide +kernel)
theorem forces_014228 : ColourForcesClause fixedClauses [20, 10] [15, 0, 5] := by
  exact colour_tree_join 1 forces_014229 forces_014758

#print axioms forces_014559
#print axioms forces_014231
#print axioms forces_014636
#print axioms forces_014230
#print axioms forces_014683
#print axioms forces_014229
#print axioms forces_014758
#print axioms forces_014228
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
