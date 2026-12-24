module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow039

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011409 : ColourForcesClause fixedClauses [5, 11, 4] [0, 1, 3, 2] := by
  exact colour_tree_join 12 forces_011410 forces_011833
theorem forces_011948 : ColourForcesClause fixedClauses [11, 4] [5, 0, 1, 3, 2] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 8 (.pivot 7 (.pivot 20 (.pivot 18 (.pivot 9 (.pivot 17 (.pivot 21 (.pivot 6 (.pivot 16 (.pivot 12 (.pivot 22 (.leaf 12) (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 67)) (.leaf 80))) (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 65)) (.leaf 37))) (.leaf 232)) (.leaf 0)) (.pivot 13 (.pivot 23 (.pivot 12 (.pivot 22 (.leaf 53) (.leaf 189)) (.leaf 188)) (.leaf 72)) (.leaf 43))) (.leaf 97)) (.pivot 14 (.pivot 17 (.pivot 21 (.pivot 6 (.pivot 16 (.pivot 12 (.pivot 22 (.leaf 12) (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 67)) (.leaf 80))) (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 65)) (.leaf 37))) (.leaf 232)) (.leaf 0)) (.pivot 13 (.pivot 23 (.pivot 6 (.pivot 12 (.pivot 22 (.leaf 53) (.leaf 189)) (.leaf 188)) (.leaf 0)) (.leaf 72)) (.leaf 43))) (.leaf 97)) (.pivot 13 (.pivot 23 (.pivot 6 (.pivot 16 (.pivot 21 (.leaf 33) (.leaf 389)) (.leaf 232)) (.leaf 0)) (.leaf 249)) (.leaf 87)))) (.leaf 85)) (.pivot 18 (.pivot 13 (.pivot 23 (.pivot 6 (.pivot 16 (.pivot 21 (.leaf 33) (.leaf 51)) (.leaf 232)) (.leaf 0)) (.leaf 42)) (.leaf 41)) (.leaf 85))) (.leaf 5)) (.leaf 3)) (.pivot 13 (.pivot 12 (.pivot 22 (.pivot 21 (.pivot 16 (.pivot 6 (.pivot 7 (.pivot 17 (.leaf 12) (.leaf 97)) (.leaf 5)) (.leaf 0)) (.leaf 232)) (.leaf 49)) (.leaf 24)) (.leaf 16)) (.leaf 86))) [11, 4] [5, 0, 1, 3, 2] (by decide +kernel)
theorem forces_011408 : ColourForcesClause fixedClauses [11, 4] [0, 1, 3, 2] := by
  exact colour_tree_join 5 forces_011409 forces_011948
theorem forces_012061 : ColourForcesClause fixedClauses [7, 6, 4] [11, 0, 1, 3, 2] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 10 (.pivot 20 (.pivot 9 (.pivot 17 (.pivot 23 (.pivot 16 (.pivot 12 (.pivot 22 (.pivot 5 (.pivot 15 (.leaf 10) (.pivot 8 (.pivot 18 (.leaf 53) (.leaf 38)) (.leaf 28))) (.pivot 8 (.pivot 18 (.leaf 53) (.leaf 85)) (.leaf 3))) (.leaf 151)) (.leaf 103)) (.pivot 5 (.pivot 15 (.pivot 12 (.pivot 22 (.leaf 10) (.leaf 151)) (.leaf 103)) (.leaf 46)) (.leaf 232))) (.leaf 62)) (.pivot 16 (.pivot 23 (.pivot 5 (.pivot 15 (.pivot 8 (.pivot 18 (.leaf 110) (.leaf 76)) (.leaf 77)) (.leaf 69)) (.leaf 97)) (.leaf 62)) (.leaf 55))) (.pivot 14 (.pivot 17 (.pivot 23 (.pivot 16 (.pivot 12 (.pivot 22 (.pivot 5 (.pivot 15 (.leaf 10) (.pivot 8 (.pivot 18 (.leaf 53) (.leaf 38)) (.leaf 28))) (.pivot 8 (.pivot 18 (.leaf 53) (.leaf 85)) (.leaf 3))) (.leaf 151)) (.leaf 103)) (.pivot 5 (.pivot 15 (.pivot 12 (.pivot 22 (.leaf 10) (.leaf 151)) (.leaf 103)) (.leaf 46)) (.leaf 232))) (.leaf 62)) (.pivot 16 (.pivot 23 (.pivot 5 (.pivot 15 (.pivot 8 (.pivot 18 (.leaf 110) (.leaf 76)) (.leaf 77)) (.leaf 69)) (.leaf 97)) (.leaf 62)) (.leaf 55))) (.pivot 5 (.pivot 15 (.pivot 8 (.pivot 18 (.pivot 23 (.leaf 110) (.leaf 62)) (.leaf 384)) (.leaf 282)) (.leaf 253)) (.leaf 254)))) (.leaf 48)) (.leaf 47)) (.leaf 133)) [7, 6, 4] [11, 0, 1, 3, 2] (by decide +kernel)
theorem forces_012166 : ColourForcesClause fixedClauses [6, 4] [7, 11, 0, 1, 3, 2] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 5 (.pivot 13 (.pivot 16 (.pivot 9 (.pivot 22 (.pivot 15 (.pivot 23 (.pivot 8 (.pivot 18 (.pivot 10 (.pivot 20 (.leaf 110) (.leaf 48)) (.leaf 47)) (.leaf 73)) (.leaf 2)) (.leaf 62)) (.leaf 68)) (.leaf 151)) (.pivot 14 (.pivot 22 (.pivot 15 (.pivot 23 (.pivot 8 (.pivot 10 (.pivot 18 (.pivot 20 (.leaf 110) (.leaf 48)) (.leaf 73)) (.leaf 47)) (.leaf 2)) (.leaf 62)) (.leaf 68)) (.leaf 151)) (.leaf 382))) (.leaf 57)) (.leaf 133)) (.leaf 5)) (.leaf 103)) [6, 4] [7, 11, 0, 1, 3, 2] (by decide +kernel)
theorem forces_012060 : ColourForcesClause fixedClauses [6, 4] [11, 0, 1, 3, 2] := by
  exact colour_tree_join 7 forces_012061 forces_012166
theorem forces_012207 : ColourForcesClause fixedClauses [4] [6, 11, 0, 1, 3, 2] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 5 (.pivot 8 (.pivot 15 (.pivot 10 (.pivot 20 (.pivot 17 (.pivot 12 (.pivot 22 (.leaf 10) (.leaf 151)) (.leaf 103)) (.leaf 54)) (.leaf 48)) (.leaf 47)) (.leaf 21)) (.leaf 52)) (.leaf 0)) (.leaf 1)) [4] [6, 11, 0, 1, 3, 2] (by decide +kernel)
theorem forces_012059 : ColourForcesClause fixedClauses [4] [11, 0, 1, 3, 2] := by
  exact colour_tree_join 6 forces_012060 forces_012207

#print axioms forces_011409
#print axioms forces_011948
#print axioms forces_011408
#print axioms forces_012061
#print axioms forces_012166
#print axioms forces_012060
#print axioms forces_012207
#print axioms forces_012059
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
