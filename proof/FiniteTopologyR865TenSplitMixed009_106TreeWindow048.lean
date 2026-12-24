module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow047

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012095 : ColourForcesClause fixedClauses [5] [4, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 15 (.pivot 13 (.pivot 19 (.pivot 10 (.pivot 6 (.leaf 21) (.pivot 16 (.pivot 17 (.pivot 12 (.pivot 21 (.pivot 8 (.leaf 20) (.leaf 5)) (.leaf 55)) (.leaf 53)) (.leaf 39)) (.leaf 16))) (.pivot 20 (.pivot 7 (.pivot 16 (.pivot 11 (.leaf 15) (.leaf 93)) (.leaf 155)) (.leaf 220)) (.leaf 94))) (.leaf 68)) (.pivot 19 (.pivot 6 (.pivot 10 (.pivot 21 (.pivot 20 (.pivot 7 (.pivot 16 (.pivot 11 (.leaf 12) (.leaf 103)) (.leaf 155)) (.leaf 143)) (.leaf 104)) (.leaf 55)) (.leaf 96)) (.leaf 115)) (.leaf 68))) (.leaf 10)) (.leaf 88)) (.pivot 11 (.pivot 16 (.pivot 20 (.pivot 7 (.pivot 10 (.pivot 15 (.pivot 19 (.pivot 6 (.leaf 12) (.leaf 3)) (.leaf 68)) (.leaf 10)) (.leaf 225)) (.leaf 139)) (.leaf 114)) (.leaf 25)) (.leaf 245))) (.leaf 222)) [5] [4, 14, 0, 2, 1, 3] (by decide +kernel)
theorem forces_011837 : ColourForcesClause fixedClauses [5] [14, 0, 2, 1, 3] := by
  exact colour_tree_join 4 forces_011838 forces_012095
theorem forces_012165 : ColourForcesClause fixedClauses [20, 11, 4] [5, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 16 (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 12) (.pivot 13 (.pivot 22 (.pivot 9 (.pivot 18 (.leaf 15) (.leaf 248)) (.leaf 251)) (.leaf 28)) (.leaf 98))) (.pivot 19 (.pivot 8 (.pivot 17 (.pivot 12 (.pivot 21 (.leaf 13) (.leaf 57)) (.leaf 66)) (.leaf 38)) (.leaf 67)) (.pivot 13 (.pivot 9 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 28)) (.leaf 241)) (.leaf 14)) (.leaf 98)))) (.pivot 15 (.pivot 19 (.pivot 8 (.pivot 17 (.pivot 21 (.pivot 12 (.leaf 13) (.leaf 53)) (.leaf 56)) (.leaf 39)) (.leaf 5)) (.leaf 61)) (.leaf 8))) (.pivot 6 (.pivot 15 (.pivot 19 (.pivot 8 (.pivot 17 (.pivot 12 (.pivot 21 (.leaf 13) (.leaf 34)) (.leaf 33)) (.leaf 36)) (.leaf 30)) (.pivot 8 (.pivot 12 (.pivot 21 (.pivot 17 (.leaf 13) (.leaf 36)) (.leaf 34)) (.leaf 33)) (.leaf 30))) (.leaf 52)) (.pivot 8 (.pivot 21 (.pivot 12 (.pivot 17 (.leaf 13) (.leaf 36)) (.leaf 33)) (.leaf 34)) (.leaf 5)))) (.pivot 8 (.pivot 6 (.pivot 10 (.pivot 19 (.pivot 15 (.pivot 17 (.pivot 12 (.pivot 21 (.leaf 19) (.leaf 182)) (.leaf 177)) (.leaf 23)) (.leaf 17)) (.leaf 302)) (.leaf 303)) (.leaf 16)) (.leaf 157))) (.pivot 8 (.pivot 16 (.pivot 12 (.pivot 21 (.pivot 17 (.pivot 6 (.pivot 15 (.pivot 19 (.pivot 10 (.leaf 19) (.leaf 220)) (.leaf 301)) (.leaf 256)) (.leaf 0)) (.leaf 134)) (.leaf 300)) (.leaf 145)) (.leaf 89)) (.leaf 1))) [20, 11, 4] [5, 14, 0, 2, 1, 3] (by decide +kernel)
theorem forces_012280 : ColourForcesClause fixedClauses [11, 4] [20, 5, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 10 (.pivot 15 (.pivot 19 (.pivot 16 (.pivot 7 (.pivot 8 (.pivot 17 (.pivot 12 (.pivot 21 (.leaf 19) (.leaf 49)) (.leaf 48)) (.leaf 299)) (.leaf 298)) (.pivot 9 (.pivot 22 (.pivot 18 (.pivot 13 (.leaf 21) (.leaf 104)) (.leaf 140)) (.leaf 124)) (.leaf 139))) (.pivot 8 (.pivot 17 (.pivot 12 (.pivot 21 (.leaf 19) (.leaf 49)) (.leaf 48)) (.leaf 23)) (.leaf 157))) (.leaf 46)) (.leaf 283)) (.leaf 94)) (.leaf 116)) [11, 4] [20, 5, 14, 0, 2, 1, 3] (by decide +kernel)
theorem forces_012164 : ColourForcesClause fixedClauses [11, 4] [5, 14, 0, 2, 1, 3] := by
  exact colour_tree_join 20 forces_012165 forces_012280
theorem forces_012317 : ColourForcesClause fixedClauses [4] [11, 5, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 18 (.pivot 22 (.pivot 13 (.pivot 15 (.pivot 19 (.pivot 10 (.pivot 6 (.leaf 21) (.leaf 106)) (.leaf 93)) (.leaf 97)) (.leaf 290)) (.leaf 103)) (.leaf 123)) (.leaf 349)) (.leaf 245)) [4] [11, 5, 14, 0, 2, 1, 3] (by decide +kernel)
theorem forces_012163 : ColourForcesClause fixedClauses [4] [5, 14, 0, 2, 1, 3] := by
  exact colour_tree_join 11 forces_012164 forces_012317
theorem forces_012334 : ColourForcesClause fixedClauses [] [4, 5, 14, 0, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 20 (.pivot 7 (.pivot 16 (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 12) (.leaf 68)) (.leaf 10)) (.leaf 6)) (.leaf 18)) (.leaf 155)) (.leaf 193)) (.leaf 114)) (.leaf 184)) [] [4, 5, 14, 0, 2, 1, 3] (by decide +kernel)

#print axioms forces_012095
#print axioms forces_011837
#print axioms forces_012165
#print axioms forces_012280
#print axioms forces_012164
#print axioms forces_012317
#print axioms forces_012163
#print axioms forces_012334
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
