module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow038

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009913 : ColourForcesClause fixedClauses [20, 5, 11, 4, 2] [14, 0, 1, 3] := by
  exact colour_tree_join 7 forces_009914 forces_010005
theorem forces_010052 : ColourForcesClause fixedClauses [5, 11, 4, 2] [20, 14, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 9 (.pivot 13 (.pivot 22 (.pivot 21 (.leaf 80) (.pivot 17 (.leaf 186) (.pivot 15 (.pivot 6 (.pivot 12 (.leaf 62) (.pivot 8 (.leaf 45) (.pivot 10 (.pivot 19 (.leaf 21) (.leaf 46)) (.leaf 94)))) (.leaf 113)) (.leaf 282)))) (.leaf 124)) (.leaf 104)) (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 19 (.pivot 21 (.leaf 80) (.pivot 7 (.pivot 17 (.leaf 77) (.leaf 344)) (.leaf 139))) (.leaf 46)) (.leaf 14)) (.leaf 3)) (.leaf 94))) (.leaf 316)) [5, 11, 4, 2] [20, 14, 0, 1, 3] (by decide +kernel)
theorem forces_009912 : ColourForcesClause fixedClauses [5, 11, 4, 2] [14, 0, 1, 3] := by
  exact colour_tree_join 20 forces_009913 forces_010052
theorem forces_009894 : ColourForcesClause fixedClauses [5, 11, 4, 2] [0, 1, 3] := by
  exact colour_tree_join 14 forces_009895 forces_009912
theorem forces_010093 : ColourForcesClause fixedClauses [20, 14, 11, 4, 2] [5, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 12 (.leaf 86) (.pivot 8 (.leaf 87) (.pivot 7 (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 12) (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 28)) (.leaf 248)) (.leaf 98)) (.leaf 274))) (.pivot 19 (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 258)) (.leaf 241)) (.leaf 361)) (.leaf 14)) (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 28)) (.leaf 241)) (.leaf 98)) (.leaf 14)))) (.pivot 13 (.pivot 9 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 359)) (.leaf 95)) (.leaf 3)) (.leaf 101))) (.pivot 9 (.pivot 18 (.pivot 13 (.pivot 22 (.leaf 15) (.leaf 27)) (.leaf 96)) (.leaf 207)) (.leaf 206))) (.pivot 10 (.pivot 22 (.pivot 13 (.pivot 9 (.pivot 18 (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 21) (.leaf 272)) (.leaf 256)) (.leaf 0)) (.leaf 140)) (.leaf 139)) (.leaf 143)) (.leaf 125)) (.leaf 219))))) (.pivot 12 (.leaf 86) (.pivot 8 (.pivot 15 (.leaf 11) (.leaf 17)) (.pivot 10 (.pivot 22 (.pivot 19 (.pivot 6 (.pivot 15 (.pivot 9 (.pivot 13 (.pivot 18 (.leaf 21) (.leaf 149)) (.leaf 268)) (.leaf 25)) (.leaf 17)) (.leaf 16)) (.leaf 269)) (.leaf 127)) (.leaf 360))))) [20, 14, 11, 4, 2] [5, 0, 1, 3] (by decide +kernel)
theorem forces_010190 : ColourForcesClause fixedClauses [14, 11, 4, 2] [20, 5, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.pivot 12 (.leaf 327) (.pivot 8 (.leaf 323) (.pivot 6 (.pivot 15 (.pivot 10 (.pivot 19 (.leaf 21) (.leaf 46)) (.leaf 94)) (.leaf 283)) (.leaf 100)))) (.leaf 104)) (.leaf 124)) (.pivot 10 (.pivot 15 (.pivot 6 (.pivot 12 (.leaf 320) (.pivot 8 (.leaf 11) (.pivot 19 (.pivot 22 (.pivot 13 (.pivot 17 (.leaf 69) (.leaf 344)) (.leaf 104)) (.leaf 124)) (.leaf 46)))) (.leaf 3)) (.leaf 14)) (.leaf 94))) (.leaf 316)) [14, 11, 4, 2] [20, 5, 0, 1, 3] (by decide +kernel)
theorem forces_010092 : ColourForcesClause fixedClauses [14, 11, 4, 2] [5, 0, 1, 3] := by
  exact colour_tree_join 20 forces_010093 forces_010190
theorem forces_010230 : ColourForcesClause fixedClauses [20, 11, 4, 2] [14, 5, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 7 (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 12) (.pivot 13 (.pivot 9 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 28)) (.leaf 248)) (.leaf 251)) (.leaf 98))) (.pivot 19 (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 258)) (.leaf 241)) (.leaf 159)) (.leaf 14)) (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 28)) (.leaf 241)) (.leaf 98)) (.leaf 14)))) (.pivot 15 (.pivot 19 (.pivot 18 (.pivot 13 (.pivot 22 (.pivot 9 (.leaf 15) (.leaf 3)) (.leaf 255)) (.leaf 115)) (.leaf 95)) (.leaf 61)) (.leaf 8))) (.pivot 15 (.pivot 6 (.pivot 19 (.pivot 9 (.pivot 18 (.pivot 22 (.pivot 13 (.leaf 15) (.leaf 96)) (.leaf 27)) (.leaf 341)) (.leaf 225)) (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 27)) (.leaf 248)) (.leaf 96)) (.leaf 225))) (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.leaf 15) (.leaf 96)) (.leaf 27)) (.leaf 3)) (.leaf 95))) (.leaf 52))) (.pivot 22 (.pivot 18 (.pivot 9 (.pivot 13 (.pivot 6 (.pivot 10 (.pivot 19 (.pivot 15 (.leaf 21) (.leaf 256)) (.leaf 301)) (.leaf 220)) (.leaf 0)) (.leaf 143)) (.leaf 139)) (.leaf 140)) (.leaf 351))) (.pivot 7 (.pivot 10 (.pivot 6 (.pivot 19 (.pivot 15 (.pivot 9 (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 21) (.leaf 265)) (.leaf 149)) (.leaf 156)) (.leaf 166)) (.leaf 25)) (.leaf 17)) (.leaf 302)) (.leaf 16)) (.leaf 303)) (.leaf 89))) [20, 11, 4, 2] [14, 5, 0, 1, 3] (by decide +kernel)

#print axioms forces_009913
#print axioms forces_010052
#print axioms forces_009912
#print axioms forces_009894
#print axioms forces_010093
#print axioms forces_010190
#print axioms forces_010092
#print axioms forces_010230
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
