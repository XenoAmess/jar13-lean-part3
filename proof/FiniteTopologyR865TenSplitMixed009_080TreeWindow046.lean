module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow044
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow045

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_013049 : ColourForcesClause fixedClauses [1, 3, 2] [0, 4] := by
  exact colour_tree_join 7 forces_013050 forces_013135
theorem forces_012229 : ColourForcesClause fixedClauses [1, 3, 2] [4] := by
  exact colour_tree_join 0 forces_012230 forces_013049
theorem forces_013696 : ColourForcesClause fixedClauses [5, 0, 3, 2] [1, 4] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 12 (.leaf 37) (.pivot 7 (.leaf 5) (.pivot 11 (.pivot 6 (.leaf 111) (.pivot 9 (.pivot 14 (.leaf 87) (.leaf 402)) (.leaf 7))) (.pivot 9 (.pivot 14 (.leaf 87) (.leaf 211)) (.leaf 371))))) (.pivot 8 (.leaf 3) (.pivot 18 (.leaf 85) (.pivot 11 (.pivot 6 (.pivot 23 (.leaf 112) (.pivot 7 (.leaf 5) (.pivot 12 (.leaf 92) (.pivot 16 (.pivot 17 (.leaf 97) (.pivot 22 (.leaf 139) (.leaf 53))) (.pivot 14 (.pivot 22 (.leaf 139) (.pivot 17 (.leaf 97) (.leaf 53))) (.leaf 312)))))) (.pivot 14 (.pivot 9 (.pivot 23 (.leaf 249) (.pivot 7 (.leaf 5) (.pivot 12 (.leaf 380) (.pivot 24 (.pivot 17 (.leaf 97) (.pivot 22 (.leaf 246) (.leaf 53))) (.leaf 309))))) (.leaf 7)) (.leaf 310))) (.pivot 9 (.pivot 14 (.pivot 23 (.leaf 249) (.pivot 7 (.leaf 5) (.pivot 12 (.leaf 380) (.pivot 19 (.pivot 24 (.pivot 17 (.leaf 97) (.pivot 22 (.leaf 246) (.leaf 53))) (.leaf 135)) (.leaf 301))))) (.leaf 211)) (.leaf 322)))))) [5, 0, 3, 2] [1, 4] (by decide +kernel)
theorem forces_013776 : ColourForcesClause fixedClauses [10, 0, 3, 2] [5, 1, 4] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 7 (.leaf 2) (.pivot 12 (.leaf 16) (.pivot 11 (.pivot 6 (.leaf 113) (.pivot 9 (.pivot 14 (.leaf 83) (.leaf 402)) (.leaf 7))) (.pivot 9 (.pivot 14 (.leaf 83) (.leaf 211)) (.leaf 371))))) (.pivot 13 (.leaf 86) (.pivot 11 (.pivot 6 (.pivot 18 (.leaf 114) (.pivot 23 (.leaf 40) (.pivot 16 (.pivot 7 (.leaf 131) (.pivot 17 (.leaf 98) (.pivot 12 (.leaf 16) (.pivot 21 (.pivot 22 (.leaf 24) (.leaf 53)) (.pivot 22 (.leaf 24) (.leaf 53)))))) (.pivot 7 (.leaf 131) (.pivot 12 (.leaf 16) (.pivot 14 (.pivot 17 (.leaf 98) (.pivot 22 (.leaf 24) (.leaf 53))) (.leaf 312))))))) (.pivot 14 (.pivot 9 (.pivot 18 (.leaf 84) (.pivot 23 (.leaf 40) (.pivot 7 (.leaf 293) (.pivot 12 (.leaf 16) (.pivot 24 (.pivot 17 (.leaf 295) (.pivot 22 (.leaf 24) (.leaf 53))) (.leaf 309)))))) (.leaf 7)) (.leaf 310))) (.pivot 9 (.pivot 14 (.pivot 18 (.leaf 84) (.pivot 23 (.leaf 40) (.pivot 19 (.pivot 24 (.pivot 7 (.leaf 293) (.pivot 12 (.leaf 16) (.pivot 17 (.leaf 295) (.pivot 22 (.leaf 24) (.leaf 53))))) (.leaf 135)) (.leaf 301)))) (.leaf 211)) (.leaf 322))))) [10, 0, 3, 2] [5, 1, 4] (by decide +kernel)
theorem forces_013870 : ColourForcesClause fixedClauses [15, 14, 9, 0, 3, 2] [10, 5, 1, 4] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 355) (.pivot 7 (.leaf 68) (.pivot 22 (.leaf 245) (.pivot 17 (.leaf 69) (.pivot 24 (.pivot 19 (.pivot 20 (.pivot 8 (.leaf 28) (.pivot 13 (.leaf 41) (.pivot 18 (.leaf 38) (.pivot 23 (.leaf 42) (.leaf 53))))) (.pivot 13 (.leaf 252) (.pivot 23 (.leaf 248) (.pivot 8 (.leaf 28) (.pivot 18 (.leaf 38) (.leaf 53)))))) (.pivot 11 (.pivot 6 (.pivot 13 (.leaf 252) (.pivot 8 (.leaf 28) (.pivot 23 (.leaf 248) (.pivot 18 (.leaf 38) (.leaf 53))))) (.leaf 134)) (.leaf 318))) (.pivot 6 (.pivot 11 (.pivot 13 (.leaf 252) (.pivot 8 (.leaf 28) (.pivot 16 (.pivot 23 (.leaf 248) (.pivot 18 (.leaf 38) (.leaf 53))) (.leaf 260)))) (.leaf 135)) (.leaf 258))))))) [15, 14, 9, 0, 3, 2] [10, 5, 1, 4] (by decide +kernel)
theorem forces_013928 : ColourForcesClause fixedClauses [20, 14, 9, 0, 3, 2] [15, 10, 5, 1, 4] := by
  exact ColourTree.check_sound (.pivot 7 (.leaf 243) (.pivot 12 (.leaf 71) (.pivot 17 (.leaf 244) (.pivot 22 (.leaf 25) (.pivot 24 (.pivot 19 (.pivot 8 (.leaf 250) (.pivot 18 (.leaf 251) (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.leaf 53))))) (.pivot 11 (.pivot 8 (.leaf 250) (.pivot 13 (.leaf 41) (.pivot 21 (.pivot 18 (.leaf 251) (.pivot 23 (.leaf 42) (.leaf 53))) (.leaf 270)))) (.leaf 318))) (.pivot 6 (.pivot 16 (.pivot 11 (.pivot 8 (.leaf 250) (.pivot 21 (.pivot 18 (.leaf 251) (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.leaf 53)))) (.leaf 156))) (.leaf 135)) (.leaf 260)) (.leaf 258))))))) [20, 14, 9, 0, 3, 2] [15, 10, 5, 1, 4] (by decide +kernel)
theorem forces_013978 : ColourForcesClause fixedClauses [24, 14, 9, 0, 3, 2] [20, 15, 10, 5, 1, 4] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 13 (.leaf 36) (.pivot 8 (.leaf 2) (.pivot 23 (.leaf 64) (.pivot 18 (.leaf 73) (.leaf 110))))) (.pivot 12 (.pivot 8 (.leaf 75) (.pivot 13 (.leaf 37) (.pivot 19 (.pivot 18 (.leaf 74) (.pivot 23 (.leaf 65) (.leaf 110))) (.pivot 18 (.leaf 74) (.pivot 23 (.leaf 65) (.leaf 110)))))) (.pivot 19 (.pivot 17 (.pivot 22 (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 35) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 63) (.leaf 110))))) (.pivot 13 (.leaf 35) (.pivot 23 (.leaf 63) (.pivot 8 (.leaf 77) (.pivot 18 (.leaf 76) (.leaf 110)))))) (.pivot 22 (.pivot 8 (.leaf 79) (.pivot 18 (.leaf 78) (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 110))))) (.leaf 10))) (.pivot 11 (.pivot 17 (.pivot 6 (.pivot 22 (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 35) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 63) (.leaf 110))))) (.pivot 13 (.leaf 35) (.pivot 21 (.pivot 23 (.leaf 63) (.pivot 8 (.leaf 77) (.pivot 18 (.leaf 76) (.leaf 110)))) (.leaf 157)))) (.leaf 134)) (.pivot 22 (.pivot 21 (.pivot 6 (.pivot 8 (.leaf 79) (.pivot 18 (.leaf 78) (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 110))))) (.leaf 134)) (.leaf 157)) (.leaf 10))) (.leaf 318))))) [24, 14, 9, 0, 3, 2] [20, 15, 10, 5, 1, 4] (by decide +kernel)
theorem forces_014077 : ColourForcesClause fixedClauses [14, 9, 0, 3, 2] [24, 20, 15, 10, 5, 1, 4] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 11 (.pivot 7 (.pivot 13 (.leaf 36) (.pivot 8 (.leaf 2) (.pivot 23 (.leaf 64) (.pivot 18 (.leaf 73) (.leaf 110))))) (.pivot 12 (.pivot 8 (.leaf 75) (.pivot 18 (.leaf 74) (.pivot 13 (.leaf 37) (.pivot 16 (.pivot 23 (.leaf 65) (.leaf 110)) (.leaf 155))))) (.pivot 16 (.pivot 17 (.pivot 22 (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 35) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 63) (.leaf 110))))) (.pivot 13 (.leaf 35) (.pivot 21 (.pivot 23 (.leaf 63) (.pivot 8 (.leaf 77) (.pivot 18 (.leaf 76) (.leaf 110)))) (.leaf 156)))) (.pivot 22 (.pivot 8 (.leaf 79) (.pivot 18 (.leaf 78) (.pivot 21 (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 110))) (.leaf 156)))) (.leaf 10))) (.leaf 155)))) (.leaf 135)) (.leaf 258)) [14, 9, 0, 3, 2] [24, 20, 15, 10, 5, 1, 4] (by decide +kernel)

#print axioms forces_013049
#print axioms forces_012229
#print axioms forces_013696
#print axioms forces_013776
#print axioms forces_013870
#print axioms forces_013928
#print axioms forces_013978
#print axioms forces_014077
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
