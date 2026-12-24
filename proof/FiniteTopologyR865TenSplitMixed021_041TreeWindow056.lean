module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow055

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_015420 : ColourForcesClause fixedClauses [4, 3, 2, 1, 20, 15] [6, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 12 (.pivot 19 (.pivot 21 (.leaf 63) (.pivot 23 (.leaf 280) (.pivot 22 (.leaf 246) (.pivot 14 (.pivot 24 (.leaf 272) (.pivot 13 (.leaf 184) (.leaf 30))) (.leaf 304))))) (.pivot 16 (.pivot 24 (.leaf 187) (.pivot 22 (.leaf 186) (.pivot 14 (.pivot 13 (.leaf 184) (.leaf 30)) (.leaf 304)))) (.pivot 17 (.pivot 18 (.pivot 22 (.leaf 247) (.pivot 24 (.leaf 270) (.pivot 14 (.pivot 13 (.leaf 184) (.leaf 30)) (.leaf 304)))) (.pivot 13 (.pivot 14 (.leaf 184) (.pivot 22 (.leaf 248) (.leaf 304))) (.leaf 30))) (.pivot 14 (.pivot 13 (.leaf 184) (.leaf 30)) (.leaf 125))))) (.leaf 16)) (.leaf 1)) [4, 3, 2, 1, 20, 15] [6, 10, 0, 5] (by decide +kernel)
theorem forces_015216 : ColourForcesClause fixedClauses [4, 3, 2, 1, 20, 15] [10, 0, 5] := by
  exact colour_tree_join 6 forces_015217 forces_015420
theorem forces_015471 : ColourForcesClause fixedClauses [3, 2, 1, 20, 15] [4, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 7 (.pivot 22 (.pivot 18 (.leaf 247) (.pivot 19 (.leaf 246) (.pivot 17 (.leaf 248) (.pivot 16 (.leaf 186) (.pivot 8 (.pivot 9 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 93)) (.leaf 107)) (.leaf 106)) (.leaf 43)) (.leaf 68)) (.leaf 75)))))) (.pivot 21 (.pivot 19 (.leaf 63) (.pivot 17 (.leaf 263) (.pivot 11 (.pivot 16 (.leaf 9) (.pivot 18 (.leaf 62) (.pivot 8 (.pivot 9 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 93)) (.leaf 107)) (.leaf 106)) (.leaf 68)) (.leaf 75)))) (.leaf 43)))) (.pivot 8 (.pivot 23 (.pivot 11 (.pivot 19 (.leaf 271) (.pivot 24 (.pivot 18 (.leaf 266) (.pivot 17 (.leaf 269) (.pivot 16 (.leaf 144) (.pivot 9 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 93)) (.leaf 107)) (.leaf 106)) (.leaf 68))))) (.pivot 17 (.leaf 269) (.pivot 9 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 93)) (.leaf 107)) (.leaf 106)) (.leaf 68))))) (.leaf 126)) (.pivot 24 (.pivot 9 (.pivot 18 (.leaf 267) (.pivot 16 (.leaf 187) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 93)) (.leaf 107)) (.leaf 106)) (.leaf 126)))) (.leaf 68)) (.pivot 9 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 93)) (.leaf 107)) (.leaf 106)) (.leaf 126)) (.leaf 68)))) (.leaf 64)))) (.leaf 70)) (.pivot 12 (.pivot 11 (.pivot 22 (.pivot 17 (.leaf 248) (.leaf 249)) (.leaf 97)) (.leaf 1)) (.leaf 16))) [3, 2, 1, 20, 15] [4, 10, 0, 5] (by decide +kernel)
theorem forces_015215 : ColourForcesClause fixedClauses [3, 2, 1, 20, 15] [10, 0, 5] := by
  exact colour_tree_join 4 forces_015216 forces_015471
theorem forces_015588 : ColourForcesClause fixedClauses [2, 1, 20, 15] [3, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 6 (.pivot 12 (.pivot 19 (.pivot 23 (.leaf 271) (.pivot 21 (.leaf 63) (.pivot 22 (.leaf 246) (.pivot 24 (.leaf 272) (.pivot 9 (.pivot 8 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 110)) (.leaf 83)) (.leaf 34)) (.leaf 18)) (.leaf 66)))))) (.pivot 18 (.pivot 24 (.leaf 267) (.pivot 22 (.leaf 247) (.pivot 9 (.pivot 8 (.pivot 23 (.leaf 266) (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 110)) (.leaf 83)) (.leaf 34))) (.leaf 18)) (.leaf 79)))) (.pivot 17 (.pivot 23 (.leaf 269) (.pivot 8 (.pivot 9 (.pivot 16 (.pivot 24 (.leaf 187) (.pivot 22 (.leaf 186) (.pivot 21 (.leaf 9) (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 110)) (.leaf 83)) (.leaf 34))))) (.pivot 13 (.pivot 14 (.pivot 11 (.leaf 145) (.leaf 34)) (.leaf 110)) (.leaf 83))) (.leaf 79)) (.leaf 18))) (.pivot 16 (.pivot 9 (.pivot 24 (.leaf 187) (.pivot 8 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 110)) (.leaf 83)) (.leaf 34)) (.leaf 18))) (.leaf 79)) (.pivot 9 (.pivot 8 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 110)) (.leaf 83)) (.leaf 34)) (.leaf 18)) (.leaf 79)))))) (.pivot 9 (.pivot 24 (.pivot 16 (.leaf 187) (.leaf 20)) (.leaf 113)) (.leaf 79))) (.leaf 15)) (.pivot 12 (.pivot 11 (.pivot 14 (.pivot 21 (.pivot 16 (.leaf 9) (.leaf 19)) (.leaf 67)) (.leaf 85)) (.leaf 34)) (.leaf 84))) [2, 1, 20, 15] [3, 10, 0, 5] (by decide +kernel)
theorem forces_015214 : ColourForcesClause fixedClauses [2, 1, 20, 15] [10, 0, 5] := by
  exact colour_tree_join 3 forces_015215 forces_015588
theorem forces_015701 : ColourForcesClause fixedClauses [1, 20, 15] [2, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 7 (.pivot 9 (.pivot 8 (.pivot 24 (.pivot 18 (.leaf 267) (.pivot 16 (.leaf 255) (.pivot 17 (.leaf 270) (.pivot 19 (.leaf 272) (.pivot 14 (.pivot 11 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 24)) (.leaf 25)) (.leaf 23)) (.leaf 27)))))) (.pivot 23 (.pivot 17 (.leaf 269) (.pivot 19 (.leaf 271) (.pivot 16 (.leaf 144) (.pivot 13 (.pivot 11 (.pivot 12 (.pivot 14 (.leaf 145) (.leaf 27)) (.leaf 25)) (.leaf 23)) (.leaf 24))))) (.pivot 22 (.pivot 18 (.leaf 247) (.pivot 12 (.pivot 13 (.pivot 14 (.pivot 11 (.leaf 145) (.leaf 23)) (.leaf 27)) (.leaf 117)) (.leaf 25))) (.pivot 12 (.pivot 13 (.pivot 11 (.pivot 14 (.leaf 145) (.leaf 27)) (.leaf 23)) (.leaf 117)) (.leaf 25))))) (.pivot 16 (.pivot 24 (.leaf 255) (.leaf 88)) (.leaf 317))) (.leaf 49)) (.leaf 21)) (.leaf 47)) [1, 20, 15] [2, 10, 0, 5] (by decide +kernel)
theorem forces_015213 : ColourForcesClause fixedClauses [1, 20, 15] [10, 0, 5] := by
  exact colour_tree_join 2 forces_015214 forces_015701

#print axioms forces_015420
#print axioms forces_015216
#print axioms forces_015471
#print axioms forces_015215
#print axioms forces_015588
#print axioms forces_015214
#print axioms forces_015701
#print axioms forces_015213
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
