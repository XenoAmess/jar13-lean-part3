module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow051

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014291 : ColourForcesClause fixedClauses [22, 6, 7, 2, 1, 20, 10] [21, 15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 13 (.leaf 148) (.pivot 12 (.leaf 112) (.pivot 11 (.leaf 41) (.pivot 9 (.pivot 8 (.pivot 14 (.leaf 150) (.pivot 3 (.pivot 4 (.leaf 11) (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 204)) (.leaf 209)) (.leaf 315))) (.pivot 17 (.pivot 16 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 206)) (.leaf 208)) (.leaf 188)) (.leaf 210)))) (.pivot 17 (.pivot 14 (.leaf 150) (.pivot 3 (.pivot 4 (.pivot 16 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 200)) (.leaf 201)) (.leaf 146)) (.leaf 75)) (.leaf 18))) (.leaf 212))) (.pivot 3 (.pivot 4 (.pivot 14 (.leaf 150) (.pivot 17 (.pivot 18 (.pivot 16 (.pivot 19 (.leaf 14) (.leaf 199)) (.leaf 293)) (.leaf 198)) (.leaf 235))) (.leaf 68)) (.leaf 65)))))) [22, 6, 7, 2, 1, 20, 10] [21, 15, 0, 5] (by decide +kernel)
theorem forces_014354 : ColourForcesClause fixedClauses [8, 9, 6, 7, 2, 1, 20, 10] [22, 21, 15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 23 (.pivot 14 (.leaf 220) (.pivot 12 (.leaf 138) (.pivot 4 (.pivot 3 (.leaf 11) (.pivot 11 (.leaf 40) (.pivot 13 (.leaf 76) (.pivot 17 (.pivot 19 (.pivot 16 (.pivot 18 (.leaf 35) (.leaf 208)) (.leaf 188)) (.leaf 206)) (.leaf 210))))) (.pivot 11 (.leaf 40) (.pivot 16 (.pivot 13 (.leaf 76) (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 209)) (.leaf 204))) (.leaf 314)))))) (.pivot 24 (.pivot 13 (.leaf 135) (.pivot 11 (.leaf 42) (.pivot 3 (.pivot 4 (.leaf 11) (.pivot 12 (.leaf 139) (.pivot 16 (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 209)) (.leaf 204)) (.leaf 314)))) (.pivot 17 (.pivot 19 (.pivot 16 (.pivot 18 (.leaf 35) (.leaf 208)) (.leaf 188)) (.leaf 225)) (.leaf 210))))) (.pivot 3 (.pivot 4 (.leaf 11) (.pivot 16 (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 209)) (.leaf 224)) (.leaf 314))) (.pivot 4 (.pivot 17 (.pivot 19 (.pivot 16 (.pivot 18 (.leaf 35) (.leaf 208)) (.leaf 188)) (.leaf 225)) (.leaf 320)) (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 208)) (.leaf 209)) (.leaf 188)))))) [8, 9, 6, 7, 2, 1, 20, 10] [22, 21, 15, 0, 5] (by decide +kernel)
theorem forces_014447 : ColourForcesClause fixedClauses [9, 6, 7, 2, 1, 20, 10] [8, 22, 21, 15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 23 (.pivot 24 (.pivot 11 (.leaf 40) (.pivot 17 (.pivot 13 (.leaf 76) (.pivot 14 (.leaf 99) (.pivot 12 (.leaf 138) (.pivot 3 (.pivot 19 (.pivot 16 (.pivot 18 (.leaf 14) (.leaf 201)) (.leaf 146)) (.leaf 200)) (.leaf 18))))) (.leaf 212))) (.pivot 3 (.pivot 14 (.leaf 220) (.pivot 12 (.leaf 138) (.pivot 11 (.leaf 40) (.pivot 17 (.pivot 19 (.pivot 16 (.pivot 18 (.leaf 14) (.leaf 201)) (.leaf 146)) (.leaf 200)) (.leaf 212))))) (.leaf 18))) (.pivot 24 (.pivot 11 (.leaf 42) (.pivot 17 (.pivot 13 (.leaf 135) (.pivot 3 (.pivot 19 (.pivot 16 (.pivot 18 (.leaf 14) (.leaf 201)) (.leaf 146)) (.leaf 223)) (.leaf 18))) (.leaf 212))) (.pivot 3 (.pivot 17 (.pivot 19 (.pivot 16 (.pivot 18 (.leaf 14) (.leaf 201)) (.leaf 146)) (.leaf 223)) (.leaf 236)) (.leaf 18)))) (.leaf 64)) [9, 6, 7, 2, 1, 20, 10] [8, 22, 21, 15, 0, 5] (by decide +kernel)
theorem forces_014353 : ColourForcesClause fixedClauses [9, 6, 7, 2, 1, 20, 10] [22, 21, 15, 0, 5] := by
  exact colour_tree_join 8 forces_014354 forces_014447
theorem forces_014514 : ColourForcesClause fixedClauses [6, 7, 2, 1, 20, 10] [9, 22, 21, 15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 3 (.pivot 4 (.pivot 23 (.pivot 16 (.pivot 14 (.leaf 154) (.pivot 12 (.leaf 138) (.pivot 11 (.leaf 40) (.pivot 18 (.pivot 13 (.leaf 76) (.pivot 17 (.pivot 19 (.leaf 14) (.leaf 199)) (.leaf 235))) (.leaf 198))))) (.leaf 298)) (.pivot 24 (.pivot 17 (.pivot 13 (.leaf 135) (.pivot 11 (.leaf 42) (.pivot 18 (.pivot 16 (.pivot 19 (.leaf 14) (.leaf 199)) (.leaf 298)) (.leaf 222)))) (.leaf 235)) (.pivot 18 (.pivot 16 (.pivot 17 (.pivot 19 (.leaf 14) (.leaf 199)) (.leaf 235)) (.leaf 298)) (.leaf 222)))) (.leaf 68)) (.leaf 66)) [6, 7, 2, 1, 20, 10] [9, 22, 21, 15, 0, 5] (by decide +kernel)
theorem forces_014352 : ColourForcesClause fixedClauses [6, 7, 2, 1, 20, 10] [22, 21, 15, 0, 5] := by
  exact colour_tree_join 9 forces_014353 forces_014514
theorem forces_014290 : ColourForcesClause fixedClauses [6, 7, 2, 1, 20, 10] [21, 15, 0, 5] := by
  exact colour_tree_join 22 forces_014291 forces_014352
theorem forces_014232 : ColourForcesClause fixedClauses [6, 7, 2, 1, 20, 10] [15, 0, 5] := by
  exact colour_tree_join 21 forces_014233 forces_014290

#print axioms forces_014291
#print axioms forces_014354
#print axioms forces_014447
#print axioms forces_014353
#print axioms forces_014514
#print axioms forces_014352
#print axioms forces_014290
#print axioms forces_014232
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
