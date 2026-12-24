module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow058

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016162 : ColourForcesClause fixedClauses [3, 2, 1, 20] [15, 10, 0, 5] := by
  exact colour_tree_join 4 forces_016163 forces_016270
theorem forces_016319 : ColourForcesClause fixedClauses [2, 1, 20] [3, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 12 (.pivot 17 (.pivot 18 (.pivot 16 (.pivot 4 (.pivot 9 (.pivot 6 (.pivot 8 (.pivot 19 (.leaf 35) (.pivot 14 (.pivot 11 (.pivot 13 (.leaf 145) (.leaf 83)) (.leaf 34)) (.leaf 110))) (.leaf 18)) (.leaf 15)) (.leaf 79)) (.pivot 6 (.pivot 9 (.pivot 8 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 18)) (.leaf 68)) (.leaf 15))) (.leaf 188)) (.leaf 208)) (.pivot 6 (.pivot 11 (.pivot 9 (.pivot 14 (.pivot 8 (.pivot 13 (.leaf 145) (.leaf 83)) (.leaf 18)) (.leaf 110)) (.leaf 79)) (.leaf 34)) (.leaf 15))) (.pivot 6 (.pivot 9 (.pivot 16 (.pivot 11 (.pivot 8 (.pivot 4 (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 35) (.leaf 242)) (.leaf 243)) (.leaf 208)) (.leaf 106)) (.leaf 18)) (.leaf 34)) (.leaf 20)) (.leaf 79)) (.leaf 15))) (.pivot 16 (.pivot 11 (.pivot 6 (.pivot 14 (.pivot 21 (.pivot 12 (.pivot 4 (.pivot 18 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 19 (.leaf 29) (.leaf 203)) (.leaf 215)) (.leaf 83)) (.leaf 79)) (.leaf 208)) (.leaf 70)) (.leaf 84)) (.leaf 67)) (.leaf 85)) (.leaf 15)) (.leaf 34)) (.leaf 19))) [2, 1, 20] [3, 15, 10, 0, 5] (by decide +kernel)
theorem forces_016161 : ColourForcesClause fixedClauses [2, 1, 20] [15, 10, 0, 5] := by
  exact colour_tree_join 3 forces_016162 forces_016319
theorem forces_016408 : ColourForcesClause fixedClauses [1, 20] [2, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 6 (.pivot 11 (.pivot 9 (.pivot 7 (.pivot 8 (.pivot 14 (.pivot 12 (.pivot 13 (.leaf 145) (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 56)) (.leaf 238)) (.leaf 276))) (.leaf 25)) (.leaf 27)) (.pivot 21 (.pivot 14 (.pivot 13 (.pivot 12 (.pivot 4 (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 29) (.leaf 56)) (.leaf 276)) (.leaf 201)) (.leaf 75)) (.leaf 25)) (.leaf 89)) (.leaf 27)) (.leaf 48))) (.leaf 21)) (.leaf 49)) (.leaf 23)) (.leaf 47)) (.leaf 55)) [1, 20] [2, 15, 10, 0, 5] (by decide +kernel)
theorem forces_016160 : ColourForcesClause fixedClauses [1, 20] [15, 10, 0, 5] := by
  exact colour_tree_join 2 forces_016161 forces_016408
theorem forces_016449 : ColourForcesClause fixedClauses [20] [1, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 9 (.pivot 6 (.pivot 8 (.pivot 14 (.pivot 12 (.pivot 11 (.pivot 13 (.leaf 145) (.leaf 5)) (.leaf 46)) (.leaf 100)) (.pivot 17 (.pivot 16 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 229)) (.leaf 31)) (.leaf 219)) (.leaf 197))) (.leaf 4)) (.leaf 0)) (.pivot 2 (.pivot 12 (.pivot 17 (.pivot 22 (.pivot 13 (.pivot 14 (.pivot 18 (.pivot 11 (.pivot 16 (.pivot 19 (.leaf 29) (.leaf 199)) (.leaf 219)) (.leaf 46)) (.leaf 31)) (.leaf 78)) (.leaf 5)) (.leaf 69)) (.leaf 211)) (.leaf 73)) (.leaf 49))) (.leaf 71)) [20] [1, 15, 10, 0, 5] (by decide +kernel)
theorem forces_016159 : ColourForcesClause fixedClauses [20] [15, 10, 0, 5] := by
  exact colour_tree_join 1 forces_016160 forces_016449
theorem forces_016499 : ColourForcesClause fixedClauses [21, 11, 6, 16, 1] [20, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 14 (.pivot 4 (.pivot 2 (.pivot 3 (.pivot 7 (.pivot 8 (.leaf 11) (.pivot 12 (.pivot 13 (.leaf 184) (.leaf 89)) (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 242)) (.leaf 201)) (.leaf 243)))) (.pivot 12 (.pivot 13 (.leaf 184) (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 203)) (.leaf 238)) (.leaf 215))) (.leaf 84))) (.pivot 7 (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 83)) (.pivot 24 (.pivot 22 (.pivot 23 (.leaf 52) (.leaf 86)) (.leaf 112)) (.leaf 113))) (.leaf 18)) (.pivot 24 (.pivot 12 (.pivot 13 (.pivot 22 (.pivot 23 (.leaf 121) (.leaf 86)) (.leaf 87)) (.leaf 83)) (.leaf 84)) (.leaf 82)))) (.pivot 24 (.pivot 7 (.pivot 12 (.pivot 8 (.pivot 13 (.leaf 145) (.pivot 22 (.pivot 23 (.leaf 52) (.leaf 76)) (.leaf 92))) (.pivot 13 (.pivot 22 (.pivot 23 (.leaf 121) (.leaf 91)) (.leaf 92)) (.leaf 89))) (.leaf 25)) (.leaf 21)) (.leaf 118))) (.pivot 24 (.pivot 7 (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 107)) (.leaf 106)) (.leaf 75)) (.leaf 70)) (.leaf 96))) (.pivot 7 (.pivot 4 (.pivot 2 (.pivot 3 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 229)) (.leaf 259)) (.leaf 245)) (.leaf 110)) (.leaf 27)) (.leaf 93)) (.leaf 177))) (.pivot 14 (.pivot 12 (.pivot 2 (.pivot 4 (.pivot 3 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 199)) (.leaf 260)) (.leaf 235)) (.leaf 79)) (.leaf 68)) (.leaf 49)) (.leaf 141)) (.leaf 78))) [21, 11, 6, 16, 1] [20, 15, 10, 0, 5] (by decide +kernel)

#print axioms forces_016162
#print axioms forces_016319
#print axioms forces_016161
#print axioms forces_016408
#print axioms forces_016160
#print axioms forces_016449
#print axioms forces_016159
#print axioms forces_016499
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
