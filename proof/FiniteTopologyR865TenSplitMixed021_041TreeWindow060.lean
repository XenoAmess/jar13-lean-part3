module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow059

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016618 : ColourForcesClause fixedClauses [11, 6, 16, 1] [21, 20, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 9 (.pivot 2 (.pivot 17 (.pivot 12 (.pivot 8 (.pivot 18 (.pivot 19 (.leaf 35) (.pivot 3 (.pivot 4 (.leaf 11) (.leaf 205)) (.leaf 28))) (.leaf 62)) (.leaf 59)) (.leaf 13)) (.leaf 263)) (.leaf 53)) (.pivot 12 (.pivot 2 (.pivot 17 (.pivot 18 (.pivot 3 (.pivot 4 (.pivot 19 (.leaf 14) (.leaf 199)) (.leaf 68)) (.leaf 28)) (.leaf 62)) (.leaf 172)) (.leaf 49)) (.leaf 13))) (.leaf 60)) [11, 6, 16, 1] [21, 20, 15, 10, 0, 5] (by decide +kernel)
theorem forces_016498 : ColourForcesClause fixedClauses [11, 6, 16, 1] [20, 15, 10, 0, 5] := by
  exact colour_tree_join 21 forces_016499 forces_016618
theorem forces_016653 : ColourForcesClause fixedClauses [6, 16, 1] [11, 20, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 21 (.pivot 7 (.pivot 2 (.pivot 17 (.pivot 22 (.pivot 3 (.pivot 4 (.pivot 18 (.pivot 19 (.leaf 14) (.pivot 12 (.pivot 8 (.pivot 9 (.leaf 11) (.leaf 199)) (.leaf 2)) (.leaf 242))) (.leaf 54)) (.pivot 12 (.pivot 8 (.pivot 9 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 54)) (.leaf 68)) (.leaf 2)) (.leaf 106))) (.leaf 34)) (.leaf 41)) (.leaf 58)) (.leaf 23)) (.leaf 50)) (.leaf 12)) [6, 16, 1] [11, 20, 15, 10, 0, 5] (by decide +kernel)
theorem forces_016497 : ColourForcesClause fixedClauses [6, 16, 1] [20, 15, 10, 0, 5] := by
  exact colour_tree_join 11 forces_016498 forces_016653
theorem forces_016688 : ColourForcesClause fixedClauses [16, 1] [6, 20, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 21 (.pivot 12 (.pivot 2 (.pivot 4 (.pivot 14 (.pivot 3 (.pivot 13 (.leaf 184) (.leaf 30)) (.leaf 15)) (.pivot 7 (.pivot 17 (.pivot 22 (.pivot 3 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 229)) (.leaf 181)) (.leaf 15)) (.leaf 37)) (.leaf 125)) (.leaf 124))) (.pivot 17 (.pivot 22 (.pivot 7 (.pivot 13 (.pivot 14 (.pivot 23 (.pivot 18 (.pivot 19 (.leaf 29) (.leaf 205)) (.leaf 181)) (.leaf 38)) (.leaf 93)) (.leaf 30)) (.leaf 70)) (.leaf 37)) (.leaf 209))) (.leaf 47)) (.leaf 16)) (.leaf 10)) (.leaf 1)) [16, 1] [6, 20, 15, 10, 0, 5] (by decide +kernel)
theorem forces_016496 : ColourForcesClause fixedClauses [16, 1] [20, 15, 10, 0, 5] := by
  exact colour_tree_join 6 forces_016497 forces_016688
theorem forces_016733 : ColourForcesClause fixedClauses [1] [16, 20, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 2 (.pivot 7 (.pivot 12 (.pivot 22 (.pivot 17 (.pivot 3 (.pivot 13 (.pivot 11 (.pivot 4 (.pivot 14 (.leaf 184) (.pivot 18 (.pivot 6 (.pivot 8 (.pivot 9 (.leaf 11) (.leaf 78)) (.leaf 146)) (.leaf 8)) (.leaf 259))) (.pivot 8 (.pivot 14 (.pivot 6 (.pivot 9 (.leaf 145) (.leaf 68)) (.leaf 8)) (.leaf 93)) (.leaf 75))) (.leaf 3)) (.leaf 6)) (.leaf 188)) (.pivot 6 (.pivot 11 (.pivot 21 (.pivot 9 (.pivot 14 (.pivot 8 (.pivot 13 (.leaf 145) (.leaf 6)) (.leaf 146)) (.leaf 149)) (.leaf 165)) (.leaf 9)) (.leaf 3)) (.leaf 8))) (.leaf 186)) (.leaf 137)) (.leaf 178)) (.leaf 55)) [1] [16, 20, 15, 10, 0, 5] (by decide +kernel)
theorem forces_016495 : ColourForcesClause fixedClauses [1] [20, 15, 10, 0, 5] := by
  exact colour_tree_join 16 forces_016496 forces_016733

#print axioms forces_016618
#print axioms forces_016498
#print axioms forces_016653
#print axioms forces_016497
#print axioms forces_016688
#print axioms forces_016496
#print axioms forces_016733
#print axioms forces_016495
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
