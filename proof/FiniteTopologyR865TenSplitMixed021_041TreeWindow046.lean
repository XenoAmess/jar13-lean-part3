module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow045

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012568 : ColourForcesClause fixedClauses [1, 21, 11, 6, 16, 0] [20, 15, 10, 5] := by
  exact colour_tree_join 14 forces_012569 forces_012680
theorem forces_012699 : ColourForcesClause fixedClauses [21, 11, 6, 16, 0] [1, 20, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 18 (.pivot 19 (.pivot 7 (.pivot 8 (.pivot 9 (.leaf 35) (.pivot 12 (.pivot 14 (.pivot 13 (.leaf 29) (.pivot 22 (.pivot 2 (.pivot 23 (.pivot 24 (.leaf 36) (.leaf 80)) (.leaf 76)) (.leaf 140)) (.leaf 148))) (.leaf 78)) (.leaf 141))) (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 29) (.pivot 22 (.pivot 24 (.pivot 23 (.leaf 36) (.leaf 91)) (.leaf 99)) (.leaf 147))) (.leaf 89)) (.leaf 136))) (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 177)) (.leaf 288)) (.leaf 84))) (.pivot 22 (.pivot 24 (.pivot 23 (.pivot 7 (.pivot 9 (.pivot 8 (.leaf 52) (.pivot 12 (.pivot 2 (.pivot 13 (.pivot 14 (.leaf 121) (.leaf 229)) (.leaf 89)) (.leaf 252)) (.leaf 136))) (.leaf 199)) (.leaf 203)) (.pivot 7 (.pivot 2 (.pivot 12 (.pivot 8 (.pivot 9 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 229)) (.leaf 76)) (.leaf 199)) (.leaf 91)) (.leaf 138)) (.leaf 310)) (.leaf 203))) (.leaf 272)) (.leaf 246))) (.pivot 7 (.pivot 9 (.pivot 8 (.pivot 14 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 238)) (.leaf 240)) (.leaf 259)) (.leaf 201)) (.leaf 260)) (.leaf 306))) (.pivot 14 (.pivot 12 (.pivot 13 (.pivot 9 (.pivot 7 (.pivot 8 (.leaf 145) (.leaf 254)) (.leaf 215)) (.leaf 235)) (.leaf 244)) (.leaf 243)) (.leaf 245))) [21, 11, 6, 16, 0] [1, 20, 15, 10, 5] (by decide +kernel)
theorem forces_012567 : ColourForcesClause fixedClauses [21, 11, 6, 16, 0] [20, 15, 10, 5] := by
  exact colour_tree_join 1 forces_012568 forces_012699
theorem forces_012802 : ColourForcesClause fixedClauses [11, 6, 16, 0] [21, 20, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 7 (.pivot 12 (.pivot 18 (.pivot 19 (.pivot 8 (.pivot 9 (.leaf 35) (.pivot 13 (.pivot 14 (.leaf 29) (.leaf 78)) (.leaf 7))) (.leaf 59)) (.pivot 22 (.pivot 2 (.pivot 8 (.pivot 9 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 229)) (.leaf 7)) (.leaf 199)) (.leaf 59)) (.leaf 63)) (.leaf 246))) (.leaf 62)) (.leaf 13)) (.leaf 60)) (.leaf 263)) [11, 6, 16, 0] [21, 20, 15, 10, 5] (by decide +kernel)
theorem forces_012566 : ColourForcesClause fixedClauses [11, 6, 16, 0] [20, 15, 10, 5] := by
  exact colour_tree_join 21 forces_012567 forces_012802
theorem forces_012833 : ColourForcesClause fixedClauses [6, 16, 0] [11, 20, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 17 (.pivot 22 (.pivot 18 (.pivot 19 (.pivot 8 (.pivot 9 (.leaf 35) (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 36) (.leaf 80)) (.leaf 40)) (.leaf 12))) (.leaf 2)) (.pivot 12 (.pivot 2 (.pivot 8 (.pivot 9 (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 272)) (.leaf 40)) (.leaf 12)) (.leaf 199)) (.leaf 2)) (.leaf 290)) (.leaf 242))) (.leaf 54)) (.leaf 41)) (.leaf 58)) (.leaf 50)) [6, 16, 0] [11, 20, 15, 10, 5] (by decide +kernel)
theorem forces_012565 : ColourForcesClause fixedClauses [6, 16, 0] [20, 15, 10, 5] := by
  exact colour_tree_join 11 forces_012566 forces_012833
theorem forces_012868 : ColourForcesClause fixedClauses [16, 0] [6, 20, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 18 (.pivot 19 (.pivot 7 (.pivot 12 (.pivot 22 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 29) (.pivot 2 (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 36) (.leaf 99)) (.leaf 38)) (.leaf 10)) (.leaf 120))) (.leaf 30)) (.leaf 1)) (.leaf 37)) (.leaf 16)) (.pivot 11 (.pivot 14 (.pivot 12 (.pivot 13 (.leaf 29) (.leaf 30)) (.leaf 16)) (.leaf 124)) (.leaf 1))) (.pivot 7 (.pivot 12 (.pivot 22 (.pivot 2 (.pivot 11 (.pivot 13 (.pivot 14 (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 121) (.leaf 272)) (.leaf 38)) (.leaf 10)) (.leaf 229)) (.leaf 30)) (.leaf 1)) (.leaf 183)) (.leaf 37)) (.leaf 16)) (.leaf 203))) (.leaf 181)) (.leaf 221)) [16, 0] [6, 20, 15, 10, 5] (by decide +kernel)

#print axioms forces_012568
#print axioms forces_012699
#print axioms forces_012567
#print axioms forces_012802
#print axioms forces_012566
#print axioms forces_012833
#print axioms forces_012565
#print axioms forces_012868
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
