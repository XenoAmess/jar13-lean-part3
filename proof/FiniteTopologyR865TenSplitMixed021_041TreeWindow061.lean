module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow060
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow059
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow058
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow055
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow047
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow030

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016784 : ColourForcesClause fixedClauses [] [1, 20, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 17 (.pivot 2 (.pivot 12 (.pivot 22 (.pivot 13 (.pivot 23 (.pivot 8 (.pivot 18 (.pivot 6 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 35) (.pivot 14 (.pivot 11 (.leaf 145) (.leaf 46)) (.leaf 229))) (.leaf 219)) (.pivot 14 (.pivot 11 (.pivot 16 (.pivot 19 (.leaf 29) (.leaf 199)) (.leaf 219)) (.leaf 46)) (.leaf 78))) (.leaf 0)) (.leaf 31)) (.leaf 4)) (.leaf 104)) (.leaf 5)) (.leaf 105)) (.leaf 100)) (.pivot 12 (.pivot 22 (.pivot 16 (.pivot 6 (.pivot 8 (.pivot 9 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 56)) (.leaf 31)) (.leaf 49)) (.leaf 4)) (.leaf 0)) (.leaf 55)) (.leaf 92)) (.leaf 25))) (.leaf 211)) (.leaf 71)) [] [1, 20, 15, 10, 0, 5] (by decide +kernel)
theorem forces_016494 : ColourForcesClause fixedClauses [] [20, 15, 10, 0, 5] := by
  exact colour_tree_join 1 forces_016495 forces_016784
theorem forces_016158 : ColourForcesClause fixedClauses [] [15, 10, 0, 5] := by
  exact colour_tree_join 20 forces_016159 forces_016494
theorem forces_015210 : ColourForcesClause fixedClauses [] [10, 0, 5] := by
  exact colour_tree_join 15 forces_015211 forces_016158
theorem forces_013002 : ColourForcesClause fixedClauses [] [0, 5] := by
  exact colour_tree_join 10 forces_013003 forces_015210
theorem forces_008420 : ColourForcesClause fixedClauses [] [5] := by
  exact colour_tree_join 0 forces_008421 forces_013002
theorem forces_000000 : ColourForcesClause fixedClauses [] [] := by
  exact colour_tree_join 5 forces_000001 forces_008420

#print axioms forces_016784
#print axioms forces_016494
#print axioms forces_016158
#print axioms forces_015210
#print axioms forces_013002
#print axioms forces_008420
#print axioms forces_000000
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
