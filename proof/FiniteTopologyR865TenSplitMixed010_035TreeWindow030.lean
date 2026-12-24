module

public import FiniteTopologyR865TenSplitMixed010_035TreeData
public import FiniteTopologyR865TenSplitMixed010_035TreeWindow029
public import FiniteTopologyR865TenSplitMixed010_035TreeWindow028
public import FiniteTopologyR865TenSplitMixed010_035TreeWindow024
public import FiniteTopologyR865TenSplitMixed010_035TreeWindow021
public import FiniteTopologyR865TenSplitMixed010_035TreeWindow015

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed010_035
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008488 : ColourForcesClause fixedClauses [] [14, 6, 4, 1, 0, 2] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 19 (.pivot 11 (.pivot 13 (.leaf 57) (.pivot 8 (.pivot 9 (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 15 (.pivot 16 (.leaf 77) (.leaf 109)) (.leaf 133)) (.leaf 137)) (.leaf 7)) (.leaf 80)) (.leaf 45)) (.leaf 67))) (.leaf 34)) (.leaf 143)) (.pivot 13 (.pivot 3 (.pivot 8 (.pivot 11 (.pivot 19 (.pivot 16 (.pivot 7 (.pivot 10 (.pivot 18 (.pivot 15 (.leaf 77) (.leaf 133)) (.leaf 137)) (.leaf 7)) (.leaf 80)) (.leaf 109)) (.leaf 143)) (.leaf 34)) (.leaf 67)) (.leaf 5)) (.leaf 59))) [] [14, 6, 4, 1, 0, 2] (by decide +kernel)
theorem forces_008348 : ColourForcesClause fixedClauses [] [6, 4, 1, 0, 2] := by
  exact colour_tree_join 14 forces_008349 forces_008488
theorem forces_008134 : ColourForcesClause fixedClauses [] [4, 1, 0, 2] := by
  exact colour_tree_join 6 forces_008135 forces_008348
theorem forces_007312 : ColourForcesClause fixedClauses [] [1, 0, 2] := by
  exact colour_tree_join 4 forces_007313 forces_008134
theorem forces_006314 : ColourForcesClause fixedClauses [] [0, 2] := by
  exact colour_tree_join 1 forces_006315 forces_007312
theorem forces_004266 : ColourForcesClause fixedClauses [] [2] := by
  exact colour_tree_join 0 forces_004267 forces_006314
theorem forces_000000 : ColourForcesClause fixedClauses [] [] := by
  exact colour_tree_join 2 forces_000001 forces_004266

#print axioms forces_008488
#print axioms forces_008348
#print axioms forces_008134
#print axioms forces_007312
#print axioms forces_006314
#print axioms forces_004266
#print axioms forces_000000
end FiniteTopology.R865TenTargetReplay.SplitMixed010_035
