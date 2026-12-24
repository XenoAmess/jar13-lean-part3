module

public import FiniteTopologyR865TenSplitMixed028_056TreeData
public import FiniteTopologyR865TenSplitMixed028_056TreeWindow029
public import FiniteTopologyR865TenSplitMixed028_056TreeWindow032
public import FiniteTopologyR865TenSplitMixed028_056TreeWindow024
public import FiniteTopologyR865TenSplitMixed028_056TreeWindow016

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_056
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007370 : ColourForcesClause fixedClauses [] [4, 5] := by
  exact colour_tree_join 3 forces_007371 forces_008886
theorem forces_004936 : ColourForcesClause fixedClauses [] [5] := by
  exact colour_tree_join 4 forces_004937 forces_007370
theorem forces_000000 : ColourForcesClause fixedClauses [] [] := by
  exact colour_tree_join 5 forces_000001 forces_004936

#print axioms forces_007370
#print axioms forces_004936
#print axioms forces_000000
end FiniteTopology.R865TenTargetReplay.SplitMixed028_056
