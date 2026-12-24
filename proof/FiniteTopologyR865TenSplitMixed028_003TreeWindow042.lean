module

public import FiniteTopologyR865TenSplitMixed028_003TreeData
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow041
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow040
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow033
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow021

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_003
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010977 : ColourForcesClause fixedClauses [0] [2, 5, 4, 3] := by
  exact colour_tree_join 1 forces_010978 forces_011161
theorem forces_011162 : ColourForcesClause fixedClauses [] [0, 2, 5, 4, 3] := by
  exact ColourTree.check_sound (.leaf 32) [] [0, 2, 5, 4, 3] (by decide +kernel)
theorem forces_010976 : ColourForcesClause fixedClauses [] [2, 5, 4, 3] := by
  exact colour_tree_join 0 forces_010977 forces_011162
theorem forces_010570 : ColourForcesClause fixedClauses [] [5, 4, 3] := by
  exact colour_tree_join 2 forces_010571 forces_010976
theorem forces_008926 : ColourForcesClause fixedClauses [] [4, 3] := by
  exact colour_tree_join 5 forces_008927 forces_010570
theorem forces_005582 : ColourForcesClause fixedClauses [] [3] := by
  exact colour_tree_join 4 forces_005583 forces_008926
theorem forces_000000 : ColourForcesClause fixedClauses [] [] := by
  exact colour_tree_join 3 forces_000001 forces_005582

#print axioms forces_010977
#print axioms forces_011162
#print axioms forces_010976
#print axioms forces_010570
#print axioms forces_008926
#print axioms forces_005582
#print axioms forces_000000
end FiniteTopology.R865TenTargetReplay.SplitMixed028_003
