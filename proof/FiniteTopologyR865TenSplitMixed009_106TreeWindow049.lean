module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow048
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow046
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow045
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow041
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow036
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow024

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012162 : ColourForcesClause fixedClauses [] [5, 14, 0, 2, 1, 3] := by
  exact colour_tree_join 4 forces_012163 forces_012334
theorem forces_011836 : ColourForcesClause fixedClauses [] [14, 0, 2, 1, 3] := by
  exact colour_tree_join 5 forces_011837 forces_012162
theorem forces_011500 : ColourForcesClause fixedClauses [] [0, 2, 1, 3] := by
  exact colour_tree_join 14 forces_011501 forces_011836
theorem forces_010638 : ColourForcesClause fixedClauses [] [2, 1, 3] := by
  exact colour_tree_join 0 forces_010639 forces_011500
theorem forces_009172 : ColourForcesClause fixedClauses [] [1, 3] := by
  exact colour_tree_join 2 forces_009173 forces_010638
theorem forces_006176 : ColourForcesClause fixedClauses [] [3] := by
  exact colour_tree_join 1 forces_006177 forces_009172
theorem forces_000000 : ColourForcesClause fixedClauses [] [] := by
  exact colour_tree_join 3 forces_000001 forces_006176

#print axioms forces_012162
#print axioms forces_011836
#print axioms forces_011500
#print axioms forces_010638
#print axioms forces_009172
#print axioms forces_006176
#print axioms forces_000000
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
