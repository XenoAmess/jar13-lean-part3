module

public import FiniteTopologyR865TenSplitMixed016_013TreeData
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow040
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow039
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow037
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow034
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow030
public import FiniteTopologyR865TenSplitMixed016_013TreeWindow020

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed016_013
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010758 : ColourForcesClause fixedClauses [] [1, 0, 18, 13, 3, 8] := by
  exact colour_tree_join 2 forces_010759 forces_010902
theorem forces_010422 : ColourForcesClause fixedClauses [] [0, 18, 13, 3, 8] := by
  exact colour_tree_join 1 forces_010423 forces_010758
theorem forces_010062 : ColourForcesClause fixedClauses [] [18, 13, 3, 8] := by
  exact colour_tree_join 0 forces_010063 forces_010422
theorem forces_009372 : ColourForcesClause fixedClauses [] [13, 3, 8] := by
  exact colour_tree_join 18 forces_009373 forces_010062
theorem forces_008078 : ColourForcesClause fixedClauses [] [3, 8] := by
  exact colour_tree_join 13 forces_008079 forces_009372
theorem forces_005462 : ColourForcesClause fixedClauses [] [8] := by
  exact colour_tree_join 3 forces_005463 forces_008078
theorem forces_000000 : ColourForcesClause fixedClauses [] [] := by
  exact colour_tree_join 8 forces_000001 forces_005462

#print axioms forces_010758
#print axioms forces_010422
#print axioms forces_010062
#print axioms forces_009372
#print axioms forces_008078
#print axioms forces_005462
#print axioms forces_000000
end FiniteTopology.R865TenTargetReplay.SplitMixed016_013
