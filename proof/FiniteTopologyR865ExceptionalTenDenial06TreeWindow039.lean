module

public import FiniteTopologyR865ExceptionalTenDenial06Clauses
public import FiniteTopologyR865ExceptionalTenDenial06TreeWindow038
public import FiniteTopologyR865ExceptionalTenDenial06TreeWindow035
public import FiniteTopologyR865ExceptionalTenDenial06TreeWindow033
public import FiniteTopologyR865ExceptionalTenDenial06TreeWindow031

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06

open R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem originalTreeForces009654 : ColourForcesClause originalTreeClauses [15, 17] [8, 12, 7, 2, 0, 1] := by
  exact ColourTree.check_sound (.pivot 22 (.pivot 3 (.pivot 5 (.pivot 13 (.pivot 10 (.pivot 23 (.pivot 14 (.pivot 6 (.leaf 16) (.pivot 16 (.pivot 4 (.leaf 1) (.leaf 152)) (.leaf 81))) (.leaf 213)) (.leaf 145)) (.pivot 23 (.pivot 18 (.pivot 19 (.pivot 4 (.pivot 25 (.leaf 25) (.leaf 237)) (.leaf 152)) (.leaf 30)) (.leaf 27)) (.leaf 35))) (.leaf 75)) (.pivot 13 (.pivot 23 (.pivot 10 (.pivot 14 (.pivot 25 (.leaf 25) (.pivot 26 (.leaf 22) (.leaf 91))) (.leaf 105)) (.leaf 50)) (.leaf 92)) (.leaf 75))) (.leaf 44)) (.leaf 96)) [15, 17] [8, 12, 7, 2, 0, 1] (by decide +kernel)
#print axioms originalTreeForces009654

theorem originalTreeForces009552 : ColourForcesClause originalTreeClauses [15, 17] [12, 7, 2, 0, 1] := by
  exact colour_tree_join 8 originalTreeForces009553 originalTreeForces009654
#print axioms originalTreeForces009552

theorem originalTreeForces009697 : ColourForcesClause originalTreeClauses [17] [15, 12, 7, 2, 0, 1] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 3 (.pivot 10 (.pivot 5 (.pivot 13 (.pivot 18 (.pivot 20 (.pivot 23 (.pivot 6 (.pivot 24 (.leaf 10) (.pivot 26 (.leaf 22) (.leaf 89))) (.leaf 54)) (.leaf 98)) (.leaf 173)) (.leaf 190)) (.pivot 18 (.pivot 21 (.pivot 20 (.pivot 19 (.leaf 63) (.leaf 94)) (.leaf 173)) (.leaf 175)) (.leaf 31))) (.leaf 53)) (.leaf 47)) (.leaf 52)) (.leaf 45)) [17] [15, 12, 7, 2, 0, 1] (by decide +kernel)
#print axioms originalTreeForces009697

theorem originalTreeForces009551 : ColourForcesClause originalTreeClauses [17] [12, 7, 2, 0, 1] := by
  exact colour_tree_join 15 originalTreeForces009552 originalTreeForces009697
#print axioms originalTreeForces009551

theorem originalTreeForces008777 : ColourForcesClause originalTreeClauses [17] [7, 2, 0, 1] := by
  exact colour_tree_join 12 originalTreeForces008778 originalTreeForces009551
#print axioms originalTreeForces008777

theorem originalTreeForces008075 : ColourForcesClause originalTreeClauses [17] [2, 0, 1] := by
  exact colour_tree_join 7 originalTreeForces008076 originalTreeForces008777
#print axioms originalTreeForces008075

theorem originalTreeForces007647 : ColourForcesClause originalTreeClauses [17] [0, 1] := by
  exact colour_tree_join 2 originalTreeForces007648 originalTreeForces008075
#print axioms originalTreeForces007647

theorem originalTreeForces006553 : ColourForcesClause originalTreeClauses [17] [1] := by
  exact colour_tree_join 0 originalTreeForces006554 originalTreeForces007647
#print axioms originalTreeForces006553

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06
