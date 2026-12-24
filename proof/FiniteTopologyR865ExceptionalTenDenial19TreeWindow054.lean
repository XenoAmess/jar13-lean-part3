module

public import FiniteTopologyR865ExceptionalTenDenial19Clauses
public import FiniteTopologyR865ExceptionalTenDenial19TreeWindow053

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial19

open R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem originalTreeForces013041 : ColourForcesClause originalTreeClauses [9, 33, 5, 3, 1] [15, 7, 8, 4, 0, 2] := by
  exact ColourTree.check_sound (.leaf 229) [9, 33, 5, 3, 1] [15, 7, 8, 4, 0, 2] (by decide +kernel)
#print axioms originalTreeForces013041

theorem originalTreeForces012809 : ColourForcesClause originalTreeClauses [9, 33, 5, 3, 1] [7, 8, 4, 0, 2] := by
  exact colour_tree_join 15 originalTreeForces012810 originalTreeForces013041
#print axioms originalTreeForces012809

theorem originalTreeForces013042 : ColourForcesClause originalTreeClauses [33, 5, 3, 1] [9, 7, 8, 4, 0, 2] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 18 (.pivot 10 (.pivot 12 (.pivot 21 (.pivot 11 (.pivot 29 (.leaf 12) (.leaf 164)) (.leaf 50)) (.leaf 36)) (.pivot 11 (.pivot 29 (.leaf 12) (.leaf 164)) (.leaf 50))) (.pivot 6 (.pivot 12 (.pivot 29 (.pivot 11 (.leaf 12) (.leaf 50)) (.leaf 164)) (.pivot 27 (.pivot 21 (.pivot 11 (.pivot 29 (.leaf 12) (.leaf 164)) (.leaf 50)) (.leaf 36)) (.leaf 129))) (.leaf 130))) (.leaf 105)) (.leaf 161)) [33, 5, 3, 1] [9, 7, 8, 4, 0, 2] (by decide +kernel)
#print axioms originalTreeForces013042

theorem originalTreeForces012808 : ColourForcesClause originalTreeClauses [33, 5, 3, 1] [7, 8, 4, 0, 2] := by
  exact colour_tree_join 9 originalTreeForces012809 originalTreeForces013042
#print axioms originalTreeForces012808

theorem originalTreeForces013077 : ColourForcesClause originalTreeClauses [5, 3, 1] [33, 7, 8, 4, 0, 2] := by
  exact ColourTree.check_sound (.leaf 192) [5, 3, 1] [33, 7, 8, 4, 0, 2] (by decide +kernel)
#print axioms originalTreeForces013077

theorem originalTreeForces012807 : ColourForcesClause originalTreeClauses [5, 3, 1] [7, 8, 4, 0, 2] := by
  exact colour_tree_join 33 originalTreeForces012808 originalTreeForces013077
#print axioms originalTreeForces012807

theorem originalTreeForces012333 : ColourForcesClause originalTreeClauses [5, 3, 1] [8, 4, 0, 2] := by
  exact colour_tree_join 7 originalTreeForces012334 originalTreeForces012807
#print axioms originalTreeForces012333

theorem originalTreeForces013078 : ColourForcesClause originalTreeClauses [3, 1] [5, 8, 4, 0, 2] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 9 (.pivot 23 (.pivot 10 (.pivot 33 (.pivot 11 (.pivot 29 (.pivot 14 (.pivot 32 (.pivot 20 (.pivot 34 (.pivot 35 (.pivot 18 (.leaf 25) (.pivot 12 (.leaf 26) (.pivot 16 (.leaf 22) (.pivot 6 (.leaf 29) (.pivot 19 (.leaf 28) (.pivot 13 (.leaf 1) (.pivot 15 (.leaf 12) (.leaf 244)))))))) (.leaf 203)) (.pivot 28 (.pivot 35 (.pivot 19 (.leaf 13) (.leaf 91)) (.leaf 203)) (.leaf 112))) (.leaf 34)) (.pivot 20 (.pivot 34 (.pivot 18 (.pivot 35 (.leaf 25) (.leaf 203)) (.leaf 56)) (.pivot 35 (.pivot 19 (.leaf 28) (.leaf 91)) (.leaf 203))) (.leaf 34))) (.pivot 32 (.pivot 12 (.leaf 26) (.leaf 155)) (.pivot 12 (.pivot 20 (.pivot 21 (.leaf 0) (.leaf 79)) (.leaf 34)) (.leaf 155)))) (.leaf 190)) (.leaf 206)) (.leaf 80)) (.pivot 11 (.pivot 33 (.pivot 29 (.pivot 20 (.pivot 32 (.pivot 34 (.pivot 6 (.leaf 29) (.leaf 163)) (.pivot 12 (.leaf 26) (.pivot 14 (.pivot 19 (.pivot 28 (.leaf 24) (.leaf 112)) (.leaf 90)) (.leaf 155)))) (.pivot 12 (.pivot 34 (.pivot 6 (.leaf 29) (.leaf 163)) (.pivot 19 (.pivot 14 (.pivot 28 (.leaf 24) (.leaf 112)) (.pivot 15 (.leaf 12) (.leaf 95))) (.leaf 90))) (.leaf 261))) (.leaf 34)) (.leaf 190)) (.leaf 80)) (.leaf 206))) (.leaf 137)) (.leaf 57)) (.leaf 33)) [3, 1] [5, 8, 4, 0, 2] (by decide +kernel)
#print axioms originalTreeForces013078

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial19
