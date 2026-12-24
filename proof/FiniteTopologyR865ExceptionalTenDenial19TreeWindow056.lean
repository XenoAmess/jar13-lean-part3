module

public import FiniteTopologyR865ExceptionalTenDenial19Clauses
public import FiniteTopologyR865ExceptionalTenDenial19TreeWindow055

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial19

open R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem originalTreeForces013537 : ColourForcesClause originalTreeClauses [11, 7, 4, 8, 1] [20, 18, 5, 3, 0, 2] := by
  exact ColourTree.check_sound (.leaf 34) [11, 7, 4, 8, 1] [20, 18, 5, 3, 0, 2] (by decide +kernel)
#print axioms originalTreeForces013537

theorem originalTreeForces013325 : ColourForcesClause originalTreeClauses [11, 7, 4, 8, 1] [18, 5, 3, 0, 2] := by
  exact colour_tree_join 20 originalTreeForces013326 originalTreeForces013537
#print axioms originalTreeForces013325

theorem originalTreeForces013538 : ColourForcesClause originalTreeClauses [7, 4, 8, 1] [11, 18, 5, 3, 0, 2] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 12 (.pivot 33 (.pivot 20 (.leaf 176) (.leaf 34)) (.pivot 29 (.pivot 9 (.pivot 6 (.leaf 130) (.pivot 20 (.pivot 27 (.leaf 129) (.pivot 14 (.pivot 23 (.pivot 32 (.pivot 15 (.leaf 95) (.pivot 19 (.pivot 34 (.leaf 124) (.leaf 11)) (.pivot 16 (.leaf 208) (.leaf 245)))) (.leaf 56)) (.leaf 204)) (.leaf 205))) (.leaf 34))) (.leaf 50)) (.leaf 51))) (.leaf 262)) (.pivot 12 (.pivot 20 (.pivot 33 (.leaf 176) (.pivot 29 (.pivot 9 (.pivot 6 (.pivot 23 (.pivot 14 (.pivot 28 (.pivot 34 (.leaf 29) (.pivot 32 (.pivot 22 (.leaf 10) (.leaf 263)) (.leaf 56))) (.pivot 13 (.leaf 14) (.pivot 32 (.pivot 15 (.leaf 161) (.leaf 6)) (.leaf 56)))) (.leaf 205)) (.leaf 204)) (.leaf 240)) (.leaf 50)) (.leaf 51))) (.leaf 34)) (.leaf 262))) [7, 4, 8, 1] [11, 18, 5, 3, 0, 2] (by decide +kernel)
#print axioms originalTreeForces013538

theorem originalTreeForces013324 : ColourForcesClause originalTreeClauses [7, 4, 8, 1] [18, 5, 3, 0, 2] := by
  exact colour_tree_join 11 originalTreeForces013325 originalTreeForces013538
#print axioms originalTreeForces013324

theorem originalTreeForces013236 : ColourForcesClause originalTreeClauses [7, 4, 8, 1] [5, 3, 0, 2] := by
  exact colour_tree_join 18 originalTreeForces013237 originalTreeForces013324
#print axioms originalTreeForces013236

theorem originalTreeForces013601 : ColourForcesClause originalTreeClauses [4, 8, 1] [7, 5, 3, 0, 2] := by
  exact ColourTree.check_sound (.leaf 33) [4, 8, 1] [7, 5, 3, 0, 2] (by decide +kernel)
#print axioms originalTreeForces013601

theorem originalTreeForces013235 : ColourForcesClause originalTreeClauses [4, 8, 1] [5, 3, 0, 2] := by
  exact colour_tree_join 7 originalTreeForces013236 originalTreeForces013601
#print axioms originalTreeForces013235

theorem originalTreeForces013183 : ColourForcesClause originalTreeClauses [4, 8, 1] [3, 0, 2] := by
  exact colour_tree_join 5 originalTreeForces013184 originalTreeForces013235
#print axioms originalTreeForces013183

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial19
