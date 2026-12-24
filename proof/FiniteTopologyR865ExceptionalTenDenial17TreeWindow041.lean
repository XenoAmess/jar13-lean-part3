module

public import FiniteTopologyR865ExceptionalTenDenial17Clauses
public import FiniteTopologyR865ExceptionalTenDenial17TreeWindow040

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17

open R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem originalTreeForces010427 : ColourForcesClause originalTreeClauses [7] [6, 9, 3, 0, 1, 2] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 8 (.pivot 22 (.pivot 18 (.pivot 16 (.leaf 4) (.pivot 12 (.leaf 10) (.leaf 94))) (.pivot 5 (.pivot 16 (.leaf 4) (.pivot 10 (.pivot 20 (.pivot 14 (.leaf 9) (.leaf 91)) (.leaf 104)) (.leaf 39))) (.leaf 30))) (.pivot 18 (.pivot 12 (.leaf 10) (.pivot 10 (.pivot 13 (.pivot 19 (.pivot 28 (.pivot 5 (.pivot 20 (.pivot 15 (.pivot 21 (.leaf 144) (.leaf 62)) (.leaf 69)) (.leaf 47)) (.leaf 51)) (.leaf 109)) (.leaf 148)) (.leaf 27)) (.leaf 26))) (.leaf 192))) (.pivot 22 (.pivot 18 (.pivot 16 (.pivot 10 (.pivot 5 (.pivot 28 (.pivot 20 (.pivot 12 (.leaf 15) (.pivot 17 (.pivot 19 (.leaf 23) (.leaf 117)) (.leaf 44))) (.leaf 158)) (.leaf 225)) (.leaf 157)) (.leaf 262)) (.leaf 40)) (.leaf 153)) (.leaf 66))) (.pivot 8 (.pivot 16 (.pivot 22 (.leaf 4) (.leaf 191)) (.leaf 37)) (.pivot 16 (.pivot 22 (.pivot 5 (.pivot 12 (.pivot 18 (.pivot 13 (.pivot 23 (.leaf 22) (.leaf 87)) (.leaf 160)) (.leaf 153)) (.leaf 25)) (.leaf 157)) (.leaf 66)) (.leaf 37)))) [7] [6, 9, 3, 0, 1, 2] (by decide +kernel)
#print axioms originalTreeForces010427

theorem originalTreeForces010329 : ColourForcesClause originalTreeClauses [7] [9, 3, 0, 1, 2] := by
  exact colour_tree_join 6 originalTreeForces010330 originalTreeForces010427
#print axioms originalTreeForces010329

theorem originalTreeForces010191 : ColourForcesClause originalTreeClauses [7] [3, 0, 1, 2] := by
  exact colour_tree_join 9 originalTreeForces010192 originalTreeForces010329
#print axioms originalTreeForces010191

theorem originalTreeForces010011 : ColourForcesClause originalTreeClauses [7] [0, 1, 2] := by
  exact colour_tree_join 3 originalTreeForces010012 originalTreeForces010191
#print axioms originalTreeForces010011

theorem originalTreeForces010511 : ColourForcesClause originalTreeClauses [6] [7, 0, 1, 2] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 3 (.pivot 4 (.pivot 9 (.pivot 22 (.leaf 66) (.pivot 16 (.leaf 37) (.leaf 254))) (.pivot 5 (.leaf 157) (.pivot 19 (.leaf 226) (.leaf 110)))) (.pivot 5 (.leaf 157) (.leaf 260))) (.pivot 9 (.pivot 4 (.pivot 22 (.leaf 66) (.pivot 5 (.pivot 16 (.leaf 40) (.leaf 254)) (.leaf 51))) (.pivot 5 (.pivot 16 (.leaf 40) (.leaf 111)) (.leaf 260))) (.pivot 4 (.pivot 5 (.pivot 13 (.pivot 19 (.pivot 17 (.pivot 24 (.pivot 12 (.pivot 14 (.pivot 16 (.pivot 23 (.leaf 22) (.pivot 22 (.leaf 23) (.leaf 58))) (.leaf 254)) (.leaf 63)) (.leaf 264)) (.pivot 22 (.leaf 23) (.leaf 270))) (.leaf 103)) (.pivot 16 (.pivot 22 (.pivot 12 (.pivot 18 (.pivot 24 (.pivot 14 (.pivot 23 (.leaf 22) (.leaf 197)) (.leaf 63)) (.leaf 189)) (.leaf 34)) (.leaf 148)) (.leaf 194)) (.leaf 184))) (.leaf 31)) (.pivot 22 (.pivot 16 (.pivot 10 (.pivot 18 (.pivot 13 (.pivot 23 (.pivot 15 (.leaf 14) (.leaf 55)) (.leaf 53)) (.leaf 31)) (.leaf 30)) (.leaf 252)) (.leaf 93)) (.leaf 51))) (.pivot 5 (.pivot 16 (.pivot 17 (.pivot 24 (.pivot 19 (.pivot 12 (.pivot 23 (.pivot 15 (.leaf 14) (.leaf 52)) (.leaf 232)) (.leaf 25)) (.leaf 83)) (.leaf 112)) (.leaf 81)) (.leaf 37)) (.leaf 260))))) (.leaf 234)) [6] [7, 0, 1, 2] (by decide +kernel)
#print axioms originalTreeForces010511

theorem originalTreeForces010612 : ColourForcesClause originalTreeClauses [] [6, 7, 0, 1, 2] := by
  exact ColourTree.check_sound (.pivot 3 (.pivot 9 (.pivot 4 (.pivot 8 (.pivot 5 (.pivot 16 (.leaf 37) (.leaf 254)) (.pivot 22 (.leaf 191) (.leaf 51))) (.leaf 234)) (.pivot 5 (.pivot 8 (.pivot 16 (.leaf 93) (.leaf 111)) (.leaf 234)) (.leaf 260))) (.pivot 8 (.pivot 22 (.pivot 16 (.pivot 4 (.pivot 23 (.pivot 17 (.pivot 5 (.pivot 13 (.leaf 22) (.leaf 31)) (.pivot 19 (.leaf 23) (.leaf 110))) (.leaf 103)) (.leaf 92)) (.pivot 5 (.pivot 23 (.pivot 15 (.leaf 14) (.leaf 52)) (.leaf 92)) (.leaf 260))) (.leaf 254)) (.leaf 38)) (.leaf 234))) (.pivot 9 (.pivot 4 (.pivot 8 (.pivot 5 (.pivot 14 (.pivot 12 (.pivot 18 (.pivot 20 (.leaf 9) (.pivot 19 (.pivot 13 (.pivot 24 (.pivot 16 (.pivot 23 (.leaf 22) (.leaf 80)) (.leaf 254)) (.leaf 256)) (.leaf 31)) (.leaf 77))) (.leaf 35)) (.leaf 134)) (.leaf 63)) (.leaf 253)) (.leaf 234)) (.leaf 99)) (.pivot 4 (.pivot 8 (.pivot 5 (.pivot 12 (.pivot 22 (.pivot 16 (.pivot 18 (.pivot 13 (.pivot 19 (.pivot 17 (.leaf 23) (.leaf 103)) (.leaf 247)) (.leaf 31)) (.leaf 35)) (.leaf 254)) (.leaf 38)) (.leaf 134)) (.leaf 253)) (.leaf 234)) (.leaf 99)))) [] [6, 7, 0, 1, 2] (by decide +kernel)
#print axioms originalTreeForces010612

theorem originalTreeForces010510 : ColourForcesClause originalTreeClauses [] [7, 0, 1, 2] := by
  exact colour_tree_join 6 originalTreeForces010511 originalTreeForces010612
#print axioms originalTreeForces010510

theorem originalTreeForces010010 : ColourForcesClause originalTreeClauses [] [0, 1, 2] := by
  exact colour_tree_join 7 originalTreeForces010011 originalTreeForces010510
#print axioms originalTreeForces010010

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17
