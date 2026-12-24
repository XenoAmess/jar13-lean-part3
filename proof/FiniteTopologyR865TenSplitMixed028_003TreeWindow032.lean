module

public import FiniteTopologyR865TenSplitMixed028_003TreeData
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow031

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_003
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008326 : ColourForcesClause fixedClauses [1, 7, 14, 4] [2, 6, 5, 3] := by
  exact ColourTree.check_sound (.pivot 0 (.pivot 8 (.pivot 15 (.leaf 49) (.pivot 18 (.pivot 11 (.leaf 75) (.pivot 16 (.leaf 57) (.pivot 9 (.leaf 0) (.pivot 10 (.pivot 12 (.leaf 76) (.pivot 13 (.leaf 245) (.leaf 104))) (.leaf 25))))) (.pivot 16 (.leaf 57) (.pivot 10 (.pivot 17 (.leaf 103) (.leaf 267)) (.leaf 25))))) (.pivot 11 (.pivot 18 (.leaf 75) (.pivot 15 (.leaf 106) (.pivot 17 (.pivot 20 (.leaf 107) (.leaf 199)) (.leaf 213)))) (.pivot 10 (.pivot 15 (.leaf 246) (.pivot 18 (.pivot 13 (.leaf 245) (.leaf 104)) (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 12 (.leaf 244) (.pivot 9 (.leaf 247) (.pivot 16 (.leaf 193) (.pivot 19 (.leaf 243) (.leaf 68))))) (.leaf 199)) (.leaf 213)) (.leaf 104)))) (.leaf 17)))) (.leaf 32)) [1, 7, 14, 4] [2, 6, 5, 3] (by decide +kernel)
theorem forces_008212 : ColourForcesClause fixedClauses [1, 7, 14, 4] [6, 5, 3] := by
  exact colour_tree_join 2 forces_008213 forces_008326
theorem forces_008385 : ColourForcesClause fixedClauses [7, 14, 4] [1, 6, 5, 3] := by
  exact ColourTree.check_sound (.pivot 2 (.pivot 0 (.pivot 10 (.pivot 18 (.leaf 183) (.pivot 15 (.leaf 6) (.pivot 8 (.leaf 3) (.pivot 11 (.leaf 109) (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 12 (.leaf 244) (.pivot 9 (.leaf 247) (.pivot 16 (.leaf 193) (.pivot 19 (.leaf 243) (.leaf 68))))) (.leaf 199)) (.leaf 213)) (.leaf 104)))))) (.pivot 8 (.pivot 11 (.pivot 15 (.leaf 49) (.leaf 25)) (.leaf 263)) (.leaf 17))) (.pivot 8 (.pivot 15 (.leaf 49) (.pivot 16 (.leaf 57) (.leaf 10))) (.pivot 10 (.pivot 16 (.leaf 193) (.leaf 99)) (.leaf 17)))) (.pivot 0 (.pivot 10 (.pivot 15 (.leaf 246) (.pivot 16 (.leaf 193) (.leaf 289))) (.pivot 12 (.pivot 9 (.pivot 16 (.leaf 71) (.leaf 4)) (.leaf 1)) (.leaf 186))) (.leaf 32))) [7, 14, 4] [1, 6, 5, 3] (by decide +kernel)
theorem forces_008211 : ColourForcesClause fixedClauses [7, 14, 4] [6, 5, 3] := by
  exact colour_tree_join 1 forces_008212 forces_008385
theorem forces_008445 : ColourForcesClause fixedClauses [2, 14, 4] [7, 6, 5, 3] := by
  exact ColourTree.check_sound (.pivot 0 (.pivot 10 (.pivot 1 (.pivot 8 (.leaf 3) (.leaf 69)) (.pivot 11 (.leaf 109) (.leaf 152))) (.leaf 46)) (.pivot 1 (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 12 (.leaf 96) (.pivot 20 (.pivot 9 (.leaf 1) (.pivot 16 (.leaf 4) (.pivot 19 (.leaf 168) (.pivot 8 (.pivot 11 (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 111)) (.leaf 112)) (.leaf 152)) (.leaf 69))))) (.leaf 216))) (.pivot 12 (.leaf 96) (.pivot 9 (.leaf 1) (.leaf 217)))) (.leaf 80)) (.leaf 46)) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 12 (.pivot 9 (.pivot 20 (.pivot 16 (.pivot 19 (.leaf 77) (.pivot 11 (.pivot 8 (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 21)) (.leaf 231)) (.leaf 69)) (.leaf 53))) (.pivot 8 (.pivot 11 (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 73)) (.leaf 10)) (.leaf 152)) (.leaf 69))) (.pivot 11 (.pivot 16 (.pivot 19 (.pivot 8 (.pivot 15 (.pivot 18 (.leaf 68) (.leaf 199)) (.leaf 275)) (.leaf 69)) (.leaf 200)) (.leaf 298)) (.leaf 152))) (.leaf 121)) (.leaf 274)) (.pivot 8 (.pivot 9 (.pivot 18 (.pivot 11 (.pivot 15 (.pivot 12 (.pivot 16 (.pivot 19 (.leaf 68) (.leaf 265)) (.leaf 299)) (.leaf 274)) (.leaf 278)) (.leaf 152)) (.leaf 267)) (.leaf 121)) (.leaf 69))) (.leaf 80)) (.leaf 46)))) [2, 14, 4] [7, 6, 5, 3] (by decide +kernel)
theorem forces_008546 : ColourForcesClause fixedClauses [14, 4] [2, 7, 6, 5, 3] := by
  exact ColourTree.check_sound (.pivot 1 (.pivot 0 (.pivot 8 (.pivot 11 (.pivot 18 (.pivot 15 (.pivot 12 (.leaf 12) (.pivot 9 (.leaf 0) (.pivot 16 (.leaf 10) (.pivot 19 (.leaf 21) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 216)) (.leaf 217)) (.leaf 80)) (.leaf 46)))))) (.pivot 12 (.leaf 12) (.pivot 9 (.leaf 0) (.leaf 112)))) (.pivot 12 (.leaf 12) (.leaf 111))) (.leaf 152)) (.leaf 69)) (.leaf 32)) (.pivot 0 (.pivot 9 (.pivot 12 (.pivot 19 (.pivot 8 (.pivot 10 (.pivot 13 (.pivot 16 (.pivot 20 (.pivot 17 (.leaf 77) (.pivot 11 (.pivot 15 (.pivot 18 (.leaf 68) (.leaf 267)) (.leaf 278)) (.leaf 152))) (.pivot 11 (.pivot 15 (.pivot 18 (.leaf 68) (.leaf 199)) (.leaf 275)) (.leaf 152))) (.pivot 20 (.pivot 17 (.pivot 11 (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 290)) (.leaf 289)) (.leaf 152)) (.leaf 251)) (.leaf 249))) (.leaf 80)) (.leaf 46)) (.leaf 69)) (.pivot 11 (.pivot 18 (.pivot 8 (.pivot 15 (.pivot 13 (.pivot 10 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 174)) (.leaf 172)) (.leaf 46)) (.leaf 80)) (.leaf 279)) (.leaf 69)) (.leaf 208)) (.leaf 152))) (.leaf 276)) (.leaf 277)) (.leaf 32))) [14, 4] [2, 7, 6, 5, 3] (by decide +kernel)
theorem forces_008444 : ColourForcesClause fixedClauses [14, 4] [7, 6, 5, 3] := by
  exact colour_tree_join 2 forces_008445 forces_008546
theorem forces_008210 : ColourForcesClause fixedClauses [14, 4] [6, 5, 3] := by
  exact colour_tree_join 7 forces_008211 forces_008444

#print axioms forces_008326
#print axioms forces_008212
#print axioms forces_008385
#print axioms forces_008211
#print axioms forces_008445
#print axioms forces_008546
#print axioms forces_008444
#print axioms forces_008210
end FiniteTopology.R865TenTargetReplay.SplitMixed028_003
