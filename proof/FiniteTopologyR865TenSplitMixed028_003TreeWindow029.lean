module

public import FiniteTopologyR865TenSplitMixed028_003TreeData
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow028

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_003
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007305 : ColourForcesClause fixedClauses [1, 6, 4] [5, 3] := by
  exact colour_tree_join 2 forces_007306 forces_007507
theorem forces_007649 : ColourForcesClause fixedClauses [10, 0, 2, 6, 4] [1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 14 (.pivot 18 (.leaf 183) (.pivot 15 (.leaf 6) (.pivot 8 (.leaf 3) (.pivot 11 (.leaf 109) (.pivot 13 (.pivot 17 (.pivot 16 (.leaf 84) (.pivot 9 (.leaf 91) (.pivot 19 (.leaf 48) (.pivot 12 (.leaf 90) (.leaf 68))))) (.leaf 213)) (.leaf 104)))))) (.pivot 11 (.leaf 109) (.pivot 18 (.pivot 13 (.leaf 29) (.leaf 104)) (.pivot 8 (.leaf 3) (.pivot 13 (.pivot 15 (.leaf 6) (.pivot 17 (.pivot 20 (.pivot 9 (.leaf 91) (.pivot 12 (.leaf 90) (.pivot 16 (.leaf 163) (.pivot 19 (.leaf 161) (.leaf 68))))) (.leaf 199)) (.leaf 213))) (.leaf 104)))))) (.pivot 14 (.pivot 18 (.pivot 15 (.leaf 6) (.pivot 17 (.leaf 127) (.leaf 278))) (.pivot 15 (.leaf 6) (.pivot 17 (.pivot 11 (.leaf 109) (.pivot 8 (.leaf 3) (.pivot 13 (.pivot 20 (.pivot 9 (.leaf 248) (.pivot 12 (.leaf 242) (.pivot 16 (.leaf 84) (.pivot 19 (.leaf 48) (.leaf 68))))) (.leaf 199)) (.leaf 104)))) (.leaf 267)))) (.pivot 8 (.leaf 3) (.pivot 11 (.leaf 109) (.pivot 15 (.leaf 6) (.leaf 49)))))) [10, 0, 2, 6, 4] [1, 5, 3] (by decide +kernel)
theorem forces_007732 : ColourForcesClause fixedClauses [0, 2, 6, 4] [10, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 7 (.pivot 8 (.pivot 11 (.pivot 15 (.leaf 49) (.leaf 25)) (.leaf 263)) (.leaf 17)) (.pivot 18 (.pivot 15 (.pivot 17 (.leaf 7) (.pivot 11 (.pivot 20 (.leaf 30) (.pivot 8 (.pivot 13 (.leaf 28) (.pivot 9 (.leaf 283) (.pivot 12 (.leaf 284) (.pivot 16 (.leaf 84) (.pivot 19 (.leaf 48) (.leaf 77)))))) (.leaf 17))) (.leaf 263))) (.leaf 25)) (.pivot 15 (.pivot 17 (.leaf 7) (.leaf 267)) (.leaf 25)))) (.pivot 7 (.pivot 11 (.pivot 18 (.pivot 8 (.pivot 13 (.leaf 28) (.pivot 15 (.pivot 17 (.leaf 7) (.pivot 20 (.leaf 30) (.pivot 9 (.leaf 91) (.pivot 12 (.leaf 90) (.pivot 16 (.leaf 258) (.pivot 19 (.leaf 287) (.leaf 77))))))) (.leaf 25))) (.leaf 17)) (.pivot 13 (.leaf 28) (.leaf 159))) (.leaf 263)) (.pivot 18 (.pivot 15 (.pivot 8 (.pivot 11 (.pivot 13 (.leaf 28) (.pivot 17 (.leaf 7) (.pivot 20 (.leaf 30) (.pivot 12 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 68) (.leaf 243)) (.leaf 193)) (.leaf 247)) (.leaf 244))))) (.leaf 263)) (.leaf 17)) (.leaf 25)) (.leaf 262)))) [0, 2, 6, 4] [10, 1, 5, 3] (by decide +kernel)
theorem forces_007648 : ColourForcesClause fixedClauses [0, 2, 6, 4] [1, 5, 3] := by
  exact colour_tree_join 10 forces_007649 forces_007732
theorem forces_007818 : ColourForcesClause fixedClauses [7, 2, 6, 4] [0, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 16 (.leaf 84) (.pivot 19 (.leaf 48) (.pivot 18 (.pivot 15 (.pivot 11 (.leaf 75) (.leaf 53)) (.leaf 10)) (.leaf 21)))) (.pivot 19 (.pivot 12 (.leaf 90) (.pivot 10 (.pivot 13 (.leaf 161) (.leaf 194)) (.leaf 261))) (.pivot 10 (.pivot 16 (.leaf 163) (.pivot 18 (.pivot 15 (.pivot 8 (.pivot 11 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 200)) (.leaf 265)) (.leaf 196)) (.leaf 53)) (.leaf 99)) (.leaf 10)) (.leaf 21))) (.pivot 9 (.leaf 91) (.leaf 282))))) [7, 2, 6, 4] [0, 1, 5, 3] (by decide +kernel)
theorem forces_007860 : ColourForcesClause fixedClauses [14, 2, 6, 4] [7, 0, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 19 (.leaf 48) (.pivot 18 (.pivot 15 (.pivot 9 (.leaf 283) (.pivot 11 (.pivot 8 (.pivot 13 (.pivot 20 (.pivot 12 (.leaf 242) (.pivot 10 (.pivot 17 (.leaf 72) (.leaf 265)) (.leaf 261))) (.leaf 200)) (.leaf 196)) (.leaf 0)) (.leaf 53))) (.leaf 231)) (.leaf 21))) [14, 2, 6, 4] [7, 0, 1, 5, 3] (by decide +kernel)
theorem forces_007884 : ColourForcesClause fixedClauses [8, 2, 6, 4] [14, 7, 0, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 18 (.pivot 15 (.pivot 12 (.pivot 19 (.pivot 9 (.pivot 16 (.leaf 68) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 298)) (.leaf 299)) (.leaf 300)) (.leaf 193))) (.pivot 16 (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 301)) (.leaf 247)) (.leaf 270)) (.leaf 282)) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 298)) (.leaf 247)) (.leaf 270)) (.leaf 193)))) (.pivot 13 (.pivot 10 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 200)) (.leaf 265)) (.leaf 260)) (.leaf 196))) (.pivot 13 (.pivot 10 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 244)) (.leaf 264)) (.leaf 261)) (.leaf 194))) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 12 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 77) (.leaf 231)) (.leaf 10)) (.leaf 8)) (.leaf 235)) (.leaf 275)) (.leaf 278)) (.leaf 292)) (.leaf 25))) (.pivot 13 (.pivot 10 (.pivot 17 (.pivot 20 (.pivot 12 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 77) (.leaf 21)) (.leaf 73)) (.leaf 230)) (.leaf 76)) (.leaf 199)) (.leaf 267)) (.leaf 262)) (.leaf 159))) (.pivot 18 (.pivot 15 (.pivot 12 (.pivot 19 (.pivot 9 (.pivot 16 (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 77) (.leaf 107)) (.leaf 266)) (.leaf 104)) (.leaf 263)) (.leaf 83)) (.leaf 74)) (.leaf 53)) (.leaf 12)) (.leaf 106)) (.leaf 75))) [8, 2, 6, 4] [14, 7, 0, 1, 5, 3] (by decide +kernel)
theorem forces_007993 : ColourForcesClause fixedClauses [2, 6, 4] [8, 14, 7, 0, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 19 (.pivot 15 (.pivot 12 (.pivot 9 (.pivot 17 (.pivot 13 (.pivot 10 (.pivot 20 (.leaf 77) (.leaf 202)) (.leaf 17)) (.leaf 198)) (.leaf 103)) (.leaf 0)) (.leaf 195)) (.leaf 49)) (.leaf 201)) (.leaf 57)) [2, 6, 4] [8, 14, 7, 0, 1, 5, 3] (by decide +kernel)

#print axioms forces_007305
#print axioms forces_007649
#print axioms forces_007732
#print axioms forces_007648
#print axioms forces_007818
#print axioms forces_007860
#print axioms forces_007884
#print axioms forces_007993
end FiniteTopology.R865TenTargetReplay.SplitMixed028_003
