module

public import FiniteTopologyR865TenSplitMixed028_003TreeData
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow029

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_003
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007883 : ColourForcesClause fixedClauses [2, 6, 4] [14, 7, 0, 1, 5, 3] := by
  exact colour_tree_join 8 forces_007884 forces_007993
theorem forces_007859 : ColourForcesClause fixedClauses [2, 6, 4] [7, 0, 1, 5, 3] := by
  exact colour_tree_join 14 forces_007860 forces_007883
theorem forces_007817 : ColourForcesClause fixedClauses [2, 6, 4] [0, 1, 5, 3] := by
  exact colour_tree_join 7 forces_007818 forces_007859
theorem forces_007647 : ColourForcesClause fixedClauses [2, 6, 4] [1, 5, 3] := by
  exact colour_tree_join 0 forces_007648 forces_007817
theorem forces_008014 : ColourForcesClause fixedClauses [7, 0, 6, 4] [2, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 90) (.pivot 10 (.pivot 19 (.pivot 14 (.leaf 48) (.pivot 13 (.leaf 161) (.leaf 96))) (.pivot 16 (.leaf 163) (.pivot 18 (.pivot 15 (.pivot 14 (.leaf 246) (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 11 (.pivot 8 (.leaf 72) (.leaf 204)) (.leaf 203)) (.leaf 113)) (.leaf 172)) (.leaf 96))) (.leaf 279)) (.leaf 208)))) (.leaf 186))) [7, 0, 6, 4] [2, 1, 5, 3] (by decide +kernel)
theorem forces_008044 : ColourForcesClause fixedClauses [14, 0, 6, 4] [7, 2, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 12 (.pivot 19 (.leaf 48) (.pivot 18 (.leaf 284) (.leaf 208))) (.pivot 18 (.pivot 15 (.leaf 283) (.pivot 19 (.leaf 48) (.leaf 279))) (.leaf 268))) (.pivot 10 (.pivot 19 (.leaf 48) (.pivot 18 (.pivot 13 (.pivot 15 (.pivot 17 (.pivot 12 (.leaf 284) (.pivot 11 (.pivot 20 (.pivot 8 (.leaf 72) (.leaf 204)) (.leaf 113)) (.leaf 203))) (.leaf 52)) (.leaf 279)) (.leaf 168)) (.leaf 208))) (.leaf 1))) [14, 0, 6, 4] [7, 2, 1, 5, 3] (by decide +kernel)
theorem forces_008080 : ColourForcesClause fixedClauses [10, 0, 6, 4] [14, 7, 2, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 11 (.pivot 8 (.pivot 15 (.pivot 18 (.leaf 72) (.pivot 12 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 77) (.leaf 208)) (.leaf 290)) (.leaf 296)) (.leaf 268))) (.pivot 12 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 77) (.leaf 279)) (.leaf 289)) (.leaf 288)) (.leaf 297))) (.pivot 15 (.pivot 9 (.pivot 12 (.pivot 16 (.pivot 19 (.leaf 77) (.leaf 209)) (.leaf 57)) (.leaf 204)) (.leaf 207)) (.leaf 49))) (.pivot 15 (.pivot 18 (.pivot 8 (.pivot 12 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 77) (.leaf 205)) (.leaf 291)) (.leaf 269)) (.leaf 203)) (.pivot 9 (.pivot 12 (.pivot 16 (.pivot 19 (.leaf 77) (.leaf 205)) (.leaf 57)) (.leaf 203)) (.leaf 207))) (.leaf 75)) (.leaf 106))) (.pivot 12 (.pivot 8 (.pivot 11 (.pivot 15 (.pivot 18 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 68) (.leaf 174)) (.leaf 249)) (.leaf 227)) (.leaf 199)) (.leaf 275)) (.leaf 107)) (.leaf 202)) (.leaf 113))) (.pivot 8 (.pivot 11 (.pivot 9 (.pivot 12 (.pivot 15 (.pivot 18 (.pivot 16 (.pivot 19 (.leaf 68) (.leaf 172)) (.leaf 251)) (.leaf 267)) (.leaf 278)) (.leaf 229)) (.leaf 52)) (.leaf 266)) (.leaf 103))) (.pivot 18 (.pivot 8 (.pivot 11 (.pivot 15 (.pivot 12 (.pivot 19 (.pivot 9 (.pivot 16 (.leaf 68) (.leaf 250)) (.leaf 226)) (.leaf 168)) (.leaf 96)) (.leaf 292)) (.leaf 104)) (.leaf 198)) (.leaf 159))) [10, 0, 6, 4] [14, 7, 2, 1, 5, 3] (by decide +kernel)
theorem forces_008191 : ColourForcesClause fixedClauses [0, 6, 4] [10, 14, 7, 2, 1, 5, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 9 (.pivot 15 (.pivot 12 (.pivot 19 (.pivot 18 (.pivot 8 (.pivot 11 (.leaf 68) (.leaf 263)) (.leaf 17)) (.leaf 262)) (.leaf 181)) (.leaf 186)) (.leaf 25)) (.leaf 1)) (.leaf 4)) [0, 6, 4] [10, 14, 7, 2, 1, 5, 3] (by decide +kernel)

#print axioms forces_007883
#print axioms forces_007859
#print axioms forces_007817
#print axioms forces_007647
#print axioms forces_008014
#print axioms forces_008044
#print axioms forces_008080
#print axioms forces_008191
end FiniteTopology.R865TenTargetReplay.SplitMixed028_003
