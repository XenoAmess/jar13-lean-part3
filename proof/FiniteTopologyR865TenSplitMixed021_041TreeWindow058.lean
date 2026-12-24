module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow057

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_015821 : ColourForcesClause fixedClauses [2, 1, 15] [20, 10, 0, 5] := by
  exact colour_tree_join 7 forces_015822 forces_015993
theorem forces_016048 : ColourForcesClause fixedClauses [1, 15] [2, 20, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 11 (.pivot 21 (.pivot 16 (.pivot 24 (.pivot 9 (.pivot 7 (.pivot 22 (.pivot 8 (.pivot 14 (.pivot 23 (.leaf 52) (.pivot 13 (.pivot 12 (.leaf 145) (.leaf 25)) (.leaf 76))) (.leaf 27)) (.pivot 13 (.pivot 14 (.pivot 12 (.pivot 23 (.leaf 121) (.leaf 91)) (.leaf 25)) (.leaf 27)) (.leaf 89))) (.leaf 92)) (.leaf 21)) (.leaf 49)) (.leaf 118)) (.pivot 24 (.pivot 9 (.pivot 14 (.pivot 7 (.pivot 8 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 24)) (.leaf 25)) (.leaf 317)) (.leaf 21)) (.leaf 27)) (.leaf 49)) (.leaf 118))) (.leaf 53)) (.leaf 23)) (.leaf 47)) [1, 15] [2, 20, 10, 0, 5] (by decide +kernel)
theorem forces_015820 : ColourForcesClause fixedClauses [1, 15] [20, 10, 0, 5] := by
  exact colour_tree_join 2 forces_015821 forces_016048
theorem forces_016097 : ColourForcesClause fixedClauses [15] [1, 20, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 2 (.pivot 12 (.pivot 22 (.pivot 17 (.pivot 13 (.pivot 23 (.pivot 8 (.pivot 6 (.pivot 14 (.pivot 11 (.pivot 9 (.leaf 145) (.pivot 21 (.pivot 24 (.leaf 121) (.leaf 80)) (.leaf 74))) (.leaf 46)) (.pivot 9 (.pivot 21 (.pivot 24 (.leaf 52) (.leaf 99)) (.leaf 74)) (.leaf 78))) (.leaf 0)) (.leaf 4)) (.leaf 104)) (.leaf 5)) (.pivot 14 (.pivot 13 (.pivot 11 (.pivot 9 (.pivot 6 (.pivot 8 (.leaf 145) (.leaf 4)) (.leaf 0)) (.leaf 316)) (.leaf 46)) (.leaf 5)) (.leaf 197))) (.leaf 105)) (.leaf 100)) (.pivot 9 (.pivot 8 (.pivot 6 (.pivot 14 (.pivot 11 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 5)) (.leaf 25)) (.leaf 23)) (.leaf 27)) (.leaf 0)) (.leaf 4)) (.leaf 49))) (.leaf 71)) [15] [1, 20, 10, 0, 5] (by decide +kernel)
theorem forces_015819 : ColourForcesClause fixedClauses [15] [20, 10, 0, 5] := by
  exact colour_tree_join 1 forces_015820 forces_016097
theorem forces_015211 : ColourForcesClause fixedClauses [15] [10, 0, 5] := by
  exact colour_tree_join 20 forces_015212 forces_015819
theorem forces_016163 : ColourForcesClause fixedClauses [4, 3, 2, 1, 20] [15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 14) (.pivot 7 (.pivot 12 (.pivot 22 (.pivot 9 (.pivot 6 (.pivot 8 (.leaf 11) (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 229)) (.leaf 89)) (.leaf 2))) (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 229)) (.leaf 30)) (.leaf 1))) (.leaf 199)) (.pivot 6 (.pivot 9 (.pivot 8 (.leaf 11) (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 229)) (.leaf 89)) (.leaf 2))) (.leaf 199)) (.leaf 182))) (.leaf 242)) (.leaf 203))) (.pivot 6 (.pivot 11 (.pivot 7 (.pivot 9 (.pivot 8 (.leaf 11) (.pivot 21 (.pivot 12 (.pivot 14 (.pivot 13 (.leaf 184) (.leaf 89)) (.leaf 245)) (.leaf 243)) (.leaf 236))) (.leaf 235)) (.leaf 215)) (.leaf 58)) (.leaf 221))) (.pivot 6 (.pivot 7 (.pivot 9 (.pivot 8 (.leaf 11) (.leaf 201)) (.leaf 260)) (.pivot 11 (.pivot 14 (.pivot 12 (.pivot 13 (.leaf 184) (.leaf 238)) (.leaf 84)) (.leaf 177)) (.leaf 50))) (.leaf 181))) (.pivot 7 (.pivot 17 (.pivot 12 (.pivot 6 (.pivot 8 (.pivot 9 (.leaf 11) (.pivot 22 (.pivot 18 (.pivot 14 (.pivot 11 (.pivot 13 (.leaf 184) (.leaf 6)) (.leaf 3)) (.leaf 78)) (.leaf 260)) (.leaf 298))) (.leaf 146)) (.leaf 8)) (.leaf 137)) (.pivot 9 (.pivot 6 (.pivot 8 (.leaf 11) (.leaf 146)) (.leaf 8)) (.leaf 165))) (.leaf 178))) [4, 3, 2, 1, 20] [15, 10, 0, 5] (by decide +kernel)
theorem forces_016270 : ColourForcesClause fixedClauses [3, 2, 1, 20] [4, 15, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 7 (.pivot 9 (.pivot 8 (.pivot 12 (.pivot 14 (.pivot 11 (.pivot 13 (.leaf 145) (.leaf 107)) (.pivot 17 (.pivot 22 (.pivot 13 (.pivot 16 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 54)) (.leaf 3)) (.leaf 107)) (.leaf 126)) (.leaf 43))) (.leaf 93)) (.leaf 106)) (.leaf 75)) (.leaf 68)) (.leaf 70)) (.pivot 17 (.pivot 12 (.pivot 7 (.pivot 22 (.pivot 13 (.pivot 18 (.pivot 11 (.pivot 14 (.pivot 16 (.pivot 19 (.leaf 29) (.leaf 205)) (.leaf 8)) (.leaf 93)) (.leaf 1)) (.leaf 181)) (.leaf 30)) (.leaf 97)) (.leaf 70)) (.leaf 16)) (.leaf 209))) [3, 2, 1, 20] [4, 15, 10, 0, 5] (by decide +kernel)

#print axioms forces_015821
#print axioms forces_016048
#print axioms forces_015820
#print axioms forces_016097
#print axioms forces_015819
#print axioms forces_015211
#print axioms forces_016163
#print axioms forces_016270
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
