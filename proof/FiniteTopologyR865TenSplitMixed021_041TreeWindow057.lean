module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow056

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_015768 : ColourForcesClause fixedClauses [20, 15] [1, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 6 (.pivot 9 (.pivot 8 (.pivot 11 (.pivot 12 (.pivot 19 (.pivot 23 (.leaf 271) (.pivot 24 (.leaf 272) (.pivot 14 (.pivot 21 (.leaf 227) (.pivot 13 (.leaf 145) (.leaf 5))) (.leaf 101)))) (.pivot 24 (.pivot 18 (.leaf 267) (.pivot 16 (.leaf 255) (.pivot 14 (.pivot 13 (.leaf 145) (.leaf 5)) (.leaf 218)))) (.pivot 14 (.pivot 13 (.leaf 145) (.leaf 5)) (.pivot 16 (.pivot 22 (.leaf 186) (.leaf 102)) (.leaf 218))))) (.leaf 100)) (.leaf 46)) (.leaf 4)) (.pivot 12 (.pivot 2 (.pivot 22 (.pivot 17 (.leaf 248) (.leaf 316)) (.leaf 69)) (.leaf 49)) (.leaf 73))) (.leaf 0)) (.leaf 71)) [20, 15] [1, 10, 0, 5] (by decide +kernel)
theorem forces_015212 : ColourForcesClause fixedClauses [20, 15] [10, 0, 5] := by
  exact colour_tree_join 1 forces_015213 forces_015768
theorem forces_015824 : ColourForcesClause fixedClauses [3, 6, 7, 2, 1, 15] [20, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 8 (.pivot 9 (.leaf 11) (.pivot 12 (.pivot 22 (.pivot 17 (.pivot 14 (.pivot 11 (.pivot 13 (.leaf 184) (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 76)) (.leaf 7))) (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 40)) (.leaf 12))) (.leaf 78)) (.pivot 11 (.pivot 14 (.pivot 13 (.leaf 184) (.pivot 21 (.pivot 16 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 76)) (.leaf 161)) (.leaf 7))) (.leaf 78)) (.leaf 51))) (.leaf 166)) (.leaf 141))) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 184) (.pivot 22 (.pivot 17 (.pivot 24 (.pivot 21 (.pivot 23 (.leaf 45) (.leaf 91)) (.leaf 59)) (.leaf 99)) (.pivot 21 (.pivot 24 (.pivot 23 (.leaf 45) (.leaf 91)) (.leaf 99)) (.leaf 59))) (.leaf 150))) (.leaf 89)) (.pivot 21 (.pivot 16 (.pivot 9 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 139)) (.leaf 91)) (.leaf 112)) (.leaf 141)) (.leaf 143)) (.leaf 13))) (.leaf 2))) (.pivot 12 (.pivot 22 (.pivot 8 (.pivot 9 (.pivot 13 (.pivot 14 (.pivot 11 (.leaf 145) (.pivot 17 (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 96)) (.leaf 40)) (.leaf 12)) (.leaf 43))) (.leaf 93)) (.leaf 107)) (.leaf 68)) (.leaf 75)) (.leaf 108)) (.leaf 106))) [3, 6, 7, 2, 1, 15] [20, 10, 0, 5] (by decide +kernel)
theorem forces_015927 : ColourForcesClause fixedClauses [6, 7, 2, 1, 15] [3, 20, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 11 (.pivot 9 (.pivot 8 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 110)) (.leaf 83)) (.leaf 18)) (.leaf 79)) (.leaf 34)) (.pivot 9 (.pivot 8 (.pivot 4 (.pivot 11 (.pivot 24 (.pivot 21 (.pivot 22 (.pivot 23 (.leaf 52) (.leaf 86)) (.leaf 112)) (.leaf 13)) (.leaf 113)) (.leaf 34)) (.leaf 106)) (.leaf 18)) (.leaf 79))) [6, 7, 2, 1, 15] [3, 20, 10, 0, 5] (by decide +kernel)
theorem forces_015823 : ColourForcesClause fixedClauses [6, 7, 2, 1, 15] [20, 10, 0, 5] := by
  exact colour_tree_join 3 forces_015824 forces_015927
theorem forces_015956 : ColourForcesClause fixedClauses [7, 2, 1, 15] [6, 20, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 22 (.pivot 3 (.pivot 4 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 184) (.pivot 17 (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 99)) (.leaf 38)) (.leaf 10)) (.leaf 125))) (.leaf 30)) (.leaf 1)) (.pivot 17 (.pivot 13 (.pivot 23 (.pivot 11 (.pivot 14 (.pivot 21 (.pivot 24 (.leaf 121) (.leaf 96)) (.leaf 10)) (.leaf 93)) (.leaf 1)) (.leaf 38)) (.leaf 30)) (.leaf 249))) (.leaf 15)) (.leaf 37)) (.leaf 16)) [7, 2, 1, 15] [6, 20, 10, 0, 5] (by decide +kernel)
theorem forces_015822 : ColourForcesClause fixedClauses [7, 2, 1, 15] [20, 10, 0, 5] := by
  exact colour_tree_join 6 forces_015823 forces_015956
theorem forces_015993 : ColourForcesClause fixedClauses [2, 1, 15] [7, 20, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 3 (.pivot 4 (.pivot 6 (.pivot 11 (.pivot 21 (.pivot 12 (.pivot 14 (.pivot 13 (.leaf 184) (.pivot 16 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 179)) (.leaf 76)) (.leaf 87)) (.leaf 176))) (.leaf 177)) (.leaf 84)) (.leaf 60)) (.leaf 50)) (.pivot 11 (.pivot 14 (.pivot 12 (.pivot 13 (.leaf 184) (.leaf 30)) (.leaf 16)) (.leaf 124)) (.leaf 1))) (.leaf 70)) (.pivot 6 (.pivot 11 (.pivot 21 (.pivot 16 (.pivot 14 (.pivot 12 (.pivot 4 (.pivot 24 (.pivot 13 (.pivot 22 (.pivot 23 (.leaf 121) (.leaf 86)) (.leaf 87)) (.leaf 83)) (.leaf 82)) (.leaf 70)) (.leaf 84)) (.leaf 85)) (.leaf 19)) (.leaf 28)) (.leaf 34)) (.leaf 15))) [2, 1, 15] [7, 20, 10, 0, 5] (by decide +kernel)

#print axioms forces_015768
#print axioms forces_015212
#print axioms forces_015824
#print axioms forces_015927
#print axioms forces_015823
#print axioms forces_015956
#print axioms forces_015822
#print axioms forces_015993
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
