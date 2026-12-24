module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow044

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012312 : ColourForcesClause fixedClauses [17, 16, 20, 0] [18, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 6 (.pivot 1 (.pivot 24 (.leaf 132) (.pivot 21 (.leaf 74) (.pivot 22 (.leaf 105) (.pivot 9 (.pivot 23 (.leaf 104) (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 238)) (.leaf 296)) (.leaf 54)) (.leaf 228)) (.leaf 201))) (.leaf 222))))) (.pivot 2 (.pivot 23 (.leaf 133) (.pivot 21 (.leaf 53) (.pivot 22 (.leaf 92) (.pivot 9 (.pivot 8 (.pivot 24 (.leaf 118) (.pivot 12 (.pivot 14 (.pivot 13 (.pivot 11 (.leaf 145) (.leaf 54)) (.leaf 238)) (.leaf 228)) (.leaf 240))) (.leaf 201)) (.leaf 222))))) (.pivot 9 (.pivot 8 (.pivot 3 (.pivot 22 (.leaf 130) (.pivot 24 (.leaf 131) (.pivot 21 (.leaf 28) (.pivot 14 (.pivot 19 (.pivot 23 (.leaf 86) (.pivot 12 (.pivot 11 (.pivot 13 (.leaf 145) (.leaf 238)) (.leaf 54)) (.leaf 240))) (.pivot 13 (.pivot 11 (.pivot 12 (.leaf 145) (.leaf 240)) (.leaf 54)) (.leaf 238))) (.leaf 228))))) (.pivot 4 (.pivot 21 (.leaf 134) (.pivot 23 (.leaf 129) (.pivot 14 (.pivot 12 (.pivot 13 (.pivot 11 (.leaf 145) (.leaf 54)) (.leaf 238)) (.leaf 240)) (.leaf 257)))) (.pivot 14 (.pivot 12 (.pivot 13 (.pivot 11 (.leaf 145) (.leaf 54)) (.leaf 238)) (.leaf 240)) (.leaf 257)))) (.leaf 201)) (.leaf 253)))) (.leaf 181)) (.pivot 11 (.pivot 12 (.pivot 14 (.pivot 1 (.pivot 21 (.leaf 74) (.leaf 226)) (.leaf 306)) (.leaf 177)) (.leaf 84)) (.leaf 50))) [17, 16, 20, 0] [18, 15, 10, 5] (by decide +kernel)
theorem forces_011920 : ColourForcesClause fixedClauses [17, 16, 20, 0] [15, 10, 5] := by
  exact colour_tree_join 18 forces_011921 forces_012312
theorem forces_012423 : ColourForcesClause fixedClauses [16, 20, 0] [17, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 7 (.pivot 11 (.pivot 1 (.pivot 21 (.leaf 74) (.pivot 22 (.leaf 105) (.pivot 23 (.leaf 104) (.pivot 9 (.pivot 8 (.pivot 24 (.leaf 132) (.pivot 14 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 297)) (.leaf 243)) (.leaf 245))) (.leaf 236)) (.leaf 235))))) (.pivot 8 (.pivot 2 (.pivot 23 (.leaf 119) (.pivot 22 (.leaf 92) (.pivot 21 (.leaf 53) (.pivot 9 (.pivot 13 (.pivot 12 (.pivot 14 (.leaf 145) (.leaf 245)) (.leaf 243)) (.leaf 244)) (.leaf 235))))) (.pivot 9 (.pivot 3 (.pivot 22 (.leaf 115) (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 145) (.leaf 245)) (.leaf 244)) (.leaf 243))) (.pivot 13 (.pivot 12 (.pivot 14 (.leaf 145) (.leaf 245)) (.leaf 243)) (.leaf 244))) (.leaf 235))) (.leaf 254))) (.leaf 58)) (.leaf 215)) (.leaf 221)) [16, 20, 0] [17, 15, 10, 5] (by decide +kernel)
theorem forces_011919 : ColourForcesClause fixedClauses [16, 20, 0] [15, 10, 5] := by
  exact colour_tree_join 17 forces_011920 forces_012423
theorem forces_012486 : ColourForcesClause fixedClauses [20, 0] [16, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 17 (.pivot 12 (.pivot 2 (.pivot 22 (.leaf 92) (.pivot 21 (.leaf 53) (.pivot 6 (.pivot 9 (.pivot 8 (.pivot 24 (.leaf 118) (.pivot 23 (.leaf 133) (.pivot 14 (.pivot 13 (.pivot 11 (.leaf 145) (.leaf 3)) (.leaf 6)) (.leaf 303)))) (.leaf 146)) (.leaf 298)) (.leaf 8)))) (.pivot 9 (.pivot 6 (.pivot 1 (.pivot 24 (.leaf 103) (.pivot 21 (.leaf 74) (.pivot 22 (.leaf 105) (.pivot 14 (.pivot 11 (.pivot 8 (.pivot 13 (.leaf 145) (.leaf 6)) (.leaf 146)) (.leaf 3)) (.leaf 213))))) (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 4 (.pivot 21 (.leaf 127) (.pivot 13 (.leaf 145) (.leaf 6))) (.pivot 13 (.leaf 145) (.leaf 6))) (.leaf 3)) (.leaf 213)) (.leaf 146))) (.leaf 8)) (.leaf 164))) (.leaf 137)) (.pivot 9 (.pivot 6 (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 6)) (.leaf 137)) (.leaf 3)) (.leaf 149)) (.leaf 146)) (.leaf 8)) (.leaf 165))) (.leaf 178)) [20, 0] [16, 15, 10, 5] (by decide +kernel)
theorem forces_011918 : ColourForcesClause fixedClauses [20, 0] [15, 10, 5] := by
  exact colour_tree_join 16 forces_011919 forces_012486
theorem forces_012569 : ColourForcesClause fixedClauses [14, 1, 21, 11, 6, 16, 0] [20, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 9 (.pivot 7 (.pivot 8 (.pivot 13 (.leaf 145) (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 35) (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 272)) (.leaf 76)) (.leaf 246))) (.pivot 22 (.pivot 24 (.pivot 23 (.leaf 52) (.leaf 76)) (.leaf 270)) (.leaf 248))) (.leaf 238))) (.pivot 13 (.pivot 18 (.pivot 17 (.pivot 19 (.leaf 29) (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 121) (.leaf 272)) (.leaf 91)) (.leaf 246))) (.pivot 22 (.pivot 24 (.pivot 23 (.leaf 121) (.leaf 91)) (.leaf 270)) (.leaf 248))) (.leaf 201)) (.leaf 89))) (.pivot 17 (.pivot 19 (.pivot 13 (.pivot 18 (.leaf 29) (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 121) (.leaf 179)) (.leaf 87)) (.leaf 266))) (.pivot 18 (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 36) (.leaf 179)) (.leaf 87)) (.leaf 76)) (.leaf 238))) (.leaf 203)) (.leaf 215))) (.pivot 17 (.pivot 18 (.pivot 19 (.pivot 13 (.leaf 29) (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 36) (.leaf 80)) (.leaf 76)) (.leaf 166))) (.leaf 199)) (.leaf 260)) (.leaf 235))) (.pivot 9 (.pivot 7 (.pivot 17 (.pivot 19 (.pivot 8 (.pivot 18 (.leaf 35) (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 52) (.leaf 139)) (.leaf 112)) (.leaf 266))) (.pivot 18 (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 36) (.leaf 139)) (.leaf 112)) (.leaf 91)) (.leaf 201))) (.leaf 242)) (.leaf 243)) (.leaf 84)) (.leaf 141))) [14, 1, 21, 11, 6, 16, 0] [20, 15, 10, 5] (by decide +kernel)
theorem forces_012680 : ColourForcesClause fixedClauses [1, 21, 11, 6, 16, 0] [14, 20, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 9 (.pivot 17 (.pivot 18 (.pivot 19 (.pivot 8 (.leaf 35) (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 36) (.leaf 99)) (.leaf 91)) (.leaf 150))) (.leaf 229)) (.leaf 259)) (.leaf 245)) (.leaf 78)) (.leaf 177)) [1, 21, 11, 6, 16, 0] [14, 20, 15, 10, 5] (by decide +kernel)

#print axioms forces_012312
#print axioms forces_011920
#print axioms forces_012423
#print axioms forces_011919
#print axioms forces_012486
#print axioms forces_011918
#print axioms forces_012569
#print axioms forces_012680
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
