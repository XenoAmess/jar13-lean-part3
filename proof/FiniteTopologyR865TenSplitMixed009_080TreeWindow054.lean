module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow052
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow053

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_015070 : ColourForcesClause fixedClauses [1, 2] [3, 4] := by
  exact colour_tree_join 0 forces_015071 forces_015792
theorem forces_016429 : ColourForcesClause fixedClauses [5, 6, 11, 0, 2] [1, 3, 4] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 92) (.pivot 7 (.leaf 5) (.pivot 16 (.pivot 21 (.pivot 17 (.leaf 97) (.pivot 22 (.leaf 139) (.pivot 9 (.pivot 14 (.pivot 24 (.pivot 19 (.leaf 50) (.pivot 13 (.pivot 8 (.pivot 18 (.pivot 23 (.leaf 33) (.leaf 366)) (.leaf 120)) (.leaf 118)) (.leaf 367))) (.pivot 19 (.pivot 8 (.pivot 18 (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 125)) (.leaf 123)) (.leaf 351)) (.leaf 347)) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 33) (.leaf 125)) (.leaf 120)) (.leaf 123)) (.leaf 118)))) (.pivot 18 (.pivot 8 (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 320)) (.leaf 194)) (.leaf 341)) (.leaf 343))) (.pivot 23 (.pivot 18 (.pivot 8 (.pivot 13 (.leaf 33) (.leaf 89)) (.leaf 4)) (.leaf 88)) (.leaf 90))))) (.pivot 8 (.pivot 13 (.pivot 22 (.leaf 139) (.pivot 17 (.leaf 97) (.pivot 18 (.pivot 23 (.pivot 9 (.pivot 19 (.pivot 14 (.pivot 24 (.leaf 61) (.leaf 156)) (.leaf 159)) (.leaf 270)) (.leaf 370)) (.leaf 72)) (.leaf 362)))) (.leaf 43)) (.leaf 363))) (.pivot 14 (.pivot 9 (.pivot 22 (.leaf 139) (.pivot 24 (.pivot 19 (.pivot 17 (.leaf 97) (.pivot 21 (.pivot 13 (.pivot 8 (.pivot 18 (.pivot 23 (.leaf 61) (.leaf 364)) (.leaf 59)) (.leaf 169)) (.leaf 365)) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 61) (.leaf 72)) (.leaf 59)) (.leaf 43)) (.leaf 169)))) (.leaf 158)) (.leaf 359))) (.leaf 9)) (.leaf 373))))) [5, 6, 11, 0, 2] [1, 3, 4] (by decide +kernel)
theorem forces_016543 : ColourForcesClause fixedClauses [10, 6, 11, 0, 2] [5, 1, 3, 4] := by
  exact ColourTree.check_sound (.pivot 7 (.leaf 131) (.pivot 12 (.leaf 16) (.pivot 16 (.pivot 21 (.pivot 17 (.leaf 98) (.pivot 19 (.pivot 24 (.pivot 9 (.pivot 14 (.leaf 50) (.pivot 22 (.leaf 24) (.pivot 18 (.pivot 8 (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 320)) (.leaf 194)) (.leaf 341)) (.leaf 343)))) (.pivot 22 (.leaf 24) (.pivot 23 (.pivot 18 (.pivot 8 (.pivot 13 (.leaf 33) (.leaf 89)) (.leaf 4)) (.leaf 88)) (.leaf 90)))) (.pivot 8 (.pivot 18 (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 125)) (.leaf 123)) (.leaf 351)) (.leaf 347))) (.pivot 13 (.pivot 23 (.pivot 8 (.pivot 18 (.leaf 33) (.leaf 120)) (.leaf 118)) (.leaf 366)) (.leaf 367)))) (.pivot 8 (.pivot 13 (.pivot 17 (.leaf 98) (.pivot 18 (.pivot 23 (.pivot 22 (.leaf 24) (.pivot 9 (.pivot 19 (.pivot 14 (.pivot 24 (.leaf 61) (.leaf 156)) (.leaf 159)) (.leaf 270)) (.leaf 370))) (.leaf 72)) (.leaf 362))) (.leaf 43)) (.leaf 363))) (.pivot 13 (.pivot 8 (.pivot 23 (.pivot 18 (.pivot 17 (.leaf 98) (.pivot 22 (.leaf 24) (.pivot 21 (.pivot 14 (.pivot 24 (.pivot 9 (.pivot 19 (.leaf 61) (.leaf 158)) (.leaf 9)) (.leaf 359)) (.leaf 373)) (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 156)) (.leaf 158)) (.leaf 159)) (.leaf 9))))) (.leaf 59)) (.leaf 364)) (.leaf 169)) (.leaf 365))))) [10, 6, 11, 0, 2] [5, 1, 3, 4] (by decide +kernel)
theorem forces_016651 : ColourForcesClause fixedClauses [20, 21, 16, 6, 11, 0, 2] [10, 5, 1, 3, 4] := by
  exact ColourTree.check_sound (.pivot 7 (.leaf 275) (.pivot 12 (.leaf 71) (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 24 (.leaf 50) (.pivot 17 (.leaf 99) (.pivot 8 (.pivot 18 (.pivot 22 (.leaf 25) (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 125)) (.leaf 123))) (.leaf 162)) (.leaf 170)))) (.pivot 13 (.pivot 8 (.pivot 17 (.leaf 99) (.pivot 23 (.pivot 18 (.leaf 33) (.leaf 120)) (.leaf 261))) (.leaf 118)) (.leaf 168))) (.pivot 18 (.pivot 8 (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 320)) (.leaf 194)) (.leaf 341)) (.leaf 163))) (.pivot 23 (.pivot 13 (.pivot 8 (.pivot 18 (.leaf 33) (.leaf 88)) (.leaf 4)) (.leaf 89)) (.leaf 90))))) [20, 21, 16, 6, 11, 0, 2] [10, 5, 1, 3, 4] (by decide +kernel)
theorem forces_016702 : ColourForcesClause fixedClauses [21, 16, 6, 11, 0, 2] [20, 10, 5, 1, 3, 4] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 13 (.pivot 8 (.pivot 23 (.pivot 18 (.leaf 33) (.pivot 12 (.leaf 93) (.pivot 22 (.leaf 268) (.pivot 7 (.leaf 68) (.pivot 14 (.pivot 24 (.pivot 9 (.pivot 19 (.leaf 50) (.leaf 120)) (.leaf 88)) (.leaf 162)) (.leaf 163)))))) (.pivot 12 (.leaf 93) (.pivot 19 (.pivot 9 (.pivot 14 (.pivot 22 (.leaf 245) (.pivot 24 (.leaf 50) (.leaf 125))) (.leaf 320)) (.leaf 153)) (.leaf 177)))) (.pivot 24 (.pivot 9 (.pivot 19 (.pivot 14 (.leaf 50) (.pivot 7 (.leaf 68) (.pivot 12 (.leaf 93) (.leaf 341)))) (.leaf 118)) (.leaf 4)) (.leaf 170))) (.pivot 19 (.pivot 9 (.pivot 14 (.pivot 24 (.leaf 50) (.leaf 123)) (.leaf 194)) (.leaf 105)) (.leaf 168))) (.pivot 18 (.pivot 8 (.pivot 13 (.pivot 23 (.leaf 33) (.pivot 19 (.pivot 9 (.pivot 14 (.pivot 24 (.leaf 50) (.leaf 125)) (.leaf 320)) (.leaf 153)) (.leaf 177))) (.pivot 19 (.pivot 9 (.pivot 14 (.pivot 24 (.leaf 50) (.leaf 123)) (.leaf 194)) (.leaf 105)) (.leaf 168))) (.pivot 24 (.pivot 19 (.pivot 9 (.pivot 14 (.leaf 50) (.leaf 334)) (.leaf 4)) (.leaf 118)) (.leaf 170))) (.pivot 14 (.pivot 24 (.pivot 19 (.pivot 9 (.leaf 50) (.leaf 88)) (.leaf 120)) (.leaf 162)) (.leaf 163)))) [21, 16, 6, 11, 0, 2] [20, 10, 5, 1, 3, 4] (by decide +kernel)
theorem forces_016650 : ColourForcesClause fixedClauses [21, 16, 6, 11, 0, 2] [10, 5, 1, 3, 4] := by
  exact colour_tree_join 20 forces_016651 forces_016702
theorem forces_016799 : ColourForcesClause fixedClauses [16, 6, 11, 0, 2] [21, 10, 5, 1, 3, 4] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 13 (.pivot 15 (.pivot 12 (.leaf 93) (.pivot 7 (.leaf 68) (.pivot 18 (.pivot 23 (.pivot 22 (.leaf 268) (.pivot 9 (.pivot 17 (.leaf 69) (.pivot 14 (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 156)) (.leaf 270)) (.leaf 159))) (.leaf 107))) (.leaf 72)) (.leaf 161)))) (.pivot 20 (.pivot 18 (.pivot 23 (.pivot 7 (.leaf 275) (.pivot 17 (.leaf 99) (.pivot 12 (.leaf 71) (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 156)) (.leaf 270)) (.leaf 159)) (.leaf 107))))) (.leaf 72)) (.leaf 161)) (.pivot 18 (.pivot 23 (.pivot 9 (.pivot 19 (.pivot 14 (.pivot 24 (.leaf 61) (.leaf 156)) (.leaf 159)) (.leaf 157)) (.leaf 107)) (.leaf 72)) (.leaf 161)))) (.leaf 43)) (.leaf 45)) [16, 6, 11, 0, 2] [21, 10, 5, 1, 3, 4] (by decide +kernel)
theorem forces_016649 : ColourForcesClause fixedClauses [16, 6, 11, 0, 2] [10, 5, 1, 3, 4] := by
  exact colour_tree_join 21 forces_016650 forces_016799

#print axioms forces_015070
#print axioms forces_016429
#print axioms forces_016543
#print axioms forces_016651
#print axioms forces_016702
#print axioms forces_016650
#print axioms forces_016799
#print axioms forces_016649
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
